/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricDiagonalSections
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentIntersection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicConeTangent
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCycleSurface
import Mathlib.Tactic

/-! The five-cycle and the polar form on the occupied centres. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Fin.NatCast
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

private theorem pentagonFixedFreeRotation (P : Equiv.Perm (Fin 5))
    (free : ∀ i, P i ≠ i) (adj : ∀ i, P (i+1) = P i+1 ∨ P (i+1) = P i-1) :
    ∃ d : Fin 5, d ≠ 0 ∧ ∀ i, P i = i+d := by
  let s := P 1-P 0
  have first : P 1 = P 0+s := by simp [s]
  have sign : s = 1 ∨ s = -1 := by
    have h := adj 0
    simp only [zero_add] at h
    rcases h with hp | hm
    · left; simp [s,hp]
    · right; simp [s,hm,sub_eq_add_neg]
  have options (i : Fin 5) : P (i+1) = P i+s ∨ P (i+1) = P i-s := by
    rcases sign with hs | hs
    · simpa only [hs] using adj i
    · rw [hs,← sub_eq_add_neg,sub_neg_eq_add]
      exact (adj i).symm
  have step (i : Fin 5) (prev : P (i+1) = P i+s) : P (i+1+1) = P (i+1)+s := by
    exact (options (i+1)).resolve_right fun back =>
      (show ∀ j : Fin 5, j+1+1 ≠ j by decide) i
        (P.injective (by rw [back,prev,add_sub_cancel_right]))
  have second : P 2 = P 1+s := step 0 (by simpa only [zero_add] using first)
  have third : P 3 = P 2+s := step 1 second
  have fourth : P 4 = P 3+s := step 2 third
  have form (i : Fin 5) : P i = P 0+i*s := by
    rcases (show ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) i with rfl|rfl|rfl|rfl|rfl
    · simp
    · simpa only [one_mul] using first
    · rw [second,first,show (2 : Fin 5) = 1+1 by decide,add_mul,one_mul,add_assoc]
    · rw [third,second,first,show (3 : Fin 5) = 2+1 by decide,add_mul,one_mul,
        show (2 : Fin 5) = 1+1 by decide,add_mul,one_mul]
      abel
    · rw [fourth,third,second,first,show (4 : Fin 5) = 3+1 by decide,add_mul,one_mul,
        show (3 : Fin 5) = 2+1 by decide,add_mul,one_mul,
        show (2 : Fin 5) = 1+1 by decide,add_mul,one_mul]
      abel
  have hs : s = 1 := sign.resolve_right fun reversed => free (3*P 0) (by
    rw [form,reversed]; exact (show ∀ x : Fin 5, x+(3*x)*(-1)=3*x by decide) _)
  exact ⟨P 0,free 0,fun i => by rw [form,hs,mul_one,add_comm]⟩

set_option maxHeartbeats 1000000 in
/-- The actual branch five-cycle makes all five diagonal cuts transverse,
or all five tangent. The criterion used in the descent is the vanishing of
the third retained coordinate at every point of the cut. -/
theorem quadricDiagonalCentreOrdersUniform {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (relation : ∑ k,c k • D.a k = 0)
    (ρ e : Equiv.Perm (Fin 5))
    (on : ∀ i j, i ≠ j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔
        j = i+1 ∨ i = j+1))
    (Q : QuadraticForm ℂ W)
    (model : ∀ v : V, (∑ k,c k*v k = 0) →
      (fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates e) = 0)) :
    let U := cubicCommonPlaneCoordinates e
    let p (i : Fin 5) := quadricLeftCentre c (ρ i) (ρ (i+1))
    let q (i : Fin 5) := quadricLeftCentre c (ρ (i+1)) (ρ (i+3))
    let B (i : Fin 5) := Q.polarBilin (p i ∘ U) (q i ∘ U)
    (∀ i, B i = 0) ∨ (∀ i, B i ≠ 0) := by
  intro U p q B
  let T (i : Fin 5) := ∀ v : V, fibreCentreOnProjectedSurface D.a v →
    v (ρ (i+2)) = 0 → v (ρ (i+4)) = 0 → v (ρ (i+3)) = 0
  have tangent (i : Fin 5) : B i = 0 ↔ T i := by
    obtain ⟨double,simple⟩ := quadricDiagonalCoordinateCentreOrders D full degree c live relation
      ρ e on Q model i
    refine ⟨fun h v hv ha hb => ?_,fun h => Classical.byContradiction fun none => ?_⟩
    · obtain ⟨t,rfl⟩ := (double h).1 v hv ha hb
      have off : (ρ (i+3)) ∉ Function.support (p i) := by
        rw [quadricLeftCentreSupport c live _ _ (ρ.injective.ne (by simp))]
        have sep : ∀ j : Fin 5, j+3 ≠ j ∧ j+3 ≠ j+1 := by decide
        simp [ρ.injective.eq_iff,(sep i).1,(sep i).2]
      change t • p i (ρ (i+3)) = 0
      rw [show p i (ρ (i+3)) = 0 from Function.notMem_support.mp off,smul_zero]
    · obtain ⟨v,hv,ha,hb,hr,_,_⟩ := simple none
      exact hr (h v hv ha hb)
  obtain ⟨r,σ,τ,π,shift,coeff,_,action⟩ := branchFiveCycle D
  let P := (ρ.trans π).trans ρ.symm
  have reindex (i : Fin 5) : ρ (P i) = π (ρ i) := by simp [P]
  have free (i : Fin 5) : P i ≠ i := by
    obtain ⟨j,hj⟩ := r.surjective (ρ i)
    intro fixed
    have moved : π (ρ i) = ρ i := (reindex i).symm.trans (congrArg ρ fixed)
    rw [←hj,shift] at moved
    exact (show j+1 ≠ j by simp) (r.injective moved)
  have adj (i : Fin 5) : P (i+1) = P i+1 ∨ P (i+1) = P i-1 := by
    have onP := (on i (i+1) (by simp)).mpr (Or.inl rfl)
    have moved := quadricLeftCentreConjugate D c live relation σ.toRingEquiv τ π coeff
      (fun k => (action k).2.1) (ρ.injective.ne (by simp : i ≠ i+1)) onP
    have next := (on (P i) (P (i+1)) (P.injective.ne (by simp))).mp
      (by simpa only [reindex] using moved)
    exact next.imp id (fun h => eq_sub_iff_add_eq.mpr h.symm)
  obtain ⟨d,dn,rotate⟩ := pentagonFixedFreeRotation P free adj
  have perm (i j : Fin 5) : π (ρ (i+j)) = ρ ((i+d)+j) := by
    rw [← reindex,rotate,add_right_comm]
  have move (i : Fin 5) (hi : T i) : T (i+d) := by
    intro v hv ha hb
    let w (k : Fin 5) := σ.symm (v (π k))
    have round : (fun j => σ (w (π.symm j))) = v := by funext j; simp [w]
    have onW := (moveSurfacePoint D σ.toRingEquiv τ π coeff (fun k => (action k).2.1) w).mp
      (show fibreCentreOnProjectedSurface D.a (fun j => σ (w (π.symm j))) from round.symm ▸ hv)
    have wa : w (ρ (i+2)) = 0 := by simp only [w,perm,ha,map_zero]
    have wb : w (ρ (i+4)) = 0 := by simp only [w,perm,hb,map_zero]
    simpa only [w,perm,map_eq_zero_iff σ.symm σ.symm.injective] using hi w onW wa wb
  by_cases some : ∃ i, B i = 0
  · obtain ⟨i,hi⟩ := some
    have each (n : ℕ) : T (i+(n:Fin 5)*d) := by
      induction n with
      | zero => simpa using (tangent i).mp hi
      | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using move _ ih
    left
    intro j
    obtain ⟨n,hn⟩ := (Finite.surjective_of_injective (fiveMultiplicationInjective d dn)) (j-i)
    change n*d = j-i at hn
    have atJ := each n.val
    change T (i+(n.val : Fin 5)*d) at atJ
    rw [Fin.cast_val_eq_self,hn,add_comm i,sub_add_cancel] at atJ
    exact (tangent j).mpr atJ
  · right
    exact fun i hi => some ⟨i,hi⟩

set_option maxHeartbeats 1000000 in
/-- In the tangent case the polar matrix of the
actual defining quadric in the five centre vectors
is a nonzero multiple of the rational matrix. -/
theorem quadricOccupiedCentrePolarForm {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (ρ e : Equiv.Perm (Fin 5))
    (on : ∀ i j, i ≠ j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔
        j = i+1 ∨ i = j+1))
    (Q : QuadraticForm ℂ W)
    (model : ∀ v : V, (∑ k,c k*v k = 0) →
      (fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates e) = 0)) :
    let U := cubicCommonPlaneCoordinates e
    let p (i : Fin 5) := quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ U
    let q (i : Fin 5) := quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) ∘ U
    (∀ i, Q.polarBilin (p i) (q i) = 0) →
    ∃ A : ℂ, A ≠ 0 ∧ ∀ i j, Q.polarBilin (p i) (p j) = A*(quadricTangentGram i j : ℂ) := by
  intro U p q tangent
  have atP (i : Fin 5) : Q (p i) = 0 :=
    (model _ (quadricLeftCentreRelation c live _ _)).mp ((on i (i+1) (by simp)).mpr (Or.inl rfl))
  have atQ : Q (q 0) ≠ 0 := fun h =>
    (show ¬ ((3 : Fin 5) = 1+1 ∨ (1 : Fin 5) = 3+1) by decide)
      ((on 1 3 (by decide)).mp ((model _ (quadricLeftCentreRelation c live _ _)).mpr h))
  have addition (i : Fin 5) : p (i+1)+p (i+2) = q i := by
    funext k
    have first : i+1+1=i+2 := by exact add_assoc i 1 1
    have second : i+2+1=i+3 := by exact add_assoc i 2 1
    simp only [p,q,Pi.add_apply,Function.comp_apply,quadricLeftCentre,Pi.sub_apply,first,second]
    abel
  have cycle : ∑ i, p i = 0 := by
    funext k
    let f (i : Fin 5) := (Pi.single (ρ i) (c (ρ i))⁻¹ : V) (U k)
    rw [Finset.sum_apply]
    change (∑ i, (f i - f (i+1))) = 0
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1:Fin 5)) f).symm
  let B : Matrix (Fin 5) (Fin 5) ℂ := fun i j => Q.polarBilin (p i) (p j)
  have symm : B.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [B,QuadraticMap.polarBilin_apply_apply]
    exact QuadraticMap.polar_comm Q _ _
  have diagonal (i : Fin 5) : B i i = 0 := by
    simp [B,QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,atP]
  have adjacent (i : Fin 5) : B i (i+1) + B i (i+2) = 0 := by
    change Q.polarBilin (p i) (p (i+1)) + Q.polarBilin (p i) (p (i+2)) = 0
    rw [← map_add,addition]
    exact tangent i
  have rows (i : Fin 5) : ∑ j, B i j = 0 := by
    change ∑ j, Q.polarBilin (p i) (p j) = 0
    rw [← map_sum,cycle,map_zero]
  have gram := quadricTangentPolarForm B symm diagonal adjacent rows
  have nonzero : B 0 1 ≠ 0 := by
    intro zero
    have pair : Q.polarBilin (p 1) (p 2) = 0 := by simpa only [B,zero,zero_mul] using gram 1 2
    apply atQ
    rw [← show p 1+p 2=q 0 from addition 0,QuadraticMap.map_add Q,← QuadraticMap.polarBilin_apply_apply,
      atP,atP,pair,add_zero,add_zero]
  exact ⟨B 0 1,nonzero,gram⟩

end
end SquareFreeQuintic
