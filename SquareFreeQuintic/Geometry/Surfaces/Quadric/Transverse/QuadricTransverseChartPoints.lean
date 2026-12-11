/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricChartAvoidance
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricDiagonalSections
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseDerivatives
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
import Mathlib.Tactic

/-! The five occupied centres and five residual points in a common quadric chart. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "P" => Fin 2 → ℂ

set_option maxHeartbeats 1100000 in
/-- Normalizing a direction by the nonzero chart coordinate gives its
actual evaluations in the same two affine variables. -/
theorem quadricChartRealizePoint (h : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (live : c (e 3) ≠ 0)
    (E : W ≃ₗ[ℂ] W) (Q : QuadraticForm ℂ W) (model : ∀ w, quadricChartForm h (E w) = Q w)
    (v : V) (relation : ∑ i,c i*v i = 0)
    (on : Q (v ∘ cubicCommonPlaneCoordinates e) = 0)
    (pivot : E (v ∘ cubicCommonPlaneCoordinates e) 3 ≠ 0) :
    ∃ (x : P) (s : ℂ), s ≠ 0 ∧ ∀ k, eval x (quadricChartCoordinate h e c E k) = s*v k := by
  let U := cubicCommonPlaneCoordinates e
  let w := E (v ∘ U)
  let s := (w 3)⁻¹
  let y := s • w
  let x : P := ![y 1,y 2]
  have y3 : y 3 = 1 := inv_mul_cancel₀ pivot
  have eq : quadricChartForm h y = 0 := by
    change quadricChartForm h (s • E (v ∘ U)) = 0
    rw [(quadricChartForm h).map_smul,model,on,smul_zero]
  have chart : quadricChartPoint h x = y := by
    rw [quadricChartForm_apply,y3,mul_one,sub_eq_zero] at eq
    funext k
    fin_cases k
    · fin_cases h <;> exact eq.symm
    · rfl
    · rfl
    · exact y3.symm
  have recon : cubicCommonSpaceLift e c (v ∘ U) = v :=
    cubicCommonSpaceLiftReconstruct e c live _ (by simpa only [Algebra.algebraMap_self_apply] using relation)
  refine ⟨x,s,inv_ne_zero pivot,fun k => ?_⟩
  rw [← aeval_eq_eval,quadricChartCoordinateValue,chart,
    show E.symm y = s • (v ∘ U) from by simp only [y,w,map_smul,E.symm_apply_apply]]
  change (quadricLeftLinearCoordinate e c k) (s • (v ∘ U)) = s*v k
  rw [map_smul,smul_eq_mul,show (quadricLeftLinearCoordinate e c k) (v ∘ U)=v k from congrFun recon k]

set_option maxHeartbeats 950000 in
private theorem quadricResidualZeroCoordinates {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ k, c k ≠ 0)
    (adjacent : ∀ i j, i ≠ j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔
        j = i+1 ∨ i = j+1))
    (i : Fin 5) (v : V) (on : fibreCentreOnProjectedSurface D.a v)
    (relation : ∑ j,c j*v j=0) (l : v (ρ (i+2))=0) (r : v (ρ (i+4))=0) (nz : v (ρ (i+3))≠0) :
    ∀ k, v (ρ k) = 0 ↔ k=i+2 ∨ k=i+4 := by
  have excludes (k : Fin 5) (hk : k=i ∨ k=i+1) : v (ρ k) ≠ 0 := by
    intro dead
    have choices : ∀ i k : Fin 5, k=i ∨ k=i+1 →
      ∃ j, i+3≠j ∧ ¬(j=i+3+1 ∨ i+3=j+1) ∧
        ∀ q, q≠i+3 → q≠j → q=k ∨ q=i+2 ∨ q=i+4 := by decide
    obtain ⟨j,off,notAdjacent,support⟩ := choices i k hk
    have sep := ρ.injective.ne off
    have vanish (m : Fin 5) (ha : m≠ρ (i+3)) (hb : m≠ρ j) : v m=0 := by
      obtain ⟨q,rfl⟩ := ρ.surjective m
      rcases support q (fun eq => ha (congrArg ρ eq)) (fun eq => hb (congrArg ρ eq)) with e | e | e
      · exact e.symm ▸ dead
      · exact e.symm ▸ l
      · exact e.symm ▸ r
    have scale := quadricLeftCentreUnique c live _ _ sep v relation vanish
    have nonzero := mul_ne_zero (live (ρ (i+3))) nz
    exact notAdjacent ((adjacent _ _ off).mp ((leftOnScaleIff nonzero).mp (scale ▸ on)))
  intro k
  constructor
  · intro zero
    have indices : ∀ i k : Fin 5, k=i ∨ k=i+1 ∨ k=i+2 ∨ k=i+3 ∨ k=i+4 := by decide
    rcases indices i k with e | e | e | e | e
    · exact (excludes k (Or.inl e) zero).elim
    · exact (excludes k (Or.inr e) zero).elim
    · exact Or.inl e
    · exact (nz (e ▸ zero)).elim
    · exact Or.inr e
  · rintro (e|e)
    · exact e.symm ▸ l
    · exact e.symm ▸ r

/-- The three zero coordinates of an occupied centre and the two zero
coordinates of the residual point of a diagonal cut. -/
def quadricTransverseCoordinateZero : Fin 5 ⊕ Fin 5 → Fin 5 → Prop
  | .inl i, j => j ≠ i ∧ j ≠ i+1
  | .inr i, j => j = i+2 ∨ j = i+4

instance quadricTransverseCoordinateZeroDecidable : DecidableRel quadricTransverseCoordinateZero := by
  intro p j
  cases p <;> unfold quadricTransverseCoordinateZero <;> infer_instance

set_option maxHeartbeats 2200000 in
/-- In the transverse pentagon all ten directions are represented in
one polynomial chart, with the original zero-coordinate incidence. -/
theorem quadricTransverseChartPoints {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (h : Fin 2) (e ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i, c i ≠ 0) (relation : ∑ i,c i • D.a i=0)
    (E : W ≃ₗ[ℂ] W) (Q : QuadraticForm ℂ W) (chart : ∀ w, quadricChartForm h (E w) = Q w)
    (model : ∀ v : V, (∑ k,c k*v k=0) →
      (fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates e)=0))
    (adjacent : ∀ i j, i ≠ j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔ j=i+1 ∨ i=j+1))
    (cross : ∀ i : Fin 5, Q.polarBilin
      (quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ cubicCommonPlaneCoordinates e)
      (quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) ∘ cubicCommonPlaneCoordinates e) ≠ 0)
    (inside : ∀ i j, i ≠ j → ∀ v : V, v ≠ 0 → fibreCentreOnProjectedSurface D.a v →
      v i=0 → v j=0 → E (v ∘ cubicCommonPlaneCoordinates e) 3 ≠ 0) :
    ∃ x : (Fin 5 ⊕ Fin 5) → P, Function.Injective x ∧
      ∀ p j, eval (x p) (quadricChartCoordinate h e c E (ρ j))=0 ↔ quadricTransverseCoordinateZero p j := by
  let p (i : Fin 5) := quadricLeftCentre c (ρ i) (ρ (i+1))
  have sep (i j : Fin 5) (off : i≠j) : ρ i≠ρ j := ρ.injective.ne off
  have occupied (i : Fin 5) : fibreCentreOnProjectedSurface D.a (p i) :=
    (adjacent i (i+1) (by simp)).mpr (Or.inl rfl)
  have nzP (i : Fin 5) : p i ≠ 0 := by
    have hn : p i (ρ i) ≠ 0 := by
      rw [show p i (ρ i)=(c (ρ i))⁻¹ from (leftCentreAt c (sep i (i+1) (by simp))).1]
      exact inv_ne_zero (live _)
    exact fun zero => hn (congrFun zero _)
  have atP (i k : Fin 5) : p i (ρ k)=0 ↔ quadricTransverseCoordinateZero (.inl i) k := by
    rw [← Function.notMem_support,quadricLeftCentreSupport c live _ _ (sep i (i+1) (by simp))]
    simp [quadricTransverseCoordinateZero,ρ.injective.eq_iff]
  have other (i : Fin 5) :
      ∃ q : V, fibreCentreOnProjectedSurface D.a q ∧ q (ρ (i+3))≠0 ∧
        ∀ k, q (ρ k)=0 ↔ quadricTransverseCoordinateZero (.inr i) k := by
    obtain ⟨v,hv,l,r,nz,_,_⟩ :=
      (quadricDiagonalCoordinateCentreOrders D full degree c live relation ρ e adjacent Q model i).2 (cross i)
    exact ⟨v,hv,nz,quadricResidualZeroCoordinates D ρ c live adjacent i v hv
      (quadricLeftRelationAtPoint D c relation hv) l r nz⟩
  choose q onQ nzQ atQ using other
  let v : Fin 5 ⊕ Fin 5 → V := Sum.elim p q
  have points (j : Fin 5 ⊕ Fin 5) : v j≠0 ∧ fibreCentreOnProjectedSurface D.a (v j) ∧
      ∀ k, v j (ρ k)=0 ↔ quadricTransverseCoordinateZero j k := by
    cases j with
    | inl i => exact ⟨nzP i,occupied i,atP i⟩
    | inr i => exact ⟨fun zero => nzQ i (congrFun zero _),onQ i,atQ i⟩
  have two : ∀ p : Fin 5 ⊕ Fin 5, ∃ i j, i≠j ∧
      quadricTransverseCoordinateZero p i ∧ quadricTransverseCoordinateZero p j := by decide
  have realized (j : Fin 5 ⊕ Fin 5) :
      ∃ (x : P) (s : ℂ), s≠0 ∧ ∀ k, eval x (quadricChartCoordinate h e c E k)=s*v j k := by
    obtain ⟨nz,on,support⟩ := points j
    obtain ⟨i,k,apart,hi,hk⟩ := two j
    have rel := quadricLeftRelationAtPoint D c relation on
    have pivot := inside (ρ i) (ρ k) (sep _ _ apart) (v j) nz on
      ((support i).mpr hi) ((support k).mpr hk)
    exact quadricChartRealizePoint h e c (live _) E Q chart (v j) rel ((model _ rel).mp on) pivot
  choose x s nz vals using realized
  have incid (p : Fin 5 ⊕ Fin 5) (j : Fin 5) :
      eval (x p) (quadricChartCoordinate h e c E (ρ j))=0 ↔ quadricTransverseCoordinateZero p j := by
    rw [vals,mul_eq_zero,or_iff_right (nz p)]
    exact (points p).2.2 j
  refine ⟨x,fun a b eq => ?_,incid⟩
  have separate : ∀ a b : Fin 5 ⊕ Fin 5,
      (∀ j, quadricTransverseCoordinateZero a j ↔ quadricTransverseCoordinateZero b j) → a=b := by decide
  exact separate a b fun k => (incid a k).symm.trans (eq ▸ incid b k)

set_option maxHeartbeats 1000000 in
/-- At each of the ten points, each pair of vanishing coordinates has
independent first derivatives in the actual affine chart. -/
theorem quadricTransverseChartPairDet {h : Fin 2} {e ρ : Equiv.Perm (Fin 5)} {c : V} {E : W ≃ₗ[ℂ] W}
    (x : (Fin 5 ⊕ Fin 5) → P) (inj : Function.Injective x)
    (cop : ∀ i j, i≠j → IsRelPrime (quadricChartCoordinate h e c E i) (quadricChartCoordinate h e c E j))
    (zero : ∀ p j, eval (x p) (quadricChartCoordinate h e c E (ρ j))=0 ↔ quadricTransverseCoordinateZero p j)
    (p : Fin 5 ⊕ Fin 5) (i j : Fin 5) (apart : i≠j)
    (hi : quadricTransverseCoordinateZero p i) (hj : quadricTransverseCoordinateZero p j) :
    let f := quadricChartCoordinate h e c E (ρ i)
    let g := quadricChartCoordinate h e c E (ρ j)
    eval (x p) (pderiv 0 f)*eval (x p) (pderiv 1 g) -
      eval (x p) (pderiv 1 f)*eval (x p) (pderiv 0 g) ≠ 0 := by
  have second : ∀ (p : Fin 5 ⊕ Fin 5) (i j : Fin 5), i≠j →
      quadricTransverseCoordinateZero p i → quadricTransverseCoordinateZero p j →
      ∃ q, p≠q ∧ quadricTransverseCoordinateZero q i ∧ quadricTransverseCoordinateZero q j := by decide
  obtain ⟨q,ne,qi,qj⟩ := second p i j apart hi hj
  exact quadricChartPairDerivativeDet (ρ i) (ρ j) (x p) (x q) (inj.ne ne)
    (cop _ _ (ρ.injective.ne apart)) ((zero p i).mpr hi) ((zero p j).mpr hj)
    ((zero q i).mpr qi) ((zero q j).mpr qj)

end
end SquareFreeQuintic
