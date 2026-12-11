/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricOccupiedCentres
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricCentreCycle
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricOccupiedCentres
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicConeTangent
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import Mathlib.Tactic

/-! Descent on the normalized coordinates at a tangent centre. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Fin.NatCast
noncomputable section

private theorem pentagonEdgeStabilizer (P : Equiv.Perm (Fin 5))
    (adj : ∀ i, P (i+1) = P i+1 ∨ P (i+1) = P i-1)
    (atEdge : (P 0=0 ∧ P 1=1) ∨ (P 0=1 ∧ P 1=0)) :
    (∀ i, P i=i) ∨ ∀ i, P i=1-i := by
  have steps (s : Fin 5) (signed : s=1 ∨ s = -1) (first : P 1=P 0+s) :
      ∀ i, P i=P 0+i*s := by
    have next (i : Fin 5) (prev : P (i+1)=P i+s) : P (i+1+1)=P (i+1)+s := by
      have choices : P (i+1+1)=P (i+1)+s ∨ P (i+1+1)=P (i+1)-s := by
        rcases signed with hs | hs
        · simpa only [hs] using adj (i+1)
        · rw [hs,← sub_eq_add_neg,sub_neg_eq_add]
          exact (adj (i+1)).symm
      exact choices.resolve_right fun back =>
        (show ∀ j : Fin 5, j+1+1≠j by decide) i (P.injective (by rw [back,prev,add_sub_cancel_right]))
    have stepN (n : ℕ) : P ((n:Fin 5)+1)=P (n:Fin 5)+s := by
      induction n with
      | zero => simpa only [Nat.cast_zero,zero_add] using first
      | succ n ih => simpa only [Nat.cast_succ] using next _ ih
    have form (n : ℕ) : P (n:Fin 5)=P 0+(n:Fin 5)*s := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,stepN,ih,add_mul,one_mul,add_assoc]
    intro i
    have hi : (i.val:Fin 5)=i := Fin.cast_val_eq_self i
    simpa only [hi] using form i.val
  rcases atEdge with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · left
    have ff := steps 1 (Or.inl rfl) (by rw [h0,h1,zero_add])
    intro i
    simpa only [h0,mul_one,zero_add] using ff i
  · right
    have ff := steps (-1) (Or.inr rfl) (by rw [h0,h1,add_neg_cancel])
    intro i
    simpa only [h0,mul_neg,mul_one,sub_eq_add_neg] using ff i

private theorem squareRootFiveSign (δ : ℂ) (sq : δ^2=5) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ δ=δ ∨ σ δ = -δ := by
  have power : (σ δ)^2=δ^2 := by rw [← map_pow,sq,map_ofNat]
  have product : (σ δ-δ)*(σ δ+δ)=0 := by linear_combination power
  exact (mul_eq_zero.mp product).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

private theorem squareRootFiveMoved :
    ∃ δ : ℂ, δ^2=5 ∧ δ≠0 ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ δ = -δ := by
  let δ := ((Real.sqrt 5:ℝ):ℂ)
  have sq : δ^2=5 := by
    dsimp only [δ]
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤5))
  have nonzero : δ≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at sq
    norm_num at sq
  have irrational : Irrational (Real.sqrt 5) :=
    (show Nat.Prime 5 by decide).irrational_sqrt
  have outside : δ ∉ Set.range (algebraMap ℚ ℂ) := by
    rintro ⟨q,hq⟩
    apply irrational
    refine ⟨q,?_⟩
    change (q:ℂ)=δ at hq
    simpa [δ] using congrArg Complex.re hq
  obtain ⟨σ,hs⟩ := not_forall.mp (fun fixed =>
    outside ((TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := ℚ) δ).mpr fixed))
  exact ⟨δ,sq,nonzero,σ,(squareRootFiveSign δ sq σ).resolve_left hs⟩

set_option maxHeartbeats 1400000 in
/-- The conjugation of the two roots of (X^2-5) can be chosen to
stabilize a prescribed edge of the actual pentagon. -/
theorem quadricTangentEdgeConjugation {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (ρ : Equiv.Perm (Fin 5))
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5),
      (∀ i, σ (D.θ (ρ i)) = D.θ (ρ (π i))) ∧
      ∀ i, π (i+1) = π i+1 ∨ π (i+1) = π i-1) :
    ∃ (δ : ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) (P : Equiv.Perm (Fin 5)),
      δ^2=5 ∧ δ≠0 ∧ σ δ = -δ ∧
      (∀ i, σ (D.θ (ρ i))=D.θ (ρ (P i))) ∧
      ((∀ i, P i=i) ∨ ∀ i, P i=1-i) := by
  obtain ⟨δ,sq,δn,flip,move⟩ := squareRootFiveMoved
  obtain ⟨numbering,rot,_,π,shift,_,_,action⟩ := branchFiveCycle D
  obtain ⟨R,rotRoot,rotAdjacent⟩ := orbit rot
  have free (i : Fin 5) : R i ≠ i := by
    intro fixed
    have eq := D.distinct ((action (ρ i)).1.symm.trans ((rotRoot i).trans (congrArg (D.θ ∘ ρ) fixed)))
    obtain ⟨j,aj⟩ := numbering.surjective (ρ i)
    rw [← aj,shift] at eq
    exact (show ∀ j : Fin 5, j+1≠j by decide) j (numbering.injective eq)
  obtain ⟨d,dn,translate⟩ := pentagonFixedFreeRotation R free rotAdjacent
  have rotate (n : ℕ) (i : Fin 5) :
      (rot^n) (D.θ (ρ i)) = D.θ (ρ (i+(n:Fin 5)*d)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,rotRoot,translate,Nat.cast_succ,add_mul,one_mul,add_assoc]
  have rotTwice : (rot^2) δ=δ := by
    rw [pow_two,AlgEquiv.mul_apply]
    rcases squareRootFiveSign δ sq rot with h | h
    · rw [h,h]
    · rw [h,map_neg,h,neg_neg]
  have evenFix (m : ℕ) : (rot^(2*m)) δ=δ := by
    rw [pow_mul]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',AlgEquiv.mul_apply,ih,rotTwice]
  obtain ⟨Q,flipRoot,flipAdjacent⟩ := orbit flip
  have signs : Q 1=Q 0+1 ∨ Q 1=Q 0-1 := by simpa only [zero_add] using flipAdjacent 0
  have shifts : ∀ d t : Fin 5, d≠0 → ∃ m : Fin 5, ((2*m.val:ℕ):Fin 5)*d=t := by decide
  let target := if Q 1=Q 0+1 then -Q 0 else 1-Q 0
  obtain ⟨m,ms⟩ := shifts d target dn
  let σ := flip.trans (rot^(2*m.val))
  have σδ : σ δ = -δ := by rw [show σ δ=(rot^(2*m.val)) (flip δ) by rfl,move,map_neg,evenFix]
  obtain ⟨P,root,adj⟩ := orbit σ
  have shiftP (i : Fin 5) : P i=Q i+target := by
    apply ρ.injective
    apply D.distinct
    rw [← root i,show σ (D.θ (ρ i))=(rot^(2*m.val)) (flip (D.θ (ρ i))) by rfl,
      flipRoot,rotate,ms]
  have edge : (P 0=0 ∧ P 1=1) ∨ (P 0=1 ∧ P 1=0) := by
    by_cases f : Q 1=Q 0+1
    · left
      rw [shiftP,shiftP,show target = -Q 0 from ite_eq_left f,f]
      constructor <;> abel
    · right
      rw [shiftP,shiftP,show target = 1-Q 0 from ite_eq_right f,signs.resolve_left f]
      constructor <;> abel
  exact ⟨δ,σ,P,sq,δn,σδ,root,pentagonEdgeStabilizer P adj edge⟩

/-- The coordinate of the left point multiplied by its coefficient in the
spanning hyperplane, in the cyclic numbering of the tangent centres. -/
def quadricPentagonCoordinate {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (ρ : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (i : Fin 5) : K :=
  algebraMap ℂ K (c (ρ i))*D.a (ρ i)

set_option maxHeartbeats 1400000 in
/-- After normalizing the spanning relation, descent acts on the five
actual left coordinates by the same permutation and a common scalar. -/
theorem quadricPentagonCoordinateAction {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (ρ : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : ∀ i,c i≠0)
    (relation : ∑ i,c i • D.a i=0)
    (occupied : ∀ i, fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ (i+1))))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (P : Equiv.Perm (Fin 5))
    (root : ∀ i, σ (D.θ (ρ i))=D.θ (ρ (P i))) :
    ∃ (τ : K ≃+* K) (μ : K), μ≠0 ∧ τ D.n=D.n ∧
      (∀ z,τ (algebraMap ℂ K z)=algebraMap ℂ K (σ z)) ∧
      ∀ i, τ (quadricPentagonCoordinate D ρ c i)=μ*quadricPentagonCoordinate D ρ c (P i) := by
  obtain ⟨π,τ,coeff,fixed,action⟩ := D.descent σ
  have reindex (i : Fin 5) : π (ρ i)=ρ (P i) := D.distinct ((action (ρ i)).1.symm.trans (root i))
  let k (i : Fin 5) := c (π (ρ i)) / σ (c (ρ i))
  have nonzero (i : Fin 5) : k i≠0 := div_ne_zero (live _) ((map_ne_zero_iff _ σ.injective).mpr (live _))
  have edge (i : Fin 5) : k i=k (i+1) := by
    let v := quadricLeftCentre c (ρ i) (ρ (i+1))
    let w (j : Fin 5) := σ (v (π.symm j))
    have onW : fibreCentreOnProjectedSurface D.a w :=
      (moveSurfacePoint D σ.toRingEquiv τ π coeff (fun j => (action j).2.1) v).mpr (occupied i)
    have lin := quadricLeftRelationAtPoint D c relation onW
    have sum : ∑ j,c (π j)*σ (v j)=0 := by
      simpa only [w,Equiv.symm_apply_apply] using
        (Equiv.sum_comp π (fun j => c j*w j)).trans lin
    suffices k i-k (i+1)=0 from sub_eq_zero.mp this
    have term (a j : Fin 5) : c (π j)*σ ((Pi.single a (c a)⁻¹ : Fin 5 → ℂ) j) =
        if j=a then c (π a)*(σ (c a))⁻¹ else 0 := by
      by_cases eq : j=a
      · subst j
        simp
      · simp [eq]
    simpa [v,quadricLeftCentre,k,Pi.sub_apply,map_sub,mul_sub,term,
      sum_sub_distrib,div_eq_mul_inv] using sum
  have constant (i : Fin 5) : k i=k 0 := by
    have step (n : ℕ) : k (n:Fin 5)=k 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.cast_succ,← edge,ih]
    have hi : (i.val:Fin 5)=i := Fin.cast_val_eq_self i
    simpa only [hi] using step i.val
  let μ := (algebraMap ℂ K (k 0) * D.a (π 0))⁻¹
  have coeffLive : algebraMap ℂ K (k 0)≠0 := (map_ne_zero _).mpr (nonzero 0)
  refine ⟨τ, μ, inv_ne_zero (mul_ne_zero coeffLive (D.unitCoords _).1), fixed, coeff, fun i => ?_⟩
  have scale : σ (c (ρ i)) = c (π (ρ i))/k 0 := by
    have r := (div_eq_iff ((map_ne_zero_iff _ σ.injective).mpr (live (ρ i)))).mp (constant i)
    exact (eq_div_iff (nonzero 0)).mpr (by rw [mul_comm]; exact r.symm)
  simp only [quadricPentagonCoordinate,map_mul,coeff,(action (ρ i)).2.1,scale,μ,
    ← reindex, div_eq_mul_inv, map_inv₀, mul_inv_rev]
  ring

end
end SquareFreeQuintic
