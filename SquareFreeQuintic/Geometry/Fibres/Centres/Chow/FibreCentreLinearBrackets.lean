/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreLinearCoordinates
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/-! Change of projective frame on actual line minors and incidence equations. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Filter
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "M" => Matrix (Fin 5) (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The alternating bracket of an ordered pair of coordinate indices. -/
def fibreCentreSignedBracket (j k : Fin 5) : Pl :=
  if h : j<k then X ⟨(j,k),h⟩ else if h : k<j then -X ⟨(k,j),h⟩ else 0

private theorem signedDegree (j k : Fin 5) : (fibreCentreSignedBracket j k).IsHomogeneous 1 := by
  unfold fibreCentreSignedBracket
  split_ifs <;> first | exact isHomogeneous_X ℂ _ | exact (isHomogeneous_X ℂ _).neg | exact isHomogeneous_zero _ _ _

private theorem signedValue (v w : Fin 5 → ℂ) (j k : Fin 5) :
    aeval (fibreCentreMinors v w) (fibreCentreSignedBracket j k)=v j*w k-w j*v k := by
  unfold fibreCentreSignedBracket
  split_ifs with h h'
  · rw [aeval_X]; rfl
  · simp only [map_neg,aeval_X,fibreCentreMinors]; ring
  · obtain rfl : j=k := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    simp [mul_comm]

/-- Substitution on Plücker polynomials induced by a linear change of point coordinates. -/
def fibreCentreBracketPull (F : M) : Pl →ₐ[ℂ] Pl := aeval (fun s : FibreCentrePluckerIndex =>
  ∑ j,∑ k,C (F s.val.1 j*F s.val.2 k)*fibreCentreSignedBracket j k)

theorem fibreCentreBracketPullDegree (F : M) {p : Pl} {d : ℕ} (hp : p.IsHomogeneous d) :
    (fibreCentreBracketPull F p).IsHomogeneous d := by
  apply IsWeightedHomogeneous.aeval hp
  intro s
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.sum
  intro k _
  exact (isHomogeneous_C _ _).mul (signedDegree j k)

/-- Specialization agrees with applying the matrix to both spanning vectors. -/
theorem fibreCentreBracketPullEval (F : M) (p : Pl) (v w : Fin 5 → ℂ) :
    eval (fibreCentreMinors v w) (fibreCentreBracketPull F p)=eval (fibreCentreMinors (F *ᵥ v) (F *ᵥ w)) p := by
  change aeval _ (aeval _ p)=_
  rw [comp_aeval_apply]
  apply congrArg (fun z => aeval (R := ℂ) z p)
  funext s
  have expand (x y : Fin 5 → ℂ) : (∑ j,x j)*(∑ k,y k)=∑ j,∑ k,x j*y k := by
    rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [map_sum,map_mul,aeval_C,Algebra.algebraMap_self_apply,signedValue,fibreCentreMinors,Matrix.mulVec,dotProduct,
    expand,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- The transformed incidence equation detects the actual points of the transformed ideal. -/
theorem fibreCentreLinearIncidence (F : M) (inv : IsUnit F.det) (I : Ideal A) (p : Pl)
    (inc : fibreCentreLineIncidence I p) :
    fibreCentreLineIncidence (I.map (fibreCentreLinearPull F).toRingHom) (fibreCentreBracketPull F p) := by
  let e := fibreCentreLinearCoordinates F inv
  intro v w free
  have lin (a b : ℂ) : F *ᵥ (a • v+b • w)=a • (F *ᵥ v)+b • (F *ᵥ w) := by
    simp [Matrix.mulVec_add,Matrix.mulVec_smul]
  have ind (a b : ℂ) (zero : a • (F *ᵥ v)+b • (F *ᵥ w)=0) : a=0 ∧ b=0 := by
    apply free
    rw [←lin] at zero
    simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul F inv,Matrix.one_mulVec,Matrix.mulVec_zero] using
      congrArg (fun t => F⁻¹ *ᵥ t) zero
  change eval (fibreCentreMinors v w) (fibreCentreBracketPull F p)=0 ↔ _
  rw [fibreCentreBracketPullEval]
  refine (inc _ _ ind).trans ?_
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  constructor
  · intro all g hg
    obtain ⟨f,hf,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hg
    exact (fibreCentreLinearPullEval F f _).trans ((congrArg (fun z => eval z f) (lin a b)).trans (all f hf))
  · intro all f hf
    rw [←lin]
    exact (fibreCentreLinearPullEval F f _).symm.trans (all _ (Ideal.mem_map_of_mem _ hf))

end
end SquareFreeQuintic
