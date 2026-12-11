/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryAffinePrimes
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryStratumHilbert

/-! Degrees of the actual generic primes in the boundary classification. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section

private theorem pointDegree {E : Type} [Field E] [Algebra ℂ E]
    (y z : Fin 5 → E) (p q : Fin 5) (yp : y p=1) (zq : z q=1)
    (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z)=⊤)
    (ind : AlgebraicIndependent ℂ (fibreBoundaryLivePair y z p q)) (r s : ℕ)
    (left : (fibreBoundaryLiveSupport y).card=r+1) (right : (fibreBoundaryLiveSupport z).card=s+1)
    (dim : r+s=3) (A B : ℕ) :
    biHilbert y z A B=(A+r).choose r*(B+s).choose s ∧
      Tendsto (fun n : ℕ => 6*biHilbert y z (n*A) (n*B)/(n:ℝ)^3) atTop
        (𝓝 ((6:ℝ)*A^r*B^s/(r.factorial*s.factorial))) := by
  let ι : Fin (r+1) ≃ fibreBoundaryLiveSupport y := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using left)).symm
  let κ : Fin (s+1) ≃ fibreBoundaryLiveSupport z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using right)).symm
  let j := ι.toEmbedding.trans (Function.Embedding.subtype _)
  let k := κ.toEmbedding.trans (Function.Embedding.subtype _)
  have counts := fibreBoundaryGenericStratumHilbert y z p q yp zq gen ind ι κ
  refine ⟨counts A B,?_⟩
  simpa only [fibreBoundaryCoordinatePairHilbert,counts] using fibreBoundaryCoordinatePairDegree j k dim A B

/-- The bidegree pieces and all integral-ray degrees at every actual
three-dimensional boundary prime. In the base-first order the vertex
has degree B³, and the contained line has degree 3AB². -/
theorem fibreBoundaryAffinePrimeDegrees {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (d : ℕ) (side : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1))
    (e : ℕ) (surface : projectedDegree x 2 e) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (P : Ideal (MvPolynomial (Fin 8) ℂ)) [P.IsPrime]
    (liesOn : fibreBoundaryAffineIncidenceIdeal x D.θ p q d idx ≤ P) (high : 3≤affineDimension P) :
    let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
    let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
    let y := aeval (genericPoint P) ∘ Y
    let z := aeval (genericPoint P) ∘ Z
    let S := fibreBoundaryLiveSupport y
    (∃ i,Y i∈P ∨ Z i∈P) → ∀ A B : ℕ,
      biHilbert y z A B = (if S.card=1 then (B+3).choose 3 else (A+1)*(B+2).choose 2) ∧
      Tendsto (fun n : ℕ => 6*biHilbert y z (n*A) (n*B)/(n:ℝ)^3) atTop
        (𝓝 (if S.card=1 then (B:ℝ)^3 else 3*(A:ℝ)*B^2)) := by
  intro Y Z y z S dead A B
  obtain ⟨spec,zq,gen,inc⟩ := fibreBoundaryAffineGenericCoordinates x D.θ d p q idx P liesOn
  have dim : (3:Cardinal)≤Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ P)) :=
    gridParentDimension P ▸ (by exact_mod_cast high)
  obtain ⟨i,hi⟩ := dead
  have boundary : ∃ i,y i=0 ∨ z i=0 := ⟨i,hi.imp (aeval_genericPoint_eq_zero_iff P _).mpr (aeval_genericPoint_eq_zero_iff P _).mpr⟩
  obtain ⟨comp,size,ind,_⟩ := (fibreBoundaryTopIncidenceStrata D x d side e surface y z p q spec zq gen inc boundary).2 dim
  change _=Sᶜ at comp
  change S.card=1 ∨ S.card=2 at size
  have count : (fibreBoundaryLiveSupport z).card=5-S.card := by rw [comp,card_compl,Fintype.card_fin]
  rcases size with sv|sl
  · have out := pointDegree y z p q spec.1 zq gen ind 0 3 sv (by omega) rfl A B
    simpa [sv,Nat.factorial] using out
  · have out := pointDegree y z p q spec.1 zq gen ind 1 2 sl (by omega) rfl A B
    rw [ite_eq_right (by omega : S.card≠1),ite_eq_right (by omega : S.card≠1)]
    refine ⟨by simpa using out.1,?_⟩
    convert out.2 using 3
    norm_num [Nat.factorial]
    ring

end
end SquareFreeQuintic
