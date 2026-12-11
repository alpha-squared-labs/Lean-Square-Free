/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryIncidenceDimension
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryStratumOccurrence
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PatchBounds
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting

/-! Exact list of top-dimensional boundary components in an affine product chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section

/-- Every boundary prime of dimension three is the explicitly indexed
complementary-support prime of a contained vertex or line, and each
contained complementary product belongs to the minimal primes of the
actual incidence ideal. -/
theorem fibreBoundaryCoordinateComponents {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (d : ℕ) (side : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1))
    (e : ℕ) (surface : projectedDegree x 2 e) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    let I := fibreBoundaryAffineIncidenceIdeal x D.θ p q d idx
    let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
    let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
    (∀ (P : Ideal (MvPolynomial (Fin 8) ℂ)) [P.IsPrime], I≤P → 3≤affineDimension P →
      (∃ i,Y i∈P ∨ Z i∈P) →
      ∃ S : Finset (Fin 5), p∈S ∧ q∉S ∧ (S.card=1 ∨ S.card=2) ∧
        fibreBoundaryContainsAt x p {k : Fin 4 | p.succAbove k∉S} ∧
        P=fibreBoundaryCoordinateProductPrime S p q idx) ∧
    (∀ (S : Finset (Fin 5)), p∈S → q∉S → fibreBoundaryContainsAt x p {k : Fin 4 | p.succAbove k∉S} →
      let P := fibreBoundaryCoordinateProductPrime S p q idx
      P∈I.minimalPrimes ∧ affineDimension P=3) := by
  classical
  intro I Y Z
  constructor
  · intro P prime liesOn high boundary
    let ev := aeval (R := ℂ) (genericPoint P)
    let y := ev ∘ Y
    let z := ev ∘ Z
    let S := fibreBoundaryLiveSupport y
    let T := fibreBoundaryLiveSupport z
    obtain ⟨eqn,complement,size,contained⟩ :=
      (fibreBoundaryAffineBoundaryPrimes D x d side e surface p q idx P liesOn boundary).2 high
    change T=Sᶜ at complement
    have sy (i) : i∈S ↔ Y i∉P := by
      change i∈fibreBoundaryLiveSupport (ev ∘ Y) ↔ _
      simpa only [fibreBoundaryLiveSupport,mem_filter,mem_univ,true_and,Function.comp_apply] using
        (not_congr (aeval_genericPoint_eq_zero_iff P (Y i)))
    have sz (i) : i∈S ↔ Z i∈P := by
      have right : i∈T ↔ Z i∉P := by
        change i∈fibreBoundaryLiveSupport (ev ∘ Z) ↔ _
        simpa only [fibreBoundaryLiveSupport,mem_filter,mem_univ,true_and,Function.comp_apply] using
          (not_congr (aeval_genericPoint_eq_zero_iff P (Z i)))
      simpa only [complement,mem_compl,not_not] using not_congr right
    have left (i : Fin 4) : Y (p.succAbove i)=X (idx (.inl i)) := Fin.insertNth_apply_succAbove ..
    have right (i : Fin 4) : Z (q.succAbove i)=X (idx (.inr i)) := Fin.insertNth_apply_succAbove ..
    have yp : Y p=1 := Fin.insertNth_apply_same ..
    have zq : Z q=1 := Fin.insertNth_apply_same ..
    have sp : p∈S := (sy p).mpr (yp ▸ (Ideal.ne_top_iff_one _).mp prime.ne_top)
    have tq : q∉S := fun h => (Ideal.ne_top_iff_one _).mp prime.ne_top (zq ▸ (sz q).mp h)
    have base : {k : Fin 4 | p.succAbove k∉S} = {k : Fin 4 | X (idx (.inl k))∈P} := by
      ext k
      simpa only [Set.mem_ofPred_eq,left,not_not] using not_congr (sy (p.succAbove k))
    refine ⟨S,sp,tq,size,base ▸ contained,?_⟩
    rw [eqn,fibreBoundaryCoordinateProductPrime]
    apply congrArg (fun s : Set (Fin 8) => Ideal.span (X (R := ℂ) '' s))
    ext k
    obtain ⟨i|i,rfl⟩ := idx.surjective k
    · simpa only [Set.mem_ofPred_eq,Equiv.symm_apply_apply,fibreBoundaryLiveLabel,decide_eq_false_iff_not,
        left,not_not] using (not_congr (sy (p.succAbove i))).symm
    · simpa only [Set.mem_ofPred_eq,Equiv.symm_apply_apply,fibreBoundaryLiveLabel,decide_eq_false_iff_not,
        right,not_not] using (sz (q.succAbove i)).symm
  · intro S hp hq contains P
    obtain ⟨pr,dim,liesOn⟩ := fibreBoundaryCoordinateProductOccurs x D.θ p q idx S hp hq contains d
    have : P.IsPrime := pr
    obtain ⟨Q,minimal,le⟩ := Ideal.exists_minimalPrimes_le liesOn
    have : Q.IsPrime := minimal.isPrime
    have upper := (fibreBoundaryAffineIncidenceDimension D x d side e surface p q idx Q minimal.le).1
    have lower := affineDimension_antitone Q P le
    change affineDimension P=3 at dim
    have same : Q=P := prime_same_dimension_eq (h := 2) Q P le (by omega) dim
    exact ⟨same ▸ minimal,dim⟩

end
end SquareFreeQuintic
