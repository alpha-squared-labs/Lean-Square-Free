/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryStratumOccurrence
public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryChartBaseChange
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryChartBaseChange
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.Tactic

/-! The local coordinate algebra of the boundary on the actual projected base. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
universe u
noncomputable section

private theorem quotientMapLength {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (onto : Function.Surjective f) (J : Ideal A) :
    Module.length A (A ⧸ (RingHom.ker f⊔J))=Module.length B (B ⧸ J.map f) := by
  rw [Module.length_quotient,Module.length_quotient,←Ideal.coheight_comap_of_surjective f onto (J.map f),
    Ideal.comap_map_of_surjective f onto,←RingHom.ker_eq_comap_bot,sup_comm]

/-- Taking a quotient before localization at a point preserves the colength of
every ideal after adding the kernel on the source side. -/
theorem fibreBoundaryQuotientLocalLength {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (onto : Function.Surjective f) (Q : PrimeSpectrum B) (J : Ideal A) :
    coneLocalQuotientLength (RingHom.ker f ⊔ J) (PrimeSpectrum.comap f Q) =
      coneLocalQuotientLength (J.map f) Q := by
  let P := Q.asIdeal.comap f
  let S := Localization.AtPrime P
  let T := Localization.AtPrime Q.asIdeal
  let g := Localization.localRingHom P Q.asIdeal f rfl
  have sur : Function.Surjective g := RingHom.surjective_localRingHom_of_surjective f onto Q.asIdeal
  have denom : Submonoid.map f P.primeCompl=Q.asIdeal.primeCompl :=
    Submonoid.map_comap_eq_of_surjective onto Q.asIdeal.primeCompl
  have ker : RingHom.ker g=(RingHom.ker f).map (algebraMap A S) :=
    IsLocalization.ker_map (S := S) T f denom
  have comp : g.comp (algebraMap A S)=(algebraMap B T).comp f :=
    RingHom.ext (Localization.localRingHom_to_map P Q.asIdeal f rfl)
  have image : (J.map (algebraMap A S)).map g=(J.map f).map (algebraMap B T) := by
    rw [Ideal.map_map,Ideal.map_map,comp]
  change Module.length S (S ⧸ (RingHom.ker f ⊔ J).map (algebraMap A S)) =
    Module.length T (T ⧸ (J.map f).map (algebraMap B T))
  rw [Ideal.map_sup,←ker,←image]
  exact quotientMapLength g sur _

/-- Impose the actual base equations on the eight-variable product chart,
retaining the four opposite coordinates as polynomial variables. -/
def fibreBoundaryQuotientChart {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    MvPolynomial (Fin 8) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℂ ⧸
      RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom) :=
  (MvPolynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ _)).comp (fibreBoundarySeparateChart idx).toAlgHom

/-- This presentation is surjective with precisely the extended base kernel.
The original normalized coordinate blocks retain their order and both pivots. -/
theorem fibreBoundaryQuotientChartPresentation {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let π := fibreBoundaryQuotientChart x p idx
    Function.Surjective π ∧ RingHom.ker π.toRingHom=I.map (rename (idx ∘ Sum.inl)).toRingHom ∧
      π ∘ fibreBoundaryAffineBlock p (idx ∘ Sum.inl) = p.insertNth 1 (fun i => C (Ideal.Quotient.mk I (X i))) ∧
      π ∘ fibreBoundaryAffineBlock q (idx ∘ Sum.inr) = q.insertNth 1 X := by
  intro I π
  let E := fibreBoundarySeparateChart idx
  let m := MvPolynomial.map (σ := Fin 4) (Ideal.Quotient.mk I)
  have sur : Function.Surjective π := (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp E.surjective
  have ker : RingHom.ker π.toRingHom=(I.map C).comap E.toRingHom := by
    change (RingHom.ker m).comap E.toRingHom=_
    rw [show RingHom.ker m=I.map C by rw [show m=MvPolynomial.map (Ideal.Quotient.mk I) from rfl,
      MvPolynomial.ker_map,Ideal.mk_ker]]
  have eqn : RingHom.ker π.toRingHom=I.map (rename (idx ∘ Sum.inl)).toRingHom := by
    apply E.toRingEquiv.idealComapOrderIso.symm.injective
    change (RingHom.ker π.toRingHom).map E.toRingHom=(I.map (rename (idx ∘ Sum.inl)).toRingHom).map E.toRingHom
    rw [ker,Ideal.map_comap_of_surjective E.toRingHom E.surjective,Ideal.map_map,separateBase]
  refine ⟨sur,eqn,?_,?_⟩
  · funext t
    rcases p.eq_self_or_eq_succAbove t with rfl|⟨i,rfl⟩
    · simp only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_apply_same,map_one]
    · simp only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_apply_succAbove]
      change m (E (X (idx (.inl i))))=C (Ideal.Quotient.mk I (X i))
      simp [m,E,fibreBoundarySeparateChart]
  · funext t
    rcases q.eq_self_or_eq_succAbove t with rfl|⟨i,rfl⟩
    · simp only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_apply_same,map_one]
    · simp only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_apply_succAbove]
      change m (E (X (idx (.inr i))))=X i
      simp [m,E,fibreBoundarySeparateChart]

/-- On the coefficient quotient the prime of the coordinate product is the
base stratum prime extended by exactly the opposite variables on the support. -/
theorem fibreBoundaryQuotientChartPrime {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (S : Finset (Fin 5)) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (contains : fibreBoundaryContainsAt x p {i : Fin 4 | p.succAbove i∉S}) :
    let π := fibreBoundaryQuotientChart x p idx
    let B := fibreBoundaryBaseStratumPoint x p {i : Fin 4 | p.succAbove i∉S} contains
    (fibreBoundaryCoordinateProductPrime S p q idx).map π.toRingHom =
      B.asIdeal.map C ⊔ Ideal.span (X '' {i : Fin 4 | q.succAbove i∈S}) := by
  classical
  intro π B
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let β := Ideal.Quotient.mk I
  obtain ⟨_,_,left,right⟩ := fibreBoundaryQuotientChartPresentation x p q idx
  have base (i : Fin 4) : π (X (idx (.inl i)))=C (β (X i)) := by
    simpa only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_apply_succAbove] using congrFun left (p.succAbove i)
  have opp (i : Fin 4) : π (X (idx (.inr i)))=X i := by
    simpa only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_apply_succAbove] using congrFun right (q.succAbove i)
  let P := fibreBoundaryCoordinateProductPrime S p q idx
  have source (i) (dead : fibreBoundaryLiveLabel S p q i=false) : X (idx i)∈P :=
    Ideal.subset_span ⟨_,by simpa using dead,rfl⟩
  change P.map π.toRingHom =
    (((Ideal.span (X '' {i : Fin 4 | p.succAbove i∉S})).map β).map C) ⊔ _
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨i,rfl⟩ := idx.surjective t
    cases i with
    | inl i =>
      have dead : p.succAbove i∉S := by simpa [fibreBoundaryLiveLabel] using ht
      change π (X (idx (.inl i)))∈ B.asIdeal.map C ⊔ Ideal.span (X '' {i : Fin 4 | q.succAbove i∈S})
      rw [base]
      have hx : X (R := ℂ) i∈Ideal.span (X '' {j : Fin 4 | p.succAbove j∉S}) :=
        Ideal.subset_span ⟨i,dead,rfl⟩
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem β hx))
    | inr i =>
      have dead : q.succAbove i∈S := by simpa [fibreBoundaryLiveLabel] using ht
      change π (X (idx (.inr i)))∈ B.asIdeal.map C ⊔ Ideal.span (X '' {i : Fin 4 | q.succAbove i∈S})
      rw [opp]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨i,dead,rfl⟩)
  · apply sup_le
    · rw [Ideal.map_map]
      apply Ideal.map_le_iff_le_comap.mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change C (β (X i))∈P.map π.toRingHom
      rw [←base]
      exact Ideal.mem_map_of_mem π.toRingHom (source (.inl i) (by simpa [fibreBoundaryLiveLabel] using hi))
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      rw [←opp]
      exact Ideal.mem_map_of_mem π.toRingHom (source (.inr i) (by simpa [fibreBoundaryLiveLabel] using hi))

end
end SquareFreeQuintic
