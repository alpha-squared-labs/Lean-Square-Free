/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
public import SquareFreeQuintic.Geometry.Fibres.QuadraticAffineFibre
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedLocal
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreVertexTransport
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The degree-two triple fibre of the actual cubic left image. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial Module
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem surfaceLeftTripleAffineField (D : Branch K) (I : Fin 3 ↪ Fin 5) :
    IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => D.a (I i.succ)/D.a (I 0))) =
      surfaceRatioField (D.a ∘ I) := by
  apply le_antisymm
  · exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i,rfl⟩; exact ⟨i.succ,rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
        change D.a (I 0)/D.a (I 0)∈_
        rw [div_self (D.unitCoords _).1]
        exact IntermediateField.one_mem _
    | succ j => exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)

set_option maxHeartbeats 1600000 in
private theorem tripleFibrePointIff (x : Fin 5 → K) (I : Fin 3 ↪ Fin 5) (live : x (I 0)≠0)
    (ι : Fin 2 → Fin 4) (axes : ∀ i,(I 0).succAbove (ι i)=I i.succ)
    (t : Fin 2 → ℂ) (y : Fin 4 → ℂ) :
    (I 0).insertNth 1 y ∈ zeroLocus ℂ (tripleFibreSection (fibreCentreSurfaceIdeal x) I t) ↔
      (∀ i,y (ι i)=t i) ∧ ∀ G : MvPolynomial (Fin 4) ℂ,
        aeval (fun j => x ((I 0).succAbove j)/x (I 0)) G=0 → aeval y G=0 := by
  let p := I 0
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let J := fibreCentreSurfaceIdeal x
  let z : Fin 5 → ℂ := p.insertNth 1 y
  let a (j : Fin 4) := x (p.succAbove j)/x p
  have equivalence : z ∈ zeroLocus ℂ J ↔ ∀ G : MvPolynomial (Fin 4) ℂ, aeval a G=0 → aeval y G=0 := by
    change J ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom ↔ _
    have relation : J.map δ.toRingHom ≤ RingHom.ker (aeval (R := ℂ) y).toRingHom ↔
        J ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      refine ⟨fun h G hG => ?_,fun h G hG => ?_⟩
      · have known : aeval y (δ G)=0 := h hG
        exact (TauCeti.aeval_dehomogenize ..).symm.trans known
      · show aeval y (δ G)=0
        exact (TauCeti.aeval_dehomogenize ..).trans (h hG)
    rw [←relation,fibreCentreProjectedChartKernel x p live]
    rfl
  have cut (i : Fin 2) : aeval z (tripleFibreHyperplane I t i)=y (ι i)-t i := by
    rw [tripleFibreHyperplane,map_sub,map_mul,aeval_X,aeval_X,aeval_C,←axes]
    change z (p.succAbove (ι i))-algebraMap ℂ ℂ (t i)*z p=_
    have loc : z (p.succAbove (ι i))=y (ι i) := Fin.insertNth_apply_succAbove ..
    have one : z p=1 := Fin.insertNth_apply_same ..
    rw [loc,one,Algebra.algebraMap_self_apply,mul_one]
  change (J ⊔ Ideal.span {tripleFibreHyperplane I t 0}) ⊔ Ideal.span {tripleFibreHyperplane I t 1} ≤
    RingHom.ker (aeval (R := ℂ) z).toRingHom ↔ _
  rw [sup_le_iff,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  change ((z ∈ zeroLocus ℂ J ∧ aeval z (tripleFibreHyperplane I t 0)=0) ∧
    aeval z (tripleFibreHyperplane I t 1)=0) ↔ _
  rw [equivalence,cut 0,cut 1,sub_eq_zero,sub_eq_zero]
  exact ⟨fun ⟨⟨van,z₀⟩,z₁⟩ => ⟨Fin.forall_fin_two.2 ⟨z₀,z₁⟩,van⟩,
    fun ⟨eval,van⟩ => ⟨⟨van,eval 0⟩,eval 1⟩⟩

set_option maxHeartbeats 1600000 in
/-- On a principal open in the target, the normalized part of a cubic
left triple section away from its centre has exactly two closed points. -/
theorem cubicLeftQuadraticOutsidePoints (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s)
    (two : finrank (pairedField D I) K*s=2) :
    ∃ F : MvPolynomial (Fin 2) ℂ, F≠0 ∧ ∀ t : Fin 2 → ℂ, aeval t F≠0 →
      ∃ z w : Fin 4 → ℂ,z≠w ∧ ∀ y : Fin 4 → ℂ,
        (I 0).insertNth 1 y ∈ zeroLocus ℂ (tripleFibreSection (fibreCentreSurfaceIdeal D.a) I t) ↔
          y=z ∨ y=w := by
  let p := I 0
  let a (j : Fin 4) := D.a (p.succAbove j)/D.a p
  let ι (j : Fin 2) := (finSuccAboveEquiv p).symm ⟨I j.succ,I.injective.ne (Fin.succ_ne_zero j)⟩
  have axes (i : Fin 2) : p.succAbove (ι i)=I i.succ :=
    congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨I i.succ,_⟩)
  have ratio : a ∘ ι = fun i : Fin 2 => D.a (I i.succ)/D.a (I 0) := by
    funext i
    change D.a (p.succAbove (ι i))/D.a p=_
    rw [axes]
  have left := (cubicLeftProjectionImage D full mixed three I hp two.le).1
  have gen : IntermediateField.adjoin ℂ (Set.range a)=⊤ :=
    fibreCentreProjectedChartGenerates D.a D.normalized.1 left p (D.unitCoords p).1
  have rank : finrank (IntermediateField.adjoin ℂ (Set.range (a ∘ ι))) K=2 := by
    rw [ratio,surfaceLeftTripleAffineField,pairedLeftProjectionRank D full I hp,two]
  have independent : AlgebraicIndependent ℂ (a ∘ ι) := by
    rw [ratio]
    exact leftTripleRatioIndependent D full I
  obtain ⟨F,fn,points⟩ := affineQuadraticFibrePoints a ι independent gen rank
  refine ⟨F,fn,fun t good => ?_⟩
  obtain ⟨z,w,zw,chart⟩ := points t good
  exact ⟨z,w,zw,fun y => (tripleFibrePointIff D.a I (D.unitCoords p).1 ι axes t y).trans (chart y)⟩

end
end SquareFreeQuintic
