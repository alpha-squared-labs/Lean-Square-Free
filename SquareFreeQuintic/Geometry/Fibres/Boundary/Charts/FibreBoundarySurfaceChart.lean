/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryOpposite
import Mathlib.RingTheory.HopkinsLevitzki
public import SquareFreeQuintic.Geometry.Branches.BranchGeometry

/-! Affine charts of the actual projected surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- Evaluation at the generic point of the projected base on its chart
with pivot p, taking values in that projection's own function field. -/
def fibreBoundaryBaseEvaluation {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (p : Fin 5) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] blockField x :=
  let y (i : Fin 5) : blockField x := ⟨x i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  aeval fun i => y (p.succAbove i) / y p

/-- On every chart of either projected surface the omitted coordinates
generate the local maximal ideal, and its tangent cone satisfies the strict
rank bound for the normalized opposite chart. At a vertex there are four
omitted coordinates, at a line there are three. -/
theorem fibreBoundarySurfaceChartRank {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (e : ℕ) (surface : projectedDegree x 2 e)
    (s : Set (Fin 4)) {n : ℕ} (coords : Fin (n+1) ≃ s)
    (contains : RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom ≤
      Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let A := MvPolynomial (Fin 4) ℂ ⧸ I
    let P := (Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let S := Localization.AtPrime P
    let u (i : Fin (n+1)) := algebraMap A S (Ideal.Quotient.mk I (X (coords i).val))
    maximalIdeal S = Ideal.span (Set.range u) ∧ fibreBoundaryTangentRank S + 1 < (n+1 : ℕ) := by
  intro I A P S u
  have prime : I.IsPrime := RingHom.ker_isPrime _
  have inst : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  have ⟨gen,_⟩ := fibreBoundaryChartLocalDimension I s contains
  have size := fibreBoundaryChartConeDimension I s contains
  have chart : Algebra.trdeg ℂ A ≤ 2 :=
    (trdeg_le_of_injective (Ideal.kerLiftAlg (fibreBoundaryBaseEvaluation x p))
      (Ideal.kerLiftAlg_injective _)).trans (by simpa using surface.1.le)
  constructor
  · refine gen.trans (congrArg Ideal.span ?_)
    exact (coords.surjective.range_comp (fun i : s => algebraMap A S (Ideal.Quotient.mk I (X i.val)))).symm
  · have bound := add_le_add (size.trans chart) (le_refl (1 : Cardinal))
    change (Nat.card {i : Fin 4 // i ∉ s} : Cardinal) + fibreBoundaryTangentRank S + 1 ≤ 2+1 at bound
    by_contra! contrary
    have total := (add_le_add (le_refl (Nat.card {i : Fin 4 // i ∉ s} : Cardinal)) contrary).trans
      ((add_assoc ..).symm.le.trans bound)
    classical
    have count : Nat.card {i : Fin 4 // i ∉ s} + (n+1) = 4 := by
      have card : Fintype.card s = n+1 := (Fintype.card_congr coords).symm.trans (Fintype.card_fin _)
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,card,Fintype.card_fin]
      have le := Fintype.card_le_of_injective (Subtype.val : s → Fin 4) Subtype.val_injective
      rw [card,Fintype.card_fin] at le
      omega
    have num : Nat.card {i : Fin 4 // i ∉ s} + (n+1) ≤ 2+1 := by exact_mod_cast total
    omega

/-- A parameter ideal containing the maximal ideal in its radical has finite
colength in every power on the Noetherian local boundary chart. -/
theorem fibreBoundaryParameterPowersFinite {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (Q : Ideal R) (primary : maximalIdeal R ≤ Q.radical) (l : ℕ) :
    Module.length R (R ⧸ Q^l) ≠ ⊤ := by
  let I := Q^l
  have : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr <|
    Ring.krullDimLE_zero_iff.mpr fun J prime => by
      let q := Ideal.Quotient.mk I
      have prime' := prime.comap q
      have above : I ≤ J.comap q := (show RingHom.ker q = I from Ideal.mk_ker).symm.le.trans (Ideal.ker_le_comap _)
      have eqn : J.comap q = maximalIdeal R :=
        le_antisymm (le_maximalIdeal prime'.ne_top) (primary.trans (prime'.radical_le_iff.mpr (Ideal.IsPrime.le_of_pow_le above)))
      apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) J
      change (J.comap q).IsMaximal
      rw [eqn]; infer_instance
  rw [Module.length_eq_of_surjective (R := R ⧸ I) Ideal.Quotient.mk_surjective,Module.length_ne_top_iff]
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩

open Filter
open scoped Topology

/-- On the actual projected surface chart the generic pivot equations have
the prescribed reduction, and their leading colength is the base leading
colength multiplied by the power of the degree. The base limit is stated
with its exponent and normalization explicit. -/
theorem fibreBoundarySurfaceParameters {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (e : ℕ) (surface : projectedDegree x 2 e)
    (roots : Fin 5 → ℂ) (distinct : Function.Injective roots)
    (s : Set (Fin 4)) {n : ℕ} (coords : Fin (n+1) ≃ s)
    (contains : RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom ≤
      Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s))
    (d h : ℕ) (hd : 0<d) (hh : 0<h) (o j v : Fin (n+1)) (oj : o≠j) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let A := MvPolynomial (Fin 4) ℂ ⧸ I
    let P := (Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let S := Localization.AtPrime P
    let u (i : Fin (n+1)) := algebraMap A S (Ideal.Quotient.mk I (X (coords i).val))
    let t (i : Fin (n+1)) := algebraMap ℂ S (roots (p.succAbove (coords i).val))
    let B := MvPolynomial (Fin n) S
    let R := Localization.AtPrime (fibreBoundaryOppositePrime S (Fin n))
    let f := algebraMap S R
    let b := v.insertNth (1:R) (fun i : Fin n => algebraMap B R (X i))
    let Q := Ideal.span (Set.range fun i =>
      (fibreBoundaryPivotForm (f ∘ t) (fun i => b i^h) d o j i).eval (f ∘ u))
    (∃ c : ℕ,(maximalIdeal R)^(c+d)=Q*(maximalIdeal R)^c) ∧
      ∀ (r : ℕ) (a : ℝ),
        Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ)^r) atTop (𝓝 a) →
        Tendsto (fun l : ℕ => ((Module.length R (R ⧸ Q^l)).toNat : ℝ)/(l:ℝ)^r) atTop (𝓝 (a*(d:ℝ)^r)) := by
  intro I A P S u t B R f b Q
  have inst : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  obtain ⟨gen,rank⟩ := fibreBoundarySurfaceChartRank x p e surface s coords contains
  have inj : Function.Injective (residue S ∘ t) :=
    ((residue S).comp (algebraMap ℂ S)).injective.comp
      (distinct.comp (p.succAbove_right_injective.comp (Subtype.val_injective.comp coords.injective)))
  obtain ⟨c,reduction⟩ := fibreBoundaryOppositeReduction (R := R) u t d h hd hh o j v oj gen inj rank
  refine ⟨⟨c,reduction⟩,fun r a limit => ?_⟩
  obtain ⟨ext,lengths⟩ := fibreBoundaryOppositeLengths (σ := Fin n) (S := S) (R := R)
  have length (l : ℕ) : Module.length R (R ⧸ (maximalIdeal R)^l) =
      Module.length S (S ⧸ (maximalIdeal S)^l) := by
    have powers := (Ideal.map_pow f (maximalIdeal S) l).trans (congrArg (fun m : Ideal R => m^l) ext)
    exact (congrArg (fun J : Ideal R => Module.length R (R ⧸ J)) powers.symm).trans (lengths _)
  have inside (i) : (f ∘ u) i ∈ maximalIdeal R := by
    rw [←ext]
    exact Ideal.mem_map_of_mem _ (gen ▸ Ideal.subset_span (Set.mem_range_self i))
  have order : Q ≤ (maximalIdeal R)^d := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have block (l : Fin (n+1)) := (isHomogeneous_X_pow (R := R) l d).C_mul (b l^h)
    exact (((block i |>.sub (block o)).C_mul _).sub ((block j |>.sub (block o)).C_mul _)).eval_mem_pow inside
  apply fibreBoundaryReductionMultiplicity _ _ c d r hd order reduction
    (fibreBoundaryParameterPowersFinite _ Ideal.le_radical) a
  simpa only [length] using limit

end
end SquareFreeQuintic
