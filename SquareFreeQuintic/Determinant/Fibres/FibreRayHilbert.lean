/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.Affine.AffineHilbertUniform
public import SquareFreeQuintic.Geometry.Hilbert.SegreHilbertNormalization
public import SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay

/-! A uniform section count on the original positive bidegree ray. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped Classical Pointwise Topology
noncomputable section

/-- The mixed volume evaluated on an integral ray is the integral degree
of the corresponding Segre–Veronese image. -/
def mixedIntegralVolume (r : ℕ) (d : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ i ∈ range (r+1), r.choose i*d i*a^(r-i)*b^i

theorem mixedIntegralVolume_cast (r : ℕ) (d : ℕ → ℕ) (a b : ℕ) :
    (mixedIntegralVolume r d a b:ℝ) = mixedVolume r d a b := by
  simp only [mixedIntegralVolume,mixedVolume,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

/-- Normalizing the integral degree by the left degree
gives the volume at the slope used in the threshold. -/
theorem mixedIntegralVolume_slope (r : ℕ) (d : ℕ → ℕ) (a b : ℕ) (ha : 0 < a) :
    (mixedIntegralVolume r d a b:ℝ)/(a:ℝ)^r = mixedVolume r d 1 ((b:ℝ)/a) := by
  have ap : (a:ℝ) ≠ 0 := (Nat.cast_pos.mpr ha : 0 < (a:ℝ)).ne'
  have volume := mixedVolume_homogeneous r d (a:ℝ) 1 ((b:ℝ)/a)
  rw [mul_one,←mul_div_assoc,mul_div_cancel_left₀ _ ap] at volume
  rw [mixedIntegralVolume_cast,volume,mul_div_cancel_left₀ _ (pow_ne_zero _ ap)]

private theorem rayCoordinateCount {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {r : ℕ} (dim : Algebra.trdeg ℂ K = r) (d : ℕ → ℕ)
    (mixed : MixedDegrees D r d) :
    let N := Fintype.card ((Fin a → Fin 5) × (Fin b → Fin 5))
    ∃ I : Ideal (MvPolynomial (Fin N) ℂ), affineDimension I = r ∧
      affineDegree I = (mixedIntegralVolume r d a b:ℚ) ∧
      ∀ M : ℕ, Module.finrank ℂ ((totalSpace M).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) =
        biHilbert D.a D.b (a*M) (b*M) := by
  intro N
  let E := (Fintype.equivFin ((Fin a → Fin 5) × (Fin b → Fin 5))).symm
  let z := segreRayCoordinates D.a D.b a b ∘ E
  let o := E.symm (fun _ => 0,fun _ => 0)
  let f := aeval (R := ℂ) z
  let I := RingHom.ker f.toRingHom
  have unit : z o = 1 := by simp [z,o,segreRayCoordinates,D.normalized.1,D.normalized.2]
  have ran : Set.range z = Set.range (segreRayCoordinates D.a D.b a b) := E.surjective.range_comp _
  have gen : IntermediateField.adjoin ℂ (Set.range z) = ⊤ := by
    rw [ran,segreRayGenerated _ _ 0 D.normalized _ _ ha hb,D.generated]
  have words (M : ℕ) : (Set.range z)^M = productsOfLength z M := by
    ext v
    rw [Set.mem_pow_iff_prod]
    constructor
    · rintro ⟨g,hg,rfl⟩
      choose k eqn using hg
      exact ⟨k,prod_congr rfl (fun i _ => eqn i)⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,fun i => ⟨k i,rfl⟩,rfl⟩
  have ranks (M : ℕ) : Module.finrank ℂ ((totalSpace M).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) =
      Module.finrank ℂ (Submodule.span ℂ (productsOfLength z M)) := by
    let q := Ideal.Quotient.mkₐ ℂ I
    let g : (MvPolynomial (Fin N) ℂ ⧸ I) →ₐ[ℂ] K := Ideal.kerLiftAlg f
    have eqn : g.toLinearMap.comp q.toLinearMap = f.toLinearMap := rfl
    rw [← total_space_words z o unit,show (aeval (R := ℂ) z) = f from rfl,← eqn,
      Submodule.map_comp q.toLinearMap g.toLinearMap]
    exact (Submodule.equivMapOfInjective g.toLinearMap (Ideal.kerLiftAlg_injective f) _).finrank_eq
  have value (M : ℕ) : Module.finrank ℂ ((totalSpace M).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) =
      biHilbert D.a D.b (a*M) (b*M) := by
    rw [ranks,segreRayHilbert,Submodule.span_pow,←ran,words]
  obtain ⟨P,deg,_,pol⟩ := affine_words_polynomial z o unit gen dim
  have same : P = coordinateHilbert I := polynomial_eq_of_eventually_nat_eval_eq _ _ (by
    filter_upwards [pol,coordinateHilbert_eventually I] with M hp hI
    rw [←hp,←hI,ranks])
  have dimI : affineDimension I = r := by rw [affineDimension,←same,deg]
  let e := mixedIntegralVolume r d a b
  have limQ := (polynomial_coefficient_limit (coordinateHilbert I) r (show (coordinateHilbert I).natDegree ≤ r from dimI.le)).const_mul
    (r.factorial:ℚ)
  have continuousCast : Continuous (fun x : ℚ => (x:ℝ)) :=
    Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  have limReal := continuousCast.continuousAt.tendsto.comp limQ
  have limit : Tendsto (fun M : ℕ => (r.factorial:ℝ)*(biHilbert D.a D.b (a*M) (b*M):ℝ)/(M:ℝ)^r)
      atTop (𝓝 (affineDegree I:ℝ)) := by
    have degree : (affineDegree I:ℝ) = ((r.factorial:ℚ)*((coordinateHilbert I).coeff r):ℚ) := by
      rw [affineDegree,dimI]
    rw [degree]
    apply limReal.congr'
    filter_upwards [coordinateHilbert_eventually I] with M eqn
    dsimp only [Function.comp_def]
    rw [←eqn,value]
    push_cast
    ring
  have realDegree : (affineDegree I:ℝ) = (e:ℝ) :=
    (tendsto_nhds_unique limit (mixed a b ha hb)).trans (mixedIntegralVolume_cast r d a b).symm
  exact ⟨I,dimI,by exact_mod_cast realDegree,value⟩

/-- On a fixed positive ray the number of independent original sections
has a lower bound with leading coefficient equal to the actual mixed volume.
The shift depends only on the two ray degrees and the integral ray degree. -/
theorem branchRayHilbertLower {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K) {r : ℕ}
    (dim : Algebra.trdeg ℂ K = r) (d : ℕ → ℕ) (mixed : MixedDegrees D r d)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    let N := Fintype.card ((Fin a → Fin 5) × (Fin b → Fin 5))
    let e := mixedIntegralVolume r d a b
    N*e ≤ M → e*(M-N*e+r).choose r ≤ biHilbert D.a D.b (a*M) (b*M) := by
  intro N e room
  obtain ⟨I,rank,degree,size⟩ := rayCoordinateCount D a b ha hb dim d mixed
  rw [←size M,← rank]
  exact boundedAffineHilbertLower I e M degree room

end
end SquareFreeQuintic
