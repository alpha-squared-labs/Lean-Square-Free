/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutSaturation
public import SquareFreeQuintic.Geometry.Fibres.Boundary.FibreBoundary
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryConeDimension
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! A common proper quadric through the coordinate vertices. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

private theorem twoCoordinatesOnCurve {H : Type} [CommRing H] [Algebra ℂ H]
    (f : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] H) (onto : Function.Surjective f) (c : Fin 5 → ℂ)
    (norm : ∑ i, c i • f (X i) = 1) (J : Ideal H) (nonmax : ¬ J.IsMaximal) [J.IsPrime] (v : Fin 5) :
    ∃ i ≠ v, f (X i) ∉ J := by
  by_contra! single
  let B := H ⧸ J
  let q := Ideal.Quotient.mkₐ ℂ J
  let g := q.comp f
  have off (i : Fin 5) (hi : i ≠ v) : g (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (single i hi)
  have atVertex : c v • g (X v) = 1 := by
    calc
      _ = ∑ i, c i • g (X i) := (Finset.sum_eq_single v (fun i _ ne => by rw [off i ne,smul_zero])
        (by simp)).symm
      _ = q (∑ i, c i • f (X i)) := by simp [g,map_sum]
      _ = 1 := by rw [norm,map_one]
  have nc : c v ≠ 0 := fun hz => one_ne_zero (α := B) (atVertex.symm.trans (by rw [hz,zero_smul]))
  let a : Fin 5 → ℂ := Pi.single v ((c v)⁻¹)
  have eqn : g = (Algebra.ofId ℂ B).comp (aeval a) := by
    apply algHom_ext
    intro i
    by_cases hi : i = v
    · subst i
      have h := congrArg (fun t : B => (c v)⁻¹ • t) atVertex
      change (c v)⁻¹ • (c v • g (X v)) = (c v)⁻¹ • (1:B) at h
      rw [smul_smul,inv_mul_cancel₀ nc,one_smul] at h
      exact h.trans (by simp [a,Algebra.smul_def])
    · simp [a,off i hi,Pi.single_eq_of_ne hi]
  have scalars : Function.Surjective (algebraMap ℂ B) := by
    intro b
    obtain ⟨P,hP⟩ := (Ideal.Quotient.mk_surjective.comp onto : Function.Surjective g) b
    exact ⟨aeval a P, (DFunLike.congr_fun eqn P).symm.trans hP⟩
  exact nonmax ((Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mpr
    ((RingEquiv.ofBijective (algebraMap ℂ B) ⟨(algebraMap ℂ B).injective,scalars⟩).symm.isField (Field.toIsField ℂ)))

/-- On a normalized affine hyperplane chart, one homogeneous quadric
vanishes at all coordinate vertices and avoids every positive-dimensional
irreducible component. A minimal prime supported at a point may be retained. -/
theorem fibreBoundaryProperQuadric {H : Type} [CommRing H] [IsNoetherianRing H] [Algebra ℂ H]
    (f : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] H) (onto : Function.Surjective f) (c : Fin 5 → ℂ)
    (norm : ∑ i, c i • f (X i) = 1) :
    ∃ Q : MvPolynomial (Fin 5) ℂ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      (∀ (v : Fin 5) (a : ℂ), eval (Pi.single v a) Q = 0) ∧
      ∀ J ∈ minimalPrimes H, ¬ J.IsMaximal → f Q ∉ J := by
  classical
  let T := {J : Ideal H | J ∈ minimalPrimes H ∧ ¬J.IsMaximal}
  have fin : T.Finite := (minimalPrimes.finite_of_isNoetherianRing H).subset (fun _ h => h.1)
  let := fin.to_subtype
  let P (j : T) := j.val.comap f.toRingHom
  have prime (j : T) : (P j).IsPrime := j.property.1.1.1.comap f
  have live (j : T) (v : Fin 5) : ∃ i ≠ v, X i ∉ P j := by
    have : j.val.IsPrime := j.property.1.1.1
    exact twoCoordinatesOnCurve f onto c norm j.val j.property.2 v
  obtain ⟨Q,nz,degree,vanishes,avoid⟩ := fibreBoundaryVertexQuadric P prime live
  refine ⟨Q,nz,degree,?_,fun J hJ nonmax => avoid ⟨J,hJ,nonmax⟩⟩
  intro v a
  have scale : Pi.single v a = a • Pi.single v (1:ℂ) := by
    ext i
    by_cases hi : i = v <;> simp [hi,Pi.single_eq_of_ne]
  rw [scale,degree.eval_smul,vanishes,mul_zero]

/-- In a section of a surface of transcendence degree at most two,
avoiding the nonmaximal minimal primes makes the double cut Artinian. -/
theorem fibreBoundaryArtinianSection {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
    (dim : Algebra.trdeg ℂ A ≤ 2) (x : A) (nx : x ≠ 0) :
    let F := Ideal.span {x}
    let H := A ⧸ F
    ∀ w : H, (∀ J ∈ minimalPrimes H, ¬ J.IsMaximal → w ∉ J) →
      IsArtinianRing (H ⧸ Ideal.span {w}) := by
  intro F H w avoid
  let q := Ideal.Quotient.mkₐ ℂ F
  have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
  have isMax (P : Ideal H) [P.IsPrime] (hw : w ∈ P) : P.IsMaximal := by
    obtain ⟨J,hJ,inc⟩ := Ideal.exists_minimalPrimes_le (J := P) bot_le
    have : J.IsPrime := hJ.1.1
    by_cases same : J = P
    · subst P
      exact Classical.byContradiction fun h => avoid J hJ h hw
    obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne inc same)
    let r := (Ideal.Quotient.mkₐ ℂ J).comp q
    have rank := specializationRank r (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      x nx (by change Ideal.Quotient.mk J (q x) = 0; rw [qx,map_zero]) 1 (by simpa only [one_add_one_eq_two] using dim)
    let f := Ideal.Quotient.factorₐ ℂ inc
    have onto : Function.Surjective f := Ideal.Quotient.factor_surjective inc
    have zero : f (Ideal.Quotient.mk J z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    have rk := specializationRank f onto (Ideal.Quotient.mk J z) (fun h => out (Ideal.Quotient.eq_zero_iff_mem.mp h))
      zero 0 (by simpa using rank)
    have alg : Algebra.IsAlgebraic ℂ (H ⧸ P) := trdeg_eq_zero_iff.mp (le_antisymm rk (bot_le))
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr (isField_of_isIntegral_of_isField' (R := ℂ) (Field.toIsField ℂ))
  apply isArtinianRing_iff_krullDimLE_zero.mpr
  apply Ring.krullDimLE_zero_iff.mpr
  intro J prime
  let π := Ideal.Quotient.mk (Ideal.span {w})
  let P := J.comap π
  have : P.IsPrime := prime.comap π
  have hw : w ∈ P := by
    change π w ∈ J
    rw [show π w = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton w))]
    exact J.zero_mem
  have : P.IsMaximal := isMax P hw
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := H) J (show P.IsMaximal from inferInstance)

/-- Properness gives finite colength also at each actual localized
hyperplane point, allowing embedded components and nilpotents. -/
theorem fibreBoundarySectionLocalFinite {H : Type} [CommRing H] [IsNoetherianRing H]
    (w : H) (art : IsArtinianRing (H ⧸ Ideal.span {w})) (p : PrimeSpectrum H) :
    let L := Localization.AtPrime p.asIdeal
    Module.length L (L ⧸ Ideal.span {algebraMap H L w}) ≠ ⊤ := by
  intro L
  let I := Ideal.span {w}
  have eqn : I.map (algebraMap H L) = Ideal.span {algebraMap H L w} := by
    rw [show I = Ideal.span {w} from rfl,Ideal.map_span,Set.image_singleton]
  rw [←eqn]
  let B := L ⧸ I.map (algebraMap H L)
  have : IsArtinianRing B := IsArtinianRing.localization_artinian (Algebra.algebraMapSubmonoid (H ⧸ I) p.asIdeal.primeCompl) B
  rw [Module.length_eq_of_surjective (R := B) Ideal.Quotient.mk_surjective,Module.length_ne_top_iff]
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩

end
end SquareFreeQuintic
