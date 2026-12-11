/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryBranchParameters
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryLocalMonic
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportTransport

/-! The actual omitted-coordinate parameter ideal on the full boundary chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- A contained coordinate stratum of the actual projected base in the p-th chart. -/
abbrev fibreBoundaryContainsAt {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (s : Set (Fin 4)) : Prop :=
  RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom ≤ Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)

/-- The prime of the base chart defining the boundary stratum. -/
def fibreBoundaryBaseStratumPoint {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (s : Set (Fin 4)) (contains : fibreBoundaryContainsAt x p s) :
    PrimeSpectrum (MvPolynomial (Fin 4) ℂ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom) :=
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  ⟨(Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)).map (Ideal.Quotient.mk I),
    (fibreBoundaryChartStratum I s contains).1⟩

/-- Bottom local ring at a contained stratum, before adjoining opposite ratios. -/
abbrev fibreBoundaryBaseLocalRing {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (s : Set (Fin 4)) (contains : fibreBoundaryContainsAt x p s) :=
  Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal

/-- The local ring of the base after adjoining the independent opposite ratios. -/
abbrev fibreBoundaryRatioRing {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (s : Set (Fin 4)) (contains : fibreBoundaryContainsAt x p s) (n : ℕ) :=
  Localization.AtPrime (fibreBoundaryOppositePrime (fibreBoundaryBaseLocalRing x p s contains) (Fin n))

/-- The five original base coordinates on the local chart with the p-th coordinate one. -/
def fibreBoundaryBaseTuple {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (s : Set (Fin 4)) (contains : fibreBoundaryContainsAt x p s) (n : ℕ) :
    Fin 5 → fibreBoundaryRatioRing x p s contains n :=
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let A := MvPolynomial (Fin 4) ℂ ⧸ I
  let S := fibreBoundaryBaseLocalRing x p s contains
  let R := fibreBoundaryRatioRing x p s contains n
  p.insertNth (1:R) (fun i : Fin 4 => algebraMap S R (algebraMap A S (Ideal.Quotient.mk I (X i))))

/-- Opposite coordinates on the complement of the support, with pivot v. -/
def fibreBoundaryRatioTuple {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (s : Set (Fin 4)) (contains : fibreBoundaryContainsAt x p s) {n : ℕ} (v : Fin (n+1)) :
    Fin (n+1) → fibreBoundaryRatioRing x p s contains n :=
  let S := fibreBoundaryBaseLocalRing x p s contains
  let R := fibreBoundaryRatioRing x p s contains n
  v.insertNth (1:R) (fun i : Fin n => algebraMap (MvPolynomial (Fin n) S) R (X i))

/-- The omitted coordinates, labelled by their original indices after
inserting the base projective pivot. -/
def fibreBoundaryOmittedEmbedding (p : Fin 5) {s : Set (Fin 4)} {k : ℕ} (coords : Fin k ≃ s) : Fin k ↪ Fin 5 :=
  coords.toEmbedding.trans ((Function.Embedding.subtype _).trans p.succAboveEmb)

/-- On the generic opposite chart the residual ideal is primary
at the centre and has weight d^r μ, where μ is the pivot
weight. The equations include all five base coordinates. -/
theorem fibreBoundarySurfaceOmittedWeight {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (e : ℕ) (surface : projectedDegree x 2 e)
    (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (s : Set (Fin 4)) {n : ℕ} (coords : Fin (n+1) ≃ s)
    (contains : RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom ≤
      Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s))
    (μ d h : ℕ) (weight : fibreBoundaryPivotWeight x p s (n-1) μ)
    (hd : 0<d) (hh : 0<h) (o j v : Fin (n+1)) (oj : o≠j) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let A := MvPolynomial (Fin 4) ℂ ⧸ I
    let P := (Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let S := Localization.AtPrime P
    let B := MvPolynomial (Fin n) S
    let R := Localization.AtPrime (fibreBoundaryOppositePrime S (Fin n))
    let f := algebraMap S R
    let u := p.insertNth (1:R) (fun i : Fin 4 => f (algebraMap A S (Ideal.Quotient.mk I (X i))))
    let b := v.insertNth (1:R) (fun i : Fin n => algebraMap B R (X i))
    let ι := fibreBoundaryOmittedEmbedding p coords
    let Q := fibreBoundaryOmittedIdeal θ ι o j u b d h
    (∀ i,u (ι i) ∈ maximalIdeal R) ∧ (∀ i ∉ Set.range ι, IsUnit (u i)) ∧
      maximalIdeal R ≤ Q.radical ∧ fibreBoundaryParameterWeight Q (n-1) (d^(n-1)*μ) := by
  intro I A P S B R f u b ι Q
  have : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  let u₀ (i : Fin (n+1)) := algebraMap A S (Ideal.Quotient.mk I (X (coords i).val))
  let t (i : Fin (n+1)) := algebraMap ℂ S (θ (ι i))
  have chart (i : Fin 4) : u (p.succAbove i) = f (algebraMap A S (Ideal.Quotient.mk I (X i))) :=
    Fin.insertNth_apply_succAbove ..
  have omitted : u ∘ ι = f ∘ u₀ := funext fun i => chart _
  have constants : algebraMap ℂ R ∘ θ ∘ ι = f ∘ t := funext fun i =>
    IsScalarTower.algebraMap_apply ℂ S R _
  let Q₀ := Ideal.span (Set.range fun i =>
    (fibreBoundaryPivotForm (f ∘ t) (fun i => b i^h) d o j i).eval (f ∘ u₀))
  have ideals : Q = Q₀ := by unfold Q fibreBoundaryOmittedIdeal; rw [constants,omitted]
  obtain ⟨gen,_⟩ := fibreBoundarySurfaceChartRank x p e surface s coords contains
  have ext := (fibreBoundaryOppositeLengths (σ := Fin n) (S := S) (R := R)).1
  refine ⟨fun i => ?_,fun i outside => ?_,?_,?_⟩
  · rw [show u (ι i) = f (u₀ i) from congrFun omitted i,←ext]
    exact Ideal.mem_map_of_mem _ (gen ▸ Ideal.subset_span (Set.mem_range_self i))
  · by_cases eqn : i=p
    · simp [u,eqn]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eqn
    have off : k ∉ s := by
      intro hk
      exact outside ⟨coords.symm ⟨k,hk⟩,by simp [ι,fibreBoundaryOmittedEmbedding]⟩
    rw [chart]
    exact ((fibreBoundaryChartSupportUnits I s contains k).mpr off).map f
  · obtain ⟨c,reduction⟩ := (fibreBoundarySurfaceParameters x p e surface θ distinct s coords contains
      d h hd hh o j v oj).1
    have bounded : (maximalIdeal R)^(c+d) ≤ Q₀ := reduction.le.trans Ideal.mul_le_left
    rw [ideals]
    exact fun z hz => ⟨c+d,bounded (Ideal.pow_mem_pow hz _)⟩
  · rw [ideals]
    have lim := fibreBoundaryWeightedParameterLimit x p e surface θ distinct s coords contains μ d h weight hd hh o j v oj
    unfold fibreBoundaryParameterWeight
    rw [show ((d^(n-1)*μ:ℕ):ℝ)/(n-1).factorial = (μ:ℝ)/(n-1).factorial*(d:ℝ)^(n-1) by push_cast; ring]
    exact lim

end
end SquareFreeQuintic
