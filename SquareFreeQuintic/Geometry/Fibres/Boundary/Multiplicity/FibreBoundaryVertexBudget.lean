/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryProperQuadric
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySurfaceSlice
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySurfaceSlice
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutDegree
import Mathlib.RingTheory.Artinian.Ring

/-! The simultaneous quadratic budget on the actual affine surface chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter
open scoped Topology
noncomputable section

private theorem normalizedChartData {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let A := MvPolynomial (Fin 5) ℂ ⧸ I
    let z (i : Fin 5) := Ideal.Quotient.mk I (X i)
    (∑ i, c i • z i = 1) ∧ Algebra.trdeg ℂ A ≤ 2 := by
  intro scale ev I A z
  constructor
  · exact (weightedChartFiltration v e surface c nonzero).1
  · let F := blockField v
    have mem (i) : v i ∈ F := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
    have hs : scale ∈ F := F.sum_mem (fun i _ => F.mul_mem (F.algebraMap_mem _) (mem i))
    let u (i : Fin 5) : F := ⟨v i / scale,F.div_mem (mem i) hs⟩
    let g := aeval (R := ℂ) u
    have comp : F.val.comp g = ev := by apply algHom_ext; intro i; simp [g,ev,u]
    have eqn : I = RingHom.ker g.toRingHom := by
      ext P
      change ev P = 0 ↔ g P = 0
      rw [←comp]
      exact F.val.injective.eq_iff' (map_zero F.val)
    let iso := Ideal.quotientEquivAlgOfEq ℂ eqn
    exact (trdeg_le_of_injective ((Ideal.kerLiftAlg g).comp iso.toAlgHom)
      ((Ideal.kerLiftAlg_injective g).comp iso.injective)).trans (by simpa using surface.1.le)

private theorem localSurfaceMultiplicity {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
    (dim : Algebra.trdeg ℂ A ≤ 2) (P : Ideal A) [P.IsPrime] :
    let S := Localization.AtPrime P
    ∃ μ : ℕ, Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ)^2)
      atTop (𝓝 ((μ:ℝ)/2)) := by
  intro S
  have : Algebra.IsAlgebraic A S := IsLocalization.isAlgebraic S P.primeCompl
  have rank := trdeg_add_eq ℂ A (A := S)
  rw [trdeg_eq_zero (R := A),add_zero] at rank
  have bound : fibreBoundaryTangentRank S ≤ (2 : Cardinal) :=
    (self_le_add_left ..).trans ((fibreBoundaryConeDimension (k := ℂ) (R := S)).trans (rank ▸ dim))
  obtain ⟨n,u,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (maximalIdeal S))
  obtain ⟨μ,limit⟩ := fibreBoundarySamuelLimit u
    (fun i => gen ▸ Ideal.subset_span (Set.mem_range_self i)) gen.symm.le 2 bound
  exact ⟨μ,by simpa only [show Nat.factorial 2 = 2 by decide,Nat.cast_ofNat] using limit⟩

private theorem vertexDataOfArtinian {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
    (dim : Algebra.trdeg ℂ A ≤ 2) (x y : A) (p : PrimeSpectrum (A ⧸ Ideal.span {x}))
    (hy : Ideal.Quotient.mk (Ideal.span {x}) y ∈ p.asIdeal)
    (art : IsArtinianRing ((A ⧸ Ideal.span {x}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {x}) y})) :
    ∃ μ : ℕ, fibreBoundaryVertexData x y p μ := by
  let F := Ideal.span {x}
  let P := p.asIdeal.comap (Ideal.Quotient.mk F)
  let S := Localization.AtPrime P
  let L := Localization.AtPrime p.asIdeal
  let w := Ideal.Quotient.mk F y
  have hx : x ∈ P := by
    change Ideal.Quotient.mk F x ∈ p.asIdeal
    rw [show Ideal.Quotient.mk F x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))]
    exact p.asIdeal.zero_mem
  obtain ⟨μ,lim⟩ := localSurfaceMultiplicity dim P
  refine ⟨μ,(IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mpr hx,
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S P y).mpr hy,?_,lim⟩
  have fin := fibreBoundarySectionLocalFinite w art p
  have once := restrictedPowerLength x y p 1
  change Module.length L (L ⧸ (Ideal.span {algebraMap _ L w})^1) =
    Module.length S (S ⧸ (Ideal.span {algebraMap A S x} ⊔ (Ideal.span {algebraMap A S y})^1)) at once
  rw [pow_one,pow_one] at once
  exact fun top => fin (once.trans top)

/-- A proper double section together with the bound on the local
surface multiplicities at every finite selection of its points. -/
def fibreBoundaryVertexSection {A : Type} [CommRing A] (x y : A) (bound : ℕ) : Prop :=
  let F := Ideal.span {x}
  let H := A ⧸ F
  let w : H := Ideal.Quotient.mk F y
  IsArtinianRing (H ⧸ Ideal.span {w}) ∧
    ∀ pts : Finset (PrimeSpectrum H), (∀ p ∈ pts, w ∈ p.asIdeal) →
      ∃ μ : PrimeSpectrum H → ℕ, (∀ p ∈ pts, fibreBoundaryVertexData x y p (μ p)) ∧ ∑ p ∈ pts, μ p ≤ bound

private theorem properQuadricBudget {A : Type} [CommRing A] [IsNoetherianRing A] [IsDomain A] [Algebra ℂ A]
    (q : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] A) (surq : Function.Surjective q) (c : Fin 5 → ℂ)
    (norm : ∑ i, c i • q (X i) = 1) (dim : Algebra.trdeg ℂ A ≤ 2) (x : A) (nx : x ≠ 0) (bound : ℕ)
    (sum : ∀ (y : A), y ∈ (Submodule.span ℂ (Set.range fun i : Fin 5 => q (X i)))^2 →
      ∀ (pts : Finset (PrimeSpectrum (A ⧸ Ideal.span {x}))) (μ : PrimeSpectrum (A ⧸ Ideal.span {x}) → ℕ),
        (∀ p ∈ pts, fibreBoundaryVertexData x y p (μ p)) → ∑ p ∈ pts, μ p ≤ bound) :
    ∃ Q : MvPolynomial (Fin 5) ℂ, Q.IsHomogeneous 2 ∧
      (∀ (i : Fin 5) (a : ℂ), eval (Pi.single i a) Q = 0) ∧ fibreBoundaryVertexSection x (q Q) bound := by
  let F := Ideal.span {x}
  let H := A ⧸ F
  let π := Ideal.Quotient.mkₐ ℂ F
  let z (i : Fin 5) := q (X i)
  let V := Submodule.span ℂ (Set.range z)
  let f : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] H := π.comp q
  have normH : ∑ i, c i • f (X i) = 1 := by
    change ∑ i, c i • π (z i) = 1
    simpa only [map_sum,map_smul,map_one] using congrArg π norm
  have onto : Function.Surjective f := Ideal.Quotient.mk_surjective.comp surq
  obtain ⟨Q,_,deg,zero,avoid⟩ := fibreBoundaryProperQuadric (H := H) f onto c normH
  let y := q Q
  let w : H := π y
  have art := fibreBoundaryArtinianSection (A := A) dim x nx w avoid
  refine ⟨Q,deg,zero,art,?_⟩
  intro pts hit
  classical
  have existsAll (p : PrimeSpectrum H) : ∃ m : ℕ, p ∈ pts → fibreBoundaryVertexData x y p m := by
    by_cases member : p ∈ pts
    · obtain ⟨m,good⟩ := vertexDataOfArtinian dim x y p (hit p member) art
      exact ⟨m,fun _ => good⟩
    · exact ⟨0,fun h => (member h).elim⟩
  choose μ data using existsAll
  have hy : y ∈ V^2 := by
    have linear : (homogeneousSubmodule (Fin 5) ℂ 1).map q.toLinearMap = V := by
      rw [homogeneousSubmodule_one_eq_span_X,Submodule.map_span,←Set.range_comp]
      rfl
    rw [←linear,←Submodule.map_pow,homogeneousSubmodule_one_pow]
    exact ⟨Q,deg,rfl⟩
  exact ⟨μ,data,sum y hy pts μ data⟩

/-- On an actual degree-e surface, every nonzero linear cut admits a
single proper quadric through all five coordinate vertices. All points of
this double section on the normalized chart share the budget 2e for
their surface Hilbert–Samuel multiplicities. -/
theorem fibreBoundaryWeightedVertexBudget {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let A := MvPolynomial (Fin 5) ℂ ⧸ I
    let z (i : Fin 5) := Ideal.Quotient.mk I (X i)
    let V := Submodule.span ℂ (Set.range z)
    ∀ (x : A), x ∈ V → x ≠ 0 →
      ∃ Q : MvPolynomial (Fin 5) ℂ, Q.IsHomogeneous 2 ∧ (∀ (i : Fin 5) (a : ℂ), eval (Pi.single i a) Q = 0) ∧
        fibreBoundaryVertexSection x (Ideal.Quotient.mk I Q) (2*e) := by
  intro scale ev I A z V x hx nx
  have prime : I.IsPrime := RingHom.ker_isPrime _
  have known : (∑ i, c i • z i = 1) ∧ Algebra.trdeg ℂ A ≤ 2 := normalizedChartData v e surface c nonzero
  exact properQuadricBudget (A := A) (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective c known.1 known.2 x nx (2*e)
    (fun y hy => fibreBoundarySurfaceSliceSum v e surface c nonzero x y 2 (by decide) hx hy nx)

end
end SquareFreeQuintic
