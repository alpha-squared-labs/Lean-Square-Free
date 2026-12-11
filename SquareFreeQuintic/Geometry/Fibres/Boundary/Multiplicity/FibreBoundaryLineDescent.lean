/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryWeightedLine
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryVertexBudget

/-! Existence and cyclic invariance of the multiplicities of the ten coordinate lines. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter
open scoped Topology
noncomputable section

private theorem genericLineMultiplicity {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
    (dim : Algebra.trdeg ℂ A ≤ 2) (f : A →ₐ[ℂ] Polynomial ℂ) (onto : Function.Surjective f) :
    let p : PrimeSpectrum A := ⟨RingHom.ker f.toRingHom,RingHom.ker_isPrime _⟩
    ∃ m : ℕ, fibreBoundaryLinePointLimit p m := by
  intro p
  let P := p.asIdeal
  have : P.IsPrime := p.isPrime
  let S := Localization.AtPrime P
  let E := Ideal.quotientKerAlgEquivOfSurjective onto
  let g := (Algebra.algHom ℂ (A ⧸ P) P.ResidueField).comp E.symm.toAlgHom
  have inject : Function.Injective g := (IsFractionRing.injective (A ⧸ P) P.ResidueField).comp E.symm.injective
  have lower : (1:Cardinal) ≤ Algebra.trdeg ℂ (ResidueField S) := by
    simpa only [Polynomial.trdeg_of_isDomain] using trdeg_le_of_injective g inject
  have : Algebra.IsAlgebraic A S := IsLocalization.isAlgebraic S P.primeCompl
  have rank := trdeg_add_eq ℂ A (A := S)
  rw [trdeg_eq_zero (R := A),add_zero] at rank
  have total := (add_le_add_left lower (fibreBoundaryTangentRank S)).trans
    ((fibreBoundaryConeDimension (k := ℂ) (R := S)).trans (rank ▸ dim))
  have bound : fibreBoundaryTangentRank S ≤ (1:Cardinal) := Cardinal.add_one_le_add_one_iff.mp
    (by rw [add_comm (fibreBoundaryTangentRank S) 1,one_add_one_eq_two]; exact total)
  obtain ⟨n,u,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (maximalIdeal S))
  obtain ⟨m,lim⟩ := fibreBoundarySamuelLimit u (fun i => gen ▸ Ideal.subset_span (Set.mem_range_self i)) gen.symm.le 1 bound
  exact ⟨m,by simpa only [fibreBoundaryLinePointLimit,pow_one,Nat.factorial_one,Nat.cast_one,div_one] using lim⟩

/-- Every line on the actual common chart has a unique weight, including
zero for absent lines. At a contained line the residue field is the field
of fractions of the parameter polynomial ring. -/
theorem fibreBoundaryLineWeightUnique {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ k, algebraMap ℂ K (c k)*v k ≠ 0) (i j : Fin 5) (ci : c i ≠ 0) :
    let z (k : Fin 5) := v k / ∑ l, algebraMap ℂ K (c l)*v l
    ∃! m : ℕ, fibreBoundaryLineWeight z c i j m := by
  intro z
  let I := RingHom.ker (aeval (R := ℂ) z).toRingHom
  let L := aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)
  have prime : I.IsPrime := RingHom.ker_isPrime _
  have dim : Algebra.trdeg ℂ (MvPolynomial (Fin 5) ℂ ⧸ I) ≤ 2 := (normalizedChartData v e surface c nonzero).2
  by_cases h : I ≤ RingHom.ker L.toRingHom
  · let f := Ideal.Quotient.liftₐ I L h
    have onto : Function.Surjective f := by
      intro P
      obtain ⟨Q,hQ⟩ := fibreBoundaryLineEvaluationSurjective c i j ci P
      exact ⟨Ideal.Quotient.mk I Q,hQ⟩
    obtain ⟨m,lim⟩ := genericLineMultiplicity dim f onto
    refine ⟨m,⟨fun _ => lim,fun no => (no h).elim⟩,fun b hb => ?_⟩
    exact_mod_cast tendsto_nhds_unique (hb.1 h) lim
  · exact ⟨0,⟨fun yes => (h yes).elim,fun _ => rfl⟩,fun b hb => hb.2 h⟩

/-- A semilinear permutation of the normalized surface coordinates
preserves containment and the local multiplicity for the ordered line ij. -/
theorem fibreBoundaryLineWeightTransport {K : Type} [Field K] [Algebra ℂ K]
    (z : Fin 5 → K) (c : Fin 5 → ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coef : ∀ t, τ (algebraMap ℂ K t) = algebraMap ℂ K (σ t))
    (weights : ∀ i, σ (c i) = c (π i)) (move : ∀ i, τ (z i) = z (π i)) (i j : Fin 5) (m : ℕ) :
    fibreBoundaryLineWeight z c i j m → fibreBoundaryLineWeight z c (π i) (π j) m := by
  let T := movePolynomial σ.toRingEquiv π
  let ev := aeval (R := ℂ) z
  let I := RingHom.ker ev.toRingHom
  let L (i j : Fin 5) := aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)
  let τP := Polynomial.mapEquiv σ.toRingEquiv
  have coeffP (b : ℂ) : τP (algebraMap ℂ (Polynomial ℂ) b) = algebraMap ℂ (Polynomial ℂ) (σ b) := by
    simp [τP,Polynomial.algebraMap_eq]
  have actP (k : Fin 5) : τP (fibreBoundaryLineCoordinates c i j k) = fibreBoundaryLineCoordinates c (π i) (π j) (π k) := by
    simp only [fibreBoundaryLineCoordinates,π.injective.eq_iff]
    split_ifs <;> simp [τP,weights]
  have onSurface (P) : ev (T P) = τ (ev P) := moveEvaluation σ.toRingEquiv τ π z z coef move P
  have onLine (P) : L (π i) (π j) (T P) = τP (L i j P) := moveEvaluation σ.toRingEquiv τP π _ _ coeffP actP P
  have stays (P) : T P ∈ I ↔ P ∈ I := by change ev (T P) = 0 ↔ _; rw [onSurface,map_eq_zero_iff _ τ.injective]; rfl
  have cut (P) : T P ∈ RingHom.ker (L (π i) (π j)).toRingHom ↔ P ∈ RingHom.ker (L i j).toRingHom := by
    change L (π i) (π j) (T P) = 0 ↔ L i j P = 0
    rw [onLine,map_eq_zero_iff _ τP.injective]
  obtain ⟨contained,isom⟩ := movedChartPrimes I T (L i j) (L (π i) (π j)) stays cut
  rintro ⟨limit,absent⟩
  refine ⟨fun hj => ?_,fun missing => absent (missing ∘ contained.mp)⟩
  let hi := contained.mpr hj
  let p := fibreBoundaryLinePoint I c i j hi
  let q := fibreBoundaryLinePoint I c (π i) (π j) hj
  obtain ⟨E,centres⟩ := isom hi hj
  have lengths (l : ℕ) := localPowerTransport E p q centres l
  have old := limit hi
  change fibreBoundaryLinePointLimit p m at old
  change fibreBoundaryLinePointLimit q m
  unfold fibreBoundaryLinePointLimit at old ⊢
  simpa only [←lengths] using old

end
end SquareFreeQuintic
