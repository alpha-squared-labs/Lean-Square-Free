/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryCoordinateVertices
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleChart

/-! Full local lengths and vertex weights under semilinear descent. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter
open scoped Topology
noncomputable section

/-- On the affine chart, a missing vertex contributes zero and a contained
one contributes its local Hilbert–Samuel multiplicity. -/
def fibreBoundaryVertexWeight {K : Type} [Field K] [Algebra ℂ K]
    (z : Fin 5 → K) (c : Fin 5 → ℂ) (i : Fin 5) (m : ℕ) : Prop :=
  let I := RingHom.ker (aeval (R := ℂ) z).toRingHom
  let b := (c i)⁻¹
  let C := I ≤ RingHom.ker (aeval (R := ℂ) (Pi.single i b)).toRingHom
  (∀ h : C, fibreBoundarySurfacePointLimit (fibreBoundaryCoordinatePoint I i b h) m) ∧ (¬ C → m = 0)

private def movePolynomial (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 5)) :
    MvPolynomial (Fin 5) ℂ ≃+* MvPolynomial (Fin 5) ℂ :=
  (mapEquiv _ σ).trans (renameEquiv ℂ π).toRingEquiv

private theorem moveEvaluation {K : Type} [CommRing K] [Algebra ℂ K]
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)) (z y : Fin 5 → K)
    (coef : ∀ t, τ (algebraMap ℂ K t) = algebraMap ℂ K (σ t)) (coord : ∀ j, τ (z j) = y (π j))
    (P : MvPolynomial (Fin 5) ℂ) :
    aeval y (movePolynomial σ π P) = τ (aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C t => simpa [movePolynomial] using (coef t).symm
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X a i h => simp only [map_mul,h]; rw [show movePolynomial σ π (X i) = X (π i) by simp [movePolynomial]]
                   simp [coord]

private theorem localIsoPowerLength {S L : Type} [CommRing S] [CommRing L] [IsLocalRing S] [IsLocalRing L]
    (E : S ≃+* L) (l : ℕ) :
    Module.length S (S ⧸ (maximalIdeal S)^l) = Module.length L (L ⧸ (maximalIdeal L)^l) := by
  have ideal : ((maximalIdeal S)^l).map E.toRingHom = (maximalIdeal L)^l := by
    rw [Ideal.map_pow,map_maximalIdeal_of_surjective E.toRingHom E.surjective]
  rw [Module.length_quotient,Module.length_quotient,←ideal,←Ideal.coheight_comap_of_surjective E.toRingHom E.surjective,
    Ideal.comap_map_of_bijective E.toRingHom E.bijective]

private theorem localPowerTransport {A B : Type} [CommRing A] [CommRing B] (g : A ≃+* B)
    (p : PrimeSpectrum A) (q : PrimeSpectrum B) (centres : p.asIdeal = q.asIdeal.comap g) (l : ℕ) :
    let S := Localization.AtPrime p.asIdeal
    let L := Localization.AtPrime q.asIdeal
    Module.length S (S ⧸ (maximalIdeal S)^l) = Module.length L (L ⧸ (maximalIdeal L)^l) := by
  intro S L
  exact localIsoPowerLength (Localization.localRingEquiv p.asIdeal q.asIdeal g centres) l

private def chartEvaluationPoint {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    (I : Ideal (MvPolynomial (Fin 5) ℂ)) (v : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] B) (h : I ≤ RingHom.ker v.toRingHom) :
    PrimeSpectrum (MvPolynomial (Fin 5) ℂ ⧸ I) :=
  let f := Ideal.Quotient.liftₐ I v h
  ⟨RingHom.ker f.toRingHom,RingHom.ker_isPrime _⟩

private theorem movedChartPrimes {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    (I : Ideal (MvPolynomial (Fin 5) ℂ)) (T : MvPolynomial (Fin 5) ℂ ≃+* MvPolynomial (Fin 5) ℂ)
    (a b : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] B) (stays : ∀ P, T P ∈ I ↔ P ∈ I)
    (zero : ∀ P, T P ∈ RingHom.ker b.toRingHom ↔ P ∈ RingHom.ker a.toRingHom) :
    (I ≤ RingHom.ker a.toRingHom ↔ I ≤ RingHom.ker b.toRingHom) ∧
      ∀ ha hb, ∃ E : (MvPolynomial (Fin 5) ℂ ⧸ I) ≃+* (MvPolynomial (Fin 5) ℂ ⧸ I),
        (chartEvaluationPoint I a ha).asIdeal = (chartEvaluationPoint I b hb).asIdeal.comap E := by
  constructor
  · constructor
    · intro old P hP
      obtain ⟨U,rfl⟩ := T.surjective P
      exact (zero U).mpr (old ((stays U).mp hP))
    · intro new P hP
      exact (zero P).mp (new ((stays P).mpr hP))
  · intro ha hb
    have same : I.comap T.toRingHom = I := Ideal.ext stays
    let E := Ideal.quotientEquiv I I T (show I = I.map T.toRingHom by
      calc I = (I.comap T.toRingHom).map T.toRingHom := (Ideal.map_comap_of_surjective _ T.surjective _).symm
           _ = _ := congrArg (Ideal.map T.toRingHom) same)
    refine ⟨E,?_⟩
    ext x
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (zero P).symm

/-- A semilinear permutation preserves containment and all the local
lengths used to define a coordinate vertex weight. -/
theorem fibreBoundaryVertexTransport {K : Type} [Field K] [Algebra ℂ K]
    (z : Fin 5 → K) (c : Fin 5 → ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coef : ∀ t, τ (algebraMap ℂ K t) = algebraMap ℂ K (σ t))
    (weights : ∀ i, σ (c i) = c (π i)) (move : ∀ i, τ (z i) = z (π i)) (i : Fin 5) (m : ℕ) :
    fibreBoundaryVertexWeight z c i m → fibreBoundaryVertexWeight z c (π i) m := by
  let T := movePolynomial σ.toRingEquiv π
  let ev := aeval (R := ℂ) z
  let I := RingHom.ker ev.toRingHom
  let b (j : Fin 5) := (c j)⁻¹
  let atPoint (j : Fin 5) := aeval (R := ℂ) (Pi.single j (b j))
  have onSurface (P) : ev (T P) = τ (ev P) := moveEvaluation σ.toRingEquiv τ π z z coef move P
  have onVertex (P) : atPoint (π i) (T P) = σ (atPoint i P) := by
    apply moveEvaluation σ.toRingEquiv σ.toRingEquiv π (Pi.single i (b i)) (Pi.single (π i) (b (π i))) (fun _ => rfl)
    intro j
    by_cases hj : j = i
    · subst j
      simp [b,weights]
    · simp [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne (π.injective.ne hj)]
  have stays (P) : T P ∈ I ↔ P ∈ I := by
    change ev (T P) = 0 ↔ ev P = 0
    rw [onSurface,map_eq_zero_iff _ τ.injective]
  have zero (P) : T P ∈ RingHom.ker (atPoint (π i)).toRingHom ↔ P ∈ RingHom.ker (atPoint i).toRingHom := by
    change atPoint (π i) (T P) = 0 ↔ atPoint i P = 0
    rw [onVertex,map_eq_zero_iff _ σ.injective]
  obtain ⟨contained,isom⟩ := movedChartPrimes I T (atPoint i) (atPoint (π i)) stays zero
  rintro ⟨limit,absent⟩
  refine ⟨fun hj => ?_,fun missing => absent (missing ∘ contained.mp)⟩
  let hi := contained.mpr hj
  let p := fibreBoundaryCoordinatePoint I i (b i) hi
  let q := fibreBoundaryCoordinatePoint I (π i) (b (π i)) hj
  obtain ⟨E,centres⟩ := isom hi hj
  have lengths (l : ℕ) := localPowerTransport E p q centres l
  have old := limit hi
  change fibreBoundarySurfacePointLimit p m at old
  change fibreBoundarySurfacePointLimit q m
  unfold fibreBoundarySurfacePointLimit at old ⊢
  simpa only [←lengths] using old

end
end SquareFreeQuintic
