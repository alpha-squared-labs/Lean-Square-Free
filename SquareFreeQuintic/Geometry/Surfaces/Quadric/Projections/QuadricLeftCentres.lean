/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftProjection
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonChart
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricForm
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicConeTangent
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Projective centres and coordinate sections of the actual quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial Fin.NatCast OAI.QuarticPowerFree
noncomputable section

local notation "V" => Fin 5 → ℂ
variable {K : Type} [Field K] [Algebra ℂ K]

/-- The representative (e_i-e_j) in the coordinates scaled by the
coefficients of the spanning hyperplane. -/
def quadricLeftCentre (c : Fin 5 → ℂ) (i j : Fin 5) : V :=
  Pi.single i (c i)⁻¹ - Pi.single j (c j)⁻¹

theorem quadricLeftCentreRelation (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (i j : Fin 5) :
    ∑ k, c k * quadricLeftCentre c i j k = 0 := by
  have single (a : Fin 5) : ∑ k, c k * (Pi.single a (c a)⁻¹ : V) k = 1 := by
    rw [sum_eq_single a]
    · simp [live a]
    · intro k _ other
      simp [Pi.single_eq_of_ne other]
    · simp
  simp only [quadricLeftCentre, Pi.sub_apply, mul_sub, sum_sub_distrib, single, sub_self]

private theorem leftCentreOff (c : Fin 5 → ℂ) {i j k : Fin 5} (hi : k ≠ i) (hj : k ≠ j) :
    quadricLeftCentre c i j k = 0 := by
  simp [quadricLeftCentre, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]

private theorem leftCentreAt (c : Fin 5 → ℂ) {i j : Fin 5} (apart : i ≠ j) :
    quadricLeftCentre c i j i = (c i)⁻¹ ∧ quadricLeftCentre c i j j = -(c j)⁻¹ := by
  simp [quadricLeftCentre, Pi.single_eq_of_ne apart, Pi.single_eq_of_ne apart.symm]

/-- The two live coordinates distinguish the ten projective centres. -/
theorem quadricLeftCentreSupport (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (i j : Fin 5) (apart : i ≠ j) : Function.support (quadricLeftCentre c i j) = {i,j} := by
  ext k
  change (quadricLeftCentre c i j k ≠ 0) ↔ k = i ∨ k = j
  by_cases h : k = i
  · subst k
    simp [(leftCentreAt c apart).1, live i]
  by_cases h' : k = j
  · subst k
    simp [(leftCentreAt c apart).2, live j]
  simp [leftCentreOff c h h', h, h']

/-- The intersection of a triple's projective centre with the spanning
hyperplane is one point, represented by its omitted pair. -/
theorem quadricLeftCentreUnique (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (i j : Fin 5) (apart : i ≠ j) (w : V) (relation : ∑ k, c k * w k = 0)
    (support : ∀ k, k ≠ i → k ≠ j → w k = 0) :
    w = (c i * w i) • quadricLeftCentre c i j := by
  have sum : c i * w i + c j * w j = 0 := by
    have same := sum_subset (subset_univ ({i, j} : Finset (Fin 5)))
      (f := fun k => c k * w k) (fun k _ h => by
        have off : k ≠ i ∧ k ≠ j := by simpa using h
        rw [support k off.1 off.2, mul_zero])
    rwa [sum_insert (by simp [apart]), sum_singleton, relation] at same
  funext k
  by_cases ki : k = i
  · subst k
    rw [Pi.smul_apply, leftCentreAt c apart |>.1, smul_eq_mul, mul_right_comm,
      mul_inv_cancel₀ (live i), one_mul]
  by_cases kj : k = j
  · subst k
    simp only [Pi.smul_apply, leftCentreAt c apart |>.2, smul_eq_mul, mul_neg]
    have neg : -(c i * w i) = c j * w j := by linear_combination -sum
    rw [← neg_mul, neg, mul_right_comm,
      mul_inv_cancel₀ (live j), one_mul]
  rw [support k ki kj, Pi.smul_apply, leftCentreOff c ki kj, smul_zero]

theorem quadricLeftRelationAtPoint (D : Branch K) (c : Fin 5 → ℂ)
    (relation : ∑ i, c i • D.a i = 0) {w : V} (on : fibreCentreOnProjectedSurface D.a w) :
    ∑ i, c i * w i = 0 := by
  have eq := on (fibreCentreLinearEquation c) 1 (fibreCentreLinearEquationHom c) (by
    simpa only [fibreCentreLinearEquation, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
      using relation)
  simpa only [fibreCentreLinearEquation, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply] using eq

private theorem leftOnScale {x : Fin 5 → K} {w : V} (t : ℂ)
    (on : fibreCentreOnProjectedSurface x w) : fibreCentreOnProjectedSurface x (t • w) := by
  intro P n hom van
  rw [hom.aeval_smul_of_algebra, on P n hom van, smul_zero]

private theorem leftOnScaleIff {x : Fin 5 → K} {w : V} {t : ℂ} (live : t ≠ 0) :
    fibreCentreOnProjectedSurface x (t • w) ↔ fibreCentreOnProjectedSurface x w :=
  ⟨fun h => by simpa only [smul_smul, inv_mul_cancel₀ live, one_smul]
    using leftOnScale t⁻¹ h, leftOnScale t⟩

private theorem leftCentreSymm (x : Fin 5 → K) (c : Fin 5 → ℂ) (i j : Fin 5) :
    fibreCentreOnProjectedSurface x (quadricLeftCentre c i j) ↔
      fibreCentreOnProjectedSurface x (quadricLeftCentre c j i) := by
  rw [show quadricLeftCentre c j i = (-1 : ℂ) • quadricLeftCentre c i j by
    simp only [neg_one_smul, quadricLeftCentre, neg_sub]]
  exact (leftOnScaleIff (neg_ne_zero.mpr one_ne_zero)).symm

/-- At least one of the ten centres misses the actual quadric. The four
centres through the omitted coordinate project to a basis of the chart,
and the six other centres project to its pairwise differences. -/
theorem quadricLeftSomeCentreOutside (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ i, c i • D.a i = 0) :
    ∃ i j : Fin 5, i ≠ j ∧ ¬ fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j) := by
  classical
  by_contra! all
  let e := Equiv.swap (3 : Fin 5) 4
  let U := cubicCommonPlaneCoordinates e
  have coord (i : Fin 4) : U i = i.castSucc := by
    fin_cases i <;> decide
  have off (i : Fin 4) : U i ≠ 4 := by rw [coord]; exact Fin.castSucc_ne_last i
  obtain ⟨F, hom, irr, kernel⟩ := quadricLeftEquation D full degree U
  obtain ⟨Q, form⟩ := homogeneousQuadricForm F hom
  let b := (Pi.basisFun ℂ (Fin 4)).unitsSMul (fun i => Units.mk0 (c (U i))⁻¹
    (inv_ne_zero (live (U i))))
  have bApply (i k : Fin 4) : b i k = (Pi.single i (c (U i))⁻¹ : Fin 4 → ℂ) k := by
    by_cases eq : k = i <;> simp [b, Basis.unitsSMul_apply, Pi.basisFun_apply, eq]
  have atBasis (i : Fin 4) : Q (b i) = 0 := by
    have value : quadricLeftCentre c (U i) 4 ∘ U = b i := by
      funext k
      simp [Function.comp_apply, quadricLeftCentre, bApply, Pi.single_apply, off k, U.injective.eq_iff]
    rw [form, ← value]
    exact (surfaceThreeSpaceChartEquation D e c (live _) relation F hom kernel _
      (by simpa using quadricLeftCentreRelation c live (U i) 4)).mp (all _ _ (off i))
  have atDiff (i j : Fin 4) (apart : i ≠ j) : Q (b i - b j) = 0 := by
    have value : quadricLeftCentre c (U i) (U j) ∘ U = b i - b j := by
      funext k
      simp [Function.comp_apply, quadricLeftCentre, bApply, Pi.single_apply, U.injective.eq_iff]
    rw [form, ← value]
    exact (surfaceThreeSpaceChartEquation D e c (live _) relation F hom kernel _
      (by simpa using quadricLeftCentreRelation c live (U i) (U j))).mp (all _ _ (U.injective.ne apart))
  have zero := quadricFormZeroOfBasisDifferences Q b atBasis atDiff
  apply irr.ne_zero
  apply MvPolynomial.funext
  intro z
  have eq := form z
  rw [zero, FunLike.coe_zero, Pi.zero_apply] at eq
  simpa only [aeval_eq_eval, map_zero] using eq.symm

/-- The semilinear descent of the branch takes one centre to the centre
with the permuted pair of nonzero coordinates. -/
theorem quadricLeftCentreConjugate (D : Branch K) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ i, c i • D.a i = 0)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coeff : ∀ t, τ (algebraMap ℂ K t) = algebraMap ℂ K (σ t))
    (coords : ∀ k, τ (D.a k) = D.a (π k) / D.a (π 0))
    {i j : Fin 5} (apart : i ≠ j)
    (on : fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j)) :
    fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (π i) (π j)) := by
  let w (k : Fin 5) := σ (quadricLeftCentre c i j (π.symm k))
  have onW : fibreCentreOnProjectedSurface D.a w := (moveSurfacePoint D σ τ π coeff coords _).mpr on
  have support (k : Fin 5) (ki : k ≠ π i) (kj : k ≠ π j) : w k = 0 := by
    change σ (quadricLeftCentre c i j (π.symm k)) = 0
    rw [leftCentreOff c (by simpa [Equiv.symm_apply_eq] using ki)
      (by simpa [Equiv.symm_apply_eq] using kj), map_zero]
  have eq := quadricLeftCentreUnique c live _ _ (π.injective.ne apart) w
    (quadricLeftRelationAtPoint D c relation onW) support
  have factor : c (π i) * w (π i) ≠ 0 := by
    apply mul_ne_zero (live _)
    simp only [w, Equiv.symm_apply_apply, (leftCentreAt c apart).1, map_inv₀]
    exact inv_ne_zero ((map_ne_zero_iff _ σ.injective).mpr (live i))
  exact (leftOnScaleIff factor).mp (eq ▸ onW)

/-- In a numbering afforded by the five-cycle, membership in the quadric
is constant on each of the two orbits of unordered pairs, and at most
one orbit lies on the quadric. -/
theorem quadricLeftCentreOrbits (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ i, c i • D.a i = 0) :
    let on (i j : Fin 5) := fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j)
    ∃ ρ : Equiv.Perm (Fin 5),
      (∀ i, on (ρ i) (ρ (i + 1)) ↔ on (ρ 0) (ρ 1)) ∧
      (∀ i, on (ρ i) (ρ (i + 2)) ↔ on (ρ 0) (ρ 2)) ∧
      ¬ (on (ρ 0) (ρ 1) ∧ on (ρ 0) (ρ 2)) := by
  intro on
  obtain ⟨ρ, σ, τ, π, shift, coeff, _, action⟩ := branchFiveCycle D
  have move (i t : Fin 5) (pos : t ≠ 0) (h : on (ρ i) (ρ (i+t))) :
      on (ρ (i+1)) (ρ (i+1+t)) := by
    have distinct : ρ i ≠ ρ (i+t) := ρ.injective.ne (by simpa using pos)
    have next := quadricLeftCentreConjugate D c live relation σ.toRingEquiv τ π coeff
      (fun k => (action k).2.1) distinct h
    rwa [shift, shift, add_right_comm i t 1] at next
  have steps (i t : Fin 5) (pos : t ≠ 0) (h : on (ρ i) (ρ (i+t))) (n : ℕ) :
      on (ρ (i+(n:Fin 5))) (ρ (i+(n:Fin 5)+t)) := by
    induction n with
    | zero => simpa using h
    | succ n ih => simpa only [Nat.cast_succ, add_assoc] using move _ t pos ih
  have orbit (i t : Fin 5) (pos : t ≠ 0) : on (ρ i) (ρ (i+t)) ↔ on (ρ 0) (ρ t) := by
    constructor
    · intro h
      simpa using steps i t pos h (-i).val
    · intro h
      simpa using steps 0 t pos (by simpa using h) i.val
  refine ⟨ρ, fun i => orbit i 1 (by decide), fun i => orbit i 2 (by decide), ?_⟩
  rintro ⟨short, long⟩
  obtain ⟨i, j, apart, outside⟩ := quadricLeftSomeCentreOutside D full degree c live relation
  obtain ⟨a, rfl⟩ := ρ.surjective i
  obtain ⟨b, rfl⟩ := ρ.surjective j
  have choices : ∀ a b : Fin 5, a ≠ b →
      b = a+1 ∨ b = a+2 ∨ a = b+1 ∨ a = b+2 := by decide
  apply outside
  rcases choices a b (fun h => apart (congrArg ρ h)) with eq | eq | eq | eq
  · exact eq ▸ (orbit a 1 (by decide)).mpr short
  · exact eq ▸ (orbit a 2 (by decide)).mpr long
  · exact (leftCentreSymm D.a c _ _).mpr (eq ▸ (orbit b 1 (by decide)).mpr short)
  · exact (leftCentreSymm D.a c _ _).mpr (eq ▸ (orbit b 2 (by decide)).mpr long)

/-- No two original coordinate hyperplanes have a common curve on the
quadric. Their intersection in the spanning three-space contains the
three centres supported on the remaining coordinates. -/
theorem quadricLeftNoCommonCoordinateCurve (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (i j : Fin 5) (apart : i ≠ j) :
    affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i, X j}) ≤ 1 := by
  classical
  by_contra! curve
  obtain ⟨_, c, live, relation⟩ := quadricLeftSpan D full degree
  obtain ⟨ρ, short, long, notBoth⟩ := quadricLeftCentreOrbits D full degree c live relation
  have inCurve {a b : Fin 5} (ai : ρ a ≠ i) (aj : ρ a ≠ j) (bi : ρ b ≠ i) (bj : ρ b ≠ j) :
      fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ a) (ρ b)) :=
    cubicCommonPairContainsHyperplaneLine D c live relation i j apart curve _
      (leftCentreOff c ai.symm bi.symm) (leftCentreOff c aj.symm bj.symm)
      (quadricLeftCentreRelation c live _ _)
  have twoOrbits : ∀ a b : Fin 5, a ≠ b →
      (∃ k, k ≠ a ∧ k+1 ≠ a ∧ k ≠ b ∧ k+1 ≠ b) ∧
      (∃ k, k ≠ a ∧ k+2 ≠ a ∧ k ≠ b ∧ k+2 ≠ b) := by decide
  obtain ⟨⟨u, ui, u₁i, uj, u₁j⟩, ⟨v, vi, v₂i, vj, v₂j⟩⟩ :=
    twoOrbits (ρ.symm i) (ρ.symm j) (ρ.symm.injective.ne apart)
  have rev {a k : Fin 5} (h : a ≠ ρ.symm k) : ρ a ≠ k := by simpa using ρ.injective.ne h
  exact notBoth ⟨(short u).mp (inCurve (rev ui) (rev uj) (rev u₁i) (rev u₁j)),
    (long v).mp (inCurve (rev vi) (rev vj) (rev v₂i) (rev v₂j))⟩

/-- One can choose the triple with no left base point on
the actual surface. Its left projection degree is two. -/
theorem quadricLeftCentreFreeProjection (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (degree : projectedDegree D.a 2 2)
    (bir : blockField D.a = ⊤) :
    ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (P : BiPoly 3), 0 < l ∧ 0 < s ∧
      sectionEquation D I P l s ∧ finrank (pairedField D I) K * s = 2 ∧
      ∀ w, fibreCentreOnProjectedSurface D.a w → (∀ i, w (I i) = 0) → w = 0 := by
  classical
  obtain ⟨e, _⟩ := quadricLeftProjectionDegreeTwo D full mixed degree bir
  obtain ⟨_, c, live, relation⟩ := quadricLeftSpan D full degree
  obtain ⟨i, j, apart, outside⟩ := quadricLeftSomeCentreOutside D full degree c live relation
  let keep : Finset (Fin 5) := univ \ {i, j}
  have card : keep.card = 3 := by simp [keep, card_sdiff_of_subset (subset_univ _), apart]
  obtain ⟨I, used⟩ := enumerateAxes keep card
  have free (w : V) (on : fibreCentreOnProjectedSurface D.a w) (zeros : ∀ k, w (I k) = 0) : w = 0 := by
    have support (k : Fin 5) (ki : k ≠ i) (kj : k ≠ j) : w k = 0 := by
      obtain ⟨t, rfl⟩ := (used k).mpr (by simp [keep, ki, kj])
      exact zeros t
    have eq := quadricLeftCentreUnique c live i j apart w (quadricLeftRelationAtPoint D c relation on) support
    by_cases wt : c i * w i = 0
    · simpa only [wt, zero_smul] using eq
    · exact (outside ((leftOnScaleIff wt).mp (eq ▸ on))).elim
  obtain ⟨_, l, s, P, hl, hs, cut⟩ := pairedSectionExists D (Or.inl rfl) full I
  have le := (surfaceProjectionIntersectionBounds D I full mixed cut).1.trans_eq e
  refine ⟨I, l, s, P, hl, hs, cut, ?_, free⟩
  by_contra ne
  obtain ⟨finite, cone⟩ := surfaceLeftTripleFinite D full I
  have loss : finrank (surfaceRatioField (D.a ∘ I)) K < 2 := by
    rw [pairedLeftProjectionRank D full I cut]
    omega
  obtain ⟨w, nz, on, axes⟩ :=
    surfaceTripleCentreOfDegreeLoss D.a degree I (D.unitCoords (I 0)).1 finite cone loss
  exact nz (free w on axes)

end
end SquareFreeQuintic
