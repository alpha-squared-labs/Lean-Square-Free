/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricRadical
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicConeTangent
import Mathlib.Tactic

/-! The vertex of a quadric cone avoids every coordinate section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial Fin.NatCast
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The intrinsic cone axis, allowing the zero representative. -/
def quadricLeftVertexDirection (D : Branch K) (w : V) : Prop :=
  fibreCentreOnProjectedSurface D.a w ∧
    ∀ y, fibreCentreOnProjectedSurface D.a y → fibreCentreOnProjectedSurface D.a (y + w)

/-- In the actual spanning three-space, the vertex directions are exactly
the radical of the polar form of the defining quadratic equation. -/
theorem quadricLeftVertexRadical (D : Branch K) (e : Equiv.Perm (Fin 5))
    (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0) (relation : ∑ i, c i • D.a i = 0)
    (F : P) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G : P, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (Q : QuadraticForm ℂ W) (form : ∀ z, Q z = aeval z F) (w : V) :
    quadricLeftVertexDirection D w ↔
      (∑ i, c i * w i = 0) ∧ ∀ z, Q.polarBilin z (w ∘ cubicCommonPlaneCoordinates e) = 0 := by
  let U := cubicCommonPlaneCoordinates e
  have member {v : V} (hit : ∑ i, c i * v i = 0) :
      fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ U) = 0 := by
    rw [form]
    exact surfaceThreeSpaceChartEquation D e c live relation F hom kernel v (by simpa using hit)
  have sumAdd (v w : V) (hv : ∑ i, c i * v i = 0) (hw : ∑ i, c i * w i = 0) :
      ∑ i, c i * (v+w) i = 0 := by simp only [Pi.add_apply, mul_add, sum_add_distrib, hv, hw, add_zero]
  constructor
  · rintro ⟨on, all⟩
    have wH := quadricLeftRelationAtPoint D c relation on
    refine ⟨wH, homogeneousQuadricRadicalOfTranslation F hom irr Q form _ ((member wH).mp on) ?_⟩
    intro z hz
    let v := cubicCommonSpaceLift e c z
    have vH : ∑ i, c i * v i = 0 := by simpa [v] using cubicCommonSpaceLiftRelation e c live z
    have proj : v ∘ U = z := cubicCommonSpaceLiftProjection e c z
    have onV := (member vH).mpr (proj.symm ▸ hz)
    have atSum := (member (sumAdd v w vH wH)).mp (all v onV)
    change Q ((v ∘ U) + (w ∘ U)) = 0 at atSum
    rwa [proj] at atSum
  · rintro ⟨wH, rad⟩
    have self : Q (w ∘ U) = 0 := by
      have h := rad (w ∘ U)
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul] at h
      linear_combination h / 2
    refine ⟨(member wH).mpr self, fun v onV => ?_⟩
    have vH := quadricLeftRelationAtPoint D c relation onV
    apply (member (sumAdd v w vH wH)).mpr
    change Q ((v ∘ U) + (w ∘ U)) = 0
    rw [QuadraticMap.map_add Q, (member vH).mp onV, self,
      ← QuadraticMap.polarBilin_apply_apply, rad, add_zero, add_zero]

/-- The original five-cycle preserves the vertex line of the actual
quadric. Therefore every nonzero vertex representative has all five
coordinates nonzero. -/
theorem quadricLeftVertexCoordinates (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) {w : V} (wn : w ≠ 0)
    (vertex : quadricLeftVertexDirection D w) : ∀ i, w i ≠ 0 := by
  obtain ⟨_, c, live, relation⟩ := quadricLeftSpan D full degree
  let e : Equiv.Perm (Fin 5) := Equiv.refl _
  let U := cubicCommonPlaneCoordinates e
  obtain ⟨F, hom, irr, kernel⟩ := quadricLeftEquation D full degree U
  obtain ⟨Q, form⟩ := homogeneousQuadricForm F hom
  have radical (v : V) := quadricLeftVertexRadical D e c (live _) relation F hom irr kernel Q form v
  have wData := (radical w).mp vertex
  obtain ⟨ρ, σ, τ, π, shift, coeff, _, action⟩ := branchFiveCycle D
  let f (v : V) (i : Fin 5) := σ (v (π.symm i))
  have preserve (v : V) : fibreCentreOnProjectedSurface D.a (f v) ↔ fibreCentreOnProjectedSurface D.a v :=
    moveSurfacePoint D σ.toRingEquiv τ π coeff (fun i => (action i).2.1) v
  have moved : quadricLeftVertexDirection D (f w) := by
    refine ⟨(preserve w).mpr vertex.1, fun y onY => ?_⟩
    let x (i : Fin 5) := σ.symm (y (π i))
    have eq : f x = y := by funext i; simp [f, x]
    have onX : fibreCentreOnProjectedSurface D.a x := (preserve x).mp (eq.symm ▸ onY)
    have add : f (x+w) = y + f w := by
      rw [← eq]
      funext i
      simp [f]
    exact add ▸ (preserve (x+w)).mpr (vertex.2 x onX)
  have vData := (radical (f w)).mp moved
  have reconstruct {v : V} (on : ∑ i, c i * v i = 0) :
      cubicCommonSpaceLift e c (v ∘ U) = v :=
    cubicCommonSpaceLiftReconstruct e c (live _) v (by simpa using on)
  have nz : w ∘ U ≠ 0 := by
    intro eq
    apply wn
    rw [← reconstruct wData.1, eq]
    funext i
    fin_cases i <;> simp [cubicCommonSpaceLift, e]
  obtain ⟨t, ht⟩ := homogeneousQuadricRadicalLine F irr Q form (w ∘ U) (f w ∘ U) nz wData.2 vData.2
  have stretch : f w = t • w := by
    have sum : ∑ i, c i * (t • w) i = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (c _) t, ← mul_sum, wData.1, mul_zero]
    rw [← reconstruct vData.1, ← reconstruct sum]
    exact congrArg (cubicCommonSpaceLift e c) ht
  have tn : t ≠ 0 := by
    intro eq
    rw [eq, zero_smul] at stretch
    apply wn
    funext i
    apply σ.injective
    simpa [f] using congrFun stretch (π i)
  have next (i : Fin 5) (zero : w i = 0) : w (π i) = 0 := by
    have rel := congrFun stretch (π i)
    simp only [f, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, zero, map_zero] at rel
    exact (mul_eq_zero.mp rel.symm).resolve_left tn
  intro i wi
  let j := ρ.symm i
  have orbit (n : ℕ) : w (ρ (j+(n:Fin 5))) = 0 := by
    induction n with
    | zero => simpa [j] using wi
    | succ n ih => simpa only [shift, Nat.cast_succ, add_assoc] using next _ ih
  apply wn
  funext k
  simpa only [Fin.cast_val_eq_self, add_comm j, sub_add_cancel, Equiv.apply_symm_apply, Pi.zero_apply]
    using orbit (ρ.symm k-j).val

end
end SquareFreeQuintic
