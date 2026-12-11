/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonAffineEquation
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The two affine charts used to restrict the time ratio to a common line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "P₃" => MvPolynomial (Fin 3) ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The actual affine equation with the selected homogeneous coordinate set to one. -/
def cubicCommonPivotIdeal (F : P₄) (p : Fin 4) : Ideal P₃ :=
  Ideal.span {TauCeti.dehomogenize p F}

abbrev CubicCommonPivotRing (F : P₄) (p : Fin 4) :=
  P₃ ⧸ cubicCommonPivotIdeal F p

/-- The five affine ratios as functions in the actual affine cubic ring. -/
def cubicCommonPivotCoordinates (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (F : P₄) (p : Fin 4) : Fin 5 → CubicCommonPivotRing F p :=
  (Ideal.Quotient.mkₐ ℂ (cubicCommonPivotIdeal F p)) ∘
    cubicCommonSpaceLift e c (p.insertNth 1 X)

/-- Dehomogenization at any live pivot identifies the full affine kernel. -/
theorem cubicCommonPivotKernel (x : Fin 4 → K) (p : Fin 4) (live : x p ≠ 0)
    (F : P₄) (hom : F.IsHomogeneous 3)
    (kernel : ∀ G : P₄, fibreCentreRayMap x G = 0 ↔ F ∣ G) :
    RingHom.ker (aeval (R := ℂ) (fun j : Fin 3 => x (p.succAbove j) / x p)).toRingHom =
      cubicCommonPivotIdeal F p := by
  let b (j : Fin 3) := x (p.succAbove j) / x p
  let δ := TauCeti.dehomogenize (R := ℂ) p
  have test (G : P₄) {n : ℕ} (h : G.IsHomogeneous n) :
      aeval b (δ G) = 0 ↔ fibreCentreRayMap x G = 0 := by
    rw [TauCeti.aeval_dehomogenize, Fin.insertNth_one_div_eq_inv_smul _ x live, h.aeval_smul_of_algebra,
      smul_eq_mul, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero live)),
      fibreCentreRayHomogeneous _ _ _ h, mul_eq_zero, or_iff_left (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.C_eq_zero]
  apply le_antisymm
  · intro G hG
    obtain ⟨G', hG', rfl⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq p (p := G) le_rfl
    exact Ideal.mem_span_singleton.mpr (map_dvd δ ((kernel G').mp ((test G' hG').mp hG)))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show aeval b (δ F) = 0 from (test F hom).mpr ((kernel F).mpr dvd_rfl)))

set_option maxHeartbeats 950000 in
/-- The affine coordinates satisfy the same linear and cubic equations,
and generate the entire affine ring. -/
theorem cubicCommonPivotCoordinates_spec (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : c (e 3) ≠ 0) (F : P₄) (p : Fin 4) :
    let A := CubicCommonPivotRing F p
    let x := cubicCommonPivotCoordinates e c F p
    x (cubicCommonPlaneCoordinates e p) = 1 ∧
      (∑ i, algebraMap ℂ A (c i) * x i = 0) ∧
      aeval (x ∘ cubicCommonPlaneCoordinates e) F = 0 ∧ Function.Surjective (aeval (R := ℂ) x) := by
  intro A x
  let q := Ideal.Quotient.mkₐ ℂ (cubicCommonPivotIdeal F p)
  have projection : x ∘ cubicCommonPlaneCoordinates e = q ∘ p.insertNth 1 X := by
    change (q ∘ cubicCommonSpaceLift e c (p.insertNth 1 X)) ∘ _ = _
    rw [Function.comp_assoc, cubicCommonSpaceLiftProjection]
  have atPivot : x (cubicCommonPlaneCoordinates e p) = 1 := by
    have h := congrFun projection p
    simpa only [Function.comp_apply, Fin.insertNth_apply_same, map_one] using h
  have linear : ∑ i, algebraMap ℂ A (c i) * x i = 0 := by
    simpa only [x, cubicCommonPivotCoordinates, Function.comp_apply,
      map_sum, map_mul, AlgHom.commutes, map_zero] using
      congrArg q (cubicCommonSpaceLiftRelation e c live (p.insertNth 1 (X : Fin 3 → P₃)))
  have cubic : aeval (x ∘ cubicCommonPlaneCoordinates e) F = 0 := by
    have value : aeval (fun j => q (X j)) (TauCeti.dehomogenize p F) = q (TauCeti.dehomogenize p F) :=
      (comp_aeval_apply (f := (X : Fin 3 → P₃)) q _).symm.trans
        (congrArg q (aeval_X_left_apply _))
    have tuple : p.insertNth 1 (fun j => q (X j)) = q ∘ p.insertNth 1 (X : Fin 3 → P₃) := by
      funext j
      refine Fin.succAboveCases p ?_ (fun l => ?_) j <;>
        simp only [Function.comp_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, map_one]
    rw [projection, ← tuple, ← TauCeti.aeval_dehomogenize, value]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  refine ⟨atPivot, linear, cubic, fun a => ?_⟩
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨rename (cubicCommonPlaneCoordinates e ∘ p.succAbove) G, ?_⟩
  rw [aeval_rename]
  change aeval ((x ∘ cubicCommonPlaneCoordinates e) ∘ p.succAbove) G = q G
  rw [projection, Function.comp_assoc, Fin.insertNth_comp_succAbove]
  have value : q (aeval (X : Fin 3 → P₃) G) = aeval (q ∘ (X : Fin 3 → P₃)) G :=
    comp_aeval_apply (f := (X : Fin 3 → P₃)) q G
  rw [← value, aeval_X_left_apply]

set_option maxHeartbeats 950000 in
/-- A normalized tuple on the cubic evaluates its affine coordinate
ring, including all five original coordinates. -/
theorem cubicCommonPivotEvaluation {R : Type} [CommRing R] [Algebra ℂ R]
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0) (F : P₄) (p : Fin 4)
    (w : Fin 5 → R) (pivot : w (cubicCommonPlaneCoordinates e p) = 1)
    (relation : ∑ i, algebraMap ℂ R (c i) * w i = 0)
    (vanishes : aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0) :
    ∃ φ : CubicCommonPivotRing F p →ₐ[ℂ] R,
      (∀ i, φ (cubicCommonPivotCoordinates e c F p i) = w i) ∧
      ∀ G : P₃, φ (Ideal.Quotient.mk (cubicCommonPivotIdeal F p) G) =
        aeval (fun j : Fin 3 => w (cubicCommonPlaneCoordinates e (p.succAbove j))) G := by
  let U := cubicCommonPlaneCoordinates e
  let b (j : Fin 3) := w (U (p.succAbove j))
  let ψ : P₃ →ₐ[ℂ] R := aeval b
  let I := cubicCommonPivotIdeal F p
  have tuple : p.insertNth 1 b = w ∘ U := by
    funext j
    refine Fin.succAboveCases p ?_ (fun i => ?_) j
    · simpa only [Fin.insertNth_apply_same, Function.comp_apply] using pivot.symm
    · rw [Fin.insertNth_apply_succAbove]
      rfl
  have inc : I ≤ RingHom.ker ψ.toRingHom := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change aeval b (TauCeti.dehomogenize p F) = 0
    rw [TauCeti.aeval_dehomogenize, tuple]
    exact vanishes
  let φ := Ideal.Quotient.liftₐ I ψ inc
  have norm : ψ ∘ p.insertNth 1 (X : Fin 3 → P₃) = p.insertNth 1 b := by
    funext j
    refine Fin.succAboveCases p ?_ (fun i => ?_) j <;>
      simp only [Function.comp_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        map_one, ψ, aeval_X]
  have values : ψ ∘ cubicCommonSpaceLift e c (p.insertNth 1 X) = w := by
    rw [cubicCommonSpaceLiftMap, norm, tuple, cubicCommonSpaceLiftReconstruct e c live w relation]
  exact ⟨φ, congrFun values, fun _ => rfl⟩

/-- An affine chart of the original left image whose fraction field is the
original branch field. Its equations describe the chart scheme itself. -/
structure CubicCommonAffineChart (D : Branch K) (e : Equiv.Perm (Fin 5))
    (c : Fin 5 → ℂ) (F : P₄) (p : Fin 4) where
  [domain : IsDomain (CubicCommonPivotRing F p)]
  [fieldAlgebra : Algebra (CubicCommonPivotRing F p) K]
  [tower : IsScalarTower ℂ (CubicCommonPivotRing F p) K]
  [fraction : IsFractionRing (CubicCommonPivotRing F p) K]
  values : ∀ i, algebraMap (CubicCommonPivotRing F p) K (cubicCommonPivotCoordinates e c F p i) =
    D.a i / D.a (cubicCommonPlaneCoordinates e p)

set_option maxHeartbeats 1800000 in
/-- Birationality of the original left projection identifies the fraction
field at every pivot and fixes the images of all five coordinates. -/
theorem cubicCommonAffineChart (D : Branch K) (gen : blockField D.a = ⊤)
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0)
    (relation : ∑ i, c i • D.a i = 0) (F : P₄) (hom : F.IsHomogeneous 3)
    (kernel : ∀ G : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (p : Fin 4) : Nonempty (CubicCommonAffineChart D e c F p) := by
  let U := cubicCommonPlaneCoordinates e
  let w (i : Fin 5) := D.a i / D.a (U p)
  let b (j : Fin 3) := w (U (p.succAbove j))
  let A := CubicCommonPivotRing F p
  let I := cubicCommonPivotIdeal F p
  let ev := aeval (R := ℂ) b
  have Iker : RingHom.ker ev.toRingHom = I :=
    cubicCommonPivotKernel (D.a ∘ U) p (D.unitCoords _).1 F hom kernel
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := Ideal.Quotient.liftₐ I ev Iker.symm.le
  have injective : Function.Injective f := RingHom.lift_injective_of_ker_le_ideal I _ Iker.le
  let _ : I.IsPrime := Iker ▸ RingHom.ker_isPrime ev.toRingHom
  let _ : IsDomain A := inferInstanceAs (IsDomain (P₃ ⧸ I))
  let _ : Algebra A K := f.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq (fun z => (f.commutes z).symm)
  let _ : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr injective
  have wrel : ∑ i, algebraMap ℂ K (c i) * w i = 0 := by
    simp_rw [w, ← mul_div_assoc]
    rw [← sum_div, show ∑ i, algebraMap ℂ K (c i) * D.a i = 0 from by
      simpa only [Algebra.smul_def] using relation, zero_div]
  have coords : p.insertNth 1 b = w ∘ U := by
    funext j
    refine Fin.succAboveCases p ?_ (fun l => ?_) j
    · simpa only [Fin.insertNth_apply_same, Function.comp_apply, w] using
        (div_self (D.unitCoords (U p)).1).symm
    · rw [Fin.insertNth_apply_succAbove]
      rfl
  have back := cubicCommonSpaceLiftReconstruct e c live w wrel
  let E := IntermediateField.adjoin ℂ (Set.range b)
  let d (j : Fin 3) : E := ⟨b j, IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)⟩
  have transported : E.val ∘ p.insertNth 1 d = w ∘ U := by
    rw [← coords]
    funext j
    refine Fin.succAboveCases p ?_ (fun l => ?_) j
    · simp only [Function.comp_apply, Fin.insertNth_apply_same, map_one]
    · simp only [Function.comp_apply, Fin.insertNth_apply_succAbove]
      rfl
  have image : E.val ∘ cubicCommonSpaceLift e c (p.insertNth 1 d) = w := by
    rw [cubicCommonSpaceLiftMap, transported, back]
  have gen' : E = ⊤ := by
    have mem (i : Fin 5) : w i ∈ E := congrFun image i ▸
      (cubicCommonSpaceLift e c (p.insertNth 1 d) i).property
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have h := E.div_mem (mem i) (mem 0)
    rwa [show w i / w 0 = D.a i / D.a 0 from div_div_div_cancel_right₀ (D.unitCoords _).1 _ _,
      D.normalized.1, div_one] at h
  let _ : IsFractionRing A K := IsFractionRing.of_field A K (fun t => by
    have mem : t ∈ E := by rw [gen']; exact IntermediateField.mem_top
    obtain ⟨a, z, h⟩ := (IntermediateField.mem_adjoin_range_iff ℂ b t).mp mem
    exact ⟨q a, q z, h⟩)
  refine ⟨{ values := fun i => ?_ }⟩
  have norm : ev ∘ p.insertNth 1 (X : Fin 3 → P₃) = p.insertNth 1 b := by
    funext j
    refine Fin.succAboveCases p ?_ (fun l => ?_) j <;>
      simp [ev, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have im : ev ∘ cubicCommonSpaceLift e c (p.insertNth 1 X) = w := by
    rw [cubicCommonSpaceLiftMap, norm, coords, back]
  exact congrFun im i

end
end SquareFreeQuintic
