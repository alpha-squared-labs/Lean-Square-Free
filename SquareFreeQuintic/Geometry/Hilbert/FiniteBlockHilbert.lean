/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.HilbertNormalization
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceBirationalProducts
import Mathlib.Tactic

/-! Hilbert comparisons with a coordinate block in a finite-index subfield. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule Module
open scoped Pointwise
noncomputable section

variable {E K : Type*} [Field E] [Field K] [Algebra ℂ E] [Algebra ℂ K]
  [Algebra E K] [IsScalarTower ℂ E K] [FiniteDimensional E K]

set_option maxHeartbeats 800000 in
/-- Above a fixed left degree, the finite degree of the extension supplies
that many independent copies of any right section space. -/
theorem finiteBlockHilbertLower {p : ℕ} (x : Fin p → K) (o : Fin p) (one : x o = 1)
    (gen : IntermediateField.adjoin E (Set.range x) = ⊤) (B : Submodule ℂ E) [Module.Finite ℂ B]
    (m : ℕ) (large : finrank E K - 1 ≤ m) :
    finrank E K * finrank ℂ B ≤
      finrank ℂ ((span ℂ (Set.range x))^m * B.map (IsScalarTower.toAlgHom ℂ E K).toLinearMap :
        Submodule ℂ K) := by
  classical
  let f := IsScalarTower.toAlgHom ℂ E K
  let U := span ℂ (Set.range x)
  let T : Submodule ℂ K := U^m * B.map f.toLinearMap
  let e := finrank E K
  have uf : U.FG := fg_span (Set.finite_range x)
  have bf : B.FG := Module.Finite.iff_fg.mp inferInstance
  let _ : Module.Finite ℂ T := Module.Finite.of_fg ((uf.pow _).mul (bf.map _))
  obtain ⟨b,ind,mem⟩ := normalizationWordBasis x o one gen
  have unit : 1 ≤ U := Submodule.one_le.mpr (one ▸ subset_span (Set.mem_range_self o))
  have inPower (i : Fin e) : b i ∈ U^m := by
    apply pow_right_monotone unit large
    change b i ∈ (span ℂ (Set.range x))^(e-1)
    rw [span_pow]
    exact subset_span (mem i)
  let V := Module.finBasis ℂ B
  let cols (j : Fin (finrank ℂ B) × Fin e) : T :=
    ⟨(V j.1 : E) • b j.2, by
      rw [Algebra.smul_def,mul_comm]
      exact mul_mem_mul (inPower j.2) ⟨V j.1, (V j.1).property, rfl⟩⟩
  have vi := V.linearIndependent.map' B.subtype (ker_subtype B)
  have independent : LinearIndependent ℂ cols :=
    LinearIndependent.of_comp T.subtype (linearIndependent_smul vi ind)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm, T, e, U, f] using
    independent.fintype_card_le_finrank

set_option maxHeartbeats 800000 in
/-- For a fixed space of left sections, clearing the coordinates of a
finite generating set in a field basis costs a fixed shift of the right
degree. The shift does not depend on that degree. -/
theorem finiteBlockHilbertUpper {q : ℕ} (W : Submodule ℂ K) (finite : W.FG)
    (y : Fin q → E) (o : Fin q) (one : y o = 1)
    (gen : IntermediateField.adjoin ℂ (Set.range y) = ⊤) :
    ∃ c : ℕ, ∀ n : ℕ,
      finrank ℂ (W * ((span ℂ (Set.range y))^n : Submodule ℂ E).map (IsScalarTower.toAlgHom ℂ E K).toLinearMap :
          Submodule ℂ K) ≤ finrank E K *
          finrank ℂ ((span ℂ (Set.range y))^(c+n) : Submodule ℂ E) := by
  classical
  let f := IsScalarTower.toAlgHom ℂ E K
  let B := span ℂ (Set.range y)
  let e := finrank E K
  let b := Module.finBasis E K
  obtain ⟨S,hS⟩ := finite
  let coefficients := (S.product (univ : Finset (Fin e))).image (fun p => b.repr p.1 p.2)
  have oneB : (1 : E) ∈ B := one ▸ subset_span (Set.mem_range_self o)
  obtain ⟨c,t,tn,_,clear⟩ := homogeneousCommonDenominator B (Set.range y) gen (by
    rintro _ ⟨i,rfl⟩
    exact ⟨1,1,one_ne_zero,by simpa using oneB,by simpa using (subset_span (Set.mem_range_self i) : y i ∈ B)⟩)
    coefficients
  let g (j : Fin e) : K →ₗ[ℂ] E :=
    ((b.coord j).restrictScalars ℂ).comp (LinearMap.mulLeft ℂ (f t))
  have fixed (j : Fin e) : W ≤ (B^c : Submodule ℂ E).comap (g j) := by
    rw [←hS]
    apply span_le.mpr
    intro v hv
    change b.repr (f t*v) j ∈ B^c
    have scale : f t*v=t • v := (Algebra.smul_def t v).symm
    rw [scale,map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact clear _ (mem_image.mpr ⟨(v,j),mem_product.mpr ⟨hv,mem_univ j⟩,rfl⟩)
  refine ⟨c,fun n => ?_⟩
  let T : Submodule ℂ K := W * (B^n : Submodule ℂ E).map f.toLinearMap
  let V : Submodule ℂ E := B^(c+n)
  let _ : Module.Finite ℂ V := Module.Finite.of_fg ((fg_span (Set.finite_range y)).pow _)
  have into (j : Fin e) : T ≤ V.comap (g j) := by
    apply Submodule.mul_le.mpr
    intro x hx z hz
    obtain ⟨w,hw,rfl⟩ := hz
    change b.repr (f t*(x*f w)) j ∈ B^(c+n)
    have scale : f t*(x*f w) = w • (f t*x) := by
      rw [Algebra.smul_def]
      change f t*(x*f w) = f w*(f t*x)
      ac_rfl
    rw [scale,map_smul,Finsupp.smul_apply,smul_eq_mul,pow_add,mul_comm w]
    exact Submodule.mul_mem_mul (fixed j hx) hw
  let h := LinearMap.pi (fun j : Fin e => ((g j).domRestrict T).codRestrict V (fun v => into j v.property))
  have inj : Function.Injective h := by
    intro x y eq
    apply Subtype.ext
    have nz : f t ≠ 0 := (map_ne_zero f).mpr tn
    apply mul_left_cancel₀ nz
    apply b.repr.injective
    ext j
    exact congrArg Subtype.val (congrFun eq j)
  have bound := LinearMap.finrank_le_finrank_of_injective (f := h) inj
  simpa [T,V,e,B,f,Module.finrank_pi_fintype] using bound

end
end SquareFreeQuintic
