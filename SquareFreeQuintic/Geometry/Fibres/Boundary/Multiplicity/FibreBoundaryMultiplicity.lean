/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The ideal-power comparison for the parameter multiplicities. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology

/-- Lifting generation of one high graded piece to
the ideal-power equality. The Jacobson condition
holds for the maximal ideal of a local ring. -/
theorem fibreBoundaryReductionOfInitialForms {R : Type*} [CommRing R] [IsNoetherianRing R]
    (m Q : Ideal R) (c d : ℕ) (localIdeal : m ≤ Ring.jacobson R) (order : Q ≤ m^d)
    (graded : m^(c+d) ≤ Q*m^c ⊔ m^(c+d+1)) :
    m^(c+d) = Q*m^c := by
  apply le_antisymm
  · apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _) localIdeal
    simpa only [pow_succ',Ideal.smul_eq_mul] using graded
  · rw [add_comm,pow_add]
    exact Ideal.mul_mono_left order

/-- A reduction of the d-th power of the maximal ideal bounds every
parameter-ideal colength between two maximal-ideal colengths. -/
theorem fibreBoundaryLengthBounds {R : Type*} [CommRing R] (m Q : Ideal R) (c d : ℕ)
    (order : Q ≤ m^d) (reduction : m^(c+d) = Q*m^c) (n : ℕ) :
    Module.length R (R ⧸ m^(d*n)) ≤ Module.length R (R ⧸ Q^n) ∧
    Module.length R (R ⧸ Q^n) ≤ Module.length R (R ⧸ m^(c+d*n)) := by
  have powers (k : ℕ) : m^(c+d*k) = Q^k*m^c := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        m^(c+d*(k+1)) = m^(c+d*k)*m^d := by rw [← pow_add]; congr 1; ring
        _ = Q^k*(m^c*m^d) := by rw [ih,mul_assoc]
        _ = Q^(k+1)*m^c := by rw [← pow_add,reduction,pow_succ,mul_assoc]
  have left : Q^n ≤ m^(d*n) := pow_mul m d n ▸ Ideal.pow_right_mono order n
  have right : m^(c+d*n) ≤ Q^n := (powers n).le.trans Ideal.mul_le_left
  exact ⟨Module.length_le_of_surjective (Submodule.factor left) (Submodule.factor_surjective left),
    Module.length_le_of_surjective (Submodule.factor right) (Submodule.factor_surjective right)⟩

/-- The leading Hilbert–Samuel coefficient is multiplied by d^r. This
comparison applies in the non-Cohen–Macaulay case as well. Finite length
is required before converting the extended natural lengths to real numbers. -/
theorem fibreBoundaryReductionMultiplicity {R : Type*} [CommRing R] (m Q : Ideal R)
    (c d r : ℕ) (hd : 0 < d) (order : Q ≤ m^d) (reduction : m^(c+d) = Q*m^c)
    (finite : ∀ k, Module.length R (R ⧸ m^k) ≠ ⊤) (a : ℝ)
    (limit : Tendsto (fun n : ℕ => ((Module.length R (R ⧸ m^n)).toNat : ℝ)/(n:ℝ)^r)
      atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => ((Module.length R (R ⧸ Q^n)).toNat : ℝ)/(n:ℝ)^r)
      atTop (𝓝 (a*(d:ℝ)^r)) := by
  let L (I : Ideal R) (n : ℕ) : ℝ := (Module.length R (R ⧸ I^n)).toNat
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have sample (s : ℕ) : Tendsto (fun n : ℕ => L m (s+d*n)/(n:ℝ)^r) atTop (𝓝 (a*(d:ℝ)^r)) := by
    have big : Tendsto (fun n : ℕ => s+d*n) atTop atTop :=
      tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hd).trans (Nat.le_add_left _ _)) tendsto_id
    have slope : Tendsto (fun n : ℕ => (s:ℝ)*(n:ℝ)⁻¹+d) atTop (𝓝 (d:ℝ)) := by
      simpa using (inv.const_mul (s:ℝ)).add_const (d:ℝ)
    apply ((limit.comp big).mul (slope.pow r)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change L m (s+d*n)/((s+d*n:ℕ):ℝ)^r * ((s:ℝ)*(n:ℝ)⁻¹+d)^r = _
    push_cast
    have pos : 0 < (s:ℝ)+d*n := by positivity
    have eqn : (s:ℝ)*(n:ℝ)⁻¹+d = ((s:ℝ)+d*n)/n := by field_simp
    rw [eqn,div_pow]
    field_simp
  have cmp (n : ℕ) : L m (d*n) ≤ L Q n ∧ L Q n ≤ L m (c+d*n) := by
    have ⟨left,right⟩ := fibreBoundaryLengthBounds m Q c d order reduction n
    have f := finite (c+d*n)
    dsimp only [L]
    exact ⟨by exact_mod_cast ENat.toNat_le_toNat left (ne_top_of_le_ne_top f right),
      by exact_mod_cast ENat.toNat_le_toNat right f⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using sample 0) (sample c)
    (fun n => div_le_div_of_nonneg_right (cmp n).1 (by positivity))
    (fun n => div_le_div_of_nonneg_right (cmp n).2 (by positivity))

open IsLocalRing in
/-- At a cofactor boundary point the radicand is in the maximal ideal.
The local quadratic algebra therefore has the same residue field. For every
power of an extended parameter ideal, its colength over the quadratic
algebra is twice the original colength, even if the base is singular. -/
theorem fibreBoundaryQuadraticLength {R : Type*} [CommRing R] [IsLocalRing R]
    (a : R) (ha : a ∈ maximalIdeal R) :
    let S := QuadraticAlgebra R a 0
    IsLocalRing S ∧ ∀ (I : Ideal R) (n : ℕ),
      Module.length S (S ⧸ (I.map (algebraMap R S))^n) = 2*Module.length R (R ⧸ I^n) := by
  intro S
  have units (z : S) : IsUnit z ↔ IsUnit z.re := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,← residue_ne_zero_iff_isUnit,
      ← residue_ne_zero_iff_isUnit,QuadraticAlgebra.norm_def]
    simp [map_mul,(residue_eq_zero_iff a).mpr ha]
  let loc : IsLocalRing S := IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun z w h =>
    ((isUnit_or_isUnit_of_isUnit_add ((units (z+w)).mp h) : IsUnit z.re ∨ IsUnit w.re)).imp
      (units z).mpr (units w).mpr
  let : IsLocalHom (algebraMap R S) := ⟨fun r h => (units (algebraMap R S r)).mp h⟩
  have resSurj : Function.Surjective (algebraMap (ResidueField R) (ResidueField S)) := by
    intro t
    obtain ⟨z,rfl⟩ := residue_surjective (R := S) t
    refine ⟨residue R z.re,?_⟩
    rw [ResidueField.algebraMap_residue]
    apply sub_eq_zero.mp
    rw [← map_sub,residue_eq_zero_iff]
    change ¬ IsUnit (algebraMap R S z.re-z)
    rw [units,QuadraticAlgebra.re_sub]
    change ¬ IsUnit (z.re-z.re)
    simp
  have residueDegree : Module.length (ResidueField R) (ResidueField S) = 1 := by
    rw [Module.length_eq_of_surjective (M := ResidueField S) resSurj]
    exact Module.length_eq_one _ _
  refine ⟨loc,fun I n => ?_⟩
  let J := I^n
  let T := J.map (algebraMap R S)
  rw [← Ideal.map_pow]
  change Module.length S (S ⧸ T) = 2*Module.length R (R ⧸ J)
  have tower := IsLocalRing.length_restrictScalars R S (S ⧸ T)
  rw [residueDegree,mul_one] at tower
  rw [← tower]
  let f := (J.mkQ.comp (QuadraticAlgebra.reₗ a 0)).prod (J.mkQ.comp (QuadraticAlgebra.imₗ a 0))
  have surv : Function.Surjective f := by
    rintro ⟨x,y⟩
    obtain ⟨s,rfl⟩ := J.mkQ_surjective x
    obtain ⟨t,rfl⟩ := J.mkQ_surjective y
    exact ⟨⟨s,t⟩,rfl⟩
  have ker : T.restrictScalars R = f.ker := by
    rw [show T.restrictScalars R = J • (⊤ : Submodule R S) from (Ideal.smul_top_eq_map J).symm]
    apply le_antisymm
    · apply Submodule.smul_le.mpr
      intro r hr z _
      change (J.mkQ (r*z.re),J.mkQ (r*z.im)) = 0
      exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right _ hr))
        (Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right _ hr))
    · intro z hz
      change (J.mkQ z.re,J.mkQ z.im) = 0 at hz
      rw [← QuadraticAlgebra.re_smul_add_im_smul z]
      exact add_mem (Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hz)) trivial)
        (Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hz)) trivial)
  let iso := (Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective surv)
  exact iso.length_eq.trans (by rw [Module.length_prod,two_mul])

open IsLocalRing in
/-- Two missing coordinates along a cofactor coordinate line
give two successive monic quadratics and a factor of four. -/
theorem fibreBoundaryTwoQuadraticLengths {R : Type*} [CommRing R] [IsLocalRing R]
    (a b : R) (ha : a ∈ maximalIdeal R) (hb : b ∈ maximalIdeal R) :
    let S := QuadraticAlgebra R a 0
    let T := QuadraticAlgebra S (algebraMap R S b) 0
    IsLocalRing T ∧ ∀ (I : Ideal R) (n : ℕ),
      Module.length T (T ⧸ ((I.map (algebraMap R S)).map (algebraMap S T))^n) =
        4*Module.length R (R ⧸ I^n) := by
  intro S T
  obtain ⟨loc,first⟩ := fibreBoundaryQuadraticLength a ha
  let : IsLocalRing S := loc
  have nonunit : algebraMap R S b ∈ maximalIdeal S := by
    change ¬ IsUnit (algebraMap R S b)
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,QuadraticAlgebra.norm_algebraMap]
    exact fun unit => hb ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp unit)
  obtain ⟨localT,second⟩ := fibreBoundaryQuadraticLength (algebraMap R S b) nonunit
  refine ⟨localT,fun I n => ?_⟩
  rw [second,first,← mul_assoc]
  norm_num

end SquareFreeQuintic
