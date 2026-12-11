/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveIdealDivisors
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Norm

/-! Uniform archimedean packing in each principal ideal of a splitting field. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset NumberField
open scoped NumberField
noncomputable section

private theorem shell {r : ℝ} (one : 1≤r) (n : ℕ) (size : r≤2^n) :
    ∃ j≤n, (2:ℝ)^j≤r ∧ r<2*2^j := by
  induction n with
  | zero => refine ⟨0,le_rfl,by simpa using one,?_⟩; simp only [pow_zero,mul_one] at *; linarith
  | succ n ih =>
    by_cases h : r≤2^n
    · obtain ⟨j,le,bot,top⟩ := ih h
      exact ⟨j,by omega,bot,top⟩
    by_cases last : r=2^(n+1)
    · exact ⟨n+1,le_rfl,last.ge,by rw [last]; linarith [show (0:ℝ)<2^(n+1) by positivity]⟩
    · refine ⟨n,by omega,le_of_not_ge h,?_⟩
      simpa only [pow_succ,mul_comm] using lt_of_le_of_ne size last

private abbrev AxisBins := ↥(Icc (-8:ℤ) 8)
private abbrev Bins (n : ℕ) := Fin (n+1) × AxisBins × AxisBins

private theorem complexBins (n : ℕ) :
    let Z := {z : ℂ // 1≤‖z‖ ∧ ‖z‖≤2^n}
    ∃ tag : Z → Bins n, ∀ z w, tag z=tag w → ‖z.val-w.val‖<‖w.val‖ := by
  classical
  intro Z
  choose j le bot top using fun z : Z => shell z.property.1 n z.property.2
  let v (z : Z) := (((2:ℝ)^(j z))⁻¹) • z.val
  have pos (z : Z) : (0:ℝ)<2^(j z) := by positivity
  have sizes (z : Z) : 1≤‖v z‖ ∧ ‖v z‖<2 := by
    rw [show ‖v z‖=‖z.val‖/2^(j z) by simp [v,div_eq_inv_mul]]
    exact ⟨(le_div_iff₀ (pos z)).mpr (by simpa using bot z),(div_lt_iff₀ (pos z)).mpr (top z)⟩
  let axis (x : ℝ) (h : |x|<2) : AxisBins := ⟨⌊4*x⌋,mem_Icc.mpr ⟨Int.le_floor.mpr (by rw [abs_lt] at h; push_cast; linarith),
    Int.floor_le_iff.mpr (by rw [abs_lt] at h; push_cast; linarith)⟩⟩
  let tag (z : Z) : Bins n := (⟨j z,by have := le z; omega⟩,
    axis (v z).re ((Complex.abs_re_le_norm _).trans_lt (sizes z).2),
    axis (v z).im ((Complex.abs_im_le_norm _).trans_lt (sizes z).2))
  refine ⟨tag,?_⟩
  intro z w eqn
  have ex := Prod.mk.inj eqn
  have same : j z=j w := congrArg Fin.val ex.1
  have diff (x y : ℝ) (eqn : ⌊4*x⌋=⌊4*y⌋) : |x-y|<1/4 := by
    have u := Int.floor_le (4*x)
    have v := Int.lt_floor_add_one (4*x)
    rw [eqn] at u v
    have g := Int.floor_le (4*y)
    have h := Int.lt_floor_add_one (4*y)
    rw [abs_lt]
    constructor <;> linarith
  have re := diff _ _ (congrArg Subtype.val (Prod.mk.inj ex.2).1)
  have im := diff _ _ (congrArg Subtype.val (Prod.mk.inj ex.2).2)
  have close : ‖v z-v w‖<‖v w‖ := by
    have bound := Complex.norm_le_abs_re_add_abs_im (v z-v w)
    simp only [Complex.sub_re,Complex.sub_im] at bound
    linarith [(sizes w).1]
  simpa only [v, same, ← smul_sub, norm_smul, mul_lt_mul_iff_right₀ (norm_pos_iff.mpr (inv_ne_zero (pos w).ne'))] using close

/-- In a fixed principal ideal the number of generators of house `≤ 2^h` is
polynomial in `h`, uniformly in the field of degree `≤ D` and in the ideal.
Embedding boxes and the norm of the difference from a unit give the
separation that can also be obtained from Northcott finiteness. -/
theorem curveIdealGeneratorCount (K : Type*) [Field K] [NumberField K] (D h : ℕ) (deg : Module.finrank ℚ K≤D)
    (I : Ideal (𝓞 K)) :
    ∃ Z : Finset (𝓞 K), Z.card≤((D*h+h+1)*17^2)^D ∧
      ∀ x : 𝓞 K, x≠0 → Ideal.span {x}=I → house (x:K)≤2^h → x∈Z := by
  classical
  let S := {x : 𝓞 K | x≠0 ∧ Ideal.span {x}=I ∧ house (x:K)≤2^h}
  let t := D*h+h
  obtain ⟨bin,sep⟩ := complexBins t
  let R : ℝ := 2^(D*h)
  have rp : 0<R := by dsimp [R]; positivity
  let emb (x : ↥S) (σ : K →+* ℂ) := R • σ (x.val:K)
  have interval (x : ↥S) (σ : K →+* ℂ) : 1≤‖emb x σ‖ ∧ ‖emb x σ‖≤2^t := by
    have size := x.property.2.2
    have lower : 1≤‖Algebra.norm ℚ (x.val:K)‖ := by
      rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast,←Int.cast_abs]
      have nz := (Algebra.norm_ne_zero_iff (R := ℤ)).mpr x.property.1
      exact_mod_cast Int.one_le_abs nz
    have bound := norm_norm_le_norm_mul_house_pow (x.val:K) σ
    have hh : house (x.val:K)^(Module.finrank ℚ K-1) ≤ R := calc
      _ ≤ ((2:ℝ)^h)^D := (pow_le_pow_left₀ (house_nonneg _) size _).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
      _ = R := by simp only [R,←pow_mul,Nat.mul_comm]
    rw [show ‖emb x σ‖=R*‖σ (x.val:K)‖ by simp [emb,Real.norm_eq_abs,rp.le]]
    constructor
    · rw [mul_comm]
      exact lower.trans (bound.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
    · rw [show (2:ℝ)^t=R*2^h from pow_add ..]
      exact mul_le_mul_of_nonneg_left ((norm_embedding_le_house ..).trans size) rp.le
  let tag (x : ↥S) (σ : K →+* ℂ) := bin ⟨emb x σ,interval x σ⟩
  have inj : Function.Injective tag := by
    intro x y eqn
    obtain ⟨q,div⟩ : y.val∣x.val := Ideal.mem_span_singleton.mp (by
      rw [y.property.2.1,←x.property.2.1]
      exact Ideal.subset_span (by simp))
    by_contra distinct
    have live : q-1≠0 := by
      intro dead
      have := sub_eq_zero.mp dead
      apply distinct
      exact Subtype.ext (by simpa [this] using div)
    obtain ⟨σ,large⟩ := exists_conjugate_one_le_norm live
    have strict := sep _ _ (congrFun eqn σ)
    have strict' : ‖σ (x.val:K)-σ (y.val:K)‖<‖σ (y.val:K)‖ := by
      simpa only [emb,←smul_sub,norm_smul,mul_lt_mul_iff_right₀ (norm_pos_iff.mpr rp.ne')] using strict
    have id : σ (x.val:K)-σ (y.val:K)=σ (y.val:K)*σ ((q-1:𝓞 K):K) := by
      rw [div]; push_cast; simp only [map_mul,map_sub,map_one]; ring
    rw [id,norm_mul] at strict'
    exact (not_lt_of_ge (le_mul_of_one_le_right (norm_nonneg _) large)) strict'
  have finite : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective tag inj)
  refine ⟨finite.toFinset,?_,fun x nx gen hh => finite.mem_toFinset.mpr ⟨nx,gen,hh⟩⟩
  let := finite.fintype
  have card := Fintype.card_le_of_injective tag inj
  have c : Fintype.card AxisBins=17 := by decide
  have ecard : Fintype.card (K →+* ℂ)=Module.finrank ℚ K := NumberField.Embeddings.card K ℂ
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,c,ecard] at card
  calc
    _ = Fintype.card ↥S := by simp
    _ ≤ _ := card
    _ ≤ _ := by rw [show 17*17=17^2 by decide]; exact Nat.pow_le_pow_right (by positivity) deg

end
end SquareFreeQuintic
