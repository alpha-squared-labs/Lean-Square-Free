/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertSimplex
public import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Finsupp
noncomputable section
open scoped Classical

/-- The uses strict weight cutoffs at both ends of the jet map. -/
def jetExponents {σ : Type*} [Fintype σ] (w : σ → ℝ) (Z : ℝ) : Finset (σ →₀ ℕ) :=
  (OAI.QuarticPowerFree.weightedMonomials w Z).filter fun m => weight w m < Z

theorem memJetExponents {σ : Type*} [Fintype σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) {Z : ℝ} (m : σ →₀ ℕ) :
    m ∈ jetExponents w Z ↔ weight w m < Z := by
  have eqn : OAI.QuarticPowerFree.monomialWeight w m = weight w m := by
    rw [OAI.QuarticPowerFree.monomialWeight,weight_eq_sum]
    simp [nsmul_eq_mul,mul_comm]
  simp only [jetExponents,mem_filter,OAI.QuarticPowerFree.mem_weightedMonomials w hw,eqn,and_iff_right_of_imp le_of_lt]

private theorem jet_lower {σ : Type*} [Fintype σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) (Z : ℝ) :
    IsLowerSet (↑(jetExponents w Z) : Set (σ →₀ ℕ)) := by
  intro m n h hn
  apply (memJetExponents hw _).mpr
  apply lt_of_le_of_lt _ ((memJetExponents hw _).mp hn)
  rw [weight_eq_sum,weight_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (hw i).le

private theorem lowest_product_coeff {σ : Type*} {K : Type*} [Field K] (w : σ → ℝ)
    (f g : MvPolynomial σ K) (a b : ℝ) (hf : ∀ m ∈ f.support, a ≤ weight w m)
    (hg : ∀ m ∈ g.support, b ≤ weight w m) (m : σ →₀ ℕ) (hm : weight w m = a+b) :
    (f*g).coeff m = (weightedHomogeneousComponent w a f * weightedHomogeneousComponent w b g).coeff m := by
  classical
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨x,y⟩ h
  have add := mem_antidiagonal.mp h
  change x+y=m at add
  have wt : weight w x+weight w y=a+b := by rw [← map_add,add,hm]
  simp only [coeff_weightedHomogeneousComponent]
  by_cases hx : f.coeff x=0
  · simp [hx]
  by_cases hy : g.coeff y=0
  · simp [hy]
  have ax := hf x (MvPolynomial.mem_support_iff.mpr hx)
  have by' := hg y (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w x=a by linarith,show weight w y=b by linarith]

/-- Multiplication by a power series with nonzero initial weighted part
is injective from weights < Z-D to the product truncated at weight < Z. -/
theorem weightedJetKernel {σ K : Type*} [Fintype σ] [Field K] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (F : MvPowerSeries σ K) (D Z : ℝ) (lowest : ∀ m, F.coeff m ≠ 0 → D ≤ weight w m)
    (attained : ∃ m, F.coeff m ≠ 0 ∧ weight w m=D) (G : MvPolynomial σ K)
    (short : ∀ m ∈ G.support, weight w m < Z-D)
    (zero : MvPowerSeries.truncFinset K (jetExponents w Z) (F * (G : MvPowerSeries σ K)) = 0) : G=0 := by
  classical
  by_contra ng
  have ns : G.support.Nonempty := by
    obtain ⟨m,hm⟩ := MvPolynomial.ne_zero_iff.mp ng
    exact ⟨m,MvPolynomial.mem_support_iff.mpr hm⟩
  obtain ⟨j,hj,small⟩ := G.support.exists_min_image (weight w) ns
  let b := weight w j
  obtain ⟨i,hi,wi⟩ := attained
  have nonneg (m : σ →₀ ℕ) : 0 ≤ weight w m := by
    rw [weight_eq_sum]; exact sum_nonneg fun k _ => nsmul_nonneg (hw k).le _
  have dpos : 0 ≤ D := wi ▸ nonneg i
  have ib : D+b < Z := by have h := short j hj; dsimp [b]; linarith
  let S := jetExponents w Z
  let f := MvPowerSeries.truncFinset K S F
  have inf (m) (hm : m ∈ f.support) : D ≤ weight w m := by
    have nz := MvPolynomial.mem_support_iff.mp hm
    by_cases inside : m ∈ S
    · exact lowest m (by rwa [MvPowerSeries.coeff_truncFinset_of_mem F inside] at nz)
    exact (nz (MvPowerSeries.coeff_truncFinset_eq_zero F inside)).elim
  have initialF : weightedHomogeneousComponent w D f ≠ 0 := by
    apply MvPolynomial.ne_zero_iff.mpr
    refine ⟨i,?_⟩
    have inside : i ∈ S := (memJetExponents hw _).mpr (by rw [wi]; linarith [nonneg j])
    simpa [coeff_weightedHomogeneousComponent,wi,f,MvPowerSeries.coeff_truncFinset_of_mem F inside] using hi
  have initialG : weightedHomogeneousComponent w b G ≠ 0 := by
    apply MvPolynomial.ne_zero_iff.mpr
    exact ⟨j,by simpa [coeff_weightedHomogeneousComponent,b] using MvPolynomial.mem_support_iff.mp hj⟩
  obtain ⟨m,nonzero⟩ := MvPolynomial.ne_zero_iff.mp (mul_ne_zero initialF initialG)
  have wt : weight w m = D+b :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous D f).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous b G)) nonzero
  have inside := (memJetExponents hw _).mpr (wt ▸ ib)
  have truncG : MvPowerSeries.truncFinset K S (G : MvPowerSeries σ K) = G := by
    ext m
    by_cases h : m ∈ S
    · simp [MvPowerSeries.coeff_truncFinset_of_mem _ h]
    rw [MvPowerSeries.coeff_truncFinset_eq_zero _ h]
    apply Eq.symm
    by_contra nz
    exact h ((memJetExponents hw _).mpr (by linarith [short m (MvPolynomial.mem_support_iff.mpr nz)]))
  have val := MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul (jet_lower hw Z) F (G : MvPowerSeries σ K) inside
  rw [truncG,← MvPowerSeries.coeff_truncFinset_of_mem _ inside,zero] at val
  exact nonzero ((lowest_product_coeff w f G D b inf small m wt).symm.trans (by simpa using val))

/-- Rows index the monomials multiplied by the relation and columns the
retained output coefficients. A square minor gives a left inverse for
multiplication in the column-vector convention. -/
def weightedJetMatrix {σ K : Type*} [Fintype σ] [Field K] (w : σ → ℝ) (D Z : ℝ) (F : MvPowerSeries σ K) :
    Matrix (jetExponents w (Z-D)) (jetExponents w Z) K :=
  Matrix.of fun a b => MvPowerSeries.coeff b.val (F * MvPowerSeries.monomial a.val 1)

private def jetProduct {σ K : Type*} [Field K] (F : MvPowerSeries σ K) :
    MvPolynomial σ K →ₗ[K] MvPowerSeries σ K where
  toFun G := F * (G : MvPowerSeries σ K)
  map_add' _ _ := by rw [MvPolynomial.coe_add,mul_add]
  map_smul' _ _ := by rw [MvPolynomial.coe_smul,mul_smul_comm]; rfl

/-- At the given relation a single set of output coefficients gives a
nonsingular maximal minor of the strict truncated multiplication matrix. -/
theorem weightedJetMinor {σ K : Type*} [Fintype σ] [Field K] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (F : MvPowerSeries σ K) (D Z : ℝ) (lowest : ∀ m, F.coeff m ≠ 0 → D ≤ weight w m)
    (attained : ∃ m, F.coeff m ≠ 0 ∧ weight w m=D) :
    ∃ pick : ↥(jetExponents w (Z-D)) ↪ ↥(jetExponents w Z), ((weightedJetMatrix w D Z F).submatrix id pick).det ≠ 0 := by
  classical
  apply Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
  apply Fintype.linearIndependent_iff.mpr
  intro v zero j
  let S := jetExponents w (Z-D)
  let G := ∑ a : S, v a • (monomial a.val 1 : MvPolynomial σ K)
  have cG (m) : G.coeff m = if h : m ∈ S then v ⟨m,h⟩ else 0 := by
    simp only [G,coeff_sum,AddMonoidAlgebra.coeff_smul]
    by_cases h : m ∈ S
    · rw [dite_eq_left h,Finset.sum_eq_single (⟨m,h⟩ : ↥S)]
      · simp
      · intro b _ ne
        simp [show b.val ≠ m from fun eqn => ne (Subtype.ext eqn)]
      · simp
    · rw [dite_eq_right h]
      exact sum_eq_zero fun a _ => by simp [show a.val ≠ m from fun eqn => h (eqn ▸ a.property)]
  have prodzero : MvPowerSeries.truncFinset K (jetExponents w Z) (F * (G : MvPowerSeries σ K)) = 0 := by
    ext m
    by_cases hm : m ∈ jetExponents w Z
    · rw [MvPowerSeries.coeff_truncFinset_of_mem _ hm]
      change (MvPowerSeries.coeff m) (jetProduct F G) = 0
      have eqn := congrFun zero (⟨m,hm⟩ : ↥(jetExponents w Z))
      simp only [G,map_sum,map_smul]
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,weightedJetMatrix,Matrix.row,Matrix.of_apply,
        jetProduct,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.coe_monomial] using eqn
    · simp [MvPowerSeries.coeff_truncFinset_eq_zero _ hm]
  have van := weightedJetKernel w hw F D Z lowest attained G (fun m hm => by
    by_contra h
    have outside : m ∉ S := fun inside => h ((memJetExponents hw _).mp inside)
    exact MvPolynomial.mem_support_iff.mp hm (by simp [cG,outside])) prodzero
  have := cG j.val
  simpa [van,j.property] using this.symm

private theorem local_minor_inverse {X J : Type*} [TopologicalSpace X] [Fintype J] [DecidableEq J]
    (M : X → Matrix J J ℂ) (x₀ : X) (cm : ContinuousAt M x₀) (nz : (M x₀).det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in nhds x₀, (M x).det ≠ 0 ∧ M x*(M x)⁻¹ = 1 ∧ ∀ a b, ‖(M x)⁻¹ a b‖ ≤ C := by
  have cd : ContinuousAt (fun x => (M x).det) x₀ := (continuous_id (X := Matrix J J ℂ)).matrix_det.continuousAt.comp cm
  have ci : ContinuousAt (fun x => (M x)⁻¹) x₀ := (continuousAt_matrix_inv (M x₀) (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ nz)).comp cm
  let C := 1 + ∑ a, ∑ b, ‖(M x₀)⁻¹ a b‖
  have nonneg (a) : 0 ≤ ∑ b, ‖(M x₀)⁻¹ a b‖ := sum_nonneg fun b _ => norm_nonneg _
  refine ⟨C,add_pos_of_pos_of_nonneg one_pos (sum_nonneg (fun a _ => nonneg a)),?_⟩
  have close (a b) : ∀ᶠ x in nhds x₀, ‖(M x)⁻¹ a b‖ ≤ C := by
    have v := (continuousAt_pi.mp (continuousAt_pi.mp ci a) b).norm
    have le := (single_le_sum (fun b _ => norm_nonneg ((M x₀)⁻¹ a b)) (mem_univ b)).trans
      (single_le_sum (fun a _ => nonneg a) (mem_univ a))
    exact (v.tendsto.eventually_lt_const (show ‖(M x₀)⁻¹ a b‖ < C by dsimp [C]; linarith)).mono fun _ h => h.le
  filter_upwards [cd.tendsto.eventually_ne nz,Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (close a))]
    with x h bound
  exact ⟨h,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),bound⟩

/-- A nonzero limiting relation selects one minor for an entire
neighborhood. The inverse of this fixed square minor has uniformly bounded
entries there, even when the lowest nonzero weight changes nearby. -/
theorem weightedJetLocalInverse {σ X : Type*} [Fintype σ] [TopologicalSpace X]
    (w : σ → ℝ) (hw : ∀ i, 0 < w i) (F : X → MvPowerSeries σ ℂ) (x₀ : X)
    (cont : ∀ m, ContinuousAt (fun x => (F x).coeff m) x₀) (D Z : ℝ)
    (lowest : ∀ m, (F x₀).coeff m ≠ 0 → D ≤ weight w m)
    (attained : ∃ m, (F x₀).coeff m ≠ 0 ∧ weight w m=D) :
    ∃ (pick : ↥(jetExponents w (Z-D)) ↪ ↥(jetExponents w Z)) (C : ℝ), 0 < C ∧
      ∀ᶠ x in nhds x₀, let M := (weightedJetMatrix w D Z (F x)).submatrix id pick
        M.det ≠ 0 ∧ M*M⁻¹ = 1 ∧ ∀ a b, ‖M⁻¹ a b‖ ≤ C := by
  classical
  obtain ⟨pick,nz⟩ := weightedJetMinor w hw (F x₀) D Z lowest attained
  let M := fun x => (weightedJetMatrix w D Z (F x)).submatrix id pick
  have cm : ContinuousAt M x₀ := by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro b
    change ContinuousAt (fun x => MvPowerSeries.coeff (pick b).val ((F x)*MvPowerSeries.monomial a.val 1)) x₀
    simp only [MvPowerSeries.coeff_mul_monomial,mul_one]
    split_ifs
    · exact cont _
    · exact continuousAt_const
  obtain ⟨C,pos,near⟩ := local_minor_inverse M x₀ cm nz
  exact ⟨pick,C,pos,near⟩

/-- On a compact family the limiting member may prescribe both its own
lowest weight and its own finite list of cutoffs. One family member supplies
all of a nearby point's cutoffs, with a common inverse bound. -/
theorem weightedJetCompactCover {σ X : Type*} [Fintype σ] [TopologicalSpace X] (S : Set X) (compact : IsCompact S)
    (w : σ → ℝ) (hw : ∀ i, 0 < w i) (F : X → MvPowerSeries σ ℂ)
    (D : S → ℝ) (n : S → ℕ) (Z : (a : S) → Fin (n a) → ℝ)
    (cont : ∀ a : S, ∀ m, ContinuousAt (fun x => (F x).coeff m) a.val)
    (lowest : ∀ a : S, ∀ m, (F a.val).coeff m ≠ 0 → D a ≤ weight w m)
    (attained : ∀ a : S, ∃ m, (F a.val).coeff m ≠ 0 ∧ weight w m = D a) :
    ∃ (pick : (a : S) → (j : Fin (n a)) → ↥(jetExponents w (Z a j-D a)) ↪ ↥(jetExponents w (Z a j)))
      (t : Finset S) (C : ℝ), 0 < C ∧ ∀ x ∈ S, ∃ a ∈ t, ∀ j : Fin (n a),
      let M := (weightedJetMatrix w (D a) (Z a j) (F x)).submatrix id (pick a j)
      M.det ≠ 0 ∧ M*M⁻¹ = 1 ∧ ∀ k l, ‖M⁻¹ k l‖ ≤ C := by
  classical
  choose pick K pos near using fun (a : S) (j : Fin (n a)) =>
    weightedJetLocalInverse w hw F a.val (cont a) (D a) (Z a j) (lowest a) (attained a)
  let M (a : S) (j : Fin (n a)) (x : X) := (weightedJetMatrix w (D a) (Z a j) (F x)).submatrix id (pick a j)
  let U (a : S) : Set X := {x | ∀ j : Fin (n a), (M a j x).det ≠ 0 ∧ (M a j x)*(M a j x)⁻¹ = 1 ∧
    ∀ k l, ‖(M a j x)⁻¹ k l‖ ≤ K a j}
  obtain ⟨t,covers⟩ := compact.elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩)
    (fun x hx => Filter.eventually_all.mpr (near ⟨x,hx⟩))
  let C := 1+∑ a ∈ t, ∑ j, K a j
  have nn (a : S) : 0 ≤ ∑ j, K a j := sum_nonneg fun j _ => (pos a j).le
  refine ⟨pick,t,C,add_pos_of_pos_of_nonneg one_pos (sum_nonneg (fun a _ => nn a)),?_⟩
  intro x hx
  obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (covers hx)
  refine ⟨a,ha,?_⟩
  intro j
  obtain ⟨nz,inv,bound⟩ := hx j
  have le := (single_le_sum (fun j _ => (pos a j).le) (mem_univ j)).trans (single_le_sum (fun a _ => nn a) ha)
  exact ⟨nz,inv,fun k l => (bound k l).trans (show K a j ≤ C by dsimp [C]; linarith)⟩

end
end SquareFreeQuintic
