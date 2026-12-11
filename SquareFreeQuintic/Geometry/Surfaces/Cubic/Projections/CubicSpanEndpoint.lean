/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanProjectionField
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceBirationalProducts
import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertCoordinates
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import Mathlib.Tactic

/-! Identifying the complete intersection H² with the actual left-image
degree when the projection of the branch is birational. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Submodule
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem comparePowers (D : Branch K) (gen : blockField D.a=⊤) :
    ∃ c : ℕ,∀ m n,biHilbert D.a (fun _ => 1) m 0≤biHilbert D.a D.b m n ∧
      biHilbert D.a D.b m n≤biHilbert D.a (fun _ => 1) (m+c*n) 0 := by
  classical
  let U := span ℂ (Set.range D.a)
  let S := span ℂ (Set.range D.b)
  have a1 : (1:K)∈U := D.normalized.1 ▸ subset_span (Set.mem_range_self 0)
  have b1 : 1≤S := Submodule.one_le.mpr (D.normalized.2 ▸ subset_span (Set.mem_range_self 0))
  obtain ⟨c,t,tn,_,clear⟩ := homogeneousCommonDenominator U (Set.range D.a) gen
    (by rintro _ ⟨i,rfl⟩; exact ⟨1,1,one_ne_zero,by simpa using a1,by simpa using (subset_span (Set.mem_range_self i) : D.a i∈U)⟩)
    (univ.image D.b)
  let v (i) := t*D.b i
  have cleared : span ℂ (Set.range v)≤U^c := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact clear _ (mem_image_of_mem _ (mem_univ i)))
  have uf : U.FG := Submodule.fg_span (Set.finite_range D.a)
  have sf : S.FG := Submodule.fg_span (Set.finite_range D.b)
  refine ⟨c,fun m n => ?_⟩
  let _ : Module.Finite ℂ (U^m*S^n : Submodule ℂ K) := Module.Finite.of_fg ((uf.pow m).mul (sf.pow n))
  let _ : Module.Finite ℂ (U^(m+c*n) : Submodule ℂ K) := Module.Finite.of_fg (uf.pow _ )
  have same := biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id D.a v D.a D.b
    1 t one_ne_zero tn (fun _ => (one_mul _).symm) (fun _ => rfl) m n
  constructor
  · rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,pow_zero,mul_one]
    have le : 1≤S^n := one_le_pow_of_one_le' b1 n
    change Module.finrank ℂ (U^m : Submodule ℂ K)≤Module.finrank ℂ (U^m*S^n : Submodule ℂ K)
    exact Submodule.finrank_mono (show U^m≤U^m*S^n from by simpa [mul_comm] using mul_le_mul_left le (U^m))
  · rw [←same]
    rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,pow_zero,mul_one]
    change Module.finrank ℂ (U^m*(span ℂ (Set.range v))^n : Submodule ℂ K)≤Module.finrank ℂ (U^(m+c*n) : Submodule ℂ K)
    apply Submodule.finrank_mono
    rw [pow_add,pow_mul]
    exact mul_le_mul_right (pow_le_pow_left' cleared n) _

private theorem quadraticLimit (a b c : ℝ) :
    Tendsto (fun n : ℕ => (a*(n:ℝ)^2+b*n+c)/(n:ℝ)^2) atTop (𝓝 a) := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply (show Tendsto _ _ (𝓝 a) from by simpa using (tendsto_const_nhds (x := a) |>.add (inv.const_mul b) |>.add ((inv.pow 2).const_mul c))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nz : (n:ℝ)≠0 := by positivity
  field_simp

/-- For a birational left projection of a surface, the degree obtained from its
single-block Hilbert function is the left endpoint of the complete mixed degrees. -/
theorem cubicSpanBirationalDegree (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (gen : blockField D.a=⊤) : projectedDegree D.a 2 (d 0) := by
  obtain ⟨c,compare⟩ := comparePowers D gen
  let H (n : ℕ) := biHilbert D.a (fun _ => 1) n 0
  have all : IntermediateField.adjoin ℂ (Set.range D.a ∪ Set.range (fun _ : Fin 5 => (1:K)))=⊤ :=
    top_unique (gen ▸ (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left : blockField D.a≤_))
  obtain ⟨P,deg,_,values⟩ := diagonalHilbertPolynomial D.a (fun _ => 1) 0 ⟨D.normalized.1,rfl⟩ full.1 all
  let a : ℝ := P.coeff 2
  let b : ℝ := P.coeff 1
  let u : ℝ := P.coeff 0
  have formula : ∀ᶠ n : ℕ in atTop,(H n:ℝ)=a*(n:ℝ)^2+b*n+u := by
    filter_upwards [values] with n hv
    have id : span ℂ (Set.range (fun _ : Fin 5 => (1:K)))=1 := by rw [Set.range_const,Submodule.one_eq_span]
    have same : biHilbert D.a (fun _ => 1) n n=H n := by
      dsimp only [H]
      rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,id,one_pow,one_pow]
    rw [same,P.eval_eq_sum_range' (n := 3) (by omega)] at hv
    simp [sum_range_succ] at hv
    have realEq := congrArg (fun z : ℚ => (z:ℝ)) hv
    dsimp [a,b,u]; push_cast at realEq; linarith
  have ray (A : ℕ) (pos : 0<A) : Tendsto (fun k : ℕ => 2*(H (A*k):ℝ)/(k:ℝ)^2) atTop (𝓝 (2*a*(A:ℝ)^2)) := by
    apply (quadraticLimit (2*a*(A:ℝ)^2) (2*b*A) (2*u)).congr'
    obtain ⟨N,later⟩ := eventually_atTop.mp formula
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [later _ (hk.trans (Nat.le_mul_of_pos_left _ pos)),Nat.cast_mul]; ring
  have cmp (A : ℕ) (pos : 0<A) :
      2*a*(A:ℝ)^2≤(d 0:ℝ)*A^2+2*d 1*A+d 2 ∧
      (d 0:ℝ)*A^2+2*d 1*A+d 2≤2*a*((A:ℝ)+c)^2 := by
    have m := mixed A 1 pos one_pos
    norm_num [mixedVolume,sum_range_succ,Nat.choose,Nat.factorial] at m
    have lo := le_of_tendsto_of_tendsto (ray A pos) m (by
      filter_upwards with k
      exact div_le_div_of_nonneg_right (by have := (compare (A*k) k).1; dsimp [H]; gcongr) (sq_nonneg _))
    have hi := le_of_tendsto_of_tendsto m (ray (A+c) (by omega)) (by
      filter_upwards with k
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [Nat.add_mul]
      have := (compare (A*k) k).2
      dsimp [H]; gcongr)
    push_cast at hi
    constructor <;> linarith
  have bounds : 2*a≤(d 0:ℝ) ∧ (d 0:ℝ)≤2*a := by
    have le : ∀ᶠ n : ℕ in atTop,2*a*(n:ℝ)^2+0*n+0≤(d 0:ℝ)*n^2+2*d 1*n+d 2 ∧
        (d 0:ℝ)*n^2+2*d 1*n+d 2≤2*a*(n:ℝ)^2+(4*a*c)*n+2*a*c^2 := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      obtain ⟨lo,hi⟩ := cmp n hn
      constructor <;> linarith
    exact ⟨le_of_tendsto_of_tendsto (quadraticLimit _ _ _) (quadraticLimit _ _ _)
      (le.mono fun n h => div_le_div_of_nonneg_right h.1 (sq_nonneg (n:ℝ))),
      le_of_tendsto_of_tendsto (quadraticLimit _ _ _) (quadraticLimit _ _ _)
      (le.mono fun n h => div_le_div_of_nonneg_right h.2 (sq_nonneg (n:ℝ)))⟩
  exact ⟨full.2.1,by simpa [Nat.factorial,←le_antisymm bounds.1 bounds.2,H] using ray 1 one_pos⟩

end
end SquareFreeQuintic
