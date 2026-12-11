/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.PairedFieldColumns
public import SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Submodule
open scoped Topology Pointwise
noncomputable section

/-- Multiplying a basis on the image by k independent full-coordinate
monomials gives an actual lower bound on every padded Hilbert piece on
the source. In particular this comparison allows projection base loci. -/
theorem pairedFieldHilbertLower {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (I : Fin (r+1) ↪ Fin 5) (dim : Algebra.trdeg ℂ K = r)
    (left : Algebra.trdeg ℂ (blockField D.a) = r) (k : ℕ) (degree : k ≤ Module.finrank (pairedField D I) K)
    (A B : ℕ) : k*biHilbert (D.a ∘ I) (D.b ∘ I) A B ≤ biHilbert D.a D.b (A+(k-1)) (B+(k-1)) := by
  classical
  let n := k-1
  let U := span ℂ (Set.range D.a)
  let V := span ℂ (Set.range D.b)
  let W := span ℂ (biMonomialValues (D.a ∘ I) (D.b ∘ I) A B)
  let T := span ℂ (biMonomialValues D.a D.b (A+n) (B+n))
  have finite {h : ℕ} (a b : Fin h → K) (p q : ℕ) : (span ℂ (biMonomialValues a b p q)).FG := by
    rw [biMonomialSpanPowers]
    exact ((fg_span (Set.finite_range a)).pow p).mul ((fg_span (Set.finite_range b)).pow q)
  have : Module.Finite ℂ W := Module.Finite.of_fg (finite ..)
  have : Module.Finite ℂ T := Module.Finite.of_fg (finite ..)
  let basis := Module.finBasis ℂ W
  let f (i : Fin (Module.finrank ℂ W)) := (basis i).val
  have ind : LinearIndependent ℂ f := basis.linearIndependent.map' W.subtype (ker_subtype W)
  obtain ⟨u,v,boost⟩ := pairedFieldIndependentColumns (σ := Fin (Module.finrank ℂ W)) D I dim left k degree
  have cols := boost A B f ind fun i => (basis i).property
  have inside : W ≤ U^A*V^B := by
    dsimp only [W,U,V]
    rw [biMonomialSpanPowers]
    gcongr <;> exact Set.range_comp_subset_range ..
  have product (x : Fin 5 → K) (w : Fin n → Fin 5) :
      (∏ t, x (w t)) ∈ (span ℂ (Set.range x))^n := by
    have h := coordinateProductMemPower (span ℂ (Set.range x)) univ (fun t => x (w t)) (fun _ => 1)
      (fun t _ => by simpa using (subset_span ⟨w t,rfl⟩ : x (w t) ∈ span ℂ (Set.range x)))
    simpa using h
  let g (p : Fin (Module.finrank ℂ W) × Fin k) : T :=
    ⟨f p.1*((∏ t, D.a (u p.2 t))*(∏ t, D.b (v p.2 t))),by
      have mem := mul_mem_mul (inside (basis p.1).property) (mul_mem_mul (product D.a (u p.2)) (product D.b (v p.2)))
      change _ ∈ span ℂ (biMonomialValues _ _ _ _)
      rw [biMonomialSpanPowers,pow_add,pow_add,mul_mul_mul_comm]
      exact mem⟩
  have li : LinearIndependent ℂ g := LinearIndependent.of_comp T.subtype cols
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm,biHilbert] using li.fintype_card_le_finrank

/-- On every positive ray the multiplicity times the volume is
bounded by the volume on the source branch. The degree shift
k−1 in each original block disappears in the normalized limit. -/
theorem pairedProjectionVolumeLe {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (hr : r=2 ∨ r=3) (I : Fin (r+1) ↪ Fin 5) (dim : Algebra.trdeg ℂ K = r)
    (left : Algebra.trdeg ℂ (blockField D.a) = r) {d : ℕ → ℕ} (hm : MixedDegrees D r d)
    (k : ℕ) (degree : k ≤ Module.finrank (pairedField D I) K) {l s : ℕ} {P : BiPoly (r+1)}
    (eqn : sectionEquation D I P l s) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (k:ℝ)*pairedVolume r l s p q ≤ mixedVolume r d p q := by
  let n := k-1
  have shifted (a : ℕ) : Tendsto (fun m : ℕ => ((a*m+n:ℕ):ℝ)/m) atTop (𝓝 (a:ℝ)) := by
    have inv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have lim := (inv.const_mul (n:ℝ)).const_add (a:ℝ)
    simp only [mul_zero,add_zero] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m pos
    push_cast
    field_simp [(Nat.cast_pos.mpr pos : 0 < (m:ℝ)).ne']
  apply le_of_tendsto_of_tendsto ((pairedDifferenceLimit r l s p q hr hp hq).const_mul (k:ℝ))
    (mixedDegreesMovingLimit D hm _ _ (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq) (shifted p) (shifted q))
  filter_upwards with m
  rw [Nat.mul_comm m p,Nat.mul_comm m q,← pairedHilbertFunction D r l s hr I P eqn,← mul_div_assoc,
    mul_left_comm (k:ℝ)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  gcongr
  exact_mod_cast pairedFieldHilbertLower D I dim left k degree (p*m) (q*m)

/-- In particular the original Segre degree bounds both
bidegrees of every saturated equation. This supplies the
finite menu directly from a bound on the original branch. -/
theorem pairedEquationDegreeBounds {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (hr : r=2 ∨ r=3) (I : Fin (r+1) ↪ Fin 5) (dim : Algebra.trdeg ℂ K = r)
    (left : Algebra.trdeg ℂ (blockField D.a) = r) {d : ℕ → ℕ} (hm : MixedDegrees D r d)
    {l s bound : ℕ} {P : BiPoly (r+1)} (eqn : sectionEquation D I P l s) (hb : mixedVolume r d 1 1 ≤ bound) :
    l ≤ bound ∧ s ≤ bound := by
  have : FiniteDimensional (pairedField D I) K := pairedProjectionFinite D r I dim left
  have volume := pairedProjectionVolumeLe D hr I dim left hm 1 Module.finrank_pos eqn 1 1 one_pos one_pos
  simp only [Nat.cast_one,one_mul] at volume
  have le := volume.trans hb
  rcases hr with rfl|rfl <;> norm_num [pairedVolume] at le <;> constructor
    <;> first | exact_mod_cast (show (l:ℝ) ≤ (bound:ℝ) by linarith) | exact_mod_cast (show (s:ℝ) ≤ (bound:ℝ) by linarith)

/-- The actual saturated equation is available in the finite
bidegree menu determined by the original Segre degree,
for every admissible choice of the projected coordinates. -/
theorem pairedSectionExistsBounded {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (hr : r=2 ∨ r=3) (full : fullProjections D r) (I : Fin (r+1) ↪ Fin 5)
    {d : ℕ → ℕ} (hm : MixedDegrees D r d) {bound : ℕ} (cap : mixedVolume r d 1 1 ≤ bound) :
    ∃ (l s : ℕ) (P : BiPoly (r+1)), 0 < l ∧ 0 < s ∧ l ≤ bound ∧ s ≤ bound ∧ sectionEquation D I P l s := by
  obtain ⟨_,l,s,P,hl,hs,eqn⟩ := pairedSectionExists D hr full I
  have ⟨lmax,smax⟩ := pairedEquationDegreeBounds D hr I full.1 full.2.1 hm eqn cap
  exact ⟨l,s,P,hl,hs,lmax,smax,eqn⟩

end
end SquareFreeQuintic
