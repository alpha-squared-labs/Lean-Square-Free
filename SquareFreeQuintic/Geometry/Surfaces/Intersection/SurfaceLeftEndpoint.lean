/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Projections.PairedLeftProjectionRank
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceRightProjectionField
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! The left endpoint on a surface and the degree of the complete left projection. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset Submodule Module
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private def cellLeftLinear (p u : ℕ) : ℝ :=
  if p=2 then 3-2*u else if p=1 then 2 else 0

private def cellLeftConstant (p u : ℕ) : ℝ :=
  if p=2 then (2-(u:ℝ))*(1-u) else if p=1 then 2*(1-(u:ℝ)) else 2

private theorem surfaceCellLeftForm (p q u v m b : ℕ) (small : p+q ≤ 2) (hm : u ≤ m) :
    2*((m-u+p).choose p:ℝ)*((b-v+q).choose q:ℝ) =
      (if p=2 then 1 else 0)*(m:ℝ)^2 +
        ((b-v+q).choose q:ℝ)*(cellLeftLinear p u*m+cellLeftConstant p u) := by
  have pLe : p≤2 := by omega
  interval_cases p
  · simp [cellLeftLinear,cellLeftConstant,mul_comm]
  · simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_sub hm,Nat.cast_one,
      cellLeftLinear,cellLeftConstant,show (1:ℕ)≠2 by decide,ite_false,ite_true]
    ring
  · obtain rfl : q=0 := by omega
    simp only [Nat.choose_zero_right,Nat.cast_one,Nat.cast_choose_two,Nat.cast_add,Nat.cast_sub hm,
      Nat.cast_ofNat,cellLeftLinear,cellLeftConstant,ite_true]
    ring

set_option maxHeartbeats 1100000 in
/-- For a surface, the leading left coefficient stabilizes at a fixed
right degree above the range where the bigraded cell formula applies.
Every family of positive Hilbert rays has this same left endpoint. -/
theorem surfaceFixedBlockHilbertCoefficient {h : ℕ} (a b : Fin h → K) (i : Fin h) (base : a i=1 ∧ b i=1)
    (gen : IntermediateField.adjoin ℂ (Set.range a ∪ Set.range b)=⊤)
    (dim : Algebra.trdeg ℂ K=2) :
    ∃ (c M : ℕ),
      (∀ n, M < n → Tendsto (fun m : ℕ => 2*(biHilbert a b m n:ℝ)/(m:ℝ)^2) atTop (𝓝 (c:ℝ))) ∧
      (∀ d : ℕ → ℕ, (∀ A B : ℕ, 0<A → 0<B →
        Tendsto (fun m : ℕ => 2*(biHilbert a b (A*m) (B*m):ℝ)/(m:ℝ)^2)
          atTop (𝓝 (mixedVolume 2 d A B))) → d 0=c) := by
  classical
  let H := biHilbert a b
  obtain ⟨M,N,p,q,u,v,cells⟩ := coneHilbertCells a b
  obtain ⟨P,deg,_,diag⟩ := diagonalHilbertPolynomial a b i base dim gen
  have counts (m n : ℕ) (hm : M < m) (hn : M < n) :
      H m n=∑ i,(m-u i+p i).choose (p i)*(n-v i+q i).choose (q i) := by
    have same := coneScaleKernelDimension a b m n
    change (finrank ℂ (coneQuotientPiece (RingHom.ker (coneScaleEval a b)) (m,n)):ℝ)=(H m n:ℝ) at same
    exact ((Nat.cast_inj (R := ℝ)).mp same).symm.trans (cells m n hm hn)
  let S (i : Fin N) := cellRay (p i) (q i) (u i) (v i) 1 1
  have values (i : Fin N) : ∀ᶠ m : ℕ in atTop, (S i).eval (m:ℚ) =
      ((m-u i+p i).choose (p i)*(m-v i+q i).choose (q i):ℕ) := by
    simpa only [one_mul] using cellRay_eventually (p i) (q i) (u i) (v i) 1 1 one_pos one_pos
  have small (i : Fin N) : p i+q i ≤ 2 := by
    have nonneg : ∀ᶠ m : ℕ in atTop, 0 ≤ (S i).eval (m:ℚ) := values i |>.mono (fun m hm => by rw [hm]; positivity)
    have major : ∀ᶠ m : ℕ in atTop, (S i).eval (m:ℚ) ≤ P.eval (m:ℚ) := by
      filter_upwards [eventually_gt_atTop M,diag,values i] with m hm hd hv
      rw [←hd,hv]
      change _ ≤ (H m m:ℚ)
      rw [counts _ _ hm hm]
      exact_mod_cast Finset.single_le_sum_of_canonicallyOrdered
        (f := fun j => (m-u j+p j).choose (p j)*(m-v j+q j).choose (q j)) (mem_univ i)
    exact (cellRay_degree _ _ _ _ 1 1 one_pos one_pos).symm.trans_le
      ((OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ nonneg major).trans_eq deg)
  let keep := univ.filter (fun i => p i=2)
  let c := keep.card
  have card : ∑ i : Fin N, (if p i=2 then (1:ℝ) else 0) = (c:ℝ) := by
    rw [←sum_filter]; simp [c,keep]
  have formula (n : ℕ) (hn : M < n) : ∀ᶠ m : ℕ in atTop,
      2*(H m n:ℝ)=(c:ℝ)*(m:ℝ)^2+
        (∑ i, ((n-v i+q i).choose (q i):ℝ)*cellLeftLinear (p i) (u i))*m+
        ∑ i, ((n-v i+q i).choose (q i):ℝ)*cellLeftConstant (p i) (u i) := by
    have large := eventually_all.mpr (fun i : Fin N => eventually_ge_atTop (u i))
    filter_upwards [eventually_gt_atTop M,large] with m hm hu
    rw [counts m n hm hn,Nat.cast_sum,mul_sum,←card,sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    have eq := surfaceCellLeftForm (p i) (q i) (u i) (v i) m n (small i) (hu i)
    linear_combination eq
  refine ⟨c,M,fun n hn => ?_,fun d rays => ?_⟩
  · apply (quadraticLimit (c:ℝ) _ _).congr'
    filter_upwards [formula n hn] with m hm
    rw [hm]
  · have secondDifference : ∀ᶠ m : ℕ in atTop,
        2*(H (3*m) m:ℝ)+2*(H m m:ℝ)-4*(H (2*m) m:ℝ)=2*(c:ℝ)*(m:ℝ)^2 := by
      have large := eventually_all.mpr (fun i : Fin N => eventually_ge_atTop (u i))
      filter_upwards [eventually_gt_atTop M,large] with m hm hu
      rw [counts (3*m) m (by omega) hm,counts m m hm hm,counts (2*m) m (by omega) hm]
      simp only [Nat.cast_sum,Nat.cast_mul,mul_sum,←sum_add_distrib,←sum_sub_distrib,←card,sum_mul]
      apply sum_congr rfl
      intro i _
      have eq₁ := surfaceCellLeftForm (p i) (q i) (u i) (v i) m m (small i) (hu i)
      have eq₂ := surfaceCellLeftForm (p i) (q i) (u i) (v i) (2*m) m (small i) (by have := hu i; omega)
      have eq₃ := surfaceCellLeftForm (p i) (q i) (u i) (v i) (3*m) m (small i) (by have := hu i; omega)
      push_cast at eq₂ eq₃
      linear_combination eq₃ + eq₁ - 2*eq₂
    have ray₁ := rays 1 1 (by decide) (by decide)
    have ray₂ := rays 2 1 (by decide) (by decide)
    have ray₃ := rays 3 1 (by decide) (by decide)
    norm_num [mixedVolume,sum_range_succ,Nat.choose] at ray₁ ray₂ ray₃
    have comb := (ray₃.add ray₁).sub (ray₂.const_mul (2:ℝ))
    have exactLimit : Tendsto (fun m : ℕ => (2*(c:ℝ)*(m:ℝ)^2)/(m:ℝ)^2) atTop
        (𝓝 (((d 0:ℝ)*9+2*d 1*3+d 2)+((d 0:ℝ)+2*d 1+d 2)-
          2*((d 0:ℝ)*4+2*d 1*2+d 2))) := by
      apply (show Tendsto _ _ (𝓝 _) from comb).congr'
      filter_upwards [secondDifference] with m hm
      change 2*(H (3*m) m:ℝ)/(m:ℝ)^2+2*(H m m:ℝ)/(m:ℝ)^2-
        2*(2*(H (2*m) m:ℝ)/(m:ℝ)^2)=_
      rw [←hm]
      ring
    have eq := tendsto_nhds_unique exactLimit (quadraticLimit (2*(c:ℝ)) 0 0 |>.congr (by intro m; ring))
    exact_mod_cast (show (d 0:ℝ)=(c:ℝ) by linarith)

/-- The fixed-right-degree coefficient in the usual normalized five-coordinate chart. -/
theorem surfaceFixedRightHilbertCoefficient (a b : Fin 5 → K) (base : a 0=1 ∧ b 0=1)
    (gen : IntermediateField.adjoin ℂ (Set.range a ∪ Set.range b)=⊤)
    (dim : Algebra.trdeg ℂ K=2) :
    ∃ (c M : ℕ),
      (∀ n, M < n → Tendsto (fun m : ℕ => 2*(biHilbert a b m n:ℝ)/(m:ℝ)^2) atTop (𝓝 (c:ℝ))) ∧
      (∀ d : ℕ → ℕ, (∀ A B : ℕ, 0<A → 0<B →
        Tendsto (fun m : ℕ => 2*(biHilbert a b (A*m) (B*m):ℝ)/(m:ℝ)^2)
          atTop (𝓝 (mixedVolume 2 d A B))) → d 0=c) :=
  surfaceFixedBlockHilbertCoefficient a b 0 base gen dim

private theorem shiftedHilbertLimit (G : ℕ → ℕ) (δ : ℝ)
    (lim : Tendsto (fun m : ℕ => 2*(G m:ℝ)/(m:ℝ)^2) atTop (𝓝 (δ:ℝ))) (e c : ℕ) :
    Tendsto (fun m : ℕ => 2*((e*G (c+m):ℕ):ℝ)/(m:ℝ)^2) atTop (𝓝 ((e:ℝ)*δ)) := by
  have shift : Tendsto (fun m : ℕ => c+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m c) tendsto_id
  have ratio : Tendsto (fun m : ℕ => ((c+m:ℕ):ℝ)/(m:ℝ)) atTop (𝓝 1) := by
    have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := (inv.const_mul (c:ℝ)).const_add (1:ℝ)
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    simp only [Function.comp_apply,Nat.cast_add]
    field_simp [Nat.cast_ne_zero.mpr hm.ne']
    ring
  have h := ((lim.comp shift).const_mul (e:ℝ)).mul (ratio.pow 2)
  simp only [one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hn : c+m≠0 := by omega
  simp only [Function.comp_apply,Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr hn,Nat.cast_ne_zero.mpr hm.ne']

/-- The pure Hilbert function of a coordinate block generating a surface
field has an integral quadratic coefficient after multiplication by two. -/
theorem surfacePureHilbertLimit {h : ℕ} (x : Fin h → K) (i : Fin h) (one : x i = 1)
    (gen : IntermediateField.adjoin ℂ (Set.range x) = ⊤) (dim : Algebra.trdeg ℂ K = 2) :
    ∃ δ : ℕ, Tendsto (fun m : ℕ => 2*(finrank ℂ ((span ℂ (Set.range x))^m : Submodule ℂ K):ℝ)/(m:ℝ)^2)
        atTop (𝓝 (δ:ℝ)) := by
  have all : IntermediateField.adjoin ℂ (Set.range x ∪ Set.range (fun _ : Fin h => (1 : K))) = ⊤ :=
    top_unique (gen ▸ IntermediateField.adjoin.mono ℂ _ _ Set.subset_union_left)
  obtain ⟨δ,M,limit,_⟩ := surfaceFixedBlockHilbertCoefficient x (fun _ => 1) i ⟨one,rfl⟩ all dim
  have ones : Set.range (fun _ : Fin h => (1 : K)) = {1} := by
    let _ : Nonempty (Fin h) := ⟨i⟩
    exact Set.range_const
  have dims (m : ℕ) : biHilbert x (fun _ => 1) m (M+1) = finrank ℂ ((span ℂ (Set.range x))^m : Submodule ℂ K) := by
    rw [biHilbert,biMonomialSpanPowers,ones,Submodule.one_eq_span.symm,one_pow,mul_one]
  exact ⟨δ,by simpa only [dims] using limit (M+1) (by omega)⟩

private theorem adjoinOverCoordinateBlock {E : Type*} [Field E] [Algebra ℂ E]
    [Algebra E K] [IsScalarTower ℂ E K] {ι κ : Type*} (a : ι → E) (b : κ → K)
    (gen : IntermediateField.adjoin ℂ (Set.range ((algebraMap E K) ∘ a) ∪ Set.range b) = ⊤) :
    IntermediateField.adjoin E (Set.range b) = ⊤ := by
  let T := IntermediateField.adjoin E (Set.range b)
  have le : IntermediateField.adjoin ℂ (Set.range ((algebraMap E K) ∘ a) ∪ Set.range b) ≤ T.restrictScalars ℂ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact T.algebraMap_mem (a i)
    · exact IntermediateField.subset_adjoin E _ (Set.mem_range_self j)
  rw [gen] at le
  exact top_unique (fun v _ => le (show v ∈ ⊤ from trivial))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- For a surface field finite over the field generated by one coordinate
block, its mixed endpoint is the pure degree of that block multiplied
by the field degree. The pure Hilbert limit is computed in the block field. -/
theorem surfaceCoordinateLeftCoefficient {E : Type*} [Field E] [Algebra ℂ E]
    [Algebra E K] [IsScalarTower ℂ E K] [FiniteDimensional E K] {h : ℕ}
    (x : Fin h → E) (b : Fin h → K) (i : Fin h) (one : x i = 1 ∧ b i = 1)
    (genX : IntermediateField.adjoin ℂ (Set.range x) = ⊤)
    (gen : IntermediateField.adjoin ℂ (Set.range ((algebraMap E K) ∘ x) ∪ Set.range b) = ⊤)
    (dim : Algebra.trdeg ℂ K = 2) {δ : ℕ}
    (pure : Tendsto (fun m : ℕ => 2*(finrank ℂ ((span ℂ (Set.range x))^m : Submodule ℂ E):ℝ)/(m:ℝ)^2)
      atTop (𝓝 (δ:ℝ))) {d : ℕ → ℕ}
    (mixed : ∀ A B : ℕ, 0<A → 0<B →
      Tendsto (fun m : ℕ => 2*(biHilbert ((algebraMap E K) ∘ x) b (A*m) (B*m):ℝ)/(m:ℝ)^2)
        atTop (𝓝 (mixedVolume 2 d A B))) :
    d 0 = finrank E K * δ := by
  let f := IsScalarTower.toAlgHom ℂ E K
  let a := (algebraMap E K) ∘ x
  have aOne : a i = 1 := by simp [a,one.1]
  obtain ⟨left,M,limits,endpoint⟩ := surfaceFixedBlockHilbertCoefficient a b i ⟨aOne,one.2⟩ gen dim
  let V := span ℂ (Set.range x)
  let U := span ℂ (Set.range b)
  let e := finrank E K
  let n := max (M+1) (e-1)
  obtain ⟨c,upper⟩ := finiteBlockHilbertUpper (U^n) ((fg_span (Set.finite_range b)).pow n) x i one.1 genX
  have image (m : ℕ) : (V^m : Submodule ℂ E).map f.toLinearMap = (span ℂ (Set.range a))^m := by
    rw [Submodule.map_pow,Submodule.map_span,←Set.range_comp]
    rfl
  have bounds (m : ℕ) : e*finrank ℂ (V^m : Submodule ℂ E) ≤ biHilbert a b m n ∧
      biHilbert a b m n ≤ e*finrank ℂ (V^(c+m) : Submodule ℂ E) := by
    let _ : Module.Finite ℂ (V^m : Submodule ℂ E) := Module.Finite.of_fg ((fg_span (Set.finite_range x)).pow m)
    have lo := finiteBlockHilbertLower b i one.2 (adjoinOverCoordinateBlock x b gen) (V^m) n
      (le_max_right (M+1) (e-1))
    have hi := upper m
    change e*finrank ℂ (V^m : Submodule ℂ E) ≤
      finrank ℂ (U^n*(V^m : Submodule ℂ E).map f.toLinearMap : Submodule ℂ K) at lo
    change finrank ℂ (U^n*(V^m : Submodule ℂ E).map f.toLinearMap : Submodule ℂ K) ≤
      e*finrank ℂ (V^(c+m) : Submodule ℂ E) at hi
    rw [mul_comm (U^n) ((V^m : Submodule ℂ E).map f.toLinearMap),image,←biMonomialSpanPowers] at lo hi
    exact ⟨lo,hi⟩
  have mid := limits n ((Nat.lt_succ_self M).trans_le (le_max_left (M+1) (e-1)))
  have lo := le_of_tendsto_of_tendsto (shiftedHilbertLimit _ δ pure e 0) mid (by
    filter_upwards with m
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    change 2*((e*finrank ℂ (V^(0+m) : Submodule ℂ E):ℕ):ℝ) ≤ 2*(biHilbert a b m n:ℝ)
    rw [Nat.zero_add]
    exact_mod_cast Nat.mul_le_mul_left 2 (bounds m).1)
  have hi := le_of_tendsto_of_tendsto mid (shiftedHilbertLimit _ δ pure e c) (by
    filter_upwards with m
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast Nat.mul_le_mul_left 2 (bounds m).2)
  rw [endpoint d mixed]
  exact_mod_cast le_antisymm hi lo

/-- The positive-ray coefficients of a normalized two-block coordinate
system generating a surface field. -/
theorem surfaceCoordinateMixedRays {h : ℕ} (a b : Fin h → K) (i : Fin h) (base : a i=1 ∧ b i=1)
    (gen : IntermediateField.adjoin ℂ (Set.range a ∪ Set.range b)=⊤) (dim : Algebra.trdeg ℂ K=2) :
    ∃ d : ℕ → ℕ, ∀ A B : ℕ, 0<A → 0<B →
      Tendsto (fun m : ℕ => 2*(biHilbert a b (A*m) (B*m):ℝ)/(m:ℝ)^2)
        atTop (𝓝 (mixedVolume 2 d A B)) := by
  obtain ⟨M,N,p,q,u,v,cells⟩ := coneHilbertCells a b
  obtain ⟨P,degree,pos,diag⟩ := diagonalHilbertPolynomial a b i base dim gen
  have counts (r s : ℕ) (hr : M<r) (hs : M<s) :
      biHilbert a b r s=∑ j,(r-u j+p j).choose (p j)*(s-v j+q j).choose (q j) := by
    have eqn := coneScaleKernelDimension a b r s
    change (finrank ℂ (coneQuotientPiece (RingHom.ker (coneScaleEval a b)) (r,s)) : ℝ)=_ at eqn
    exact ((Nat.cast_inj (R := ℝ)).mp eqn).symm.trans (cells r s hr hs)
  obtain ⟨d,ray,_⟩ := hilbertCellMixedLimits (biHilbert a b) M N 2 p q u v counts P degree pos diag
  exact ⟨d,fun A B ha hb => by simpa only [mixedVolume,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat]
    using (ray A B ha hb).1⟩

set_option maxHeartbeats 1200000 in
/-- The left Hilbert endpoint equals the degree of the complete left
image multiplied by the degree of its function field in the branch. -/
theorem surfaceLeftCompleteDegree {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) :
    ∃ δ : ℕ, projectedDegree D.a 2 δ ∧ d 0=finrank (blockField D.a) K*δ := by
  let E : IntermediateField ℂ K := blockField D.a
  let x : Fin 5 → E := adjoinedCoordinate D.a
  let tower : IsScalarTower ℂ E K := IntermediateField.isScalarTower_mid' (S := E)
  let _ : IsScalarTower ℂ E K := tower
  have et : Algebra.EssFiniteType ℂ K := IntermediateField.fg_top_iff.mp (D.generated ▸
    IntermediateField.fg_adjoin_of_finite ((Set.finite_range D.a).union (Set.finite_range D.b)))
  let _ : FiniteDimensional E K := finiteOfSameTrdeg 2 full.2.1 full.1
  have xOne : x 0=1 := Subtype.ext D.normalized.1
  obtain ⟨δ,pure⟩ := surfacePureHilbertLimit x 0 xOne (adjoinedCoordinateGenerates D.a) full.2.1
  refine ⟨δ,⟨full.2.1,?_⟩,@surfaceCoordinateLeftCoefficient K _ _ E _ _ _ tower _ _ x D.b 0 ⟨xOne,D.normalized.2⟩
    (adjoinedCoordinateGenerates D.a) D.generated full.1 δ pure d (fun A B hA hB => by
      change Tendsto (fun m : ℕ => 2*(biHilbert D.a D.b (A*m) (B*m):ℝ)/(m:ℝ)^2) atTop _
      simpa only [show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat] using mixed A B hA hB)⟩
  let V := span ℂ (Set.range x)
  let f := IsScalarTower.toAlgHom ℂ E K
  have same (m : ℕ) : finrank ℂ (V^m : Submodule ℂ E)=biHilbert D.a (fun _ => 1) m 0 := by
    rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
    have image : (V^m : Submodule ℂ E).map f.toLinearMap=(span ℂ (Set.range D.a))^m := by
      rw [Submodule.map_pow,Submodule.map_span,←Set.range_comp]
      rfl
    rw [←image]
    exact (Submodule.equivMapOfInjective f.toLinearMap f.injective _).finrank_eq
  refine pure.congr (fun m => ?_)
  change 2*(finrank ℂ (V^m : Submodule ℂ E):ℝ)/(m:ℝ)^2 = _
  rw [same]
  norm_num

end
end SquareFreeQuintic
