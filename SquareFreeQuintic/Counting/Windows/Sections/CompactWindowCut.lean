/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.CubicWindowCut

@[expose] public section
namespace SquareFreeQuintic
open Filter Set OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section
universe u

/-- Monotonicity of the original height bounds and prime cutoff, for the
same finite sample and the same nonvanishing section on a fixed branch. -/
theorem pairedClassSampleSectionMono {K : Type} {F : Type*} [Field K] [NumberField K] [Field F] [Algebra ℂ F]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (Z : Branch F) (r a b m : ℕ)
    (hi lo hi' lo' w ρ ρ' H J B X : ℝ) (left right : Fin 5)
    (hX : 1 ≤ X) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hhi : hi' ≤ hi) (hlo : lo ≤ lo') (hp : ρ ≤ ρ')
    (cut : pairedClassSampleSection T θ Z r a b m hi lo w ρ H J B X left right) :
    pairedClassSampleSection T θ Z r a b m hi' lo' w ρ' H J B X left right := by
  intro S prime prod N base pts same good M μ n₀ α₀ β₀ mesh hx bal ax bx n α β inputs axes cell points heights
  apply cut S prime
    ((Real.rpow_le_rpow_of_exponent_le hX hp).trans prod) base pts same good M μ n₀ α₀ β₀ mesh hx bal ax bx
    n α β inputs axes cell points
  intro i τ
  obtain ⟨p,q,ca,cb⟩ := heights i τ
  exact ⟨p,q,ca.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hH),
    cb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hJ)⟩

/-- The same cut works with smaller original-coordinate heights or a
larger good-prime requirement, at every scale X ≥ 1. -/
theorem pairedImageDegreeCutMono {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (r bound a b l s m : ℕ) (hi lo hi' lo' w ρ ρ' H J B X : ℝ) (left right : Fin 5)
    (I : Fin (r+1) ↪ Fin 5) (hX : 1 ≤ X) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hhi : hi' ≤ hi) (hlo : lo ≤ lo') (hp : ρ ≤ ρ')
    (cut : pairedImageDegreeCut.{u} T θ r bound a b l s hi lo w ρ H J B left right I m X) :
    pairedImageDegreeCut.{u} T θ r bound a b l s hi' lo' w ρ' H J B left right I m X := by
  intro F _ _ Z roots dim dimA d deg bounded P eq
  exact pairedClassSampleSectionMono T θ Z r a b m hi lo hi' lo' w ρ ρ' H J B X left right
    hX hH hJ hhi hlo hp (cut F Z roots dim dimA d deg bounded P eq)

/-- A finite neighborhood cover makes both eventual quantifiers uniform.
The ray at each parameter is selected before either the degree or the scale. -/
theorem compactWindowParameterChoice {s : Set ℝ} (compact : IsCompact s) {V : Type*}
    (P : V → ℕ → ℝ → ℝ → Prop)
    (patch : ∀ x ∈ s, ∃ (v : V) (u : Set ℝ), u ∈ 𝓝 x ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y ∈ u, P v m X y) :
    ∃ ray : s → V, ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y : s, P (ray y) m X y := by
  classical
  choose v u nh eventual using patch
  obtain ⟨T,cover⟩ := compact.elim_nhds_subcover' u nh
  have pick (y : s) : ∃ x ∈ T, y.val ∈ u x.val x.property := by
    obtain ⟨x,inside,member⟩ := mem_iUnion₂.mp (cover y.property)
    exact ⟨x,inside,member⟩
  choose center inside hit using pick
  refine ⟨fun y => v (center y).val (center y).property,?_⟩
  filter_upwards [(eventually_all_finset T).mpr (fun x _ => eventual x.val x.property)] with m deg
  filter_upwards [(eventually_all_finset T).mpr deg] with X scale y
  exact scale (center y) (inside y) y.val (hit y)

private theorem choosePaddedCut (G ρ : ℝ → ℝ) (x : ℝ) (cont : Continuous G)
    (continuous : Continuous ρ) (strict : G 0 < ρ x) :
    ∃ v : ℝ, 0<v ∧ G v < ρ x-v ∧ Ioo (x-v) (x+v) ∩ {y | ρ x-v < ρ y} ∈ 𝓝 x := by
  have loc : {d | G d < ρ x-d} ∈ 𝓝 0 := by
    apply (isOpen_lt cont (continuous_const.sub continuous_id)).mem_nhds
    change G 0 < ρ x-0
    simpa only [sub_zero] using strict
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp loc
  let v := δ/2
  have vp : 0 < v := half_pos hδ
  have padded : G v < ρ x-v := ball (show v ∈ Metric.ball 0 δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos vp]; dsimp [v]; linarith)
  let U := Ioo (x-v) (x+v) ∩ {y | ρ x-v < ρ y}
  have nb : U ∈ 𝓝 x := inter_mem (Ioo_mem_nhds (by linarith) (by linarith))
    ((isOpen_lt continuous_const continuous).mem_nhds (by change ρ x-v < ρ x; linarith))
  exact ⟨v,vp,padded,nb⟩

/-- The uniformity in the real dyadic parameter, for (3,1) images. A
strict height comparison on a compact set suffices, even when the
admissible ray changes. Heights and the prime threshold are first
perturbed on both sides, then finitely many fixed cuts are applied. -/
theorem cubicWindowCompactCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound : ℕ) (hr : r=2 ∨ r=3)
    (ξ w H J B : ℝ) (hξ₀ : 0 ≤ ξ) (hξ : ξ<1) (hw : 0<w) (hH : 0<H) (hJ : 0<J) (hB : 0<B)
    (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0=0)
    (s : Set ℝ) (compact : IsCompact s) (ρ : ℝ → ℝ) (continuous : Continuous ρ)
    (R : ℕ → ℕ → Prop) (fit : ∀ x ∈ s, ∃ a b : ℕ, R a b ∧ 0<a ∧ 0<b ∧
      let t := (b:ℝ)/a
      cubicWindowThreshold r t ξ w ((x+t*(5-2*x))/5) < ρ x) :
    ∃ ray : s → {p : ℕ × ℕ // R p.1 p.2}, ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ∀ y : s, pairedImageDegreeCut.{u} T θ r bound (ray y).val.1 (ray y).val.2 3 1
        y y w (ρ y) H J B left right I m X := by
  apply compactWindowParameterChoice compact (fun (p : {q : ℕ × ℕ // R q.1 q.2}) m X y =>
    pairedImageDegreeCut.{u} T θ r bound p.val.1 p.val.2 3 1 y y w (ρ y) H J B left right I m X)
  intro x hx
  obtain ⟨a,b,ok,ha,hb,strict⟩ := fit x hx
  let t := (b:ℝ)/a
  let G := fun d : ℝ => cubicWindowThreshold r t ξ w ((x+d+t*(5-2*(x-d)))/5)
  have cont : Continuous G := by dsimp [G,cubicWindowThreshold,jointThreshold]; fun_prop
  obtain ⟨v,vp,padded,nb⟩ := choosePaddedCut G ρ x cont continuous (by simpa [G,t] using strict)
  let U := Ioo (x-v) (x+v) ∩ {y | ρ x-v < ρ y}
  refine ⟨⟨(a,b),ok⟩,U,nb,?_⟩
  have cut := cubicWindowCutAt.{u} T θ model r bound a b hr ha hb (x+v) (x-v) ξ w (ρ x-v)
    H J B hξ₀ hξ hw hH hJ hB left right I axis padded
  filter_upwards [cut] with m cut
  filter_upwards [cut,eventually_ge_atTop (1:ℝ)] with X cut hX y hy
  exact pairedImageDegreeCutMono T θ r bound a b 3 1 m (x+v) (x-v) y y w (ρ x-v) (ρ y) H J B X
    left right I hX hH.le hJ.le hy.1.2.le hy.1.1.le hy.2.le cut

/-- The low-window ray can change with η. Its degree cutoff is common
to the whole interval, and for each such degree so is the initial scale. -/
theorem cubicWindowLowUniform {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (H J B : ℝ)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) :
    let s : Set ℝ := Icc 1 1.2501
    ∃ ray : s → {p : ℕ × ℕ // (p.1=2 ∧ p.2=1) ∨ (p.1=5 ∧ p.2=3)},
      ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y : s,
        pairedImageDegreeCut.{u} T θ 3 bound (ray y).val.1 (ray y).val.2 3 1 y y 0.15605
          (lowThreefoldExponent y) H J B left right I m X := by
  intro s
  let w : ℝ := 0.15605
  apply cubicWindowCompactCut T θ model 3 bound (Or.inr rfl) (1-5*w) w H J B (by norm_num [w])
    (by norm_num [w]) (by norm_num [w]) hH hJ hB left right I axis s isCompact_Icc
    lowThreefoldExponent (by unfold lowThreefoldExponent; fun_prop) (fun a b => (a=2 ∧ b=1) ∨ (a=5 ∧ b=3))
  intro x _
  obtain ⟨half,other⟩ := cubicWindowLowBudgets x
  let line := 0.06831+0.017*max (1.245-x) 0-0.016*max (x-1.245) 0
  rcases le_total 0.06865 line with le | ge
  · refine ⟨2,1,Or.inl ⟨rfl,rfl⟩,by decide,by decide,?_⟩
    have cap : 0.06865 ≤ lowThreefoldExponent x := by
      change _ ≤ max _ (min _ line); rw [min_eq_left le]; exact le_max_right ..
    simpa only [w,Nat.cast_one,Nat.cast_ofNat] using half.trans_le cap
  · refine ⟨5,3,Or.inr ⟨rfl,rfl⟩,by decide,by decide,?_⟩
    have cap : line ≤ lowThreefoldExponent x := by
      change _ ≤ max _ (min _ line); rw [min_eq_right ge]; exact le_max_right ..
    exact other.trans_le cap

/-- The two one-sided middle-window (3,1) choices, each with uniform
degree and scale on its closed interval. Both include the point 1.33. -/
theorem cubicWindowMiddleUniform {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (upper : Bool) (H J B : ℝ)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) :
    let s : Set ℝ := if upper then Icc 1.33 1.485 else Icc 1.2501 1.33
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y : s,
      pairedImageDegreeCut.{u} T θ 3 bound (if upper then 10 else 5) (if upper then 7 else 3)
        3 1 y y 0.15605 (middleThreefoldExponent upper y) H J B left right I m X := by
  intro s
  let a : ℕ := if upper then 10 else 5
  let b : ℕ := if upper then 7 else 3
  let w : ℝ := 0.15605
  have compact : IsCompact s := by cases upper <;> exact isCompact_Icc
  have cont : Continuous (middleThreefoldExponent upper) := by
    change Continuous (fun x => middleThreefoldExponent upper x)
    cases upper <;> dsimp [middleThreefoldExponent,jointThreshold] <;> fun_prop
  have contact : max (6*w) (1-(1-5*w)+w) = 6*w := by norm_num [w]
  obtain ⟨ray,uniform⟩ := cubicWindowCompactCut.{u} T θ model 3 bound (Or.inr rfl) (1-5*w) w H J B
    (by norm_num [w]) (by norm_num [w]) (by norm_num [w]) hH hJ hB left right I axis s compact
    (middleThreefoldExponent upper) cont (fun A B => A=a ∧ B=b) (by
      intro x _
      refine ⟨a,b,⟨rfl,rfl⟩,by cases upper <;> decide,by cases upper <;> decide,?_⟩
      cases upper
      · simp only [cubicWindowThreshold,a,b,contact,middleThreefoldExponent,Bool.false_eq_true,ite_false,Nat.cast_ofNat]
        exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<0.000001)) (le_max_right ..)
      · simp only [cubicWindowThreshold,a,b,contact,middleThreefoldExponent,ite_true,Nat.cast_ofNat]
        exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<0.000001)) ((le_max_right ..).trans (le_max_left ..)))
  filter_upwards [uniform] with m good
  filter_upwards [good] with X cuts y
  simpa only [(ray y).property.1,(ray y).property.2] using cuts y

/-- The competing birational (2,1) cut on the upper side also has
a common degree cutoff and a common scale at each degree. -/
theorem quadraticWindowMiddleUniform {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (H J B : ℝ)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y ∈ Icc (1.33:ℝ) 1.485,
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ d : ℕ → ℕ, MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, birationalSection Z I P 2 1 →
        pairedClassSampleSection T θ Z 3 5 3 m y y 0.15605 (middleThreefoldExponent true y) H J B X left right := by
  let w : ℝ := 0.15605
  let ξ := 1-4*w
  let ρ := middleThreefoldExponent true
  let cut := fun (_ : Unit) (m : ℕ) (X y : ℝ) =>
    ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ d : ℕ → ℕ, MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, birationalSection Z I P 2 1 →
        pairedClassSampleSection T θ Z 3 5 3 m y y w (ρ y) H J B X left right
  have cont : Continuous ρ := by change Continuous (fun x => middleThreefoldExponent true x); dsimp [middleThreefoldExponent,jointThreshold]; fun_prop
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice (s := Icc (1.33:ℝ) 1.485) isCompact_Icc cut (by
    intro x _
    let t : ℝ := 3/5
    let G := fun v : ℝ => jointThreshold 3 (pairedVolume 3 2 1 1 t) ((x+v+t*(5-2*(x-v)))/5)
      ξ (filtrationMean (pairedVolume 3 2 1) t) w (max (4*w) (1-ξ))
    have strict : G 0 < ρ x := by
      simp only [G,ρ,ξ,sub_sub_cancel,max_self,middleThreefoldExponent,ite_true,add_zero,sub_zero]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<0.000001)) (le_max_right ..)
    obtain ⟨v,_,padded,nb⟩ := choosePaddedCut G ρ x (by dsimp [G,jointThreshold]; fun_prop) cont strict
    refine ⟨(),_,nb,?_⟩
    filter_upwards [threefoldQuadraticWindowSection.{u} T θ model bound 5 3 (by decide) (by decide)
      (x+v) (x-v) ξ w (ρ x-v) H J B (by norm_num [ξ,w]) (by norm_num [ξ,w]) (by norm_num [w]) hH hJ hB
      left right I axis 1 (by decide)] with m degree
    filter_upwards [degree,eventually_ge_atTop (1:ℝ)] with X current hX y mem F _ _ Z roots full d mixed bounded P eq
    exact pairedClassSampleSectionMono T θ Z 3 5 3 m (x+v) (x-v) y y w (ρ x-v) (ρ y) H J B X left right
      hX hH.le hJ.le mem.1.2.le mem.1.1.le mem.2.le (current F Z roots full d mixed bounded P eq padded))
  filter_upwards [uniform] with m good
  filter_upwards [good] with X actual y mem
  exact actual ⟨y,mem⟩

end
end SquareFreeQuintic
