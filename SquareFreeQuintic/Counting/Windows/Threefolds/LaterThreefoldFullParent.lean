/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.LaterSurfaceFibreBudget
public import SquareFreeQuintic.Counting.Windows.Fourfolds.LaterFourfoldBudget
public import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut
public import SquareFreeQuintic.Counting.Windows.Sections.PairedTimeLayerSection
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree

/-! Full-projection threefold cuts on the actual later-window grid classes. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Set MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section
universe u

theorem threefoldVolumeThreeHalves (l s : ℕ) :
    pairedVolume 3 l s 1 (3/2)=45*(l:ℝ)+46*(s:ℝ) := by
  norm_num [pairedVolume]
  ring

/-- The untilted (t=3/2) rows, for any positive paired bidegree. At
total degree at least four only a linear lower bound in the total
degree and a common bound on the volume/contact ratio are needed. -/
theorem rightEndpointThreefoldThreshold (l s : ℕ) (lp : 0 < l) (sp : 0 < s) (γ : ℝ) :
    jointThreshold 3 (pairedVolume 3 l s 1 (3/2)) (laterSurfaceFibreHeight .rightEndpoint false)
      0 γ 0.125 (laterFourfoldContact 0.125 l s) < 0.092 := by
  let h := laterSurfaceFibreHeight .rightEndpoint false
  let V := pairedVolume 3 l s 1 (3/2)
  let D := laterFourfoldContact 0.125 l s
  have vp : 0 < V := by
    dsimp only [V]
    rw [threefoldVolumeThreeHalves]
    positivity
  have dp : 0 < D := laterFourfoldContact_pos _ (by norm_num) l s (by omega)
  have test (v q : ℝ) (v0 : 0 ≤ v) (q0 : 0 ≤ q) (vol : v^3 ≤ V) (ratio : q^3*D ≤ V)
      (margin : (4/3)*h < 0.092*v+0.125*q) : jointThreshold 3 V h 0 γ 0.125 D < 0.092 :=
    untiltedWindowThresholdFromPowers 3 V h γ 0.125 D 0.092 h v q (by decide) vp dp
      (by norm_num) (by norm_num) v0 q0 vol ratio le_rfl (by norm_num at margin ⊢; exact margin)
  by_cases small : l+s ≤ 3
  · have rows : (l=1 ∧ s=1) ∨ (l=2 ∧ s=1) ∨ (l=1 ∧ s=2) := by omega
    rcases rows with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply test 4.49 6.23 <;> norm_num [V,h,D,threefoldVolumeThreeHalves,laterFourfoldContact,laterSurfaceFibreHeight]
    · apply test 5.14 5.14 <;> norm_num [V,h,D,threefoldVolumeThreeHalves,laterFourfoldContact,laterSurfaceFibreHeight]
    · apply test 5.15 6.02 <;> norm_num [V,h,D,threefoldVolumeThreeHalves,laterFourfoldContact,laterSurfaceFibreHeight]
  have total : (4:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast (show 4 ≤ l+s by omega)
  have vol : 45*((l:ℝ)+s) ≤ V := by
    dsimp only [V]
    rw [threefoldVolumeThreeHalves]
    linarith only [Nat.cast_nonneg (α := ℝ) s]
  have eqD : D = 3*0.125*((l:ℝ)+s) := by
    simp [D,laterFourfoldContact,lp.ne',sp.ne',show l+s≠2 by omega,show l+s≠3 by omega]
  refine test 5.64 4.93 (by norm_num) (by norm_num) ?_ ?_ (by norm_num [h,laterSurfaceFibreHeight])
  · linarith only [vol,total]
  · rw [eqD,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) vol
    norm_num

/-- Uniformize one fixed layered row over a closed height interval.
A fixed padding of both block heights is charged in the height bound. -/
theorem threefoldLayeredWindowSectionsOn {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (bound a b l s : ℕ) (ap : 0 < a) (bp : 0 < b) (degrees : 0 < l+s)
    (h ξ w D ρ H J B : ℝ) (ξ0 : 0 ≤ ξ) (ξ1 : ξ < 1) (wp : 0 < w) (dp : 0 < D)
    (hp : 0 < H) (jp : 0 < J) (bal : 0 < B)
    (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0)
    (slope : Set ℝ) (compact : IsCompact slope) (ε : ℝ) (ep : 0 < ε)
    (height : ∀ x ∈ slope, (x+ε+((b:ℝ)/a)*(5-2*(x-ε)))/5 ≤ h)
    (orders : WindowTimeOrder l s → ℕ)
    (fit : ∀ k, Interpolates 4 (l-2*k.val) (s-k.val) (orders k) ∨
        Interpolates 3 (l-2*k.val) (s-k.val) (orders k))
    (weight : ∀ k, (k.val:ℝ)*(1-ξ)+(orders k:ℝ)*w ≤ D)
    (strict : let t := (b:ℝ)/a
      jointThreshold 3 (pairedVolume 3 l s 1 t) h ξ (filtrationMean (pairedVolume 3 l s) t) w D < ρ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ slope,
      pairedImageDegreeCut.{u} T θ 3 bound a b l s η η w ρ H J B left right I m X := by
  let t := (b:ℝ)/a
  let V := pairedVolume 3 l s 1 t
  have V0 : 0 ≤ V := by
    have t0 : 0 ≤ t := by dsimp [t]; positivity
    simp only [V,pairedVolume,show (3:ℕ)≠2 by decide,ite_false]
    positivity
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice compact
    (fun (_ : Unit) m X y => pairedImageDegreeCut.{u} T θ 3 bound a b l s y y w ρ H J B left right I m X) (by
    intro x hx
    let hi := x+ε
    let lo := x-ε
    have nb : Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
    refine ⟨(),Ioo lo hi,nb,?_⟩
    have cost : (hi+t*(5-2*lo))/5 ≤ h := height x hx
    have lt : jointThreshold 3 V ((hi+t*(5-2*lo))/5) ξ
        (filtrationMean (pairedVolume 3 l s) t) w D < ρ := by
      apply lt_of_le_of_lt _ strict
      unfold jointThreshold
      exact sub_le_sub_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right cost _) (by positivity))
          (Real.rpow_nonneg V0 _)) _
    have cut := pairedTimeLayerWindowSectionOfInterpolation.{u} T θ model 3 bound a b l s
      (Or.inr rfl) ap bp degrees hi lo ξ w D ρ H J B ξ0 ξ1 wp dp hp jp bal left right I axis orders fit weight lt
    filter_upwards [cut] with m cut
    filter_upwards [cut,eventually_ge_atTop (1:ℝ)] with X cut hX y hy
    exact pairedImageDegreeCutMono T θ 3 bound a b l s m hi lo y y w ρ ρ H J B X left right I
      hX hp.le jp.le hy.2.le hy.1.le le_rfl cut)
  filter_upwards [uniform] with m atDegree
  filter_upwards [atDegree] with X atScale η mem
  exact atScale ⟨η,mem⟩

/-- The right-end full-projection cut on every actual grid of the closed
interval, for one bidegree of the projected equation. -/
theorem rightEndpointThreefoldSections {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (bound l s : ℕ) (lp : 0 < l) (sp : 0 < s) (H J B : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < B)
    (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ laterWindowInterval .rightEndpoint,
      pairedImageDegreeCut.{u} T θ 3 bound 2 3 l s η η 0.125 0.092 H J B left right I m X := by
  have pos : 0 < l+s := by omega
  let D := laterFourfoldContact 0.125 l s
  have dp : 0 < D := laterFourfoldContact_pos _ (by norm_num) l s pos
  refine threefoldLayeredWindowSectionsOn.{u} T θ model bound 2 3 l s (by decide) (by decide) pos
    (laterSurfaceFibreHeight .rightEndpoint false) 0 0.125 D 0.092 H J B le_rfl zero_lt_one (by norm_num) dp
    hp jp bp left right I axis _ isCompact_Icc 0.0001 (by norm_num) ?_
    (fourfoldLayerDegree l s) (fun k => Or.inl (fourfoldLayerInterpolation l s k)) ?_ ?_
  · intro x hx
    have lo : (5:ℝ)/3 ≤ x := hx.1
    norm_num [laterSurfaceFibreHeight]
    linarith only [lo]
  · intro k
    simpa only [sub_zero, mul_one, mul_comm (fourfoldLayerDegree l s k:ℝ)] using
      laterFourfoldLayerWeight 0.125 (by norm_num) (by norm_num) l s k
  · simpa only [Nat.cast_ofNat,D] using
      rightEndpointThreefoldThreshold l s lp sp (filtrationMean (pairedVolume 3 l s) (3/2))

/-- The right-end uniform threshold cuts every full-projection
threefold of bounded affine degree in its original cumulative class. -/
theorem gridChartRightThreefoldFullDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ η j : ℝ, η ∈ laterWindowInterval .rightEndpoint → 0 ≤ j →
      ∀ (M : ℕ), X^(0.125:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(laterWindowExponents .rightEndpoint η j 2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k,D.θ k=T.σ k (θ:K)) → fullProjections D 3 → GridChartBranchCoordinates T G C l b D →
      gridChartStrictChild G u i C V blocks := by
  classical
  let I : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let Deg := {p : Fin (8*cap+1) × Fin (8*cap+1) // 0 < p.1.val ∧ 0 < p.2.val}
  let _ : Fintype Deg := Fintype.ofFinite _
  have sections (l b : Fin 5) (p : Deg) :=
    rightEndpointThreefoldSections.{0} T θ model (8*cap) p.val.1.val p.val.2.val p.property.1 p.property.2
      H J balance hp jp bp l b I rfl
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun l => eventually_all.mpr fun b => eventually_all.mpr (sections l b)).exists
  refine ⟨m*2+m*3,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr (fun l => eventually_all.mpr (fun b =>
    eventually_all.mpr (atDegree l b)))] with X hX atScale
  intro η j window hj M mesh left right ι d r G box i u C prime V blocks room capBound state dim spanCols
    bad good S subset primes avoids product D roots full coordinates
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,bound,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact bound.trans (by exact_mod_cast capBound)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coordinates dim affine
  have volume : mixedVolume 3 δ 1 1 ≤ ((8*cap:ℕ):ℝ) := by simpa using vol
  obtain ⟨l,s,P,lp,sp,lc,sc,eqn⟩ := pairedSectionExistsBounded D (Or.inr rfl) full I mixed volume
  let q : Deg := ⟨(⟨l,by omega⟩,⟨s,by omega⟩),lp,sp⟩
  have subproduct := (Real.rpow_le_rpow_of_exponent_le hX (laterThreefoldCutoff_le .rightEndpoint η j hj)).trans product
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim room bad good
    S subset primes avoids subproduct D coordinates
    (atScale left right q η window _ D roots full.1 full.2.1 δ mixed volume P eqn)

end
end SquareFreeQuintic
