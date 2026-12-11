/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.CentralThreefoldBudget
public import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut
public import SquareFreeQuintic.Counting.Windows.Sections.PairedTimeLayerSection
public import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldBilinearWindow
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldQuadraticWindow

/-! The full-projection threefold cuts on the original central-window classes. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Set MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section
universe u

theorem jointThreshold_le_of_height_le {r : ℕ} {V h h' ξ γ w D : ℝ} (height : h ≤ h')
    (volume : 0 ≤ V) : jointThreshold r V h ξ γ w D ≤ jointThreshold r V h' ξ γ w D := by
  unfold jointThreshold
  exact sub_le_sub_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right height _) (by positivity))
      (Real.rpow_nonneg volume _)) _

/-- Every central threefold with the designated paired bidegree has a
true section in its cumulative class. The two small birational cases use
their sharper contact, and a proper ratio field supplies a second column
group when needed. Both the section degree and scale are chosen uniformly. -/
theorem centralThreefoldSections {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (leftWindow : Bool) (bound l s : ℕ) (lp : 0 < l) (sp : 0 < s)
    (H J B : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < B)
    (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) :
    let r := centralWindowRow leftWindow
    let p := centralThreefoldRay leftWindow l s
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ laterWindowInterval r,
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ k,Z.θ k=T.σ k (θ:K)) →
      fullProjections Z 3 → ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, sectionEquation Z I P l s →
        ∃ e ≤ 1, pairedClassSampleSection T θ Z 3 (m*p.1+e) (m*p.2+e) 1 η η
          (laterWindowGridWidth r) (laterThreefoldCutoff r) H J B X left right := by
  intro r p
  let w := laterWindowGridWidth r
  let ρ := laterThreefoldCutoff r
  let t : ℝ := (p.2:ℝ)/p.1
  let ξ := centralThreefoldTilt leftWindow l s
  let c := centralThreefoldColumnGroups l s
  let D := centralThreefoldContact leftWindow l s
  let V := pairedVolume 3 l s
  have ray := centralThreefoldRay_cases leftWindow l s
  have ap : 0 < p.1 := by rcases ray with h | h <;> simp [p,h]
  have bp' : 0 < p.2 := by rcases ray with h | h <;> simp [p,h]
  have ht : (1/2:ℝ) ≤ t := by rcases ray with h | h <;> norm_num [t,p,h]
  have hV : 0 ≤ V 1 t := by
    have t0 : 0 ≤ t := by linarith only [ht]
    simp only [V,pairedVolume,show (3:ℕ)≠2 by decide,ite_false]
    positivity
  have cp : 0 < c := by unfold c centralThreefoldColumnGroups; split <;> decide
  have cMax : c-1 ≤ 1 := by unfold c centralThreefoldColumnGroups; split <;> decide
  have wp : 0 < w := by cases leftWindow <;> norm_num [r,w,centralWindowRow,laterWindowGridWidth]
  have q0 : 0 ≤ (1-4*w:ℝ) := by
    cases leftWindow <;> norm_num [r,w,centralWindowRow,laterWindowGridWidth]
  have q1 : (1-4*w:ℝ) < 1 := by linarith only [wp]
  obtain ⟨ξ0,ξ1⟩ := centralThreefoldTiltBounds leftWindow l s
  let Cut (m : ℕ) (X hi lo : ℝ) :=
    ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ k,Z.θ k=T.σ k (θ:K)) →
      fullProjections Z 3 → ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, sectionEquation Z I P l s →
        ∃ e ≤ 1, pairedClassSampleSection T θ Z 3 (m*p.1+e) (m*p.2+e) 1 hi lo w ρ H J B X left right
  have compact : IsCompact (laterWindowInterval r) := by cases leftWindow <;> exact isCompact_Icc
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice compact
    (fun (_ : Unit) m X y => Cut m X y y) (by
    intro x hx
    let hi := x+0.0001
    let lo := x-0.0001
    let height (slope : ℝ) := (hi+slope*(5-2*lo))/5
    have nb : Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
    refine ⟨(),Ioo lo hi,nb,?_⟩
    have cost (slope : ℝ) (hs : 1/2 ≤ slope) : height slope ≤ laterPairedHeight r slope :=
      laterPairedHeight_bound r hx hs
    have strict : jointThreshold 3 (V 1 t) (height t) ξ (filtrationMean V t) w D/(c:ℝ)^(1/3:ℝ) < ρ :=
      (div_le_div_of_nonneg_right (jointThreshold_le_of_height_le (cost t ht) hV) (by positivity)).trans_lt
        (centralThreefoldThreshold leftWindow l s lp sp)
    have pos : 0 < l+s := by omega
    have layer := pairedTimeLayerWindowSectionWithGroups.{u} T θ model 3 bound p.1 p.2 l s c cp
      (Or.inr rfl) ap bp' pos hi lo ξ w D ρ H J B ξ0 ξ1 wp (centralThreefoldContact_pos leftWindow l s lp sp)
      hp jp bp left right I axis (fun k => centralThreefoldSpatialOrder (l-2*k.val) (s-k.val))
      (fun _ => centralThreefoldSpatialInterpolation ..) (centralThreefoldLayerWeight leftWindow l s lp sp) strict
    have bilinear := threefoldBilinearWindowSection.{u} T θ model bound 1 1 (by decide) (by decide)
      hi lo 0 w ρ H J B le_rfl zero_lt_one wp hp jp bp left right I axis 1 (by decide)
    have quadratic := threefoldQuadraticWindowSection.{u} T θ model bound 2 3 (by decide) (by decide)
      hi lo (1-4*w) w ρ H J B q0 q1 wp hp jp bp left right I axis 1 (by decide)
    obtain ⟨bi,quad⟩ := centralThreefoldBirationalThreshold leftWindow
    have biStrict : jointThreshold 3 (pairedVolume 3 1 1 1 1) (height 1) 0
        (filtrationMean (pairedVolume 3 1 1) 1) w w < ρ :=
      (jointThreshold_le_of_height_le (cost 1 (by norm_num)) (by norm_num [pairedVolume])).trans_lt bi
    have quadStrict : jointThreshold 3 (pairedVolume 3 2 1 1 (3/2)) (height (3/2)) (1-4*w)
        (filtrationMean (pairedVolume 3 2 1) (3/2)) w (max (4*w) (1-(1-4*w))) < ρ :=
      (jointThreshold_le_of_height_le (cost (3/2) (by norm_num)) (by norm_num [pairedVolume])).trans_lt quad
    filter_upwards [layer,bilinear,quadratic] with m atLayer atBi atQuad
    filter_upwards [atLayer,atBi,atQuad,eventually_ge_atTop (1:ℝ)] with X atLayer atBi atQuad hX y hy
    intro F _ _ Z roots full d mixed volume P eqn
    have finish (e : ℕ) (le : e ≤ 1)
        (cut : pairedClassSampleSection T θ Z 3 (m*p.1+e) (m*p.2+e) 1 hi lo w ρ H J B X left right) :
        ∃ e ≤ 1, pairedClassSampleSection T θ Z 3 (m*p.1+e) (m*p.2+e) 1 y y w ρ H J B X left right :=
      ⟨e,le,pairedClassSampleSectionMono T θ Z 3 _ _ 1 hi lo y y w ρ ρ H J B X left right
        hX hp.le jp.le hy.2.le hy.1.le le_rfl cut⟩
    let _ := pairedProjectionFinite Z 3 I full.1 full.2.1
    have rankPos : 0 < Module.finrank (pairedField Z I) F := Module.finrank_pos
    by_cases top : pairedField Z I=⊤
    · by_cases shape : (l=1 ∨ l=2) ∧ s=1
      · obtain ⟨one | two,rfl⟩ := shape
        · subst l
          have eqp : p=(1,1) := by simp [p,centralThreefoldRay]
          apply finish 0 (by decide)
          simpa only [eqp,Prod.fst,Prod.snd,pairedClassSampleSection,Nat.one_mul,Nat.add_zero] using
            atBi F Z roots full d mixed volume P ⟨eqn,top⟩ (by simpa only [Nat.cast_one,div_one] using biStrict)
        · subst l
          have eqp : p=(2,3) := by simp [p,centralThreefoldRay]
          apply finish 0 (by decide)
          simpa only [eqp,Prod.fst,Prod.snd,pairedClassSampleSection,Nat.one_mul,Nat.add_zero] using
            atQuad F Z roots full d mixed volume P ⟨eqn,top⟩ (by simpa only [Nat.cast_ofNat] using quadStrict)
      · have count : c=1 := by simp [c,centralThreefoldColumnGroups,shape]
        exact finish (c-1) cMax (atLayer F Z roots full.1 full.2.1 (by simpa only [count] using Nat.succ_le_of_lt rankPos)
          d mixed volume P eqn)
    · have two : 2 ≤ Module.finrank (pairedField Z I) F := by
        have := mt IntermediateField.finrank_eq_one_iff_eq_top.mp top
        omega
      have count : c ≤ Module.finrank (pairedField Z I) F := by
        unfold c centralThreefoldColumnGroups
        split <;> omega
      exact finish (c-1) cMax (atLayer F Z roots full.1 full.2.1 count d mixed volume P eqn))
  filter_upwards [uniform] with m atDegree
  filter_upwards [atDegree] with X atScale η mem
  exact atScale ⟨η,mem⟩

/-- Full-projection threefolds in both central windows are cut in the
actual cumulative kernel by sections of a common bounded degree. -/
theorem gridChartCentralThreefoldFullDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (leftWindow : Bool) (η j : ℝ),
      η ∈ laterWindowInterval (centralWindowRow leftWindow) → 0 ≤ j →
      ∀ (M : ℕ), X^(laterWindowGridWidth (centralWindowRow leftWindow)) ≤ (M:ℝ) →
      ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(laterWindowExponents (centralWindowRow leftWindow) η j 2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k,D.θ k=T.σ k (θ:K)) → fullProjections D 3 → GridChartBranchCoordinates T G C l b D →
      gridChartStrictChild G u i C V blocks := by
  classical
  let I : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let Deg := {p : Fin (8*cap+1) × Fin (8*cap+1) // 0 < p.1.val ∧ 0 < p.2.val}
  let _ : Fintype Deg := Fintype.ofFinite _
  have sections (leftWindow : Bool) (l b : Fin 5) (p : Deg) :=
    centralThreefoldSections.{0} T θ model leftWindow (8*cap) p.val.1.val p.val.2.val
      p.property.1 p.property.2 H J balance hp jp bp l b I rfl
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun w => eventually_all.mpr fun l =>
    eventually_all.mpr fun b => eventually_all.mpr (sections w l b)).exists
  refine ⟨5*m+2,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr (fun w => eventually_all.mpr (fun l =>
    eventually_all.mpr (fun b => eventually_all.mpr (atDegree w l b))))] with X hX atScale
  intro leftWindow η j window hj M mesh left right ι d r G box i u C prime V blocks room capBound state dim spanCols
    bad good S subset primes avoids product D roots full coordinates
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,bound,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact bound.trans (by exact_mod_cast capBound)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coordinates dim affine
  have volume : mixedVolume 3 δ 1 1 ≤ ((8*cap:ℕ):ℝ) := by simpa using vol
  obtain ⟨l,s,P,lp,sp,lc,sc,eqn⟩ := pairedSectionExistsBounded D (Or.inr rfl) full I mixed volume
  let q : Deg := ⟨(⟨l,by omega⟩,⟨s,by omega⟩),lp,sp⟩
  let p := centralThreefoldRay leftWindow l s
  obtain ⟨e,small,cut⟩ := atScale leftWindow left right q η window _ D roots full δ mixed volume P eqn
  have fit : 1*(m*p.1+e)+1*(m*p.2+e) ≤ G.degree i := by
    rcases centralThreefoldRay_cases leftWindow l s with ray | ray <;> simp [p,ray] <;> omega
  have subproduct := (Real.rpow_le_rpow_of_exponent_le hX
    (laterThreefoldCutoff_le (centralWindowRow leftWindow) η j hj)).trans product
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim fit bad good
    S subset primes avoids subproduct D coordinates cut

end
end SquareFreeQuintic
