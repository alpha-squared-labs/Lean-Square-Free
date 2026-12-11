/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.LaterTwofoldBudget
public import SquareFreeQuintic.Counting.Windows.Threefolds.CentralThreefoldWindow
public import SquareFreeQuintic.Counting.Windows.Curves.CurveShortLatticeParent
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceHorizontalDegree
public import SquareFreeQuintic.Counting.Windows.Surfaces.SurfaceBilinearWindow

/-! Full projection in dimension two on the original later grid classes. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Set MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section
universe u

/-- The local analytic comparison gives one degree and initial scale
over the full dyadic interval for each pair of equation degrees. -/
theorem laterTwofoldSections {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (row : LaterWindowRow) (bound l s : ℕ) (lp : 0 < l) (sp : 0 < s)
    (H J B : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < B)
    (left right : Fin 5) (I : Fin 3 ↪ Fin 5) (axis : I 0=0) :
    let p := laterTwofoldRay row l s
    let c := laterTwofoldGroups row l s
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ laterWindowInterval row,
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ k,Z.θ k=T.σ k (θ:K)) →
      fullProjections Z 2 → c ≤ Module.finrank (pairedField Z I) F →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 2 d → mixedVolume 2 d 1 1 ≤ bound →
      ∀ P : BiPoly 3, sectionEquation Z I P l s →
        pairedClassSampleSection T θ Z 2 (m*p.1+(c-1)) (m*p.2+(c-1)) 1 η η
          (laterWindowGridWidth row) (laterTwofoldCutoff row) H J B X left right := by
  intro p c
  let w := laterWindowGridWidth row
  let ρ := laterTwofoldCutoff row
  let t : ℝ := (p.2:ℝ)/p.1
  let ξ := laterTwofoldTilt row l s
  let D := laterTwofoldContact row l s
  let V := pairedVolume 2 l s
  obtain ⟨ap,bp',_,ht⟩ := laterTwofoldRayBounds row l s
  have hV : 0 ≤ V 1 t := by
    have t0 : 0 ≤ t := by linarith only [ht]
    simp only [V,pairedVolume,ite_true]
    positivity
  have cp : 0 < c := by unfold c laterTwofoldGroups; split <;> decide
  have wp : 0 < w := by cases row <;> norm_num [w,laterWindowGridWidth]
  obtain ⟨ξ0,ξ1⟩ := laterTwofoldTiltBounds row l s
  let Cut (m : ℕ) (X hi lo : ℝ) :=
    ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ k,Z.θ k=T.σ k (θ:K)) →
      fullProjections Z 2 → c ≤ Module.finrank (pairedField Z I) F →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 2 d → mixedVolume 2 d 1 1 ≤ bound →
      ∀ P : BiPoly 3, sectionEquation Z I P l s →
        pairedClassSampleSection T θ Z 2 (m*p.1+(c-1)) (m*p.2+(c-1)) 1 hi lo w ρ H J B X left right
  have compact : IsCompact (laterWindowInterval row) := by cases row <;> exact isCompact_Icc
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice compact
    (fun (_ : Unit) m X y => Cut m X y y) (by
    intro x hx
    let hi := x+0.0001
    let lo := x-0.0001
    have nb : Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
    refine ⟨(),Ioo lo hi,nb,?_⟩
    have cost : (hi+t*(5-2*lo))/5 ≤ laterPairedHeight row t := laterPairedHeight_bound row hx ht
    have strict : jointThreshold 2 (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w D/(c:ℝ)^(1/2:ℝ) < ρ :=
      (div_le_div_of_nonneg_right (jointThreshold_le_of_height_le cost hV) (by positivity)).trans_lt
        (laterTwofoldThreshold row l s lp sp)
    have pos : 0 < l+s := by omega
    have layer := pairedTimeLayerWindowSectionWithGroups.{u} T θ model 2 bound p.1 p.2 l s c cp
      (Or.inl rfl) ap bp' pos hi lo ξ w D ρ H J B ξ0 ξ1 wp (laterTwofoldContact_pos row l s lp sp)
      hp jp bp left right I axis (laterTwofoldSpatialOrder row l s)
      (laterTwofoldLayerInterpolation row l s) (laterTwofoldLayerWeight row l s lp sp) strict
    filter_upwards [layer] with m layer
    filter_upwards [layer,eventually_ge_atTop (1:ℝ)] with X layer hX y hy
    intro F _ _ Z roots full rank d mixed volume P eqn
    exact pairedClassSampleSectionMono T θ Z 2 _ _ 1 hi lo y y w ρ ρ H J B X left right
      hX hp.le jp.le hy.2.le hy.1.le le_rfl (layer F Z roots full.1 full.2.1 rank d mixed volume P eqn))
  filter_upwards [uniform] with m atDegree
  filter_upwards [atDegree] with X atScale η mem
  exact atScale ⟨η,mem⟩

/-- Horizontal degree at least 41 leaves a strict margin in the
twofold cumulative budget, including all layers of both central grids. -/
theorem laterTwofoldHorizontalBudget (row : LaterWindowRow) (η j : ℝ) (hj : 0 ≤ j) :
    (1-3*(4*laterWindowGridWidth row)/5+0.00003+3*j)/(41:ℝ)^(1/2:ℝ)+0.000001 ≤
      laterWindowExponents row η j 1 := by
  have root : (6.403:ℝ) ≤ (41:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  let height := 1-3*(4*laterWindowGridWidth row)/5+0.00003+3*j
  have nonneg : 0 ≤ height := by cases row <;> norm_num [height,laterWindowGridWidth] <;> linarith only [hj]
  have bound := div_le_div_of_nonneg_left nonneg (by norm_num : (0:ℝ)<6.403) root
  apply (add_le_add bound (le_refl (0.000001:ℝ))).trans
  apply le_trans _ (show laterTwofoldCutoff row+j/2 ≤ laterWindowExponents row η j 1 by
    cases row
    · exact le_rfl
    · exact add_le_add (le_max_left ..) le_rfl
    · exact add_le_add (le_max_left ..) le_rfl)
  cases row <;> norm_num [height,laterWindowGridWidth,laterTwofoldCutoff] <;> linarith only [hj]

set_option maxHeartbeats 2000000 in
/-- All full-projection surfaces cut their actual cumulative class.
When the horizontal degree is less than 41 in a central window, there
is a retained triple for which any (2,1) equation is nonbirational. -/
theorem gridChartLaterTwofoldFullDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (row : LaterWindowRow) (η : ℝ),
      η ∈ laterWindowInterval row → ∀ (M : ℕ), X^(laterWindowGridWidth row) ≤ (M:ℝ) →
      ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=2 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      let j := (gridLayerIndex M X (4*laterWindowGridWidth row) 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001
      X^(laterWindowExponents row η j 1) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k,D.θ k=T.σ k (θ:K)) → fullProjections D 2 → GridChartBranchCoordinates T G C l b D →
      gridChartStrictChild G u i C V blocks := by
  classical
  let Idx := {I : Fin 3 ↪ Fin 5 // I 0=0}
  let Deg := {p : Fin (4*cap+1) × Fin (4*cap+1) // 0 < p.1.val ∧ 0 < p.2.val}
  let _ : Fintype Deg := Fintype.ofFinite _
  have sections (row : LaterWindowRow) (l b : Fin 5) (I : Idx) (p : Deg) :=
    laterTwofoldSections.{0} T θ model row (4*cap) p.val.1.val p.val.2.val
      p.property.1 p.property.2 H J balance hp jp bp l b I.val I.property
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun row => eventually_all.mpr fun l =>
    eventually_all.mpr fun b => eventually_all.mpr fun I => eventually_all.mpr (sections row l b I)).exists
  choose horizontalDegree horizontalCut using fun row : LaterWindowRow =>
    gridChartShortLatticeHalfRayDrop T θ μ (4*cap) 2 (by decide) H J balance (2*0.000001)
      hp bp (by norm_num) (4*laterWindowGridWidth row)
      (by cases row <;> norm_num [laterWindowGridWidth]) (by cases row <;> norm_num [laterWindowGridWidth]) 41 (by decide)
  let horizontalCap := (univ : Finset LaterWindowRow).sup horizontalDegree
  refine ⟨max (21*m+2) horizontalCap,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr horizontalCut,
    eventually_all.mpr (fun row => eventually_all.mpr (fun l => eventually_all.mpr
      (fun b => eventually_all.mpr (fun I => eventually_all.mpr (atDegree row l b I)))))] with X hX horizontal cut
  intro row η window M mesh left right ι d r G box i u C prime V blocks room capBound state dim spanCols
    bad good S subset primes avoids j product D roots full coordinates
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,bound,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact bound.trans (by exact_mod_cast capBound)
  obtain ⟨δ,mixed,volume⟩ := gridChartBranchMixedDegrees C D coordinates dim affine
  have volume : mixedVolume 2 δ 1 1 ≤ ((4*cap:ℕ):ℝ) := by simpa using volume
  have hj : 0≤j := by dsimp [j]; positivity
  by_cases horizontalEnough : (41:ℝ) ≤ mixedVolume 2 δ 2 1
  · have mpos : 0 < M := by
      exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _).trans_le mesh
    have room' : horizontalDegree row ≤ G.degree i :=
      (Finset.le_sup (f := horizontalDegree) (mem_univ row)).trans ((le_max_right ..).trans room)
    have subproduct := (Real.rpow_le_rpow_of_exponent_le hX (laterTwofoldHorizontalBudget row η j hj)).trans product
    exact horizontal row η M mpos left right G box u i C V blocks state dim room' spanCols bad good S subset primes
      avoids (by
        simpa only [Nat.cast_ofNat, j, show (2:ℝ)*0.000001/2=0.000001 by norm_num] using subproduct)
      D coordinates δ mixed volume horizontalEnough
  have noBilinear (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) : ¬ birationalSection D I P 1 1 := by
    intro bir
    obtain ⟨h₀,h₁,h₂,_⟩ := bilinearSurface D δ full mixed I P bir
    apply horizontalEnough
    norm_num [mixedVolume,sum_range_succ,Nat.choose,h₀,h₁,h₂]
  have choice : ∃ I : Fin 3 ↪ Fin 5, row=.rightEndpoint ∨ ¬ ∃ P, birationalSection D I P 2 1 := by
    by_contra no
    have both (I : Fin 3 ↪ Fin 5) : ∃ P, birationalSection D I P 2 1 := by
      by_contra none
      exact no ⟨I,Or.inr none⟩
    have bound := surfaceHorizontalDegreeBoundOfBirationalTwoOne D δ full mixed both
    apply horizontalEnough
    norm_num [mixedVolume,sum_range_succ,Nat.choose]
    have realBound : (41:ℝ) ≤ 4*(δ 0:ℝ)+4*(δ 1:ℝ)+(δ 2:ℝ) := by exact_mod_cast bound
    linarith only [realBound]
  obtain ⟨I,choice⟩ := choice
  obtain ⟨l,s,P,lp,sp,lc,sc,eqn⟩ := pairedSectionExistsBounded D (Or.inl rfl) full I mixed volume
  obtain ⟨I',P',axis,eqn',sameRank⟩ := pairedSectionAtAxisZero D I P eqn
  let q : Deg := ⟨(⟨l,by omega⟩,⟨s,by omega⟩),lp,sp⟩
  let p := laterTwofoldRay row l s
  let c := laterTwofoldGroups row l s
  let F₀ := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)
  let _ : Module.Finite (pairedField D I) F₀ := pairedProjectionFinite D 2 I full.1 full.2.1
  have rankPos : 0 < Module.finrank (pairedField D I) F₀ := Module.finrank_pos
  have groups : c ≤ Module.finrank (pairedField D I') F₀ := by
    rw [sameRank]
    by_cases two : row≠.rightEndpoint ∧ (l=1 ∨ l=2) ∧ s=1
    · have proper : pairedField D I ≠ ⊤ := by
        intro top
        obtain ⟨hne,one | two,rfl⟩ := two
        · subst l
          exact noBilinear I P ⟨eqn,top⟩
        · subst l
          exact (choice.resolve_left hne) ⟨P,eqn,top⟩
      have neRank : Module.finrank (pairedField D I) F₀ ≠ 1 :=
        mt IntermediateField.finrank_eq_one_iff_eq_top.mp proper
      simpa only [c,laterTwofoldGroups,ite_eq_left two] using
        (show 2 ≤ Module.finrank (pairedField D I) F₀ by omega)
    · simpa only [c,laterTwofoldGroups,ite_eq_right two] using Nat.succ_le_of_lt rankPos
  have small : c-1 ≤ 1 := by unfold c laterTwofoldGroups; split <;> decide
  have sumRay : p.1+p.2 ≤ 21 := (laterTwofoldRayBounds row l s).2.2.1
  have fit : 1*(m*p.1+(c-1))+1*(m*p.2+(c-1)) ≤ G.degree i := by
    have h := Nat.mul_le_mul_left m sumRay
    have r : 21*m+2 ≤ G.degree i := (le_max_left ..).trans room
    rw [Nat.mul_add,Nat.mul_comm m 21] at h
    omega
  have subproduct := (Real.rpow_le_rpow_of_exponent_le hX (laterTwofoldCutoff_le row η j hj)).trans product
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim fit bad good S subset primes avoids
    subproduct D coordinates (cut row left right (⟨I',axis⟩ : Idx) q η window _ D roots full groups δ mixed volume P' eqn')

end
end SquareFreeQuintic
