/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Curves.CurveWindowTerminal
public import SquareFreeQuintic.Counting.Windows.Surfaces.ShortLatticeMenuWindow
public import SquareFreeQuintic.Determinant.Fibres.Surfaces.FibreSurfaceSample
import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeMovingHilbert

/-! The horizontal short-lattice cut on the actual cumulative curve class. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Matrix MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- With normalized height, a curve of horizontal degree at least d₀
admits a finite common set of independent filtered columns. -/
theorem shortLatticeHalfRayMenus {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    {r : ℕ} (rp : 0 < r) (dim : Algebra.trdeg ℂ F = r) {d : ℕ → ℕ} (mixed : MixedDegrees D r d)
    (d₀ : ℕ) (dp : 0 < d₀) (horizontal : (d₀:ℝ) ≤ mixedVolume r d 2 1)
    (pos : 0 < mixedVolume r d 1 (1/2))
    (ρ : ℝ) (strict : 1/(d₀:ℝ)^(1/(r:ℝ)) < ρ) :
    ∃ (m L : ℕ) (menus : Finset (Fin L → ↥(filteredSectionMenu 5 (m*2) m))),
      0 < L ∧ 0 < monomialWeight r L ∧
      (∀ e ∈ menus, (L:ℝ)*m-(∑ i,((e i).val.1.val:ℝ)) ≤ ρ*monomialWeight r L) ∧
      ∀ (K : Type) [Field K] [Algebra ℂ K] (B : Branch K), Algebra.trdeg ℂ K = r → MixedDegrees B r d →
        ∀ (M N : Matrix (Fin 5) (Fin 5) ℂ), IsUnit M.det → IsUnit N.det →
          ∃ e ∈ menus, LinearIndependent ℂ (fun j =>
            aeval (Sum.elim B.a B.b) (shortFilteredPolynomial 1 1 M N (e j).val)) := by
  classical
  have dp' : 0 < (d₀:ℝ) := Nat.cast_pos.mpr dp
  have ray : shortLatticeThreshold r d 0 1 (1/2) < ρ := by
    rw [shortLatticeThresholdHalf r rp d 0 1 pos]
    have denom := Real.rpow_le_rpow dp'.le horizontal (by positivity : 0 ≤ 1/(r:ℝ))
    have bound : (1:ℝ)/(mixedVolume r d 2 1)^(1/(r:ℝ)) ≤ 1/(d₀:ℝ)^(1/(r:ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos dp' _) denom
    simpa only [mul_zero,zero_add] using bound.trans_lt strict
  obtain ⟨m,L,O,live,margin,select⟩ := (shortLatticeUniformColumns D rp dim mixed 2 1
    (by decide) one_pos 0 1 ρ
    (by simpa only [Nat.cast_one,Nat.cast_ofNat] using pos)
    (by simpa only [Nat.cast_one,Nat.cast_ofNat] using ray)).exists
  generalize hm : m*1 = b at margin select
  have eq : b=m := hm.symm.trans (Nat.mul_one m)
  clear hm
  subst b
  let W : ℝ := monomialWeight r L
  let E : ℝ := (L:ℝ)*m-O
  have bound : E < ρ*W := by simpa [E,W,shortLatticeColumnExponent] using margin
  have wp : 0 < W := by
    have unit : IsUnit (1 : Matrix (Fin 5) (Fin 5) ℂ).det := by simp
    obtain ⟨e,mem,_,orders⟩ := select F D dim mixed 1 1 unit unit
    have top : O ≤ L*m := orders.trans (calc
      _ ≤ ∑ _i : Fin L,m := sum_le_sum (fun i _ => by have := (mem_filter.mp (mem i)).2.2; omega)
      _ = _ := by simp)
    have ep : 0 ≤ E := sub_nonneg.mpr (by exact_mod_cast top)
    by_contra! nonpos
    have zero : W=0 := le_antisymm nonpos (Nat.cast_nonneg _)
    rw [zero,mul_zero] at bound
    exact (not_lt_of_ge ep) bound
  let Entry := Fin L → ↥(filteredSectionMenu 5 (m*2) m)
  let menu : Finset Entry := univ.filter (fun e => O ≤ ∑ i,(e i).val.1.val)
  refine ⟨m,L,menu,live,Nat.cast_pos.mp wp,?_,?_⟩
  · intro e mem
    have orders : (O:ℝ) ≤ ∑ i,((e i).val.1.val:ℝ) := by exact_mod_cast (mem_filter.mp mem).2
    exact (sub_le_sub_left orders _).trans bound.le
  · intro K _ _ B dimB mixedB M N unitM unitN
    obtain ⟨e,mem,ind,orders⟩ := select K B dimB mixedB M N unitM unitN
    let entry : Entry := fun i => ⟨e i,mem i⟩
    exact ⟨entry,mem_filter.mpr ⟨mem_univ _,orders⟩,ind⟩

theorem curveHalfRayMenus {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (dim : Algebra.trdeg ℂ F = 1) {d : ℕ → ℕ} (mixed : MixedDegrees D 1 d)
    (d₀ : ℕ) (dp : 0 < d₀) (horizontal : d₀ ≤ 2*d 0+d 1)
    (ρ : ℝ) (strict : 1/(d₀:ℝ) < ρ) :
    ∃ (m L : ℕ) (menus : Finset (Fin L → ↥(filteredSectionMenu 5 (m*2) m))),
      0 < L ∧ 0 < monomialWeight 1 L ∧
      (∀ e ∈ menus, (L:ℝ)*m-(∑ i,((e i).val.1.val:ℝ)) ≤ ρ*monomialWeight 1 L) ∧
      ∀ (K : Type) [Field K] [Algebra ℂ K] (B : Branch K), Algebra.trdeg ℂ K = 1 → MixedDegrees B 1 d →
        ∀ (M N : Matrix (Fin 5) (Fin 5) ℂ), IsUnit M.det → IsUnit N.det →
          ∃ e ∈ menus, LinearIndependent ℂ (fun j =>
            aeval (Sum.elim B.a B.b) (shortFilteredPolynomial 1 1 M N (e j).val)) := by
  have deg : (d₀:ℝ) ≤ 2*(d 0:ℝ)+(d 1:ℝ) := by exact_mod_cast horizontal
  have bound : (d₀:ℝ) ≤ mixedVolume 1 d 2 1 := by
    simpa [mixedVolume,sum_range_succ,Nat.choose,mul_comm (2:ℝ)] using deg
  have pos : 0 < mixedVolume 1 d 1 (1/2) := by
    have hp : 0 < (d₀:ℝ) := Nat.cast_pos.mpr dp
    norm_num [mixedVolume,sum_range_succ,Nat.choose]
    linarith only [deg,hp]
  exact shortLatticeHalfRayMenus D one_pos dim mixed d₀ dp bound pos ρ
    (by simpa only [Nat.cast_one,div_one,Real.rpow_one] using strict)

/-- Common filtered columns on the ray `(2m,m)` for a realized curve
profile. Both short bases may vary, and the same budget works on every layer. -/
theorem curveShortLatticeMenus {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (dim : Algebra.trdeg ℂ F = 1) {d : ℕ → ℕ} (mixed : MixedDegrees D 1 d)
    (horizontal : 8 ≤ 2*d 0+d 1) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (m L : ℕ) (menus : Finset (Fin L → ↥(filteredSectionMenu 5 (m*2) m))),
      0 < L ∧
      (∀ e ∈ menus, ∃ δ : ℝ, 0 < δ ∧ ∀ η j : ℝ, 0 ≤ j →
        shortLatticeColumnExponent L (m*2) m (∑ i,((e i).val.1.val:ℝ))
          (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)+δ ≤
            (0.62551/8+j+γ/2)*monomialWeight 1 L) ∧
      ∀ (K : Type) [Field K] [Algebra ℂ K] (B : Branch K), Algebra.trdeg ℂ K = 1 → MixedDegrees B 1 d →
        ∀ (M N : Matrix (Fin 5) (Fin 5) ℂ), IsUnit M.det → IsUnit N.det →
          ∃ e ∈ menus, LinearIndependent ℂ (fun j =>
            aeval (Sum.elim B.a B.b) (shortFilteredPolynomial 1 1 M N (e j).val)) := by
  classical
  let ρ : ℝ := 1/8+min (γ/4) (1/8)
  have slack : 0 < min (γ/4) (1/8:ℝ) := lt_min (div_pos hγ (by norm_num)) (by norm_num)
  obtain ⟨m,L,menu,live,wpos,bound,select⟩ := curveHalfRayMenus D dim mixed 8 (by decide) horizontal ρ
    (lt_add_of_pos_right _ slack)
  let W : ℝ := monomialWeight 1 L
  have wp : 0 < W := Nat.cast_pos.mpr wpos
  refine ⟨m,L,menu,live,?_,select⟩
  · intro e mem
    refine ⟨γ/4*W,by positivity,fun η j hj => ?_⟩
    let U := leftWindowGridWeight η+j
    let V := leftWindowGridWeight (5-2*η)+j
    have hUV : 2*U+V=0.62551+3*j := by dsimp [U,V,leftWindowGridWeight]; ring
    have heightNonneg : 0 ≤ 2*U+V := by rw [hUV]; positivity
    have base : (0.62551:ℝ)*ρ ≤ 0.62551/8+γ/4 := by
      have h := min_le_left (γ/4) (1/8:ℝ)
      have g := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.62551)
      dsimp [ρ]
      linarith
    have layer : 3*j*ρ ≤ j := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (γ/4) (1/8)) (show 0 ≤ 3*j by positivity)
      dsimp [ρ]
      linarith
    calc
      _ = (2*U+V)*((L:ℝ)*m-(∑ i,((e i).val.1.val:ℝ)))+γ/4*W := by
        unfold shortLatticeColumnExponent
        push_cast
        ring
      _ ≤ (2*U+V)*(ρ*W)+γ/4*W := add_le_add (mul_le_mul_of_nonneg_left (bound e mem) heightNonneg) le_rfl
      _ = ((0.62551+3*j)*ρ+γ/4)*W := by rw [hUV]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [base,layer]) wp.le

private structure BranchWithMixedDegrees (k : ℕ) (d : ℕ → ℕ) where
  F : Type
  [field : Field F]
  [algebra : Algebra ℂ F]
  branch : Branch F
  dimension : Algebra.trdeg ℂ F = k
  mixed : MixedDegrees branch k d

set_option maxHeartbeats 2000000 in
/-- The horizontal determinant cuts the original cumulative class
at a degree and scale chosen before the grid and the mixed-degree profile. -/
theorem gridChartShortLatticeHalfRayDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap k : ℕ) (kp : 0 < k) (H J balance γ : ℝ)
    (hp : 0 < H) (bp : 0 < balance) (hγ : 0 < γ)
    (ω : ℝ) (hω : 0 ≤ ω) (hω' : ω ≤ 1) (d₀ : ℕ) (dp : 0 < d₀) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ η : ℝ,
      ∀ (M : ℕ), 0 < M → ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime]
      (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      gridChartStateAt G i u (some C,V) → affineDimension C.1 = k → degree ≤ G.degree i →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v = P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ) ∣ bad) →
      let j := (gridLayerIndex M X ω 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001
      X^((1-3*ω/5+0.00003+3*j)/(d₀:ℝ)^(1/(k:ℝ))+γ/2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1))), GridChartBranchCoordinates T G C l b D →
      ∀ δ : ℕ → ℕ, MixedDegrees D k δ → mixedVolume k δ 1 1 ≤ (cap:ℝ) →
        (d₀:ℝ) ≤ mixedVolume k δ 2 1 →
        gridChartStrictChild G u i C V blocks := by
  classical
  let Code := Fin (k+1) → Fin (cap+1)
  let profile (p : Code) (i : ℕ) : ℕ := if hi : i < k+1 then (p ⟨i,hi⟩).val else 0
  let Profiles := {p : Code //
    (d₀:ℝ) ≤ mixedVolume k (profile p) 2 1 ∧ Nonempty (BranchWithMixedDegrees k (profile p))}
  let _ : Fintype Profiles := Fintype.ofFinite _
  let root : ℝ := (d₀:ℝ)^(1/(k:ℝ))
  let ρ : ℝ := 1/root+γ/8
  have data (p : Profiles) := by
    let q := p.property.2.some
    letI : Field q.F := q.field
    letI : Algebra ℂ q.F := q.algebra
    have dpos : 0 < (d₀:ℝ) := Nat.cast_pos.mpr dp
    have volume := dpos.trans_le p.property.1
    have eqn : mixedVolume k (profile p.val) 2 1 = 2^k*mixedVolume k (profile p.val) 1 (1/2) := by
      convert mixedVolume_homogeneous k (profile p.val) 2 1 (1/2) using 2 <;> norm_num
    have pos : 0 < mixedVolume k (profile p.val) 1 (1/2) := by
      rw [eqn] at volume
      exact pos_of_mul_pos_right volume (by positivity)
    exact shortLatticeHalfRayMenus q.branch kp q.dimension q.mixed d₀ dp p.property.1 pos ρ
      (lt_add_of_pos_right _ (by positivity))
  choose m L menus lives weight budget select using data
  let cutoff (_ : ℝ) (j : ℝ) := (1-3*ω/5+0.00003+3*j)/(d₀:ℝ)^(1/(k:ℝ))+γ/2
  have compare (p : Profiles) (e) (he : e ∈ menus p) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ (Set.univ : Set ℝ), ∀ j : ℝ, 0 ≤ j → j ≤ ω/5 →
        shortLatticeColumnExponent (L p) (m p*2) (m p) (∑ i,((e i).val.1.val:ℝ))
          ((η-ω)/5+j+0.00001) ((5-2*η-ω)/5+j+0.00001)+δ ≤ cutoff η j*monomialWeight k (L p) := by
    let W : ℝ := monomialWeight k (L p)
    have Wp : 0 < W := Nat.cast_pos.mpr (weight p)
    refine ⟨γ/4*W,by positivity,?_⟩
    intro η _ j hj upper
    let H₀ : ℝ := 1-3*ω/5+0.00003+3*j
    have H₀nonneg : 0 ≤ H₀ := by dsimp [H₀]; linarith only [hω',hj]
    have H₀cap : H₀ ≤ 2 := by dsimp [H₀]; linarith only [upper]
    have eps : H₀*(γ/8) ≤ γ/4 := by
      linarith only [mul_le_mul_of_nonneg_right H₀cap (div_nonneg hγ.le (by norm_num : (0:ℝ) ≤ 8))]
    calc
      _ = H₀*((L p:ℝ)*m p-(∑ i,((e i).val.1.val:ℝ)))+γ/4*W := by
        unfold shortLatticeColumnExponent
        dsimp only [H₀]
        push_cast
        ring
      _ ≤ H₀*(ρ*W)+γ/4*W := add_le_add (mul_le_mul_of_nonneg_left (budget p e he) H₀nonneg) le_rfl
      _ = (H₀/root+H₀*(γ/8)+γ/4)*W := by dsimp only [ρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by change _ ≤ H₀/(d₀:ℝ)^(1/(k:ℝ))+γ/2; linarith only [eps]) Wp.le
  let E := max H J
  refine ⟨univ.sup (fun p : Profiles => m p*2+m p),?_⟩
  filter_upwards [eventually_all.mpr (fun p : Profiles => shortLatticeWindowCutOfDimensionAt.{0,0} k kp
      T θ μ E (hp.trans_le (le_max_left H J)) (menus p) (fun _ => m p*2) (fun _ => m p) (fun _ => L p)
      (fun e i => (e i).val) (fun e i => (e i).property) (fun _ => lives p) ω 0.00001 hω (by norm_num) Set.univ cutoff (compare p)),eventually_gt_atTop (1:ℝ)] with X cut hX
  intro η M mesh l b ι d r G box u i C prime V blocks state dim room span bad good S subset primes avoids
    j product D coords δ mixed capBound horizontal
  let F := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)
  have rank : Algebra.trdeg ℂ F=k := (gridParentDimension C.1).trans (congrArg Nat.cast dim)
  let p₀ : Code := fun i => ⟨δ i,Nat.lt_succ_of_le (mixedDegreeCoefficientBound capBound i)⟩
  have volume (a b : ℝ) : mixedVolume k (profile p₀) a b = mixedVolume k δ a b := by
    unfold mixedVolume
    refine sum_congr rfl (fun i hi => ?_)
    simp only [profile,dite_eq_left (mem_range.mp hi),p₀]
  have degrees : MixedDegrees D k (profile p₀) := by
    intro a b ap bp
    rw [volume]
    exact mixed a b ap bp
  let witness : BranchWithMixedDegrees k (profile p₀) :=
    { F := F
      field := inferInstance
      algebra := inferInstance
      branch := D
      dimension := rank
      mixed := degrees }
  let p : Profiles := ⟨p₀,by rw [volume]; exact horizontal,⟨witness⟩⟩
  let Z := GridChartClass G u i C blocks
  let N := Fintype.card Z
  let enum : Fin N ≃ Z := (Fintype.equivFin Z).symm
  let pts (k : Fin N) : G.box := (enum k).val
  have regular := gridChartClassGoodResidues (s := k) (N := N) G u i C V blocks state dim
    (fun k => enum k) bad good S subset primes avoids
  obtain ⟨_,_,P,degree,proper,zero⟩ := cut p η (Set.mem_univ η) M mesh l b box.cells.1 box.cells.2 _ le_rfl
    S primes product (G.dir u) (fun k => G.dir (pts k)) regular.1 regular.2
    (fun k => (box.content (pts k)).1) (fun k => (box.content (pts k)).2)
    (fun k => (box.sample (pts k)).1) (fun k => (box.sample (pts k)).2.1) (fun k => (box.sample (pts k)).2.2)
    (fun k => gridChartBalancedIncidence box bp (pts k)) (fun k => box.label (pts k))
    (fun k => box.leftRep (pts k)) (fun k => box.rightRep (pts k))
    (fun k t => ⟨(box.height (pts k) t).1.trans (mul_le_mul_of_nonneg_right (le_max_left H J)
      (Real.rpow_nonneg (zero_le_one.trans hX.le) _)), (box.height (pts k) t).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right H J) (Real.rpow_nonneg (zero_le_one.trans hX.le) _))⟩)
    F D (select p F D rank degrees)
  have fits := (le_sup (f := fun p : Profiles => m p*2+m p) (mem_univ p)).trans room
  refine gridChartCumulativeSectionDrop box bp u i C V blocks state span D coords P degree fits proper ?_
  intro z
  simpa only [pts,enum.apply_symm_apply] using zero (enum.symm z)


set_option maxHeartbeats 2000000 in
/-- The dimension-one determinant cuts the original cumulative class
at a degree and scale chosen before the grid, row and curve. -/
theorem gridChartShortLatticeCurveDropAt {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H J balance γ : ℝ)
    (hp : 0 < H) (bp : 0 < balance) (hγ : 0 < γ)
    (ω : ℝ) (hω : 0 ≤ ω) (hω' : ω ≤ 1) (d₀ : ℕ) (dp : 0 < d₀) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ η : ℝ,
      ∀ (M : ℕ), 0 < M → ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime]
      (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      gridChartStateAt G i u (some C,V) → affineDimension C.1 = 1 → degree ≤ G.degree i →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v = P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ) ∣ bad) →
      let j := (gridLayerIndex M X ω 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001
      X^((1-3*ω/5+0.00003+3*j)/(d₀:ℝ)+γ/2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1))), GridChartBranchCoordinates T G C l b D →
      ∀ δ : ℕ → ℕ, MixedDegrees D 1 δ → δ 0+δ 1 ≤ cap → d₀ ≤ 2*δ 0+δ 1 →
        gridChartStrictChild G u i C V blocks := by
  obtain ⟨degree,cut⟩ := gridChartShortLatticeHalfRayDrop T θ μ cap 1 one_pos H J balance γ
    hp bp hγ ω hω hω' d₀ dp
  refine ⟨degree,?_⟩
  filter_upwards [cut] with X cut
  intro η M mesh l b ι d r G box u i C prime V blocks state dim room span bad good S subset primes avoids
    j product D coords δ mixed capBound horizontal
  have fixedBound : mixedVolume 1 δ 1 1 ≤ (cap:ℝ) := by
    norm_num [mixedVolume,sum_range_succ,Nat.choose]
    exact_mod_cast capBound
  have fixedVolume : (d₀:ℝ) ≤ mixedVolume 1 δ 2 1 := by
    have h : (d₀:ℝ) ≤ 2*(δ 0:ℝ)+δ 1 := by exact_mod_cast horizontal
    simpa [mixedVolume,sum_range_succ,Nat.choose,mul_comm (2:ℝ)] using h
  exact cut η M mesh l b G box u i C V blocks state dim room span bad good S subset primes avoids
    (by simpa only [Nat.cast_one,div_one,Real.rpow_one] using product) D coords δ mixed fixedBound fixedVolume


set_option maxHeartbeats 2000000 in
/-- The low and middle curve rows use the original degree-eight threshold. -/
theorem gridChartShortLatticeCurveDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H J balance γ : ℝ)
    (hp : 0 < H) (bp : 0 < balance) (hγ : 0 < γ) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ η (row : LowMiddleWindowRow),
      ∀ (M : ℕ), 0 < M → ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime]
      (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      gridChartStateAt G i u (some C,V) → affineDimension C.1 = 1 → degree ≤ G.degree i →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v = P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ) ∣ bad) →
      let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001
      X^(windowParentRowExponents row η j 0+γ/2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1))), GridChartBranchCoordinates T G C l b D →
      ∀ δ : ℕ → ℕ, MixedDegrees D 1 δ → δ 0+δ 1 ≤ cap → 8 ≤ 2*δ 0+δ 1 →
        gridChartStrictChild G u i C V blocks := by
  obtain ⟨degree,cut⟩ := gridChartShortLatticeCurveDropAt T θ μ cap H J balance γ hp bp hγ
    (4*0.15605) (by norm_num) (by norm_num) 8 (by decide)
  refine ⟨degree,?_⟩
  filter_upwards [cut,eventually_ge_atTop (1:ℝ)] with X cut hX
  intro η row M mesh l b ι d r G box u i C prime V blocks state dim room span bad good S subset primes avoids
    j product D coords δ mixed capBound horizontal
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have comparison : (1-3*(4*0.15605)/5+0.00003+3*j)/8 ≤ windowParentRowExponents row η j 0 :=
    (show _ ≤ 0.62551/8+j by linarith only [hj]).trans (lowMiddleCurveBaseBudget row η j)
  have enough := (Real.rpow_le_rpow_of_exponent_le hX (add_le_add comparison (le_refl (γ/2)))).trans product
  exact cut η M mesh l b G box u i C V blocks state dim room span bad good S subset primes avoids
    (by simpa using enough) D coords δ mixed capBound horizontal

end
end SquareFreeQuintic
