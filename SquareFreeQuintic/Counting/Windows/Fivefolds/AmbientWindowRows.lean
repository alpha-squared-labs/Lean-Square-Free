/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fivefolds.AmbientWindowSection
public import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow

/-! The five-dimensional parameter rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Set OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section
universe u

private theorem fifthRootLower {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (bound : x^5 < y) :
    x < y^(1/(5:ℝ)) := by
  rwa [one_div,Real.lt_rpow_inv_iff_of_pos xp yp (by norm_num : (0:ℝ) < 5),← Nat.cast_ofNat (n := 5),
    Real.rpow_natCast]

private theorem fifthRootUpper {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (bound : x < y^5) :
    x^(1/(5:ℝ)) < y := by
  rwa [one_div,Real.rpow_inv_lt_iff_of_pos xp yp (by norm_num : (0:ℝ) < 5),← Nat.cast_ofNat (n := 5),
    Real.rpow_natCast]

/-- The low-window endpoint and the slope of the unfiltered one-third ray. -/
theorem ambientLowThirdThreshold (η : ℝ) (side : η ≤ 1.16) :
    ambientThreshold (1/3) ((η+(1/3)*(5-2*η))/5) 0 0.15605 < 0.0676-0.047*(1.16-η) := by
  let d := (1075/81:ℝ)^(1/(5:ℝ))
  let g := ((0.15605:ℝ)^4)^(1/(5:ℝ))
  have dl : (1.67719:ℝ) < d := fifthRootLower (by norm_num) (by norm_num) (by norm_num)
  have du : d < 1.67721 := fifthRootUpper (by norm_num) (by norm_num) (by norm_num)
  have gl : (0.22626:ℝ) < g := fifthRootLower (by norm_num) (by norm_num) (by norm_num)
  have dp : 0 < d := (by norm_num : (0:ℝ)<1.67719).trans dl
  have slope : (0.047:ℝ) < 0.08/d := (lt_div_iff₀ dp).mpr (by linarith)
  have endpoint : (0.4928:ℝ)/d-g < 0.0676 := by
    have compare : (0.4928:ℝ)/d ≤ 0.4928/1.67719 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) dl.le
    linarith
  have formula : ambientThreshold (1/3) ((η+(1/3)*(5-2*η))/5) 0 0.15605 =
      0.4928/d-g-(0.08/d)*(1.16-η) := by
    have vol : ambientVolume 1 (1/3) = 1075/81 := by norm_num [ambientVolume]
    simp only [ambientThreshold,vol,zero_mul,sub_zero,show (1:ℝ)-0=1 by norm_num,mul_one]
    change _/d-g = _
    field_simp
    ring
  rw [formula]
  calc
    _ ≤ 0.4928/d-g-0.047*(1.16-η) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right slope.le (sub_nonneg.mpr side)) _
    _ < _ := sub_lt_sub_right endpoint _

/-- The low-window half-ray with its time filtration average 1/12. -/
theorem ambientLowHalfThreshold (η : ℝ) :
    ambientThreshold (1/2) ((η+(1/2)*(5-2*η))/5) (1/10) 0.15605 < 0.06825 := by
  let d := (35:ℝ)^(1/(5:ℝ))
  let g := ((0.15605:ℝ)^4*(9/10))^(1/(5:ℝ))
  have dl : (2.03616:ℝ) < d := fifthRootLower (by norm_num) (by norm_num) (by norm_num)
  have gl : (0.22154:ℝ) < g := fifthRootLower (by norm_num) (by norm_num) (by norm_num)
  have vol : ambientVolume 1 (1/2) = 35 := by norm_num [ambientVolume]
  have mean : filtrationMean ambientVolume (1/2) = 1/12 := by
    norm_num [middleAmbientFiltrationMean (1/2) (le_refl _),vol]
  have height : (η+(1/2)*(5-2*η))/5 = 1/2 := by ring
  rw [ambientThreshold,vol,mean,height]
  have time : (1:ℝ)-1/10=9/10 := by norm_num
  have mass : (6/5:ℝ)*(1/2-(1/10)*(1/12))=0.59 := by norm_num
  rw [time,mass]
  change 0.59/d-g < _
  have compare : (0.59:ℝ)/d ≤ 0.59/2.03616 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) dl.le
  linarith

/-- Uniform section degree and scale on a compact height interval for
one fixed ray, obtained by padding the two height exponents locally. -/
theorem ambientWindowCompactCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ξ w H J balance : ℝ) (nonneg : 0 ≤ ξ) (small : ξ < 1) (wp : 0 < w)
    (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) (left right : Fin 5)
    (s : Set ℝ) (compact : IsCompact s) (ρ : ℝ → ℝ) (cont : Continuous ρ)
    (threshold : ∀ x ∈ s, let t := (b:ℝ)/a; ambientThreshold t ((x+t*(5-2*x))/5) ξ w < ρ x) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y ∈ s,
      ambientWindowDegreeCut.{u} T θ a b m y y w (ρ y) H J balance X left right := by
  let cut (_ : Unit) (m : ℕ) (X y : ℝ) :=
    ambientWindowDegreeCut.{u} T θ a b m y y w (ρ y) H J balance X left right
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice compact cut (by
    intro x hx
    let t := (b:ℝ)/a
    let G (d : ℝ) := ambientThreshold t ((x+d+t*(5-2*(x-d)))/5) ξ w
    have gc : Continuous G := by dsimp [G,ambientThreshold]; fun_prop
    obtain ⟨r,gr,ρr⟩ := exists_between (threshold x hx)
    have near : {d | G d < r} ∈ 𝓝 0 := (isOpen_lt gc continuous_const).mem_nhds (by
      change G 0 < r
      simpa only [G,add_zero,sub_zero,t] using gr)
    obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp near
    let d := ε/2
    have padded : G d < r := ball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos ep)]
      exact half_lt_self ep)
    let U := Ioo (x-d) (x+d) ∩ {y | r < ρ y}
    have openAt : U ∈ 𝓝 x := inter_mem (Ioo_mem_nhds (by dsimp [d]; linarith) (by dsimp [d]; linarith))
      ((isOpen_lt continuous_const cont).mem_nhds ρr)
    refine ⟨(),U,openAt,?_⟩
    filter_upwards [ambientWindowCutAt.{u} T θ model a b ha hb (x+d) (x-d) ξ w r H J balance
      nonneg small wp hp jp bp left right padded] with m atDegree
    filter_upwards [atDegree,eventually_ge_atTop (1:ℝ)] with X actual hX y hy F _ _ D roots dim
    exact pairedClassSampleSectionMono T θ D 5 a b m (x+d) (x-d) y y w r (ρ y) H J balance X left right
      hX hp.le jp.le hy.1.2.le hy.1.1.le hy.2.le (actual F D roots dim))
  filter_upwards [uniform] with m atDegree
  filter_upwards [atDegree] with X actual y hy
  exact actual ⟨y,hy⟩

end
end SquareFreeQuintic
