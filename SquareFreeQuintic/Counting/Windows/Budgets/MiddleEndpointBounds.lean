/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowBudget

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private def rootTest (r : ℕ) (h vol w rad q cap : ℝ) : Prop :=
  0 < vol ∧ 0 ≤ w ∧ 0 ≤ q ∧ q^r ≤ rad ∧ 0 < cap+w*q ∧ h^r < (cap+w*q)^r*vol

/-- A lower root q for the saving and a direct comparison of r-th
powers suffice even when h is negative. All checker inputs are rational. -/
private theorem rootTest_sound {r : ℕ} (rp : 0 < r) {h vol w rad q cap : ℝ} (chk : rootTest r h vol w rad q cap) :
    h/vol^(1/(r:ℝ))-w*rad^(1/(r:ℝ)) < cap := by
  obtain ⟨vp,wp,qp,save,pos,upper⟩ := chk
  have radp := (pow_nonneg qp r).trans save
  have root : q ≤ rad^(1/(r:ℝ)) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos qp radp (by exact_mod_cast rp),Real.rpow_natCast]
    exact save
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (Real.rpow_pos_of_pos vp _)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left root wp) _) (Real.rpow_nonneg vp.le _))
  by_contra! he
  have raised := pow_le_pow_left₀ (mul_nonneg pos.le (Real.rpow_nonneg vp.le _)) he r
  rw [mul_pow,one_div,Real.rpow_inv_natCast_pow vp.le rp.ne'] at raised
  linarith

private def fiveCheck (t ξ α q cap : ℝ) : Prop :=
  let V := ambientVolume 1 t
  let γ := (10*t^4+40/3*t^3+5/2*t^2)/V
  rootTest 5 (6/5*((α+t*(5-2*α))/5-ξ*γ)) V 1 (0.15605^4*(1-ξ)) q (cap-0.000001)

private def pairedCheck (l : ℕ) (t z D α q cap : ℝ) : Prop :=
  let V := pairedVolume 3 l 1 1 t
  let γ := (l*(2*t^3+3/2*t^2)+(3*t^2+t))/V
  rootTest 3 (4/3*((α+t*(5-2*α))/5-(1-z)*γ)) V 0.15605 (z/D) q (cap-0.000001)

private def tiltedCheck (e h d : ℕ) (t α cap : ℝ) : Prop :=
  let U := leftWindowGridWeight α
  let V := leftWindowGridWeight (5-2*α)
  let vol := (e:ℝ)+2*h*t+d*t^2
  let γ := t/3+(e*(2/3*t*(1-t)*(1-2*t))+h*(1/3*t^2*(1-2*t)))/vol
  t ≤ 1/2 ∧ rootTest 2 (3/2*(U+t*V-(2*U+V)*γ)) vol 0 0 0 (cap-0.000001) ∧
    0.4857 < middleModelDecreaseMargin e h d t α

private theorem fiveBound {t ξ α q cap : ℝ} (ht : 1/2 ≤ t) (chk : fiveCheck t ξ α q cap) :
    middleFiveExponent t ξ α ≤ cap := by
  have lt := rootTest_sound (by decide : 0<5) chk
  rw [middleFiveExponent,ambientThreshold,middleAmbientFiltrationMean t ht]
  simp only [Nat.cast_ofNat,one_mul] at lt
  linarith

private theorem pairedBound {l : ℕ} {t z D α q cap : ℝ} (ht : 1/2 ≤ t) (chk : pairedCheck l t z D α q cap) :
    jointThreshold 3 (pairedVolume 3 l 1 1 t) ((α+t*(5-2*α))/5) (1-z)
      (filtrationMean (pairedVolume 3 l 1) t) 0.15605 D + 0.000001 ≤ cap := by
  have lt := rootTest_sound (by decide : 0<3) chk
  rw [jointThreshold,(pairedWindowFiltrationMeans l 1 t ht).2]
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul,sub_sub_cancel,show 1+1/(3:ℝ) = 4/3 by norm_num] at lt ⊢
  linarith

private theorem modelBound {e h d : ℕ} {t α cap : ℝ} (chk : tiltedCheck e h d t α cap) :
    middleTiltedCost e h d t α + 0.000001 ≤ cap ∧ 0.4857 < middleModelDecreaseMargin e h d t α := by
  obtain ⟨ht,test,margin⟩ := chk
  have lt := rootTest_sound (by decide : 0<2) test
  refine ⟨?_,margin⟩
  rw [middleTiltedCost,shortLatticeThreshold,middleModelFiltrationMean e h d t ht test.1.ne',middleModelVolume]
  simp only [zero_mul,sub_zero,Nat.cast_ofNat,one_pow,mul_one,show 1+1/(2:ℝ) = 3/2 by norm_num] at lt ⊢
  linarith

private def threeCheck (upper : Bool) (α cap : ℝ) : Prop :=
  let w : ℝ := 0.15605
  let q : ℝ := 0.9410360288810284
  if upper then 0.0652 ≤ cap ∧ pairedCheck 3 (7/10) (5*w) (6*w) α q cap ∧ pairedCheck 2 (3/5) (4*w) (4*w) α 1 cap
  else 0.06725 ≤ cap ∧ pairedCheck 3 (3/5) (5*w) (6*w) α q cap

private theorem threeBound {upper : Bool} {α cap : ℝ} (chk : threeCheck upper α cap) : middleThreefoldExponent upper α ≤ cap := by
  cases upper
  · exact max_le chk.1 (pairedBound (by norm_num) chk.2)
  · exact max_le (max_le chk.1 (pairedBound (by norm_num) chk.2.1)) (pairedBound (by norm_num) chk.2.2)

private def endpointCheck (upper : Bool) (t ξ t₂ α cumulativeCap q c₅ c₃ c₂ : ℝ) : Prop :=
  1/2 ≤ t ∧ fiveCheck t ξ α q c₅ ∧ threeCheck upper α c₃ ∧ max c₅ 0.061 ≤ c₃ ∧
    0.0837 ≤ c₂ ∧ leftWindowGridWeight α/2+0.000001 ≤ c₂ ∧ middleFiveModels t₂ (fun e h d u => tiltedCheck e h d u α c₂) ∧
    c₃ < 0.06841174 ∧ 4*0.15605+c₅+max c₅ 0.061+c₃+2*c₂ < cumulativeCap

/-- The third-stage threshold, cumulative cap and five decrease margins at a single endpoint. -/
def middleEndpointBound (upper : Bool) (t ξ t₂ α cumulativeCap : ℝ) : Prop :=
  middleCumulativeThree upper t ξ α < 0.06841174 ∧ middleCumulativeBudget upper t ξ t₂ α < cumulativeCap ∧
    middleFiveModels t₂ (fun e h d u => 0.4857 < middleModelDecreaseMargin e h d u α)

private theorem checkedEndpoint {upper : Bool} {t ξ t₂ α cumulativeCap : ℝ} (q c₅ c₃ c₂ : ℝ)
    (chk : endpointCheck upper t ξ t₂ α cumulativeCap q c₅ c₃ c₂) : middleEndpointBound upper t ξ t₂ α cumulativeCap := by
  obtain ⟨ht,five,three,four,floor,grid,models,stage,total⟩ := chk
  have h₅ := fiveBound ht five
  have h₄ : max (middleFiveExponent t ξ α) 0.061 ≤ max c₅ 0.061 := max_le_max_right _ h₅
  have h₃ : middleCumulativeThree upper t ξ α ≤ c₃ := max_le (h₄.trans four) (threeBound three)
  obtain ⟨a,b,c,d,e⟩ := models
  obtain ⟨a₁,a₂⟩ := modelBound a
  obtain ⟨b₁,b₂⟩ := modelBound b
  obtain ⟨c₁,c₂'⟩ := modelBound c
  obtain ⟨d₁,d₂⟩ := modelBound d
  obtain ⟨e₁,e₂⟩ := modelBound e
  have h₂ : middleSurfaceExponent t₂ α ≤ c₂ := max_le (max_le floor grid)
    (max_le (max_le a₁ b₁) (max_le c₁ (max_le d₁ e₁)))
  refine ⟨h₃.trans_lt stage,?_,a₂,b₂,c₂',d₂,e₂⟩
  unfold middleCumulativeBudget
  linarith


/-- A row of the middle-window interval partition,
with the endpoint caps measured in units of 10⁻⁸. -/
structure MiddleWindowRow where
  lo : ℝ
  hi : ℝ
  tFive : ℝ
  ξFive : ℝ
  tSurface : ℝ
  upper : Bool
  leftUnits : ℕ
  rightUnits : ℕ

/-- All nine closed one-sided comparisons. -/
def middleWindowRows : Fin 9 → MiddleWindowRow :=
  ![⟨1.2501, 1.30, 0.55, 0.095, 0.2, false, 99683521, 99756520⟩,
    ⟨1.30, 1.33, 0.6, 0.093, 0.225, false, 99741503, 99942987⟩,
    ⟨1.33, 4/3, 0.6, 0.093, 0.225, true, 99939406, 99961395⟩,
    ⟨4/3, 1.35, 0.64, 0.089, 0.245, true, 99935639, 99986848⟩,
    ⟨1.35, 1.37, 0.674, 0.087, 0.26, true, 99980812, 99987897⟩,
    ⟨1.37, 1.385, 0.71, 0.082, 0.276, true, 99977919, 99941996⟩,
    ⟨1.385, 1.41, 0.75, 0.076, 0.29, true, 99942147, 99924242⟩,
    ⟨1.41, 1.45, 5/6, 0.066, 1/3, true, 99932611, 99731406⟩,
    ⟨1.45, 1.485, 11/12, 0.05, 3/8, true, 99721097, 99659179⟩]

private def rowEndpoints (r : MiddleWindowRow) : Prop :=
  middleEndpointBound r.upper r.tFive r.ξFive r.tSurface r.lo (r.leftUnits/10^8) ∧
    middleEndpointBound r.upper r.tFive r.ξFive r.tSurface r.hi (r.rightUnits/10^8)

local macro "verify_endpoint" q:term:max c₅:term:max c₃:term:max c₂:term:max : tactic =>
  `(tactic| (apply checkedEndpoint $q $c₅ $c₃ $c₂
             norm_num [middleWindowRows,endpointCheck,fiveCheck,threeCheck,pairedCheck,tiltedCheck,rootTest,
               leftWindowGridWeight,middleFiveModels,middleModelDecreaseMargin,pairedVolume,ambientVolume]))

private theorem row0 : rowEndpoints (middleWindowRows 0) := by
  constructor
  · verify_endpoint 0.2217893735497727 0.068411734053 0.068411734054 0.083700000001
  · verify_endpoint 0.2217893735497727 0.067851214827 0.067851214828 0.084905776848

private theorem row1 : rowEndpoints (middleWindowRows 1) := by
  constructor
  · verify_endpoint 0.2218873154619090 0.067858638437 0.067858638438 0.084819555213
  · verify_endpoint 0.2218873154619090 0.067214194391 0.067250000001 0.086775736990

private theorem row2 : rowEndpoints (middleWindowRows 2) := by
  constructor
  · verify_endpoint 0.2218873154619090 0.067214194391 0.067214194392 0.086775736990
  · verify_endpoint 0.2218873154619090 0.067142589497 0.067142589498 0.086993090521

private theorem row3 : rowEndpoints (middleWindowRows 3) := by
  constructor
  · verify_endpoint 0.2220826821001146 0.067104517140 0.067104517141 0.086921418363
  · verify_endpoint 0.2220826821001146 0.066619917880 0.066619917881 0.087904361999

private theorem row4 : rowEndpoints (middleWindowRows 4) := by
  constructor
  · verify_endpoint 0.2221801081880996 0.066616284729 0.066616284730 0.087879630074
  · verify_endpoint 0.2221801081880996 0.065913067310 0.065913067311 0.088969882358

private theorem row5 : rowEndpoints (middleWindowRows 5) := by
  constructor
  · verify_endpoint 0.2224229285582134 0.065901679136 0.065901679137 0.088937072477
  · verify_endpoint 0.2224229285582134 0.065282611859 0.065282611860 0.089686060598

private theorem row6 : rowEndpoints (middleWindowRows 6) := by
  constructor
  · verify_endpoint 0.2227129203238447 0.065297551099 0.065297551100 0.089664405241
  · verify_endpoint 0.2227129203238447 0.064105087018 0.065200000001 0.090816120817

private theorem row7 : rowEndpoints (middleWindowRows 7) := by
  constructor
  · verify_endpoint 0.2231929095200334 0.064176942852 0.065200000001 0.090786109411
  · verify_endpoint 0.2231929095200334 0.061775945516 0.065200000001 0.092181081075

private theorem row8 : rowEndpoints (middleWindowRows 8) := by
  constructor
  · verify_endpoint 0.2239524095445451 0.061788490617 0.065200000001 0.092116990445
  · verify_endpoint 0.2239524095445451 0.059298733829 0.065200000001 0.093446523600


/-- Each scaled integer cap strictly bounds the actual cumulative budget at
its endpoint. At a shared endpoint each row keeps its own parameters. -/
theorem middleWindowEndpointBounds (i : Fin 9) :
    let r := middleWindowRows i
    middleEndpointBound r.upper r.tFive r.ξFive r.tSurface r.lo (r.leftUnits/10^8) ∧
      middleEndpointBound r.upper r.tFive r.ξFive r.tSurface r.hi (r.rightUnits/10^8) := by
  change rowEndpoints (middleWindowRows i)
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8

end
end SquareFreeQuintic
