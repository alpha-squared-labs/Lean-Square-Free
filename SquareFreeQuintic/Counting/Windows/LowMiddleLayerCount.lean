/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.LowMiddleBoxCount
public import SquareFreeQuintic.Counting.Windows.WindowHeights

/-! The sum over the occupied boxes and half-open layers. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

private def middleFiveNumerator (t ξ η : ℝ) : ℝ :=
  (6/5)*((η+t*(5-2*η))/5-ξ*((10*t^4+40/3*t^3+5/2*t^2)/ambientVolume 1 t))

/-- The first physical block has a positive target in all low and
middle rows, including every allowed endpoint of a middle row. -/
theorem lowMiddleWindowLastNonnegative (row : LowMiddleWindowRow) {η j : ℝ}
    (window : windowParentRowContains row η) : 0≤windowParentRowExponents row η j 4 := by
  cases row with
  | low =>
    change 0≤(if η≤1.16 then max 0.061 (0.0676-0.047*(1.16-η)) else 0.06825)
    split_ifs
    · exact (by norm_num : (0:ℝ)≤0.061).trans (le_max_left ..)
    · norm_num
  | middle i =>
    let R := middleWindowRows i
    let t := R.tFive
    let ξ := R.ξFive
    let v := ambientVolume 1 t
    let save := (0.15605:ℝ)^4*(1-ξ)
    have check : 1/2≤t ∧ ξ≤1 ∧ 0 < middleFiveNumerator t ξ R.hi ∧ v*save<(middleFiveNumerator t ξ R.hi)^5 := by
      fin_cases i <;> norm_num [R,t,ξ,v,save,middleWindowRows,middleFiveNumerator,ambientVolume]
    obtain ⟨ht,hξ,num,hi⟩ := check
    have hv : 0<v := by
      have p : 0<t := by linarith
      unfold v ambientVolume
      positivity
    have hs : 0 ≤ save := mul_nonneg (by positivity) (sub_nonneg.mpr hξ)
    have root : (v*save)^(1/5:ℝ) < middleFiveNumerator t ξ R.hi := by
      rw [one_div,Real.rpow_inv_lt_iff_of_pos (mul_nonneg hv.le hs) num.le (by norm_num : (0:ℝ)<5),
        show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
      exact hi
    have step : middleFiveNumerator t ξ R.hi ≤ middleFiveNumerator t ξ η := by
      have upper : η≤R.hi := window.2
      unfold middleFiveNumerator
      nlinarith only [mul_nonneg (show 0≤2*t-1 by linarith) (sub_nonneg.mpr upper)]
    have pos : save^(1/5:ℝ) < middleFiveNumerator t ξ η/v^(1/5:ℝ) :=
      (lt_div_iff₀ (Real.rpow_pos_of_pos hv _)).mpr (by
        rw [mul_comm,←Real.mul_rpow hv.le hs]
        exact root.trans_le step)
    change 0 ≤ middleFiveExponent t ξ η
    rw [middleFiveExponent,ambientThreshold,middleAmbientFiltrationMean t ht]
    change 0 ≤ middleFiveNumerator t ξ η/v^(1/5:ℝ)-save^(1/5:ℝ)+0.000001
    linarith only [pos]

set_option maxHeartbeats 2500000 in
/-- Count a finite set of ordinary pairs with a fixed balanced ideal norm.
The common Bertrand mesh and all occupied labels are obtained from those
same representatives. All dyadic parameters may vary in the row bounds. -/
theorem lowMiddleOrdinaryRowsBound
    {K : Type} [Field K] [NumberField K] (F : IntPoly) (hf : IrreducibleQuintic F)
    (T : IntegralEmbeddingChart K 5) (f : IntPoly) (hf' : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ)
    (σ : Fin 5 ≃ (K →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x)
    (μ m a₀ : ℕ) (μp : 0<μ) (mp : 0 < m) (ap : 0<a₀) (H J balance C ε exponent : ℝ)
    (hp : 0<H) (jp : 0<J) (bp : 0<balance) (cp : 0<C) (hε : 0<ε) (exp : exponent≤1) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ X : ℝ in atTop, ∀ η (row : LowMiddleWindowRow), windowParentRowContains row η →
      (∀ j : ℝ, 0≤j → layerBudget (4*0.15605) j (windowParentRowExponents row η j)+ε≤exponent) →
      ∀ (points : Finset (ℕ×ℕ)) (sample : points → ℕ × 𝓞 K × 𝓞 K),
      let P := X^η
      (∀ z : points, z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
        (sample z).1=a₀*z.val.1 ∧ a₀*z.val.1 ∉ exceptionalCurveInputs f θ σ μ m a₀ C X) →
      (∀ z, X≤(sample z).1 ∧ balancedIntegralInput T θ μ balance (sample z)) →
      (∀ z k, ‖T.σ k ((sample z).2.1:K)‖≤H*X^(η/5) ∧ ‖T.σ k ((sample z).2.2:K)‖≤J*X^((5-2*η)/5)) →
      (∀ z, (Algebra.norm ℤ (sample z).2.1).natAbs=z.val.2*m ∧
        ∀ k, comparable C ‖σ k ((sample z).2.1:K)‖ (P^(1/5:ℝ)) ∧
          comparable C ‖σ k ((sample z).2.2:K)‖ (X*P^(-2/5:ℝ))) →
      (points.card:ℝ) ≤ B*X^exponent := by
  obtain ⟨B,Bpos,countBox⟩ := lowMiddleOrdinaryBoxBound F hf T f hf' θ model σ ord
    μ m a₀ μp mp ap H J balance C ε hp jp bp cp hε
  obtain ⟨D,Dpos,countGrid⟩ := integralPairedLayerCount T θ balance bp
  let w : ℝ := 0.15605
  let τ : ℝ := 0.00001
  let L := Nat.floor ((4*w/5)/τ)+1
  refine ⟨L*D*B,by dsimp [L]; positivity,?_⟩
  filter_upwards [countBox,eventually_gt_atTop (1:ℝ),eventually_gt_atTop (2*‖T.σ 0 (θ:K)‖),
    (tendsto_rpow_atTop (show 0<1-w by norm_num [w])).eventually_ge_atTop 2] with X countBox x1 root growth
  intro η row window budget points sample P original balanced sizes comparableAt
  have xp : 0<X := zero_lt_one.trans x1
  obtain ⟨M,prime,mlo,mhi⟩ := existsPrimeGridMesh x1.le (show 0≤w by norm_num [w])
  have mX : (M:ℝ)≤X := calc
    _ ≤ 2*X^w := mhi
    _ ≤ X^(1-w)*X^w := mul_le_mul_of_nonneg_right growth (Real.rpow_nonneg xp.le _)
    _ = X := by rw [←Real.rpow_add xp,sub_add_cancel,Real.rpow_one]
  let label (z : points) := integralGridLabel T M (sample z)
  let level (z : points) := gridLayerIndex M X (4*w) τ (label z).2.1 (label z).2.2
  have spec (z : points) := gridLayerIndex_spec M x1 (show 0≤4*w by norm_num [w]) (show 0<τ by norm_num [τ])
    (label z).2.1 (label z).2.2
  have within (z : points) : level z ∈ range L := mem_range.mpr (Nat.lt_succ_of_le (spec z).1)
  let layers (i : ℕ) := points.attach.filter (fun z => level z=i)
  have layerBound (i : ℕ) (hi : i ∈ range L) : ((layers i).card:ℝ) ≤ D*B*X^exponent := by
    let R := layers i
    let cells := R.image label
    let j := (i:ℝ)*τ
    let ρ := windowParentRowExponents row η j
    have j0 : 0≤j := by dsimp [j,τ]; positivity
    have jle : 5*j≤4*w := by
      have bound := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans
        (Nat.floor_le (show 0≤(4*w/5)/τ by norm_num [w,τ]))
      dsimp [j,τ,w] at *
      linarith only [bound]
    have last : 0≤ρ 4 := lowMiddleWindowLastNonnegative row window
    have top : cumulativeExponent ρ 0≤1 := windowCumulativeExponent_le_one ρ (4*w) j last jle (by
      have h := (budget j j0).trans exp
      change layerBudget (4*w) j ρ+ε≤1 at h
      linarith)
    have cellsBound : (cells.card:ℝ)≤D*X^(4*w-5*j) := by
      let triples := R.image sample
      have equal : cells=triples.image (integralGridLabel T M) := by
        simp only [cells,triples,label,image_image,Function.comp_def]
      rw [equal]
      apply countGrid triples μ M X w j x1 (by norm_num [w]) j0 prime mlo mhi
      intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      have nz : X≤(sample z).1 := (balanced z).1
      have low := (spec z).2.1
      have lev : level z=i := (mem_filter.mp hz).2
      change X^((level z:ℝ)*τ)≤_ at low
      rw [lev] at low
      exact ⟨by exact_mod_cast mX.trans nz,root.trans_le nz,(balanced z).2,low⟩
    have fibres (cell) (hc : cell ∈ cells) :
        (((R.filter (fun z => label z=cell)).card):ℝ)≤B*X^((∑ k,cumulativeExponent ρ k)+ε) := by
      let Q := R.filter (fun z => label z=cell)
      let val : points ↪ ℕ×ℕ := ⟨Subtype.val,Subtype.val_injective⟩
      let S := Q.map val
      have inside : S⊆points := by
        intro z hz
        obtain ⟨q,_,rfl⟩ := mem_map.mp hz
        exact q.property
      let pick (z : S) : points := ⟨z.val,inside z.property⟩
      have hit (z : S) : pick z ∈ Q := by
        obtain ⟨q,hq,eq⟩ := mem_map.mp z.property
        have e : q=pick z := Subtype.ext eq
        exact e ▸ hq
      obtain ⟨z,member,eq⟩ := mem_image.mp hc
      have lev : gridLayerIndex M X (4*w) τ cell.2.1 cell.2.2=i := by
        rw [←eq]
        exact (mem_filter.mp member).2
      have atLayer : (↑(gridLayerIndex M X (4*0.15605) 0.00001 cell.2.1 cell.2.2):ℝ)*0.00001=j := by
        change (↑(gridLayerIndex M X (4*w) τ cell.2.1 cell.2.2):ℝ)*τ=j
        rw [lev]
      have cut := countBox η row window M mlo.le cell.1.1 cell.1.2 cell.2 S (fun x => sample (pick x))
        (fun x => original (pick x)) (fun x => balanced (pick x)) (fun x => (mem_filter.mp (hit x)).2)
        (fun x k => sizes (pick x) k) (fun x => comparableAt (pick x))
      dsimp only at cut
      rw [atLayer] at cut
      simpa only [S,card_map] using cut last top
    calc
      (R.card:ℝ) = ∑ c ∈ cells, (((R.filter (fun z => label z=c)).card):ℝ) := by
        rw [←Nat.cast_sum]
        exact_mod_cast card_eq_sum_card_fiberwise (f := label) (fun z hz => mem_image_of_mem _ hz)
      _ ≤ (cells.card:ℝ)*(B*X^((∑ k,cumulativeExponent ρ k)+ε)) :=
        (sum_le_sum fibres).trans_eq (by rw [sum_const,nsmul_eq_mul])
      _ ≤ D*X^(4*w-5*j)*(B*X^((∑ k,cumulativeExponent ρ k)+ε)) :=
        mul_le_mul_of_nonneg_right cellsBound (by positivity)
      _ = D*B*(X^(4*w-5*j)*X^((∑ k,cumulativeExponent ρ k)+ε)) := by ring
      _ = D*B*X^(layerBudget (4*w) j ρ+ε) := by
        rw [←Real.rpow_add xp]
        rw [show 4*w-5*j+((∑ k,cumulativeExponent ρ k)+ε)=layerBudget (4*w) j ρ+ε by
          unfold layerBudget; ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1.le (budget j j0)) (by positivity)
  calc
    (points.card:ℝ) = ∑ i ∈ range L, ((layers i).card:ℝ) := by
      rw [←card_attach (s := points),←Nat.cast_sum]
      exact_mod_cast card_eq_sum_card_fiberwise (f := level) (fun z _ => within z)
    _ ≤ ∑ _i ∈ range L,D*B*X^exponent := sum_le_sum layerBound
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; ring

end
end SquareFreeQuintic
