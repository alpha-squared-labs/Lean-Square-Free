/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.LaterCurveProjectedWindow
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreeStart
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedWindowCount
public import SquareFreeQuintic.Counting.Windows.LaterHigherDimensionalStep
public import SquareFreeQuintic.Counting.Windows.Threefolds.LaterThreefoldProjectedWindow
public import SquareFreeQuintic.Counting.Windows.Surfaces.LaterTwofoldProjectedWindow

/-! The five actual parent steps and the terminal count in one balanced box. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 3500000 in
/-- The original pairs in one actual later-window box satisfy the
counting-tree estimate. -/
theorem laterBoxBound
    {K : Type} [Field K] [NumberField K] (F : IntPoly) (hf : IrreducibleQuintic F)
    (T : IntegralEmbeddingChart K 5) (f : IntPoly) (hf' : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ)
    (σ : Fin 5 ≃ (K →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x)
    (μ m a₀ : ℕ) (μp : 0<μ) (mp : 0 < m) (ap : 0<a₀) (H J balance C ε : ℝ)
    (hp : 0<H) (jp : 0<J) (bp : 0<balance) (cp : 0<C) (hε : 0<ε) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ X : ℝ in atTop, ∀ η (row : LaterWindowRow),
      η ∈ laterWindowInterval row → ∀ (M : ℕ), X^(laterWindowGridWidth row) ≤ (M:ℝ) →
      ∀ (l b : Fin 5) (cells : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (points : Finset (ℕ×ℕ))
        (sample : points → ℕ × 𝓞 K × 𝓞 K),
      let P := X^η
      (∀ z : points, z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
        (sample z).1=a₀*z.val.1) →
      (∀ z, X≤(sample z).1 ∧ balancedIntegralInput T θ μ balance (sample z)) →
      (∀ z, integralGridLabel T M (sample z)=((l,b),cells)) →
      (∀ z k, ‖T.σ k ((sample z).2.1:K)‖≤H*X^(η/5) ∧ ‖T.σ k ((sample z).2.2:K)‖≤J*X^((5-2*η)/5)) →
      (∀ z, (Algebra.norm ℤ (sample z).2.1).natAbs=z.val.2*m ∧
        ∀ k, comparable C ‖σ k ((sample z).2.1:K)‖ (P^(1/5:ℝ)) ∧
          comparable C ‖σ k ((sample z).2.2:K)‖ (X*P^(-2/5:ℝ))) →
      let j := (gridLayerIndex M X (4*laterWindowGridWidth row) 0.00001 cells.1 cells.2:ℝ)*0.00001
      let ρ := laterWindowExponents row η j
      0≤ρ 4 → cumulativeExponent ρ 0≤1 →
      (points.card:ℝ) ≤ B*X^((∑ k,cumulativeExponent ρ k)+ε) := by
  obtain ⟨γ,κ,γp,κp,κ1,loss,overhead⟩ := windowPrimeBudgetParameters ε hε
  choose highDegree high using fun cap : ℕ => gridProjectedLaterHighWindowStep T hf' θ model
    μ cap μp H J balance hp jp bp
  choose threeDegree three using fun cap : ℕ => gridProjectedLaterThreefoldWindowStep F hf T hf' θ model
    μ cap a₀ μp ap H J balance hp jp bp
  choose surfaceDegree surface using fun cap : ℕ => gridProjectedLaterTwofoldWindowStep F hf T f hf' θ model
    μ cap a₀ μp ap H J balance hp jp bp
  choose curveDegree B N hB curve using fun cap : ℕ => gridProjectedLaterCurveWindowStep F hf T f hf' θ model
    σ ord μ m cap a₀ μp mp ap H J balance C (ε/2) γ hp bp cp (half_pos hε) γp
  let required (_ e : ℕ) := max (highDegree e) (max (threeDegree e) (max (surfaceDegree e) (curveDegree e)))
  obtain ⟨roots,cols,D,scale,scale1,makeTree⟩ :=
    balancedProjectedGridTreeStart T f θ model μ μp H J balance hp jp bp 5 required
  let C₀ := max 6 ((range (D+1)).sup' (f := B) (nonempty_range_add_one : (range (D+1)).Nonempty))
  let N₀ := (range (D+1)).sup N
  have C₀pos : 0<C₀ := (by norm_num : (0:ℝ)<6).trans_le (le_max_left ..)
  obtain ⟨A,X₀,Apos,X₀le,count⟩ := gridProjectedRegularWindowCount (ι := ℕ×ℕ) (d := cols) D N₀ ε γ κ
    hε γp κp κ1 loss overhead
  refine ⟨A*roots*C₀+1,by positivity,?_⟩
  filter_upwards [(eventually_all_finset (range (D+1))).mpr (fun e _ => high e),
    (eventually_all_finset (range (D+1))).mpr (fun e _ => three e),
    (eventually_all_finset (range (D+1))).mpr (fun e _ => surface e),
    (eventually_all_finset (range (D+1))).mpr (fun e _ => curve e), gridPointTerminalPairs F hf,
    eventually_ge_atTop scale,eventually_gt_atTop X₀] with X highAt threeAt surfaceAt curveAt pointAt hscale hX
  intro η row window M mesh l b cells points sample P original balanceAt labels sizes comparableAt j ρ last top
  have big : 1<X := X₀le.trans_lt hX
  have xp : 0<X := zero_lt_one.trans big
  have mpos : 0<M := by exact_mod_cast (Real.rpow_pos_of_pos xp (laterWindowGridWidth row)).trans_le mesh
  obtain ⟨lo,hi⟩ := laterWindowRange row window
  have pw : X≤P := (Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_le big.le lo)
  obtain ⟨G,sameBox,box,dimension,height,sameCells,samples,stage,degree,colDegree,L,start,root,rootCount⟩ :=
    makeTree X η big.le (by linarith) (by linarith) M l b cells points sample balanceAt labels sizes
  have org (z : G.box) : z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
      (box.sample z).1=a₀*z.val.1 := by
    rw [samples z]
    exact original ⟨z.val,sameBox ▸ z.property⟩
  have cmp (z : G.box) : (Algebra.norm ℤ (box.sample z).2.1).natAbs=z.val.2*m ∧
      ∀ k, comparable C ‖σ k ((box.sample z).2.1:K)‖ (P^(1/5:ℝ)) ∧
        comparable C ‖σ k ((box.sample z).2.2:K)‖ (X*P^(-2/5:ℝ)) := by
    rw [samples z]
    exact comparableAt ⟨z.val,sameBox ▸ z.property⟩
  have eMem (i : ℕ) (hi : i≤5) : gridTreeDegree G i ∈ range (D+1) := mem_range.mpr (Nat.lt_succ_of_le (degree i hi))
  let leaf := C₀*X^(ε/2)
  have leaf6 : 6≤leaf := (le_max_left ..).trans (le_mul_of_one_le_right C₀pos.le (Real.one_le_rpow big.le (by positivity)))
  have leafPos : 0≤leaf := by positivity
  have gridHeight : G.H≤X^(2:ℝ) := by
    rw [height,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,pow_two]
    exact mul_le_mul_of_nonneg_right hscale xp.le
  let S (blocks : Fin 5 → Finset ℕ) (i : ℕ) (bad : ℤ) :=
    (cumulativeBlockPrimes blocks i).filter (fun p : ℕ => ¬(p:ℤ)∣bad)
  have makeExtra (u : G.box) (state : GridPatchState ℂ GridProjectedNode cols) :
      ∃ extra : ℤ, extra≠0 ∧ |(extra:ℝ)|≤X^(N₀:ℝ) ∧
        ∀ s : GridProjectedNode, state.1=some s → gridProjectedLabel G L s.1 u=s.2 →
        gridChartStateAt G 4 u (some s.1,state.2) → affineDimension s.1.1=1 →
        ∀ (blocks : Fin 5 → Finset ℕ) (bad : ℤ), extra ∣ bad → gridChartGoodAway G u (some s.1,state.2) bad →
        (∀ p ∈ S blocks 4 bad,p.Prime) → X^(ρ 0+γ/2)≤((∏ p ∈ S blocks 4 bad,p:ℕ):ℝ) →
        gridProjectedStrictChild G L s u 4 state.2 blocks ∨ ((gridProjectedClassPoints G L s u 4 blocks).card:ℝ)≤leaf := by
    by_cases incident : ∃ s : GridProjectedNode, state.1=some s ∧ gridProjectedLabel G L s.1 u=s.2 ∧
      gridChartStateAt G 4 u (some s.1,state.2) ∧ affineDimension s.1.1=1
    · obtain ⟨s,eq,lab,valid,dim⟩ := incident
      have info := valid
      obtain ⟨q,e,prime,_,_,_,_,_⟩ := info
      have same : q=s.1 := (Option.some.inj e).symm
      subst q
      let _ : s.1.1.IsPrime := prime
      let cap := gridTreeDegree G 4
      have mem := eMem 4 (by decide)
      have req := (stage 4 (by decide)).1.2.1
      have fits : curveDegree cap ≤ G.degree 4 := ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans req
      obtain ⟨extra,live,bound,solve⟩ := curveAt cap mem η row window M mpos l b (r := 5) G L box org cmp s u lab 4 state.2
        fits le_rfl valid dim ((stage 4 (by decide)).2 s.1)
      have extraHeight : |(extra:ℝ)|≤X^(N₀:ℝ) := by
        rw [Real.rpow_natCast]
        exact bound.trans (pow_le_pow_right₀ big.le (le_sup (f := N) mem))
      refine ⟨extra,live,extraHeight,?_⟩
      intro q eqQ _ _ _ blocks bad dvd good primeMembers product
      have same : q=s := Option.some.inj (eqQ.symm.trans eq)
      subst q
      have product' : X^(laterWindowExponents row η
          ((gridLayerIndex M X (4*laterWindowGridWidth row) 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001) 0+γ/2)≤
          ((∏ p ∈ S blocks 4 bad,p:ℕ):ℝ) := by simpa only [sameCells] using product
      rw [gridProjectedClassPoints_card G L s u lab]
      exact (solve blocks bad dvd good primeMembers product').imp id (fun count => count.trans
        (mul_le_mul_of_nonneg_right ((le_sup' B mem).trans (le_max_right ..)) (Real.rpow_nonneg xp.le _)))
    · exact ⟨1,one_ne_zero,by simpa using Real.one_le_rpow big.le (Nat.cast_nonneg N₀),
        fun s eq lab valid dim => (incident ⟨s,eq,lab,valid,dim⟩).elim⟩
  choose extra live extraHeight terminalCurve using makeExtra
  have countBox := count X hX G L start root dimension degree colDegree gridHeight ρ last top
    extra (fun u s => ⟨live u s,extraHeight u s⟩) leaf leafPos
  have raw := countBox (by
    intro blocks i u s V eq dim bad dvd good goodProj primes product
    obtain ⟨q,eqQ,label,state⟩ := eq ▸ (gridProjectedStageSpec G L start root blocks i.val (by omega) u).1
    have same : q=s := (Option.some.inj eqQ).symm
    subst q
    have info := state
    obtain ⟨R,eqR,prime,_,_,_,_,_⟩ := info
    have same : R=s.1 := (Option.some.inj eqR).symm
    subst R
    let _ : s.1.1.IsPrime := prime
    by_cases one : i=4
    · subst i
      exact terminalCurve u (some s,V) s rfl label state dim blocks bad dvd good
        (fun p hp => primes p (mem_filter.mp hp).1) product
    let cap := gridTreeDegree G i.val
    have room := stage i.val i.isLt
    have mem := eMem i.val (by omega)
    have weaker : X^(ρ i.rev) ≤ ((∏ p ∈ S blocks i.val bad,p:ℕ):ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le big.le (by linarith)).trans product
    by_cases two : i=3
    · subst i
      have fits : surfaceDegree cap ≤ G.degree 3 := ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans room.1.2.1
      have rev : (3:Fin 5).rev=1 := by decide
      have step : (3:Fin 5).val=3 := by decide
      have budget : X^(laterWindowExponents row η
          ((gridLayerIndex M X (4*laterWindowGridWidth row) 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001) 1)≤
          ((∏ p ∈ S blocks 3 bad,p:ℕ):ℝ) := by simpa only [sameCells,rev,step,ρ,j] using weaker
      have resolved := surfaceAt cap mem P pw row η window M mesh l b G L box org s u label 3 V blocks
        fits le_rfl state dim room.1.2.2 (room.2 s.1) bad good goodProj primes budget
      rw [gridProjectedClassPoints_card G L s u label]
      exact resolved.imp id (fun h => ((Nat.cast_le (α := ℝ)).mpr h.2).trans leaf6)
    by_cases three : i=2
    · subst i
      have fits : threeDegree cap ≤ G.degree 2 := ((le_max_left ..).trans (le_max_right ..)).trans room.1.2.1
      have rev : (2:Fin 5).rev=2 := by decide
      have step : (2:Fin 5).val=2 := by decide
      have budget : X^(laterWindowExponents row η j 2) ≤ ((∏ p ∈ S blocks 2 bad,p:ℕ):ℝ) := by
        simpa only [rev,step,ρ] using weaker
      have j0 : 0 ≤ j := by dsimp [j]; positivity
      have resolved := threeAt cap mem P pw row η j window j0 M mesh l b G L box org s u label 2 V blocks
        fits le_rfl state dim (room.2 s.1) bad good (S blocks 2 bad) (filter_subset _ _)
        (fun p hp => primes p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2) budget
      rw [gridProjectedClassPoints_card G L s u label]
      exact resolved.imp id (fun h => ((Nat.cast_le (α := ℝ)).mpr h.2).trans leaf6)
    have fit : highDegree cap ≤ G.degree i.val := (le_max_left ..).trans room.1.2.1
    have rank : affineDimension s.1.1=i.rev.val+1 := by
      rw [dim,Fin.val_rev]
      have := i.isLt
      omega
    have highRank : i.rev=3 ∨ i.rev=4 := by
      have h2 : i.val≠2 := fun h => three (Fin.ext h)
      have h3 : i.val≠3 := fun h => two (Fin.ext h)
      have h4 : i.val≠4 := fun h => one (Fin.ext h)
      have := i.isLt
      have range : i.val=0 ∨ i.val=1 := by omega
      rcases range with h | h
      · have eq : i=0 := Fin.ext h
        rw [eq]
        exact Or.inr (by decide)
      · have eq : i=1 := Fin.ext h
        rw [eq]
        exact Or.inl (by decide)
    exact Or.inl (highAt cap mem row η j window M mesh l b G L box s u label i.val V blocks
      fit le_rfl state i.rev highRank rank (room.2 s.1) bad good (S blocks i.val bad) (filter_subset _ _)
        (fun p hp => primes p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2) weaker)) (by
    intro Q s prime dim on
    let ps := Q.image (fun v : G.box => v.val)
    have cardEq : ps.card=Q.card := card_image_of_injective Q Subtype.val_injective
    have bound := pointAt P pw a₀ ap T f θ model μ μp G.vars G.a G.b l b s.1.1 dim (↑ps : Set (ℕ×ℕ))
      (by intro q hq; obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_coe.mp hq); exact (org v).1)
      (by
        intro q hq
        obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_coe.mp hq)
        have axes := G.axes v v.property
        obtain ⟨a,b,inc⟩ := gridChartBalancedIncidence box bp v
        refine ⟨G.dir v,(box.sample v).2.1,(box.sample v).2.2,(box.content v).1,(box.content v).2,
          (on v hv).1.1,axes.1,axes.2,a,b,?_,box.leftRep v,box.rightRep v⟩
        rw [← (org v).2]
        exact inc)
    rw [Set.ncard_coe_finset,cardEq] at bound
    exact ((Nat.cast_le (α := ℝ)).mpr bound.2).trans leaf6)
  have aux := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rootCount) Apos.le
  calc
    (points.card:ℝ) = G.box.card := by rw [sameBox]
    _ ≤ A*(univ.image start).card*leaf*X^((∑ k,cumulativeExponent ρ k)+ε/2) := raw
    _ ≤ A*roots*leaf*X^((∑ k,cumulativeExponent ρ k)+ε/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux leafPos) (by positivity)
    _ = A*roots*C₀*X^((∑ k,cumulativeExponent ρ k)+ε) := by
      dsimp only [leaf]
      rw [show (∑ k,cumulativeExponent ρ k)+ε=ε/2+((∑ k,cumulativeExponent ρ k)+ε/2) by ring,
        Real.rpow_add xp (ε/2) ((∑ k,cumulativeExponent ρ k)+ε/2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end SquareFreeQuintic
