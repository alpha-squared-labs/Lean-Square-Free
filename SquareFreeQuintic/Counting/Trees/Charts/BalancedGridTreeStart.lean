/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Trees.Charts.ChartIncidenceRoot

/-! The initial chart tree of an actual balanced grid box. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
open scoped NumberField Classical
noncomputable section

/-- The degree cap, monomial columns and root bound precede all boxes.
Take primitive representatives of the two pivot-first integer blocks in
the original coordinates. Every balanced row occurs in the initial cover. -/
theorem balancedGridTreeStartBounded {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (θ : 𝓞 K) (model : RootModel f θ) (μ : ℕ) (μp : 0<μ)
    (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance)
    (stages : ℕ) (required : ℕ → ℕ → ℕ) :
    ∃ (rootCount columns degreeCap : ℕ) (height : ℝ), 1≤height ∧
      ∀ (X η : ℝ), 1≤X → 0≤η → η≤5 → ∀ (M : ℕ) (l b : Fin 5) (cells : (Fin 4 → ℤ) × (Fin 4 → ℤ))
      {ι : Type} (points : Finset ι) (sample : points → ℕ × 𝓞 K × 𝓞 K),
      (∀ z, X≤(sample z).1 ∧ balancedIntegralInput T θ μ balance (sample z)) →
      (∀ z, integralGridLabel T M (sample z)=((l,b),cells)) →
      (∀ z k, ‖T.σ k ((sample z).2.1:K)‖ ≤ H*X^(η/5) ∧
        ‖T.σ k ((sample z).2.2:K)‖ ≤ J*X^((5-2*η)/5)) →
      ∃ (G : GridChartTree ι columns) (sameBox : G.box=points)
        (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        G.dimension=5 ∧ G.H=height*X ∧ box.cells=cells ∧
        (∀ z : G.box, box.sample z=sample ⟨z.val,sameBox ▸ z.property⟩) ∧
        (∀ i<stages, (max 3 (gridTreeDegree G i) ≤ G.degree i ∧ required i (gridTreeDegree G i) ≤ G.degree i) ∧
          ∀ C (P : MvPolynomial (Fin 8) ℂ), P.totalDegree≤G.degree i →
            ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) ∧
        (∀ i ≤ stages, gridTreeDegree G i ≤ degreeCap) ∧
        (∀ i < stages, G.degree i ≤ degreeCap) ∧
        ∃ L : List GridChartPiece, L.length≤rootCount ∧ ∀ u : G.box,
          gridChartStateAt G 0 u (L.find? (fun C => decide (onGridPatch G.vars G.a G.b C.1 C.2 (G.dir u))),⊥) := by
  classical
  obtain ⟨count,initial,roots⟩ := gridIncidenceTreeStart
  obtain ⟨degree,stage⟩ := gridChartStageDegrees 5 initial required
  let cap := (range stages).sup degree
  let pathCap := (range (stages+1)).sup (pathDegreeBudget 8 degree 0 5 initial)
  let degreeCap := max cap pathCap
  obtain ⟨d,cols,degreeCols,spanCols⟩ := gridStageColumnFamily cap
  obtain ⟨E,hE,coord⟩ := T.coordinates_bound
  let H₀ := max 1 (E*max H J)
  have one : 1≤H₀ := le_max_left ..
  refine ⟨count,d,degreeCap,H₀,one,?_⟩
  intro X η x1 lo hi M l b cells ι points sample balanced label size
  have xp := zero_lt_one.trans_le x1
  have ep := zero_lt_one.trans_le hE
  let α (z : points) := (sample z).2.1
  let β (z : points) := (sample z).2.2
  have axes (z : points) : integralGridAxis T (α z)=l ∧ integralGridAxis T (β z)=b :=
    Prod.ext_iff.mp (congrArg Prod.fst (label z))
  have nonzero (z : points) : α z≠0 ∧ β z≠0 := by
    obtain ⟨_,p,q,pp,qp,bal⟩ := (balanced z).2
    have live (a : 𝓞 K) (v : ℝ) (vp : 0<v) (lower : v/balance≤‖T.σ 0 (a:K)‖) : a≠0 := by
      rintro rfl
      exact (div_pos vp bp).not_ge (by simpa using lower)
    exact ⟨live _ p pp (bal 0).1.1,live _ q qp (bal 0).2.1⟩
  have primitive (a : 𝓞 K) (o : Fin 5) (ax : integralGridAxis T a=o) (nz : a≠0) :
      ∃ (s : ℤ) (p : PrimitiveGridBlock), s≠0 ∧ p.val 0≠0 ∧
        ∀ k,s*p.val k=T.coord a (Equiv.swap 0 o k) := by
    have leading : T.coord a o≠0 := ax ▸ integralGridAxisNeZero T a nz
    have nonzero : (fun k => T.coord a (Equiv.swap 0 o k)) ≠ 0 := by
      intro h
      exact leading (by simpa using congrFun h 0)
    obtain ⟨s,hs,p,rep⟩ := primitiveGridLift _ nonzero
    refine ⟨s,p,hs,fun van => leading ?_,fun k => (rep k).symm⟩
    simpa [van] using rep 0
  choose s a sa a0 arep using fun z => primitive (α z) l (axes z).1 (nonzero z).1
  choose t b' sb b0 brep using fun z => primitive (β z) b (axes z).2 (nonzero z).2
  let unit : PrimitiveGridBlock := ⟨fun _ => 1,by decide⟩
  let dir (z : ι) : PrimitiveGridBlock × PrimitiveGridBlock :=
    if hz : z∈points then (a ⟨z,hz⟩,b' ⟨z,hz⟩) else (unit,unit)
  have actual (z : points) : dir z=(a z,b' z) := by simp [dir,z.property]
  have heightRep (v : 𝓞 K) (o : Fin 5) (g : ℤ) (p : PrimitiveGridBlock) (nz : g≠0)
      (rep : ∀ k,g*p.val k=T.coord v (Equiv.swap 0 o k)) (q h : ℝ) (qh : q≤1) (hh : 0<h) (bound : h ≤ max H J)
      (sizes : ∀ k,‖T.σ k (v:K)‖≤h*X^q) (k : Fin 5) : |(p.val k:ℝ)|≤H₀*X := by
    have oneG : (1:ℝ)≤|(g:ℝ)| := by exact_mod_cast Int.one_le_abs nz
    have r : (g:ℝ)*(p.val k:ℝ)=(T.coord v (Equiv.swap 0 o k):ℝ) := by exact_mod_cast rep k
    calc
      _ ≤ |(T.coord v (Equiv.swap 0 o k):ℝ)| := by
        rw [← r,abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) oneG
      _ ≤ E*(h*X^q) := coord v (h*X^q) (by positivity) sizes _
      _ ≤ H₀*X := by
        rw [← mul_assoc]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left bound ep.le).trans (le_max_right ..))
          (by simpa using Real.rpow_le_rpow_of_exponent_le x1 qh) (by positivity) (zero_lt_one.trans_le one).le
  let G : GridChartTree ι d := {
    box := points
    dir := dir
    vars := (finSumFinEquiv (m := 4) (n := 4)).symm
    a := 0
    b := 0
    H := H₀*X
    one_le := one_le_mul_of_one_le_of_one_le one x1
    axes := fun z hz => by rw [show dir z=(a ⟨z,hz⟩,b' ⟨z,hz⟩) from actual ⟨z,hz⟩]; exact ⟨a0 ⟨z,hz⟩,b0 ⟨z,hz⟩⟩
    height := fun z hz k => by
      let p : points := ⟨z,hz⟩
      rw [show dir z=(a p,b' p) from actual p]
      exact ⟨heightRep (α p) l _ _ (sa p) (arep p) _ H (by linarith) hp (le_max_left ..) (fun i => (size p i).1) k,
        heightRep (β p) b _ _ (sb p) (brep p) _ J (by linarith) jp (le_max_right ..) (fun i => (size p i).2) k⟩
    dimension := 5
    initialDegree := initial
    degree := degree
    columns := fun i _ => cols (degree i)
    column_degree := fun i _ => degreeCols (degree i) }
  let box : GridChartBalancedBox T G θ μ M X η H J balance l b := {
    sample := sample
    content := fun z => (s z,t z)
    cells := cells
    balanced := balanced
    label := label
    leftRep := fun z k => by change s z*(dir z).1.val k = _; rw [actual z]; exact arep z k
    rightRep := fun z k => by change t z*(dir z).2.val k = _; rw [actual z]; exact brep z k
    height := size }
  refine ⟨G,rfl,box,rfl,rfl,rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨stage i,fun _ P h => spanCols (degree i) (Finset.le_sup (Finset.mem_range.mpr hi)) P h⟩
  · intro i hi
    have small : gridTreeDegree G i ≤ pathCap :=
      Finset.le_sup (f := pathDegreeBudget 8 degree 0 5 initial) (mem_range.mpr (Nat.lt_succ_of_le hi))
    exact small.trans (le_max_right ..)
  · intro i hi
    have small : G.degree i ≤ cap := Finset.le_sup (mem_range.mpr hi)
    exact small.trans (le_max_left ..)
  · apply roots T f θ model μ μp G le_rfl le_rfl l b
    intro z hz
    let u : G.box := ⟨z,hz⟩
    have e := gridChartBalancedIncidence box bp u
    exact ⟨(box.sample u).1,(box.sample u).2.1,(box.sample u).2.2,(box.content u).1,(box.content u).2,
      e.1,e.2.1,e.2.2,box.leftRep u,box.rightRep u⟩

/-- The ambient starting cover of a balanced grid box. -/
theorem balancedGridTreeStart {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (θ : 𝓞 K) (model : RootModel f θ) (μ : ℕ) (μp : 0<μ)
    (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance)
    (stages : ℕ) (required : ℕ → ℕ → ℕ) :
    ∃ (rootCount columns : ℕ) (height : ℝ), 1≤height ∧
      ∀ (X η : ℝ), 1≤X → 0≤η → η≤5 → ∀ (M : ℕ) (l b : Fin 5) (cells : (Fin 4 → ℤ) × (Fin 4 → ℤ))
      {ι : Type} (points : Finset ι) (sample : points → ℕ × 𝓞 K × 𝓞 K),
      (∀ z, X≤(sample z).1 ∧ balancedIntegralInput T θ μ balance (sample z)) →
      (∀ z, integralGridLabel T M (sample z)=((l,b),cells)) →
      (∀ z k, ‖T.σ k ((sample z).2.1:K)‖ ≤ H*X^(η/5) ∧
        ‖T.σ k ((sample z).2.2:K)‖ ≤ J*X^((5-2*η)/5)) →
      ∃ (G : GridChartTree ι columns) (sameBox : G.box=points)
        (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        G.dimension=5 ∧ G.H=height*X ∧ box.cells=cells ∧
        (∀ z : G.box, box.sample z=sample ⟨z.val,sameBox ▸ z.property⟩) ∧
        (∀ i<stages, (max 3 (gridTreeDegree G i) ≤ G.degree i ∧ required i (gridTreeDegree G i) ≤ G.degree i) ∧
          ∀ C (P : MvPolynomial (Fin 8) ℂ), P.totalDegree≤G.degree i →
            ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) ∧
        ∃ L : List GridChartPiece, L.length≤rootCount ∧ ∀ u : G.box,
          gridChartStateAt G 0 u (L.find? (fun C => decide (onGridPatch G.vars G.a G.b C.1 C.2 (G.dir u))),⊥) := by
  obtain ⟨count,d,_,height,one,boxes⟩ :=
    balancedGridTreeStartBounded T f θ model μ μp H J balance hp jp bp stages required
  refine ⟨count,d,height,one,?_⟩
  intro X η hX e0 e5 M l b cells ι points sample balanced label sizes
  obtain ⟨G,same,box,dim,ht,cl,rows,stage,_,_,roots⟩ :=
    boxes X η hX e0 e5 M l b cells points sample balanced label sizes
  exact ⟨G,same,box,dim,ht,cl,rows,stage,roots⟩

end
end SquareFreeQuintic
