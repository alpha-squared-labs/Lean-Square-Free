/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartPointTerminal
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection

/-! Early stopping at a constant input on a parent of any dimension. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- If the generic time is constant, the same constant is the input at
every actual integral row on the parent. -/
theorem gridChartBranchInputConstant {K ι : Type} [Field K] [NumberField K] {d : ℕ}
    {T : IntegralEmbeddingChart K 5} {G : GridChartTree ι d} {f : IntPoly} {θ : 𝓞 K} (model : RootModel f θ)
    {μ M : ℕ} (μp : 0<μ) {X η H J balance : ℝ} {l b : Fin 5}
    (box : GridChartBalancedBox T G θ μ M X η H J balance l b) (bp : 0<balance)
    (I : GridChartPiece) [I.1.IsPrime] (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I.1)))
    (coords : GridChartBranchCoordinates T G I l b D) (roots : ∀ i,D.θ i=T.σ i (θ:K))
    (c : ℂ) (constant : algebraMap ℂ _ c = D.n) (z : G.box)
    (onI : ∀ P ∈ I.1,eval (gridAffineRatios G.vars G.a G.b (G.dir z)) P = 0) :
    ((box.sample z).1:ℂ) = c := by
  let K₀ := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I.1)
  let w := genericPoint I.1
  let A := gridChartForms G.a (G.vars.symm ∘ Sum.inl) (integralGridMatrix T l)
  let B := gridChartForms G.b (G.vars.symm ∘ Sum.inr) (integralGridMatrix T b)
  let U (k : Fin 5) := A k^2*B k
  let e := coords.leftScale^2*coords.rightScale
  have form (k : Fin 5) : aeval w (U k) = e*(D.a k^2*D.b k) := by
    dsimp only [U,w,A,B,e]
    rw [map_mul,map_pow,coords.left,coords.right]
    ring
  have form0 : aeval w (U 0) = e := by rw [form,D.normalized.1,D.normalized.2]; simp
  let E : MvPolynomial (Fin 8) ℂ := C (c-D.θ 0)*(U 1-U 0)-C (D.θ 0-D.θ 1)*U 0
  have generic : aeval w E = 0 := by
    simp only [E,map_sub,map_mul,aeval_C,constant,form0,form 1]
    rw [show (D.n-algebraMap ℂ K₀ (D.θ 0))*(e*(D.a 1^2*D.b 1)-e)=
        e*((D.n-algebraMap ℂ K₀ (D.θ 0))*D.a 1^2*D.b 1)-
          e*(D.n-algebraMap ℂ K₀ (D.θ 0)) by ring,D.incidence 1]
    ring
  let p := gridAffineRatios (F := ℂ) G.vars G.a G.b (G.dir z)
  let r := fun k => eval p (U k)
  have value : (c-D.θ 0)*(r 1-r 0) = (D.θ 0-D.θ 1)*r 0 := by
    have van := onI E ((aeval_genericPoint_eq_zero_iff I.1 E).mp generic)
    exact sub_eq_zero.mp (by simpa only [E,p,r,map_mul,map_sub,eval_C] using van)
  have point := gridChartBalancedIncidence box bp z
  have axis := G.axes z z.property
  obtain ⟨live,formula⟩ := gridChartInputValue T f θ model μ (box.sample z).1 μp (box.sample z).2.1 (box.sample z).2.2
    point.1 point.2.1 point.2.2 G.vars G.a G.b l b (G.dir z) axis.1 axis.2
    (box.content z).1 (box.content z).2 (box.leftRep z) (box.rightRep z)
  have ratio : (D.θ 0-D.θ 1)*r 0/(r 1-r 0)=c-D.θ 0 := (div_eq_iff live).mpr value.symm
  change ((box.sample z).1:ℂ)=T.σ 0 (θ:K)+(T.σ 0 (θ:K)-T.σ 1 (θ:K))*r 0/(r 1-r 0) at formula
  rw [← roots 0,← roots 1,ratio] at formula
  calc
    _ = D.θ 0+(c-D.θ 0) := formula
    _ = c := by ring

/-- A parent of any dimension with algebraic time contributes at most six
original dyadic prime-square pairs. The bound is uniform over all parents
and all of their cumulative classes. -/
theorem gridChartConstantInputPairs (F : IntPoly) (hf : IrreducibleQuintic F) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → ∀ a₀ : ℕ,0<a₀ →
    ∀ {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5) {f : IntPoly}
      (θ : 𝓞 K) (_model : RootModel f θ) (μ M : ℕ), 0<μ →
    ∀ (η H J balance : ℝ), 0<balance → ∀ (l b : Fin 5) {d : ℕ} (G : GridChartTree (ℕ×ℕ) d)
      (box : GridChartBalancedBox T G θ μ M X η H J balance l b) (I : GridChartPiece) [I.1.IsPrime]
      (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I.1))),
      GridChartBranchCoordinates T G I l b D → (∀ i,D.θ i=T.σ i (θ:K)) → ¬Transcendental ℂ D.n →
    ∀ S : Set (ℕ×ℕ), S ⊆ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) →
      (∀ q∈S, ∃ hz : q ∈ G.box, (box.sample ⟨q,hz⟩).1=a₀*q.1 ∧
        (∀ g∈I.1,eval (gridAffineRatios G.vars G.a G.b (G.dir q)) g=0)) → S.Finite ∧ S.ncard≤6 := by
  filter_upwards [windowPairsOverInputs F hf] with X bound P hp a₀ ha K _ _ T f θ model μ M μp
    η H J balance bp l b d G box I prime D coords roots constant S sub samples
  rcases S.eq_empty_or_nonempty with rfl | ⟨p,mem⟩
  · simp
  have algebraic : IsAlgebraic ℂ D.n := Classical.not_not.mp constant
  obtain ⟨c,hc⟩ := algebraic.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := ℂ) (IsAlgClosed.splits _)
  have time (q : ℕ×ℕ) (hq : q ∈ S) : ((a₀*q.1:ℕ):ℂ) = c := by
    obtain ⟨hz,theInput,onI⟩ := samples q hq
    rw [← theInput]
    exact gridChartBranchInputConstant model μp box bp I D coords roots c hc ⟨q,hz⟩ onI
  obtain ⟨finite,count⟩ := bound P hp a₀ ha {a₀*p.1} (Set.finite_singleton _)
  have included : S ⊆ {q | q ∈ divisionPairs F X (fun k => P≤(k:ℝ) ∧ (k:ℝ)<2*P) ∧ a₀*q.1∈({a₀*p.1}:Set ℕ)} := by
    intro q hq
    exact ⟨sub hq,by exact_mod_cast (time q hq).trans (time p mem).symm⟩
  exact ⟨finite.subset included,(Set.ncard_le_ncard included finite).trans (by simpa using count)⟩

end
end SquareFreeQuintic
