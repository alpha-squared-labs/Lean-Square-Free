/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldFixedParent
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldMovingParent
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldLayeredParent
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldLargeParent

/-! Exhaustion of the full-projection threefold rows in both windows. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

set_option maxRecDepth 10000 in
private theorem finiteThreefoldDegrees : ∀ (upper : Bool) (a : Fin 7) (s : Fin 8), 0<a.val → 0<s.val →
    (a.val=1 ∧ s.val ≤ 4) ∨ (s.val=1 ∧ (a.val=2 ∨ a.val=3 ∨ a.val=4)) ∨
    (∃ i : Fin 12, (threefoldLayeredRow upper i).leftDegree=a.val ∧ (threefoldLayeredRow upper i).rightDegree=s.val) ∨
    ((s.val=1 ∧ 7 ≤ a.val) ∨ (2 ≤ s.val ∧ 9 ≤ a.val+s.val) ∨ (a.val+s.val=7 ∧ 4 ≤ s.val) ∨ (a.val+s.val=8 ∧ 3 ≤ s.val)) := by
  decide +kernel

/-- Every positive projected bidegree is covered by a fixed, moving,
finite layered, or large-bidegree row. -/
theorem threefoldProjectionBidegrees (upper : Bool) (a s : ℕ) (pa : 0<a) (ps : 0<s) :
    (a=1 ∧ s ≤ 4) ∨ (s=1 ∧ (a=2 ∨ a=3 ∨ a=4)) ∨
    (∃ i : Fin 12, (threefoldLayeredRow upper i).leftDegree=a ∧ (threefoldLayeredRow upper i).rightDegree=s) ∨
    threefoldLargeBidegree a s := by
  by_cases high : threefoldLargeBidegree a s
  · exact Or.inr (Or.inr (Or.inr high))
  unfold threefoldLargeBidegree at high
  exact finiteThreefoldDegrees upper ⟨a,by omega⟩ ⟨s,by omega⟩ pa ps

/-- At the actual three-dimensional prime budget, every full-projection
parent is cut. The positive bidegree and the defining equation are obtained
from the generic point of the same parent. -/
theorem gridChartThreefoldFullDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η j : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(windowParentRowExponents row η j 2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → fullProjections D 3 → GridChartBranchCoordinates T G C l b D →
      gridChartStrictChild G u i C V blocks := by
  obtain ⟨fixedDegree,atFixed⟩ := gridChartThreefoldFixedDrop T θ model μ cap H J balance hp jp bp
  obtain ⟨movingDegree,atMoving⟩ := gridChartThreefoldMovingDrop T θ model μ cap H J balance hp jp bp
  obtain ⟨layeredDegree,atLayered⟩ := gridChartThreefoldLayeredDrop T θ model μ cap H J balance hp jp bp
  obtain ⟨largeDegree,atLarge⟩ := gridChartThreefoldLargeDrop T θ model μ cap H J balance hp jp bp
  refine ⟨max fixedDegree (max movingDegree (max layeredDegree largeDegree)),?_⟩
  filter_upwards [atFixed,atMoving,atLayered,atLarge] with X fixed moving layered large
  intro η j row range M mesh l b ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop prod D roots full coords
  let I : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨_,a,s,P,pa,ps,eqn⟩ := pairedSectionExists D (Or.inr rfl) full I
  let upper := match row with | .low => false | .middle k => (middleWindowRows k).upper
  let ρ := windowParentRowExponents row η j 2
  have fixedDrop (h : threefoldFixedWindowRow a s (pairedField D I=⊤) ρ) : gridChartStrictChild G u i C V blocks :=
    fixed η j row range M mesh l b G box i u C V blocks (by omega) capParent state dim spanCols
      bad good S subset primes cop prod D roots full coords ⟨I,P,a,s,eqn,h⟩
  have movingDrop (h : sectionEquation D I P 3 1 ∨ (upper=true ∧ birationalSection D I P 2 1)) :
      gridChartStrictChild G u i C V blocks :=
    moving η j row range M mesh l b G box i u C V blocks (by omega) capParent state dim spanCols
      bad good S subset primes cop prod D roots full coords ⟨I,P,h.imp id (fun ⟨up,bir⟩ => ⟨by
        cases row with
        | low => exact (Bool.false_ne_true up).elim
        | middle k => exact up, bir⟩)⟩
  rcases threefoldProjectionBidegrees upper a s pa ps with ⟨one,small⟩ | ⟨rfl,rfl|rfl|rfl⟩ | ⟨k,left,right⟩ | high
  · exact fixedDrop (Or.inl ⟨one,ps,small⟩)
  · by_cases bir : pairedField D I=⊤
    · by_cases up : upper=true
      · exact movingDrop (Or.inr ⟨up,eqn,bir⟩)
      · have threshold : 0.06725 ≤ ρ := by
          refine le_trans ?_ (windowParentThreefoldLowerBound row η j)
          cases row with
          | low => norm_num
          | middle k => simp only [ite_eq_right (show (middleWindowRows k).upper ≠ true from up),le_refl]
        exact fixedDrop (Or.inr ⟨rfl,Or.inl ⟨rfl,Or.inr threshold⟩⟩)
    · exact fixedDrop (Or.inr ⟨rfl,Or.inl ⟨rfl,Or.inl bir⟩⟩)
  · exact movingDrop (Or.inl eqn)
  · exact fixedDrop (Or.inr ⟨rfl,Or.inr rfl⟩)
  · exact layered η j row range M mesh l b G box i u C V blocks (by omega) capParent state dim spanCols
      bad good S subset primes cop prod D roots full coords ⟨I,P,k,by
        change sectionEquation D I P (threefoldLayeredRow upper k).leftDegree (threefoldLayeredRow upper k).rightDegree
        rwa [left,right]⟩
  · exact large η j row range M mesh l b G box i u C V blocks (by omega) capParent state dim spanCols
      bad good S subset primes cop prod D roots full coords ⟨I,P,a,s,eqn,high⟩

end
end SquareFreeQuintic
