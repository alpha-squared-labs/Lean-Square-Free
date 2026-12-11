/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.SurfaceDirectParent
public import SquareFreeQuintic.Counting.Windows.Surfaces.SurfaceShortLatticeParent
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverLowTiltTree
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverSmallTree
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverHorizontalTree
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricModels

/-! Direct and full-projection surface rows on the original cumulative class. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem fullSurfaceWindowRowsFinite : Finite LowMiddleWindowRow := by
  let code : LowMiddleWindowRow → Option (Fin 9) := fun
    | .low => none
    | .middle i => some i
  exact Finite.of_injective code (by
    intro a b h
    cases a <;> cases b <;> simp_all [code])

set_option maxHeartbeats 1500000 in
/-- Every full-projection surface in the low and middle windows admits a strict
cut on the actual cumulative class. -/
theorem gridChartFullSurfaceDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H balance : ℝ) (hp : 0 < H) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), 0 < M → X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (box : GridChartBalancedBox T G θ μ M X η H H balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1 = 2 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p ∈ S,p.Prime) → (∀ p ∈ S,¬(p:ℤ) ∣ bad) →
      let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001
      X^(windowParentRowExponents row η j 1) ≤ ((∏ p ∈ S,p:ℕ):ℝ) →
      ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1))),
      (∀ k, D.θ k=T.σ k (θ:K)) → fullProjections D 2 → GridChartBranchCoordinates T G C l b D →
      gridChartStrictChild G u i C V blocks := by
  classical
  obtain ⟨directDegree,direct⟩ := gridChartSurfaceDirectDrop T θ model μ cap H balance hp bp
  obtain ⟨lowDegree,low⟩ := planeDoubleCoverLowTiltTreeDrop T θ μ cap H hp
  obtain ⟨smallDegree,small⟩ := planeDoubleCoverSmallTreeDrop T θ model μ cap balance H bp hp
  obtain ⟨horizontalDegree,horizontal⟩ := planeDoubleCoverHorizontalTreeDrop T θ μ cap H hp
  let _ : Finite LowMiddleWindowRow := fullSurfaceWindowRowsFinite
  let _ : Fintype LowMiddleWindowRow := Fintype.ofFinite _
  choose rayDegree ray using fun row : LowMiddleWindowRow => gridChartShortLatticeSurfaceDropAt T θ μ cap H balance hp bp row
  let other := (univ : Finset LowMiddleWindowRow).sup rayDegree
  let degree := max directDegree (max other (max lowDegree (max smallDegree horizontalDegree)))
  refine ⟨degree,?_⟩
  filter_upwards [direct,low,small,horizontal,eventually_all.mpr ray] with X direct low small horizontal ray
  intro η row window M mpos mesh l b ι d r G box i u C prime V blocks room stage state dim span
    bad good S sub primes avoids j prod D roots full coords
  have cdeg : affineDegree C.1 ≤ cap := by
    obtain ⟨Q,eqn,_,_,bound,_,_,_⟩ := state
    obtain rfl := Option.some.inj eqn
    exact bound.trans (by exact_mod_cast stage)
  have useDirect := direct η row window M mpos mesh l b G box i u C V blocks (by dsimp [degree] at room; omega)
    stage state dim span bad good S sub primes avoids prod D roots full coords
  by_cases directRow : ∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 1 ∨
      birationalSection D I P 1 2 ∨ sectionEquation D I P 1 3
  · exact useDirect (Or.inl directRow)
  have noDirect (I : Fin 3 ↪ Fin 5) (s : ℕ) (pos : 0 < s) (le : s ≤ 3) (P : BiPoly 3) :
      ¬birationalSection D I P 1 s := by
    intro cut
    have cases : s=1 ∨ s=2 ∨ s=3 := by omega
    rcases cases with rfl | rfl | rfl
    · exact directRow ⟨I,P,Or.inl cut⟩
    · exact directRow ⟨I,P,Or.inr (Or.inl cut)⟩
    · exact directRow ⟨I,P,Or.inr (Or.inr cut.1)⟩
  obtain ⟨e,mixed,vol⟩ := existsMixedDegrees D full.1
  by_cases unit : e 0 = 1
  · exact useDirect (Or.inr ⟨e,mixed,unit⟩)
  have useRay (budget : ShortLatticeSurfaceRowBudget row e) : gridChartStrictChild G u i C V blocks := by
    let q : GridChartShortLatticeSurfaceCase T θ μ cap H balance row X :=
      { ι := ι, d := d, r := r, M := M, mesh := mpos, η := η, window := window, l := l, b := b
        tree := G, box := box, stage := i, centre := u, parent := C, prime := prime, V := V, blocks := blocks
        state := state, dimension := dim, degreeBound := cdeg, spanColumns := span, bad := bad, good := good
        primes := S, subset := sub, primeMembers := primes, avoids := avoids, product := prod
        branch := D, coordinates := coords, profile := e, mixed := mixed, volume := vol
        budget := budget }
    have roomRay : rayDegree row ≤ G.degree i :=
      (Finset.le_sup (f := rayDegree) (mem_univ row)).trans (by dsimp [degree] at room; omega)
    exact ray row q roomRay
  by_cases high : 3 ≤ e 0
  · exact useRay (highSurfaceShortLatticeBudget D full mixed high noDirect row)
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let F₀ := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)
  obtain ⟨finite,leftDegree,s,P,_,sp,sectionEq⟩ := pairedSectionExists D (Or.inl rfl) full I
  let _ : Module.Finite (pairedField D I) F₀ := finite
  have epos : 0 < e 0 := (Nat.mul_pos Module.finrank_pos sp).trans_le
    (surfaceProjectionIntersectionBounds D I full mixed sectionEq).1
  have two : e 0 = 2 := by omega
  obtain ⟨δ,proj,eqn⟩ := surfaceLeftCompleteDegree D full mixed
  have choices : δ = 1 ∨ δ = 2 ∧ Module.finrank (blockField D.a) F₀ = 1 := by
    change e 0 = Module.finrank (blockField D.a) F₀ * δ at eqn
    rw [two] at eqn
    have dp : 0 < δ := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at eqn
    have rank : 0 < Module.finrank (blockField D.a) F₀ := by
      by_contra! h; simp [Nat.eq_zero_of_le_zero h] at eqn
    have δhi := Nat.le_mul_of_pos_left δ rank
    rw [←eqn] at δhi
    rcases (show δ = 1 ∨ δ = 2 by omega) with rfl | rfl
    · exact Or.inl rfl
    · have exactProduct : 2 = Module.finrank (blockField D.a) F₀ * 2 := eqn
      exact Or.inr ⟨rfl,by omega⟩
  rcases choices with rfl | ⟨rfl,bir⟩
  swap
  · have birational := IntermediateField.finrank_eq_one_iff_eq_top.mp bir
    have excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 2 :=
      fun ⟨I,P,h⟩ => noDirect I 2 (by decide) (by decide) P h
    exact useRay (shortLatticeSurfaceRowBudgetOfModels row e
      (fun _ => Or.inr (Or.inl (quadricModels D e full mixed proj birational excluded)))
      (fun _ => middleQuadricSurfaceAlternatives D full mixed proj birational excluded))
  obtain ⟨a,ap,⟨chart⟩⟩ := planeDoubleCoverSectionChart D full mixed two proj
  have age : 2 ≤ a := by
    by_contra! tiny
    have one : a = 1 := by omega
    have cutEquation : sectionEquation D chart.idx chart.P 1 2 := one ▸ chart.sectionEq
    have bir := (planeDoubleCoverProjection D full mixed two proj chart.idx (by decide : 0 < 2) cutEquation).2
    exact noDirect chart.idx 2 (by decide) (by decide) chart.P ⟨cutEquation,bir⟩
  let sample (z : ι) : ℕ × 𝓞 K × 𝓞 K := if hz : z ∈ G.box then box.sample ⟨z,hz⟩ else (0,0,0)
  let content (z : ι) : ℤ × ℤ := if hz : z ∈ G.box then box.content ⟨z,hz⟩ else (0,0)
  let n z := (sample z).1
  let α z := (sample z).2.1
  let β z := (sample z).2.2
  let c z := (content z).1
  let g z := (content z).2
  have balanced (z) (hz : z ∈ G.box) : X ≤ n z ∧ balancedIntegralInput T θ μ balance (n z,α z,β z) := by
    simpa [n,α,β,sample,hz] using box.balanced ⟨z,hz⟩
  have data (z) (hz : z ∈ G.box) : α z ≠ 0 ∧ β z ≠ 0 ∧ α z^2*β z=(μ:𝓞 K)*((n z:𝓞 K)-θ) := by
    simpa [n,α,β,sample,hz] using gridChartBalancedIncidence box bp ⟨z,hz⟩
  have label (z) (hz : z ∈ G.box) : integralGridLabel T M (n z,α z,β z) = ((l,b),box.cells.1,box.cells.2) := by
    simpa [n,α,β,sample,hz] using box.label ⟨z,hz⟩
  have ra (z) (hz : z ∈ G.box) (k) : c z*(G.dir z).1.val k = T.coord (α z) (Equiv.swap 0 l k) := by
    simpa [c,α,sample,content,hz] using box.leftRep ⟨z,hz⟩ k
  have rb (z) (hz : z ∈ G.box) (k) : g z*(G.dir z).2.val k = T.coord (β z) (Equiv.swap 0 b k) := by
    simpa [g,β,sample,content,hz] using box.rightRep ⟨z,hz⟩ k
  have height (z) (hz : z ∈ G.box) (k) : ‖T.σ k (α z:K)‖≤H*X^(η/5) ∧ ‖T.σ k (β z:K)‖≤H*X^((5-2*η)/5) := by
    simpa [α,β,sample,hz] using box.height ⟨z,hz⟩ k
  have smallCut := small η M mesh l b box.cells.1 box.cells.2 G i u C V blocks
    (by dsimp [degree] at room; omega) stage state dim span bad good _ S sub primes avoids prod
    n α β c g balanced label ra rb height prime D roots full coords.leftScale coords.rightScale
    coords.leftNonzero coords.rightNonzero coords.left coords.right e mixed two proj a chart
  cases row with
  | low =>
    by_cases twice : a=2
    · simpa only [gridChartStrictChild,dim] using smallCut (Or.inl ⟨twice,window.2,le_rfl⟩)
    · have cut := low η window M mpos l b box.cells.1 box.cells.2 G i u C V blocks
        (by dsimp [degree] at room; omega) stage state dim span bad good S sub primes avoids prod
        n α β c g data label ra rb height prime D full coords.leftScale coords.rightScale
        coords.leftNonzero coords.rightNonzero coords.left coords.right e mixed two proj chart.idx a chart.P chart.sectionEq
        (by omega)
      simpa only [gridChartStrictChild,dim] using cut
  | middle k =>
    by_cases upto : a ≤ 4
    · have lo : (1.2501:ℝ) ≤ η := by
        have h := middleWindowRowSide k window
        split at h <;> linarith [h.1]
      simpa only [gridChartStrictChild,dim] using smallCut (Or.inr ⟨age,upto,lo,k,le_rfl⟩)
    · have cut := horizontal η M mpos l b box.cells.1 box.cells.2 G i u C V blocks
        (by dsimp [degree] at room; omega) stage state dim span bad good S sub primes avoids k prod
        n α β c g data label ra rb height prime D full coords.leftScale coords.rightScale
        coords.leftNonzero coords.rightNonzero coords.left coords.right e mixed two proj chart.idx a chart.P chart.sectionEq
        (by omega)
      simpa only [gridChartStrictChild,dim] using cut

end
end SquareFreeQuintic
