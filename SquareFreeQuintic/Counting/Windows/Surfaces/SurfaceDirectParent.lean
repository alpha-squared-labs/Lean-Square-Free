/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow
public import SquareFreeQuintic.Counting.Windows.Surfaces.SurfaceBilinearCut
public import SquareFreeQuintic.Counting.Windows.Surfaces.ShortLatticePlaneWindow
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.PlaneQuarticUniform

/-! Direct surface cuts, applied to the actual parent class. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem analyticSurfaceAtAxis {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (cut : birationalSection D I P 1 2 ∨ sectionEquation D I P 1 3) :
    ∃ J : {J : Fin 3 ↪ Fin 5 // J 0=0}, ∃ Q : BiPoly 3,
      birationalSection D J.val Q 1 2 ∨ sectionEquation D J.val Q 1 3 := by
  rcases cut with two | three
  · obtain ⟨J,Q,axis,eqn,same⟩ := pairedSectionAtAxisZero D I P two.1
    have top : pairedField D J = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp
      (same.trans (IntermediateField.finrank_eq_one_iff_eq_top.mpr two.2))
    exact ⟨⟨J,axis⟩,Q,Or.inl ⟨eqn,top⟩⟩
  · obtain ⟨J,Q,axis,eqn,_⟩ := pairedSectionAtAxisZero D I P three
    exact ⟨⟨J,axis⟩,Q,Or.inr eqn⟩

/-- All direct surface projections and all full-projection surfaces with
`H² = 1` cut the actual child in both windows. The stage degree and starting
scale are chosen before the mesh, layer, axes, projection and prime blocks. -/
theorem gridChartSurfaceDirectDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H balance : ℝ) (hp : 0<H) (bp : 0<balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), 0 < M → X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (box : GridChartBalancedBox T G θ μ M X η H H balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree≤G.degree i → gridTreeDegree G i≤cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=2 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree≤G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001
      X^(windowParentRowExponents row η j 1) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → fullProjections D 2 → GridChartBranchCoordinates T G C l b D →
      ((∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 1 ∨
        birationalSection D I P 1 2 ∨ sectionEquation D I P 1 3) ∨ (∃ δ, MixedDegrees D 2 δ ∧ δ 0=1)) →
      gridChartStrictChild G u i C V blocks := by
  classical
  obtain ⟨bdeg,atB⟩ := bilinearSurfaceWindowCut T θ μ H hp
  obtain ⟨hdeg,atH⟩ := horizontalPlaneWindowCut T θ μ (4*cap) H hp
  let Indices := {I : Fin 3 ↪ Fin 5 // I 0=0}
  have analytic (l b : Fin 5) (I : Indices) :=
    leftSurfaceDirectUniform T θ model (4*cap) H H balance hp hp bp l b I.val I.property
  have fixed (l b : Fin 5) := planeFixedWindowStages T θ model l b balance H H bp hp hp
  obtain ⟨m,atA,atF⟩ := ((eventually_all.mpr (fun l : Fin 5 => eventually_all.mpr (fun b : Fin 5 =>
    eventually_all.mpr (analytic l b)))).and (eventually_all.mpr (fun l : Fin 5 => eventually_all.mpr (fixed l)))).exists
  let capDegree := 3*max m (max bdeg hdeg)
  refine ⟨capDegree,?_⟩
  filter_upwards [atB,atH,eventually_all.mpr (fun l : Fin 5 => eventually_all.mpr (fun b : Fin 5 => eventually_all.mpr (atA l b))),
    eventually_all.mpr (fun l : Fin 5 => eventually_all.mpr (atF l))] with X bilinear horizontal analytic plane
  intro η row range M mesh meshPower l b ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop j prod D roots full coords rows
  let ρ := windowParentRowExponents row η j 1
  have j0 : 0 ≤ j := by dsimp only [j]; positivity
  have threshold : 0.0837+j ≤ ρ := by
    cases row with
    | low => exact (horizontalPlaneStageExponents η j (middleWindowRows 0)).1
    | middle k => exact (horizontalPlaneStageExponents η j (middleWindowRows k)).2
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,degree,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact degree.trans (by exact_mod_cast capParent)
  have allowedFixed : m*2+m*1 ≤ G.degree i := by dsimp [capDegree] at room; omega
  have useAnalytic (cut : pairedClassSampleSection T θ D 2 2 1 m η η 0.15605 ρ H H balance X l b) :=
    gridChartPairedSampleDrop box bp meshPower u i C V blocks state spanCols dim allowedFixed
      bad good S subset primes cop prod D coords cut
  let e := (Fintype.equivFin (GridChartClass G u i C blocks)).symm
  let pts := fun k => (e k).val
  let n := fun z : G.box => (box.sample z).1
  let α := fun z : G.box => (box.sample z).2.1
  let β := fun z : G.box => (box.sample z).2.2
  obtain ⟨cls,regular⟩ := gridChartClassGoodResidues G u i C V blocks state dim e bad good S subset primes cop
  have useShort (m' : ℕ) (hm : m'*2+m' ≤ G.degree i) (Q : BiPoly 5) (degree : bidegree Q (m'*2) m')
      (live : Q∉imageIdeal D (Function.Embedding.refl _))
      (zero : ∀ k, eval (Sum.elim (fun z => T.σ z (α (pts k):K)/T.σ 0 (α (pts k):K))
        (fun z => T.σ z (β (pts k):K)/T.σ 0 (β (pts k):K))) Q=0) :
      gridChartStrictChild G u i C V blocks := by
    apply gridChartCumulativeSectionDrop box bp u i C V blocks state spanCols D coords Q degree hm live
    intro z
    simpa only [pts,e.apply_symm_apply] using zero (e.symm z)
  rcases rows with ⟨I,P,bilinearRow | other⟩ | ⟨δ,mixed,unitLeft⟩
  · obtain ⟨a,ha,Q,degree,live,zero⟩ := bilinear η M mesh l b box.cells.1 box.cells.2 ρ threshold
      S primes prod (G.dir u) (fun k => G.dir (pts k)) cls regular
      (fun k => (box.content (pts k)).1) (fun k => (box.content (pts k)).2) (n ∘ pts) (α ∘ pts) (β ∘ pts)
      (fun k => gridChartBalancedIncidence box bp (pts k)) (fun k => box.label (pts k))
      (fun k => box.leftRep (pts k)) (fun k => box.rightRep (pts k)) (fun k => box.height (pts k)) _ D full I P bilinearRow
    exact useShort a (by dsimp [capDegree] at room; omega) Q degree live zero
  · obtain ⟨I',P',eqn⟩ := analyticSurfaceAtAxis D I P other
    obtain ⟨δ,mixed,volume⟩ := gridChartBranchMixedDegrees C D coords dim affine
    exact useAnalytic (analytic l b I' η (lowMiddleWindowRowRange row range) ρ (by linarith) _ D roots full δ mixed
      (by simpa using volume) P' eqn)
  · obtain ⟨p⟩ := planeUnitBranchModel D full mixed unitLeft
    by_cases small : p.l ≤ 5
    · have cuts := plane l b η (lowMiddleWindowRowRange row range) j j0 _ D roots full δ mixed unitLeft p small
      apply useAnalytic
      cases row with
      | low => exact cuts.1 range.2
      | middle k => exact cuts.2 (by
          have h := middleWindowRowSide k range
          split at h
          · exact (by norm_num : (1.2501:ℝ) ≤ 1.33).trans h.1
          · exact h.1) k
    · have volume := gridChartBranchVolumeBound C D coords dim affine mixed
      obtain ⟨a,ha,Q,degree,live,zero⟩ := horizontal η M mesh l b box.cells.1 box.cells.2 ρ threshold
        S primes prod (G.dir u) (fun k => G.dir (pts k)) cls regular
        (fun k => (box.content (pts k)).1) (fun k => (box.content (pts k)).2) (n ∘ pts) (α ∘ pts) (β ∘ pts)
        (fun k => gridChartBalancedIncidence box bp (pts k)) (fun k => box.label (pts k))
        (fun k => box.leftRep (pts k)) (fun k => box.rightRep (pts k)) (fun k => box.height (pts k))
        _ D full δ mixed unitLeft (by simpa using volume) p (by omega)
      exact useShort a (by dsimp [capDegree] at room; omega) Q degree live zero

end
end SquareFreeQuintic
