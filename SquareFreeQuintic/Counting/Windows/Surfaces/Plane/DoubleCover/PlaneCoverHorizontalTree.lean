/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartSegreDegree
public import SquareFreeQuintic.Geometry.Charts.ChartParentBranch
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverHorizontalCut
public import SquareFreeQuintic.Counting.Patches.ChartNorm
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowCertificate

/-! The horizontal plane double cover at a parent node. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The degree and starting scale depend on the inherited affine degree cap,
before the choice of mesh, tree, parent, prime blocks or samples. A good
subproduct of the cumulative class suffices for the actual child to drop. -/
theorem planeDoubleCoverHorizontalTreeDrop {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (μ cap : ℕ) (H : ℝ) (hH : 0<H) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η : ℝ) (M : ℕ), 0 < M →
    ∀ (l b : Fin 5) (c h : Fin 4 → ℤ), let j := (gridLayerIndex M X (4*0.15605) 0.00001 c h:ℝ)*0.00001
    ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (i : ℕ) (u : G.box)
      (C : GridChartPiece) (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      degree≤G.degree i → gridTreeDegree G i≤cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=2 →
      (∀ f : MvPolynomial (Fin 8) ℂ, f.totalDegree≤G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=f) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      ∀ k : Fin 9, X^(middleWindowLayerExponents (middleWindowRows k) η j 1)≤((∏ p∈S,p:ℕ):ℝ) →
      ∀ (n : ι → ℕ) (α β : ι → 𝓞 K) (s t : ι → ℤ),
      (∀ z∈G.box, α z≠0 ∧ β z≠0 ∧ α z^2*β z=(μ:𝓞 K)*((n z:𝓞 K)-θ)) →
      (∀ z∈G.box,integralGridLabel T M (n z,α z,β z)=((l,b),c,h)) →
      (∀ z∈G.box, ∀ k, s z*(G.dir z).1.val k=T.coord (α z) (Equiv.swap 0 l k)) →
      (∀ z∈G.box, ∀ k, t z*(G.dir z).2.val k=T.coord (β z) (Equiv.swap 0 b k)) →
      (∀ z∈G.box, ∀ k, ‖T.σ k (α z:K)‖≤H*X^(η/5) ∧ ‖T.σ k (β z:K)‖≤H*X^((5-2*η)/5)) →
      ∀ prime : C.1.IsPrime, letI := prime
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)), fullProjections D 2 →
      ∀ (g q : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)), g≠0 → q≠0 →
      (∀ k,aeval (genericPoint C.1) (gridChartForms G.a (G.vars.symm ∘ Sum.inl) (integralGridMatrix T l) k)=g*D.a k) →
      (∀ k,aeval (genericPoint C.1) (gridChartForms G.b (G.vars.symm ∘ Sum.inr) (integralGridMatrix T b) k)=q*D.b k) →
      ∀ d₀ : ℕ → ℕ, MixedDegrees D 2 d₀ → d₀ 0=2 → projectedDegree D.a 2 1 →
      ∀ (I : Fin 3 ↪ Fin 5) (a : ℕ) (P : BiPoly 3), sectionEquation D I P a 2 → 5 ≤ a →
      let plan := chartTreePlan G
      let W := patchBlockKernel plan u i (some C,V) blocks
      let next := patchResidueNext plan u i (some C,V) W
      ∃ child, next.1=some child ∧ gridChartStateAt G (i+1) u next ∧ affineDimension child.1<2 := by
  classical
  obtain ⟨m,cut⟩ := planeDoubleCoverHorizontalWindowCut T θ μ (4*cap) H hH
  refine ⟨3*m,?_⟩
  filter_upwards [cut] with X sections η M mesh l b c h j ι d r G i u C V blocks room capParent state dim
    spanCols bad good S subset primes cop k height n α β s t data labels ra rb heights prime D full g q ng nq left right d₀
    mixed leftDegree plane I a P row high
  let := prime
  obtain ⟨C',same,_,dimG,deg,onC,_,hit⟩ := state
  obtain rfl := Option.some.inj same
  let Z := {z : G.box // onGridPatch G.vars G.a G.b C.1 C.2 (G.dir z) ∧
    pairedResidueClass (cumulativeBlockPrimes blocks i) (G.dir u) (G.dir z)}
  let e := (Fintype.equivFin Z).symm
  let pts := fun k => (e k).val
  have cls k : pairedResidueClass S (G.dir u) (G.dir (pts k)) :=
    fun v hv vp => (e k).property.2 v (subset hv) vp
  have regular (v) (hv : v∈S) : letI : Fact v.Prime := ⟨primes v hv⟩
      goodGridResidue (r := 2) (k := 6) v (G.dir u) (fun k => G.dir (pts k)) := by
    let : Fact v.Prime := ⟨primes v hv⟩
    simpa only [dim] using gridChartGoodResidue G C u pts (some C,V) rfl bad good onC hit.1
      (fun k => (e k).property.1.1) S cls v hv (cop v hv)
  have volume := chartBranchSegreDegree C.1 D _ _ (fun k => gridChartFormDegree _ _ _ k) (fun k => gridChartFormDegree _ _ _ k)
    g q ng nq left right 2 dim d₀ mixed
  have bound : mixedVolume 2 d₀ 1 1 ≤ ((4*cap:ℕ):ℝ) := by
    have le : (affineDegree C.1:ℝ)≤(cap:ℝ) := by exact_mod_cast deg.trans (show (gridTreeDegree G i:ℚ)≤cap by exact_mod_cast capParent)
    norm_num at volume ⊢
    linarith
  have threshold : 0.0837+j ≤ middleWindowLayerExponents (middleWindowRows k) η j 1 := by
    change 0.0837+j ≤ middleSurfaceExponent (middleWindowRows k).tSurface η+j
    have cost : 0.0837 ≤ middleSurfaceExponent (middleWindowRows k).tSurface η := (le_max_left ..).trans (le_max_left ..)
    exact add_le_add cost le_rfl
  obtain ⟨m',hm,Q,degree,live,zero⟩ := sections η M mesh l b c h _ threshold S primes height (G.dir u)
    (fun k => G.dir (pts k)) cls regular (fun k => s (pts k)) (fun k => t (pts k)) (fun k => n (pts k))
    (fun k => α (pts k)) (fun k => β (pts k)) (fun k => data _ (pts k).property) (fun k => labels _ (pts k).property)
    (fun k => ra _ (pts k).property) (fun k => rb _ (pts k).property) (fun k => heights _ (pts k).property)
    _ D full d₀ mixed leftDegree plane bound I a P row high
  have small : m'*2+m'≤G.degree i := by omega
  rw [←dim] at ⊢
  apply gridChartDropOfIntegralBranch T G u i C V blocks prime dimG deg hit spanCols D (genericPoint C.1)
    (gridParentGeneric C.1).1.le l b g q ng nq left right Q degree small live
  intro z hz patch same
  let w : Z := ⟨⟨z,hz⟩,patch,same⟩
  have row := zero (e.symm w)
  exact ⟨α z,β z,s z,t z,(data z hz).1,(data z hz).2.1,ra z hz,rb z hz,by simpa only [pts,e.apply_symm_apply] using row⟩

end
end SquareFreeQuintic
