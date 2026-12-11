/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverSmallWindowCut
public import SquareFreeQuintic.Geometry.Charts.ChartSegreDegree
public import SquareFreeQuintic.Counting.Trees.Charts.ChartBranchSample
public import SquareFreeQuintic.Counting.Patches.ChartNorm
public import SquareFreeQuintic.Counting.Grids.ReducedIntegralGrid

/-! The four analytic plane double-cover rows at a parent of the deletion tree. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The analytic cuts give a strict dimension drop for the
actual child. The degree cap and starting scale precede the
axes, parent branch, prime blocks, and integral samples. -/
theorem planeDoubleCoverSmallTreeDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (C₀ H : ℝ) (cp : 0 < C₀) (hp : 0 < H) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η : ℝ) (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) →
    ∀ (l b : Fin 5) (c h : Fin 4 → ℤ), let j := (gridLayerIndex M X (4*0.15605) 0.00001 c h:ℝ)*0.00001
    ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (i : ℕ) (u : G.box)
      (C : GridChartPiece) (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      degree≤G.degree i → gridTreeDegree G i≤cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=2 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree≤G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ (ρ : ℝ) (S : Finset ℕ), S ⊆ cumulativeBlockPrimes blocks i →
      (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) → X^ρ≤((∏ p∈S,p:ℕ):ℝ) →
      ∀ (n : ι → ℕ) (α β : ι → 𝓞 K) (s t : ι → ℤ),
      (∀ z∈G.box, X≤n z ∧ balancedIntegralInput T θ μ C₀ (n z,α z,β z)) →
      (∀ z∈G.box, integralGridLabel T M (n z,α z,β z)=((l,b),c,h)) →
      (∀ z∈G.box, ∀ k,s z*(G.dir z).1.val k=T.coord (α z) (Equiv.swap 0 l k)) →
      (∀ z∈G.box, ∀ k,t z*(G.dir z).2.val k=T.coord (β z) (Equiv.swap 0 b k)) →
      (∀ z∈G.box, ∀ k, ‖T.σ k (α z:K)‖≤H*X^(η/5) ∧ ‖T.σ k (β z:K)‖≤H*X^((5-2*η)/5)) →
      ∀ prime : C.1.IsPrime, letI := prime
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)), (∀ k,D.θ k=T.σ k (θ:K)) → fullProjections D 2 →
      ∀ (g q : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)), g≠0 → q≠0 →
      (∀ k,aeval (genericPoint C.1) (gridChartForms G.a (G.vars.symm ∘ Sum.inl) (integralGridMatrix T l) k)=g*D.a k) →
      (∀ k,aeval (genericPoint C.1) (gridChartForms G.b (G.vars.symm ∘ Sum.inr) (integralGridMatrix T b) k)=q*D.b k) →
      ∀ d₀ : ℕ → ℕ, MixedDegrees D 2 d₀ → d₀ 0=2 → projectedDegree D.a 2 1 →
      ∀ a : ℕ, PlaneSectionChart D a 2 →
      ((a=2 ∧ η≤1.2501 ∧ lowWindowLayerExponents η j 1≤ρ) ∨
        (2≤a ∧ a≤4 ∧ 1.2501≤η ∧ ∃ k : Fin 9, middleWindowLayerExponents (middleWindowRows k) η j 1≤ρ)) →
      let plan := chartTreePlan G
      let W := patchBlockKernel plan u i (some C,V) blocks
      let next := patchResidueNext plan u i (some C,V) W
      ∃ child, next.1=some child ∧ gridChartStateAt G (i+1) u next ∧ affineDimension child.1<2 := by
  classical
  choose m atAxis using fun l b : Fin 5 => planeDoubleCoverSmallWindowCut (4*cap) T θ model l b C₀ H H cp hp hp
  let D₀ := (univ : Finset (Fin 5 × Fin 5)).sup (fun z => m z.1 z.2)
  refine ⟨13*D₀,?_⟩
  filter_upwards [eventually_all.mpr (fun l => eventually_all.mpr (atAxis l)),eventually_ge_atTop (1:ℝ)] with
    X cuts one η M mesh l b c h j ι d r G i u C V blocks room capParent state dim spanCols
    bad good ρ S subset primes cop product n α β s t data labels ra rb heights prime D roots full g q ng nq left right d₀
    mixed leftDegree plane a chart window
  let := prime
  obtain ⟨C',same,_,dimG,deg,onC,_,hit⟩ := state
  obtain rfl := Option.some.inj same
  let Z := {z : G.box // onGridPatch G.vars G.a G.b C.1 C.2 (G.dir z) ∧
    pairedResidueClass (cumulativeBlockPrimes blocks i) (G.dir u) (G.dir z)}
  let e := (Fintype.equivFin Z).symm
  let pts := fun k => (e k).val
  have cls k : pairedResidueClass S (G.dir u) (G.dir (pts k)) :=
    fun p hp vp => (e k).property.2 p (subset hp) vp
  have regular (p) (mem : p∈S) : letI : Fact p.Prime := ⟨primes p mem⟩
      goodGridResidue (r := 2) (k := 6) p (G.dir u) (fun k => G.dir (pts k)) := by
    let : Fact p.Prime := ⟨primes p mem⟩
    simpa only [dim] using gridChartGoodResidue G C u pts (some C,V) rfl bad good onC hit.1
      (fun k => (e k).property.1.1) S cls p mem (cop p mem)
  have volume := chartBranchSegreDegree C.1 D _ _ (fun k => gridChartFormDegree _ _ _ k) (fun k => gridChartFormDegree _ _ _ k)
    g q ng nq left right 2 dim d₀ mixed
  have bound : mixedVolume 2 d₀ 1 1 ≤ ((4*cap:ℕ):ℝ) := by
    have le : (affineDegree C.1:ℝ)≤(cap:ℝ) := by exact_mod_cast deg.trans (show (gridTreeDegree G i:ℚ)≤cap by exact_mod_cast capParent)
    norm_num at volume ⊢
    linarith
  have nz (z : G.box) : α z≠0 ∧ β z≠0 := by
    obtain ⟨A,B,ap,bp,bal⟩ := (data z z.property).2.2
    have live (x : 𝓞 K) (w : ℝ) (wp : 0 < w) (lo : w/C₀ ≤ ‖T.σ 0 (x:K)‖) : x≠0 := by
      rintro rfl
      have bad : w/C₀ ≤ 0 := by simpa using lo
      exact (div_pos wp cp).not_ge bad
    exact ⟨live _ A ap (bal 0).1.1,live _ B bp (bal 0).2.1⟩
  have axes (z : G.box) : integralGridAxis T (α z)=l ∧ integralGridAxis T (β z)=b :=
    Prod.ext_iff.mp (congrArg Prod.fst (labels z z.property))
  have cells (z : G.box) : directionGridCell M (integralGridDirection T (α z) l)=c := by
    simpa only [integralGridLabel,(axes z).1] using congrArg (fun t => t.2.1) (labels z z.property)
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  have onBranch (k) : Sum.elim (gridConjugateRatio T ref (α (pts k))) (gridConjugateRatio T ref (β (pts k))) ∈
      zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) := by
    let z := pts k
    have ax := G.axes z z.property
    exact integralGridBranchImagePoint T C.1 D G.vars G.a G.b l b (G.dir z) ax.1 ax.2 g q left right
      (e k).property.1.1 (α z) (β z) (s z) (t z) (nz z).1 (nz z).2 (ra z z.property) (rb z z.property)
  have size (z : G.box) (τ : K →ₐ[ℚ] ℂ) :
      0 < ‖τ (α z:K)‖ ∧ 0 < ‖τ (β z:K)‖ ∧ ‖τ (α z:K)‖ ≤ H*X^(η/5) ∧ ‖τ (β z:K)‖ ≤ H*X^((5-2*η)/5) := by
    have ca : 0 < ‖τ (α z:K)‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr (by exact_mod_cast (nz z).1))
    have cb : 0 < ‖τ (β z:K)‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr (by exact_mod_cast (nz z).2))
    have h := heights z z.property (T.σ.symm τ.toRingHom)
    rw [T.σ.apply_symm_apply] at h
    exact ⟨ca,cb,h⟩
  have fromClass {A B m' : ℕ} {ρ₀ : ℝ} (limit : ρ₀ ≤ ρ)
      (cut : pairedClassSampleSection T θ D 2 A B m' η η 0.15605 ρ₀ H H C₀ X l b) :
      ∃ Q : BiPoly 5, bidegree Q (m'*A) (m'*B) ∧ Q∉imageIdeal D (Function.Embedding.refl _) ∧
        ∀ k, eval (Sum.elim (gridConjugateRatio T ref (α (pts k))) (gridConjugateRatio T ref (β (pts k)))) Q=0 :=
    cut S primes ((Real.rpow_le_rpow_of_exponent_le one limit).trans product) (G.dir u) (fun k => G.dir (pts k))
      cls regular M μ (n u) (α u) (β u) mesh (data u u.property).1 (data u u.property).2 (axes u).1 (axes u).2
      (fun k => n (pts k)) (fun k => α (pts k)) (fun k => β (pts k)) (fun k => data _ (pts k).property)
      (fun k => axes (pts k)) (fun k => (cells (pts k)).trans (cells u).symm) onBranch (fun k => size (pts k))
      (fun k => s (pts k)) (fun k => t (pts k)) (fun k => ra _ (pts k).property) (fun k => rb _ (pts k).property)
  suffices haveSection : ∃ (A B : ℕ) (Q : BiPoly 5), A+B≤G.degree i ∧ bidegree Q A B ∧
      Q∉imageIdeal D (Function.Embedding.refl _) ∧
      ∀ k, eval (Sum.elim (gridConjugateRatio T ref (α (pts k))) (gridConjugateRatio T ref (β (pts k)))) Q=0 by
    obtain ⟨A,B,Q,degree,degQ,live,zero⟩ := haveSection
    rw [← dim] at ⊢
    apply gridChartDropOfIntegralBranch T G u i C V blocks prime dimG deg hit spanCols D (genericPoint C.1)
      (gridParentGeneric C.1).1.le l b g q ng nq left right Q degQ degree live
    intro z hz patch same
    let w : Z := ⟨⟨z,hz⟩,patch,same⟩
    exact ⟨α z,β z,s z,t z,(nz ⟨z,hz⟩).1,(nz ⟨z,hz⟩).2,ra z hz,rb z hz,by
      change eval (Sum.elim (gridConjugateRatio T ref (α z)) (gridConjugateRatio T ref (β z))) Q=0
      simpa only [pts,e.apply_symm_apply,w] using zero (e.symm w)⟩
  have layer : 0≤j := by dsimp [j]; positivity
  obtain ⟨low,middle⟩ := cuts l b η j layer _ D roots full d₀ mixed leftDegree plane bound
  have le : m l b≤D₀ := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => m z.1 z.2) (mem_univ (l,b))
  rcases window with ⟨rfl,hi,ρ₀⟩ | ⟨lo,hi,mid,k,ρ₀⟩
  · obtain ⟨m',hm,cut⟩ := low chart hi
    obtain ⟨Q,degree,live,zero⟩ := fromClass ρ₀ cut
    exact ⟨_,_,Q,by omega,degree,live,zero⟩
  · obtain ⟨m',hm,cut⟩ := middle mid k a lo hi chart
    obtain ⟨Q,degree,live,zero⟩ := fromClass ρ₀ cut
    exact ⟨_,_,Q,by omega,degree,live,zero⟩

end
end SquareFreeQuintic
