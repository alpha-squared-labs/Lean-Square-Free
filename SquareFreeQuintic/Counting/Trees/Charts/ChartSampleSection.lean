/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartBranchSample
public import SquareFreeQuintic.Counting.Trees.Charts.ChartConjugateCut
public import SquareFreeQuintic.Counting.Patches.ChartNorm
public import SquareFreeQuintic.Geometry.Charts.ChartSegreDegree
public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection

/-! Balanced integral rows of an actual grid box and sections of its cumulative classes. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- A balanced integral representative for each row of a single paired grid box. -/
structure GridChartBalancedBox {K ι : Type} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K 5) (G : GridChartTree ι d) (θ : 𝓞 K) (μ M : ℕ)
    (X η H J balance : ℝ) (l b : Fin 5) where
  sample : G.box → ℕ × 𝓞 K × 𝓞 K
  content : G.box → ℤ × ℤ
  cells : (Fin 4 → ℤ) × (Fin 4 → ℤ)
  balanced : ∀ z, X ≤ (sample z).1 ∧ balancedIntegralInput T θ μ balance (sample z)
  label : ∀ z, integralGridLabel T M (sample z) = ((l,b),cells)
  leftRep : ∀ z k, (content z).1*(G.dir z).1.val k = T.coord (sample z).2.1 (Equiv.swap 0 l k)
  rightRep : ∀ z k, (content z).2*(G.dir z).2.val k = T.coord (sample z).2.2 (Equiv.swap 0 b k)
  height : ∀ z k, ‖T.σ k ((sample z).2.1:K)‖ ≤ H*X^(η/5) ∧
    ‖T.σ k ((sample z).2.2:K)‖ ≤ J*X^((5-2*η)/5)

/-- Conjugate coordinates of a branch, in the function field of the actual parent. -/
structure GridChartBranchCoordinates {K ι : Type} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K 5) (G : GridChartTree ι d) (C : GridChartPiece) (l b : Fin 5)
    [C.1.IsPrime] (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1))) where
  leftScale : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)
  rightScale : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)
  leftNonzero : leftScale ≠ 0
  rightNonzero : rightScale ≠ 0
  left : ∀ k, aeval (genericPoint C.1) (gridChartForms G.a (G.vars.symm ∘ Sum.inl) (integralGridMatrix T l) k) = leftScale*D.a k
  right : ∀ k, aeval (genericPoint C.1) (gridChartForms G.b (G.vars.symm ∘ Sum.inr) (integralGridMatrix T b) k) = rightScale*D.b k

/-- The samples used by the cumulative evaluation kernel. -/
abbrev GridChartClass {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (u : G.box) (i : ℕ)
    (C : GridChartPiece) (blocks : Fin r → Finset ℕ) :=
  {z : G.box // onGridPatch G.vars G.a G.b C.1 C.2 (G.dir z) ∧
    pairedResidueClass (cumulativeBlockPrimes blocks i) (G.dir u) (G.dir z)}

/-- The first child selected by the actual kernel is a strictly smaller valid piece. -/
abbrev gridChartStrictChild {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (u : G.box) (i : ℕ)
    (C : GridChartPiece) (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ) : Prop :=
  let plan := chartTreePlan G
  let W := patchBlockKernel plan u i (some C,V) blocks
  let next := patchResidueNext plan u i (some C,V) W
  ∃ child, next.1 = some child ∧ gridChartStateAt G (i+1) u next ∧ affineDimension child.1 < affineDimension C.1

variable {K ι : Type} [Field K] [NumberField K] {d r : ℕ}
variable {T : IntegralEmbeddingChart K 5} {G : GridChartTree ι d} {θ : 𝓞 K} {μ M : ℕ}
variable {X η H J balance : ℝ} {l b : Fin 5}

/-- Balance supplies nonzero original representatives and the incidence
equation for every row, prior to taking any residue subclasses. -/
theorem gridChartBalancedIncidence (box : GridChartBalancedBox T G θ μ M X η H J balance l b)
    (bp : 0 < balance) (z : G.box) :
    (box.sample z).2.1 ≠ 0 ∧ (box.sample z).2.2 ≠ 0 ∧
      (box.sample z).2.1^2*(box.sample z).2.2 = (μ:𝓞 K)*(((box.sample z).1:𝓞 K)-θ) := by
  obtain ⟨inc,A,B,ap,bp',bound⟩ := (box.balanced z).2
  have live (a : 𝓞 K) (v : ℝ) (vp : 0 < v) (lo : v/balance ≤ ‖T.σ 0 (a:K)‖) : a ≠ 0 := by
    rintro rfl
    have zero : v/balance ≤ 0 := by simpa using lo
    exact (div_pos vp bp).not_ge zero
  exact ⟨live _ A ap (bound 0).1.1,live _ B bp' (bound 0).2.1,inc⟩

/-- Resolve an actual parent directly from the balanced box used for the window. -/
theorem gridChartResolveBalancedParent (f : IntPoly) (hf : IrreducibleQuintic f) (model : RootModel f θ)
    (μp : 0 < μ) (bp : 0 < balance) (box : GridChartBalancedBox T G θ μ M X η H J balance l b)
    (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime]
    (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ)
    (state : gridChartStateAt G i u (some C,V)) (room : max 3 (gridTreeDegree G i) ≤ G.degree i)
    (spanCols : ∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
      ∃ v, Fintype.linearCombination ℂ (G.columns i C) v = P) :
    gridChartStrictChild G u i C V blocks ∨
      ∃ D, D.f = f ∧ D.θ = (fun k => T.σ k (θ:K)) ∧ Nonempty (GridChartBranchCoordinates T G C l b D) := by
  have rows z (hz : z ∈ G.box) := gridChartBalancedIncidence box bp ⟨z,hz⟩
  rcases gridChartResolveParent T f hf θ model μ μp G u i C V blocks l b state room spanCols (by
    intro z hz
    let v : G.box := ⟨z,hz⟩
    exact ⟨(box.sample v).1,(box.sample v).2.1,(box.sample v).2.2,(box.content v).1,(box.content v).2,
      (rows z hz).1,(rows z hz).2.1,(rows z hz).2.2,box.leftRep v,box.rightRep v⟩) with drop | branch
  · exact Or.inl drop
  · obtain ⟨D,same,roots,ng,nq,left,right⟩ := branch
    exact Or.inr ⟨D,same,roots,⟨⟨_,_,ng,nq,left,right⟩⟩⟩

/-- A mixed-volume upper bound uniform over parents of bounded affine degree. -/
theorem gridChartBranchVolumeBound (C : GridChartPiece) [C.1.IsPrime]
    (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)))
    (coords : GridChartBranchCoordinates T G C l b D) {s cap : ℕ}
    (dim : affineDimension C.1 = s) (bound : affineDegree C.1 ≤ cap) {δ : ℕ → ℕ} (mixed : MixedDegrees D s δ) :
    mixedVolume s δ 1 1 ≤ ((2^s*cap:ℕ):ℝ) := by
  have deg := chartBranchSegreDegree C.1 D _ _ (fun k => gridChartFormDegree _ _ _ k)
    (fun k => gridChartFormDegree _ _ _ k) _ _ coords.leftNonzero coords.rightNonzero coords.left coords.right s dim δ mixed
  apply deg.trans
  push_cast
  gcongr
  exact_mod_cast bound

/-- The reconstructed branch admits mixed degrees with the inherited cap. -/
theorem gridChartBranchMixedDegrees (C : GridChartPiece) [C.1.IsPrime]
    (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)))
    (coords : GridChartBranchCoordinates T G C l b D) {s cap : ℕ}
    (dim : affineDimension C.1 = s) (bound : affineDegree C.1 ≤ cap) :
    ∃ δ, MixedDegrees D s δ ∧ mixedVolume s δ 1 1 ≤ ((2^s*cap:ℕ):ℝ) := by
  obtain ⟨δ,mixed,_,_⟩ := branchHilbertExpansion D ((gridParentDimension C.1).trans (congrArg Nat.cast dim))
  exact ⟨δ,mixed,gridChartBranchVolumeBound C D coords dim bound mixed⟩

/-- A good prime subproduct for the actual cumulative class works on any enumeration of that class. -/
theorem gridChartClassGoodResidues {s N : ℕ} (G : GridChartTree ι d) (u : G.box) (i : ℕ) (C : GridChartPiece)
    (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ)
    (state : gridChartStateAt G i u (some C,V)) (dim : affineDimension C.1 = s)
    (pts : Fin N → GridChartClass G u i C blocks)
    (bad : ℤ) (good : gridChartGoodAway G u (some C,V) bad) (S : Finset ℕ)
    (subset : S ⊆ cumulativeBlockPrimes blocks i) (primes : ∀ p∈S,p.Prime) (cop : ∀ p∈S,¬(p:ℤ)∣bad) :
    (∀ k, pairedResidueClass S (G.dir u) (G.dir (pts k).val)) ∧
      ∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨primes p hp⟩
        goodGridResidue (r := s) (k := 8-s) p (G.dir u) (fun k => G.dir (pts k).val) := by
  obtain ⟨C',same,_,_,_,onC,_,hit⟩ := state
  obtain rfl := Option.some.inj same
  have cls k : pairedResidueClass S (G.dir u) (G.dir (pts k).val) :=
    fun p hp vp => (pts k).property.2 p (subset hp) vp
  refine ⟨cls,fun p hp => ?_⟩
  let _ : Fact p.Prime := ⟨primes p hp⟩
  simpa only [dim] using gridChartGoodResidue G C u (fun k => (pts k).val) (some C,V) rfl bad good onC hit.1
    (fun k => (pts k).property.1.1) S cls p hp (cop p hp)

/-- A true section through the entire cumulative class cuts the actual child. -/
theorem gridChartCumulativeSectionDrop (box : GridChartBalancedBox T G θ μ M X η H J balance l b) (bp : 0 < balance)
    (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
    (blocks : Fin r → Finset ℕ) (state : gridChartStateAt G i u (some C,V))
    (spanCols : ∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
      ∃ v, Fintype.linearCombination ℂ (G.columns i C) v = P)
    (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)))
    (coords : GridChartBranchCoordinates T G C l b D) {a b' : ℕ} (Q : BiPoly 5) (degree : bidegree Q a b')
    (room : a+b' ≤ G.degree i) (live : Q ∉ imageIdeal D (Function.Embedding.refl _))
    (zero : ∀ z : GridChartClass G u i C blocks,
      eval (Sum.elim (fun k => T.σ k ((box.sample z.val).2.1:K)/T.σ 0 ((box.sample z.val).2.1:K))
        (fun k => T.σ k ((box.sample z.val).2.2:K)/T.σ 0 ((box.sample z.val).2.2:K))) Q = 0) :
    gridChartStrictChild G u i C V blocks := by
  obtain ⟨C',same,prime,dim,cap,_,_,hit⟩ := state
  obtain rfl := Option.some.inj same
  apply gridChartDropOfIntegralBranch T G u i C V blocks prime dim cap hit spanCols D (genericPoint C.1)
    (gridParentGeneric C.1).1.le l b _ _ coords.leftNonzero coords.rightNonzero coords.left coords.right Q degree room live
  intro z hz patch cls
  let w : G.box := ⟨z,hz⟩
  have nz := gridChartBalancedIncidence box bp w
  exact ⟨(box.sample w).2.1,(box.sample w).2.2,(box.content w).1,(box.content w).2,nz.1,nz.2.1,
    box.leftRep w,box.rightRep w,zero ⟨w,patch,cls⟩⟩

/-- Apply the analytic good-class section to the actual cumulative class. The
center, primitive rows, good primes and the kernel are those of the same box. -/
theorem gridChartPairedSampleDrop (box : GridChartBalancedBox T G θ μ M X η H J balance l b) (bp : 0 < balance)
    {w ρ : ℝ} (mesh : X^w ≤ (M:ℝ)) (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime]
    (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ) (state : gridChartStateAt G i u (some C,V))
    (spanCols : ∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
      ∃ v, Fintype.linearCombination ℂ (G.columns i C) v = P)
    {s a b' m : ℕ} (dim : affineDimension C.1=s) (degree : m*a+m*b'≤G.degree i)
    (bad : ℤ) (good : gridChartGoodAway G u (some C,V) bad) (S : Finset ℕ)
    (subset : S ⊆ cumulativeBlockPrimes blocks i) (primes : ∀ p∈S,p.Prime) (cop : ∀ p∈S,¬(p:ℤ)∣bad)
    (prod : X^ρ ≤ ((∏ p∈S,p:ℕ):ℝ))
    (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)))
    (coords : GridChartBranchCoordinates T G C l b D)
    (cut : pairedClassSampleSection T θ D s a b' m η η w ρ H J balance X l b) :
    gridChartStrictChild G u i C V blocks := by
  classical
  let Z := GridChartClass G u i C blocks
  let e := (Fintype.equivFin Z).symm
  let pts := fun k => (e k).val
  let n := fun z : G.box => (box.sample z).1
  let α := fun z : G.box => (box.sample z).2.1
  let β := fun z : G.box => (box.sample z).2.2
  obtain ⟨cls,regular⟩ := gridChartClassGoodResidues G u i C V blocks state dim e bad good S subset primes cop
  have live (z : G.box) := gridChartBalancedIncidence box bp z
  have axes (z : G.box) : integralGridAxis T (α z)=l ∧ integralGridAxis T (β z)=b :=
    Prod.ext_iff.mp (congrArg Prod.fst (box.label z))
  have cells (z : G.box) : directionGridCell M (integralGridDirection T (α z) l)=box.cells.1 := by
    have eq := congrArg (fun j => j.2.1) (box.label z)
    change directionGridCell M (integralGridDirection T (α z) (integralGridAxis T (α z))) = box.cells.1 at eq
    rwa [(axes z).1] at eq
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  have branch (k) : Sum.elim (gridConjugateRatio T ref (α (pts k))) (gridConjugateRatio T ref (β (pts k))) ∈
      zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) := by
    let z := pts k
    have ax := G.axes z z.property
    exact integralGridBranchImagePoint T C.1 D G.vars G.a G.b l b (G.dir z) ax.1 ax.2 _ _ coords.left coords.right
      (e k).property.1.1 (α z) (β z) _ _ (live z).1 (live z).2.1 (box.leftRep z) (box.rightRep z)
  have size (z : G.box) (τ : K →ₐ[ℚ] ℂ) :
      0 < ‖τ (α z:K)‖ ∧ 0 < ‖τ (β z:K)‖ ∧ ‖τ (α z:K)‖ ≤ H*X^(η/5) ∧ ‖τ (β z:K)‖ ≤ J*X^((5-2*η)/5) := by
    have na : 0 < ‖τ (α z:K)‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr (by exact_mod_cast (live z).1))
    have nb : 0 < ‖τ (β z:K)‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr (by exact_mod_cast (live z).2.1))
    have h := box.height z (T.σ.symm τ.toRingHom)
    rw [T.σ.apply_symm_apply] at h
    exact ⟨na,nb,h⟩
  obtain ⟨Q,deg,proper,zero⟩ := cut S primes prod (G.dir u) (fun k => G.dir (pts k)) cls regular
    M μ (n u) (α u) (β u) mesh (box.balanced u).1 (box.balanced u).2 (axes u).1 (axes u).2
    (n ∘ pts) (α ∘ pts) (β ∘ pts) (fun k => box.balanced (pts k)) (fun k => axes (pts k))
    (fun k => (cells (pts k)).trans (cells u).symm) branch (fun k τ => size (pts k) τ)
    (fun k => (box.content (pts k)).1) (fun k => (box.content (pts k)).2)
    (fun k => box.leftRep (pts k)) (fun k => box.rightRep (pts k))
  apply gridChartCumulativeSectionDrop box bp u i C V blocks state spanCols D coords Q deg degree proper
  intro z
  change eval (Sum.elim (gridConjugateRatio T ref (α z.val)) (gridConjugateRatio T ref (β z.val))) Q = 0
  simpa only [Function.comp_apply,pts,e.apply_symm_apply] using zero (e.symm z)

end
end SquareFreeQuintic
