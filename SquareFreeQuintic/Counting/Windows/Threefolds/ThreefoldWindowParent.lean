/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.FibreSurfaceParent
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldFullParent
public import SquareFreeQuintic.Geometry.Branches.BranchProjectionDimension

/-! All nonconstant three-dimensional parents in the low and middle windows. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The projection alternatives exhaust the nonconstant threefolds on the
actual paired grid. The chosen degree and scale are shared by the full
projection rows and both moving surface-base rows. -/
theorem gridChartThreefoldDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η j : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p ∈ S,p.Prime) → (∀ p ∈ S,¬(p:ℤ) ∣ bad) →
      X^(windowParentRowExponents row η j 2) ≤ ((∏ p ∈ S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → Transcendental ℂ D.n → GridChartBranchCoordinates T G C l b D →
      gridChartStrictChild G u i C V blocks := by
  obtain ⟨fullDegree,full⟩ := gridChartThreefoldFullDrop T θ model μ cap H J balance hH hJ bp
  obtain ⟨fibreDegree,fibre⟩ := gridChartFibreSurfaceDrop T θ model μ cap H J balance hH hJ bp
  refine ⟨max fullDegree fibreDegree,?_⟩
  filter_upwards [full,fibre] with X atFull atFibre
  intro η j row range M mesh l b ι d r G box i u C prime V blocks room below state dim span
    bad good S sub primes avoids product D roots time coords
  have trdeg : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)) = (2+1:ℕ) := by
    exact (gridParentDimension C.1).trans (congrArg Nat.cast (show affineDimension C.1 = 2+1 from dim))
  have cdeg : affineDegree C.1 ≤ cap := by
    obtain ⟨C',same,_,_,bound,_,_,_⟩ := state
    obtain rfl := Option.some.inj same
    exact bound.trans (by exact_mod_cast below)
  have surface (right : Bool) (projection : Algebra.trdeg ℂ (blockField (if right then D.b else D.a)) = 2) :
      gridChartStrictChild G u i C V blocks := by
    let sample : GridChartFibreSurfaceCase T θ μ cap H J balance row right l b X :=
      { ι := ι, d := d, r := r, M := M, η := η, j := j, window := range, mesh := mesh
        tree := G, box := box, stage := i, centre := u, parent := C, prime := prime, V := V, blocks := blocks
        state := state, dimension := dim, degreeBound := cdeg, spanColumns := span, bad := bad, good := good
        primes := S, subset := sub, primeMembers := primes, avoids := avoids, product := product
        branch := D, roots := roots, coordinates := coords, projection := projection }
    exact atFibre row right l b sample ((le_max_right ..).trans room)
  rcases branchProjectionRankCases D 2 trdeg time with full | left | right
  · exact atFull η j row range M mesh l b G box i u C V blocks ((le_max_left ..).trans room) below state dim span
      bad good S sub primes avoids product D roots full coords
  · exact surface false left
  · exact surface true right

end
end SquareFreeQuintic
