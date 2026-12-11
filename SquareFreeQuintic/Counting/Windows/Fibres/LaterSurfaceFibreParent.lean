/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.LaterSurfaceFibreBudget
public import SquareFreeQuintic.Counting.Windows.Fibres.FibreSurfaceParent

/-! The two surface projections of the later threefolds on the original cumulative class. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section

/-- The later ray, the limiting base and the minor comparison are taken
on a single subsequence of the actual grid sequence. -/
theorem laterFibreSurfaceSequenceEstimate {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) (row : LaterWindowRow) (right : Bool) :
    FibreSequenceEstimate T θ (laterWindowGridWidth row) (fun η => η ∈ laterWindowInterval row)
      (fun η j => laterWindowExponents row η j 2) 2 right (fun _ j => 0 ≤ j) := by
  intro A₀ B₀ hA hB roots C₀ one K Kfield Kalg D e ep d vol dim mixed surface base M X η j large mesh window layer
  obtain ⟨r,c,hr,conv⟩ := fibreGridCentreSubsequence one right base
  have geometry : ∃ (s : ℕ → ℕ) (m : Fin 5 → Fin 2 → ℕ)
      (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      let I := fun n => fibreCentreSurfaceIdeal (if right then (D (r (s n))).b else (D (r (s n))).a)
      StrictMono s ∧ affineDimension (fibreCentreCoefficientIdeal I)=3 ∧
      fibreCentreSchemeCentreBound (fibreCentreCoefficientIdeal I) Q.val e m := by
    cases right
    · obtain ⟨s,m,Q,incr,dimJ,centre,_⟩ := @fibreCentreDirectionTaylorInput
        (fun n => K (r n)) (fun n => Kfield (r n)) (fun n => Kalg (r n))
        (fun n => D (r n)) e ep (fun n => surface (r n))
        (fun _ => d) (fun n => dim (r n)) (fun n => mixed (r n))
      exact ⟨s,m,Q,incr,dimJ,centre⟩
    · obtain ⟨s,Q,incr,dimJ,_,_,centre⟩ := @fibreCentreCofactorTaylorInput
        (fun n => K (r n)) (fun n => Kfield (r n)) (fun n => Kalg (r n))
        (fun n => D (r n)) e ep (fun n => surface (r n))
        (fun _ => d) (fun n => dim (r n)) (fun n => mixed (r n))
      exact ⟨s,fun _ _ => 0,Q,incr,dimJ,centre⟩
  obtain ⟨s,m,Q,hs,dimJ,centre⟩ := geometry
  let k := r ∘ s
  let w := laterWindowGridWidth row
  have wp : 0 < w := by cases row <;> norm_num [w,laterWindowGridWidth]
  let cap := fibreSurfaceCentreCap e m
  have capLe : cap ≤ e := by dsimp only [cap,fibreSurfaceCentreCap]; split_ifs <;> omega
  let p := laterSurfaceFibreRay row right
  obtain ⟨ap,bp⟩ := laterSurfaceFibreRay_pos row right
  apply fibreSurfaceSequenceBudgetOfCentre T θ hA hB one right K D e d vol dim mixed base M X η j
    large w wp mesh k (hr.comp hs) c (fun i => (conv i).comp hs.tendsto_atTop) m Q dimJ centre
    p.1 p.2 ap bp (laterSurfaceFibreHeight row right) (laterThreefoldCutoff row)
  · exact laterSurfaceFibreRayBudget (D 0) row right e ep d (dim 0) (mixed 0) (surface 0) cap capLe
  · intro n
    exact ⟨laterSurfaceFibreHeight_le row right (η n) (window n),
      laterThreefoldCutoff_le row (η n) (j n) (layer n)⟩

/-- Both dimension-two projection bases cut the original threefold
cumulative class. The section degree and starting scale precede the
choice of window, parent, class and cumulative good-prime subproduct. -/
theorem gridChartLaterThreefoldFibreDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (row : LaterWindowRow) (η j : ℝ),
      η ∈ laterWindowInterval row → 0 ≤ j →
      ∀ (M : ℕ), X^(laterWindowGridWidth row) ≤ (M:ℝ) → ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(laterWindowExponents row η j 2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k,D.θ k=T.σ k (θ:K)) → GridChartBranchCoordinates T G C l b D →
      ∀ right : Bool, Algebra.trdeg ℂ (blockField (if right then D.b else D.a))=2 →
      gridChartStrictChild G u i C V blocks := by
  obtain ⟨degree,cut⟩ := gridChartFibreDropForWindows T θ model μ cap H J balance hp jp bp 2
    laterWindowGridWidth (fun row η => η ∈ laterWindowInterval row)
    (fun row η j => laterWindowExponents row η j 2) (fun _ _ _ j => 0 ≤ j)
    (laterFibreSurfaceSequenceEstimate T θ)
  refine ⟨degree,?_⟩
  filter_upwards [cut] with X cut
  intro row η j window hj M mesh l b ι d r G box i u C prime V blocks room capBound state dim spanCols
    bad good S subset primes avoids product D roots coordinates right projection
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,bound,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact bound.trans (by exact_mod_cast capBound)
  let sample : GridChartFibreCaseAt T θ μ cap H J balance (laterWindowGridWidth row)
      (fun η => η ∈ laterWindowInterval row) (fun η j => laterWindowExponents row η j 2) 2 right l b X :=
    { ι := ι, d := d, r := r, M := M, η := η, j := j, window := window, mesh := mesh
      tree := G, box := box, stage := i, centre := u, parent := C, prime := prime, V := V, blocks := blocks
      state := state, dimension := dim, degreeBound := affine, spanColumns := spanCols, bad := bad, good := good
      primes := S, subset := subset, primeMembers := primes, avoids := avoids, product := product
      branch := D, roots := roots, coordinates := coordinates, projection := projection }
  exact cut row right l b sample (fun _ _ => hj) room

end
end SquareFreeQuintic
