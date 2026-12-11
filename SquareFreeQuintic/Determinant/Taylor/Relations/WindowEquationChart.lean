/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowEquationFamily

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Metric OAI.QuarticPowerFree
open scoped NumberField Classical
noncomputable section

/-- Realized equations with their own time scales and centers. Restricting
this set retains all correlations among the three inputs. -/
def realizedWindowParameters {r : ℕ} (l s : ℕ) (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ))) :
    Set (windowEquationParameters r l s → ℂ) :=
  (fun v => windowEquationParameter v.1 v.2.1 v.2.2) '' V

def windowClearedEquation {r : ℕ} (l s : ℕ) (roots : Fin (r+1) → ℂ) :=
  pairedTaylorPolynomial roots (fun i => X (.inl (some i))) (X (.inl none)) (windowEquationFamily r l s)

/-- The coarse upper bound given by the finite combined polynomial support
works over every realized family, before using a sharper contact estimate. -/
theorem windowEquationCoarseOrder {r : ℕ} (l s : ℕ) (roots : Fin (r+1) → ℂ) (w : Option (Fin r) → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ))),
      ∀ z ∈ pairedRelationLimits (windowClearedEquation l s roots) (realizedWindowParameters l s V),
      ∃ m, Finsupp.weight w m ≤ D ∧ z m ≠ 0 := by
  let Q := windowClearedEquation l s roots
  let S := ∑ m ∈ Q.support, |Finsupp.weight w m|
  have nn : 0 ≤ S := sum_nonneg fun m _ => abs_nonneg _
  refine ⟨1+S,by linarith,fun V => pairedRelationCoarseOrder Q _ w _ (fun m hm => ?_)⟩
  have le : |Finsupp.weight w m| ≤ S := single_le_sum (f := fun i => |Finsupp.weight w i|) (fun _ _ => abs_nonneg _) hm
  exact (le_abs_self _).trans (by linarith)

/-- Build the compact chart for a bounded family of biforms at a given
embedding. It suffices to test contact on limits obtained from the realized
equations and their own centers, including limits under scalar degeneration. -/
theorem windowChartOfEquations {K : Type} [Field K] [NumberField K] {r : ℕ}
    (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ) (θ : 𝓞 K) (I : Fin (r+1) ↪ Fin 5)
    (l s : ℕ) (w : Option (Fin r) → ℝ) (D C₀ R H : ℝ) (hC : 1 ≤ C₀) (hR : 0 < R) (hH : 1 ≤ H)
    (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ))) (data : ∀ v ∈ V,
      bidegree v.1 l s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ H ∧ ∀ i, ‖v.2.2 i‖ ≤ H)
    (contact : ∀ z ∈ pairedRelationLimits (windowClearedEquation l s (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
        (realizedWindowParameters l s V), ∃ m, Finsupp.weight w m ≤ D ∧ z m ≠ 0) :
    ∃ G : WindowRelationChart T σ θ I w D, G.balance = C₀ ∧ (∀ i, G.radius i = R) ∧
      ∀ v ∈ V, ∃ p ∈ G.params, eval p G.scale = v.2.1 ∧ (∀ i, eval p (G.center i) = v.2.2 i) ∧
        ∃ c : ℂ, c ≠ 0 ∧ map (eval p) G.relation = MvPolynomial.C c*v.1 := by
  let S := realizedWindowParameters l s V
  have subset : S ⊆ closedBall 0 H := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨deg,nz,sc,ct⟩ := data v hv
    exact (windowEquationEncoding v.1 deg nz v.2.1 v.2.2 H hH sc ct).1
  let G : WindowRelationChart T σ θ I w D := {
    Param := windowEquationParameters r l s
    center := fun i => X (.inl (some i))
    scale := X (.inl none)
    relation := windowEquationFamily r l s
    params := closure S
    compact := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal subset isClosed_closedBall)
    radius := fun _ => R
    positive := fun _ => hR
    balance := C₀
    one_le_balance := hC
    leftDegree := l
    rightDegree := s
    degree := fun p _ => windowEquationFamilyDegree r l s p
    survives := by rw [pairedRelationLimitsClosure]; exact contact }
  refine ⟨G,rfl,fun _ => rfl,?_⟩
  intro v hv
  obtain ⟨deg,nz,sc,ct⟩ := data v hv
  let p := windowEquationParameter (l := l) (s := s) v.1 v.2.1 v.2.2
  have member : p ∈ S := ⟨v,hv,rfl⟩
  exact ⟨p,subset_closure member,eval_X _,fun i => eval_X _,
    (windowEquationEncoding v.1 deg nz v.2.1 v.2.2 H hH sc ct).2⟩

/-- The same chart works for every integral sample in a realized equation
family. The data for each cell consist of its actual relation at the
conjugate points, its bidegree, and membership of the cell triple in V. -/
theorem windowEquationSamples {K : Type} [Field K] [NumberField K] {r : ℕ}
    (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ) (B : ℝ) (hB : 0 < B)
    (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (j : Fin (r+1)) (θ : 𝓞 K) (l s : ℕ)
    (w ξ D H : ℝ) (hH : 1 ≤ H) (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ)))
    (data : ∀ v ∈ V, bidegree v.1 l s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ H ∧ ∀ i, ‖v.2.2 i‖ ≤ H) :
    let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
    let roots := fun i => σ (gridFieldEmbeddings T i (θ:K))
    roots (I j) ≠ roots (I 0) →
    (∀ z ∈ pairedRelationLimits (windowClearedEquation l s (roots ∘ I)) (realizedWindowParameters l s V),
      ∃ m, Finsupp.weight weights m ≤ D ∧ z m ≠ 0) →
    ∃ G : WindowRelationChart T σ θ I weights D, ∀ (X : ℝ) (M μ : ℕ), 1 ≤ X → X^w ≤ (M:ℝ) →
      ∀ {N : ℕ} (n : Fin N → ℕ) (α β : Fin N → 𝓞 K) (n₀ : ℕ) (α₀ β₀ : 𝓞 K),
      integralGridAxis T α₀ = left → integralGridAxis T β₀ = right → 2*‖roots 0‖ < n₀ →
      balancedIntegralInput T θ μ B (n₀,α₀,β₀) →
      (∀ i, integralGridAxis T (α i) = left ∧ integralGridAxis T (β i) = right) →
      (∀ i, 2*‖roots 0‖ < n i ∧ X ≤ n i ∧ balancedIntegralInput T θ μ B (n i,α i,β i)) →
      (∀ i, directionGridCell M (integralGridDirection T (α i) left) = directionGridCell M (integralGridDirection T α₀ left)) →
      ∀ P : BiPoly (r+1), (P,((X^(-ξ):ℝ):ℂ),fun i => gridConjugateRatio T σ α₀ (I i.succ)) ∈ V →
      P ∉ ambientIdeal roots I →
      (∀ i, eval (Sum.elim (gridConjugateRatio T σ (α i) ∘ I) (gridConjugateRatio T σ (β i) ∘ I)) P = 0) →
      windowRelationSample G left right X ξ α β := by
  intro weights roots distinct contact
  obtain ⟨C₀,R,hC,hR,cell⟩ := windowRelationSampleOfCell T σ B hB left right I j
  obtain ⟨G,bal,rad,encode⟩ := windowChartOfEquations T σ θ I l s weights D C₀ R H hC (zero_lt_one.trans_le hR) hH V data contact
  refine ⟨G,?_⟩
  intro X M μ hx mesh N n α β n₀ α₀ β₀ ax bx big bal₀ axes inp same P member outside zeros
  obtain ⟨p,hp,scale,center,c,nz,pol⟩ := encode _ member
  apply cell θ μ D w ξ X M G bal (fun i => (rad i).ge) hx mesh n α β n₀ α₀ β₀ ax bx big bal₀ axes inp same p hp
    scale center distinct
  · rw [pol,Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.mpr nz).map (MvPolynomial.C : ℂ →+* BiPoly (r+1)))]
    exact outside
  · intro i
    rw [pol,map_mul,zeros,mul_zero]

end
end SquareFreeQuintic
