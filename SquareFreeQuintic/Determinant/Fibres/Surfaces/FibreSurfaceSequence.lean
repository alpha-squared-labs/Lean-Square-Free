/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Surfaces.FibreSurfaceGrid
public import SquareFreeQuintic.Counting.Windows.Fibres.FibreSurfaceWindowRay
public import SquareFreeQuintic.Counting.Windows.Fibres.FibreCentreCofactorWindow
public import SquareFreeQuintic.Determinant.Fibres.FibreRayColumns

/-! The fixed finite-degree comparison along a moving sequence of actual surface bases. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Matrix Metric MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section

theorem fibreGridCentreSubsequence {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀) (right : Bool)
    (base : ℕ → PairedDirectionPoint A B roots C₀) :
    ∃ (k : ℕ → ℕ) (c : Fin 5 → ℂ), StrictMono k ∧
      ∀ j, Tendsto (fun n => fibreSurfaceGridRatios right (base (k n)) j) atTop (𝓝 (c j)) := by
  let x n := fibreSurfaceGridRatios right (base n)
  have ball (n : ℕ) : x n ∈ closedBall 0 (C₀^2) := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (sq_nonneg C₀)]
    intro j
    cases right
    · exact (balancedRatioBounds one (base n).leftBalance j).2
    · exact (balancedRatioBounds one (base n).rightBalance j).2
  obtain ⟨c,_,k,inc,conv⟩ := (isCompact_closedBall _ _).tendsto_subseq ball
  exact ⟨k,c,inc,tendsto_pi_nhds.mp conv⟩

/-- A common finite bidegree and determinant budget on a subsequence of
original grid classes of dimension `slot.val+1`. -/
abbrev FibreSequenceBudget {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) {A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ}
    {roots : Fin 5 → ℂ} {C₀ : ℝ} (cutoff : ℝ → ℝ → ℝ) (slot : Fin 5) (right : Bool)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)] (D : ∀ n, Branch (K n))
    (base : ℕ → PairedDirectionPoint A₀ B₀ roots C₀) (M : ℕ → ℕ) (X η j : ℕ → ℝ) : Prop :=
  let ref := (IntermediateField.normalClosure ℚ L ℂ).val.toRingHom
  ∃ (k : ℕ → ℕ) (A B ℓ : ℕ) (ρ saving δ C : ℝ),
    StrictMono k ∧ 0 < ℓ ∧ 0 < δ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let v := k n
    let I := fibreCentreSurfaceIdeal (if right then (D v).b else (D v).a)
    1 ≤ X v ∧ ρ ≤ cutoff (η v) (j v) ∧
    (ℓ:ℝ)*((A:ℝ)*(η v/5)+(B:ℝ)*((5-2*η v)/5))-saving+δ ≤ ρ*monomialWeight (slot.val+1) ℓ ∧
    ∃ rows : Fin ℓ → FilteredSectionIndex 5 A B, (∀ i, rows i ∈ filteredSectionMenu 5 A B) ∧
      LinearIndependent ℂ (fun i => aeval (Sum.elim (D v).a (D v).b)
        ((pairedBoundarySection (D v).θ 0 1)^(rows i).1.val*filteredSectionMonomial (rows i))) ∧
      ∀ (p : Fin ℓ → PairedDirectionPoint A₀ B₀ roots C₀) (α β : Fin ℓ → 𝓞 L),
      (∀ i, fibreSurfaceGridPoint right I (base v) (M v) (X v) (p i)) →
      (∀ i, directionRatios A₀ (integralDirection (p i).left) = gridConjugateRatio T ref (α i)) →
      (∀ i, directionRatios B₀ (integralDirection (p i).right) = gridConjugateRatio T ref (β i)) →
      ∀ σ : gridCoefficientField L →+* ℂ,
      ‖(conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 rows
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤ C*(X v)^(-saving)

abbrev FibreWindowSequenceBudget {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) {A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ}
    {roots : Fin 5 → ℂ} {C₀ : ℝ} (row : LowMiddleWindowRow) (slot : Fin 5) (right : Bool)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)] (D : ∀ n, Branch (K n))
    (base : ℕ → PairedDirectionPoint A₀ B₀ roots C₀) (M : ℕ → ℕ) (X η j : ℕ → ℝ) : Prop :=
  FibreSequenceBudget T θ (fun η j => windowParentRowExponents row η j slot) slot right D base M X η j

/-- The uniform multiplicity bound for a centre on the limiting base. -/
def fibreSurfaceCentreCap (e : ℕ) (m : Fin 5 → Fin 2 → ℕ) : ℕ :=
  if e < (∑ j : Fin 2,∑ i : Fin 5,m i j) then e-1 else e

/-- Insert the chosen ray and height bounds into the original surface-base
minors along a subsequence with a common limiting centre scheme. -/
theorem fibreSurfaceSequenceBudgetOfCentre {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) {A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ}
    (hA : IsUnit A₀.det) (hB : IsUnit B₀.det) {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀)
    (right : Bool) (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (D : ∀ n, Branch (K n)) (e : ℕ) (d : ℕ → ℕ) (vol : 0 < mixedVolume 3 d 1 1)
    (dim : ∀ n, Algebra.trdeg ℂ (K n)=3) (mixed : ∀ n, MixedDegrees (D n) 3 d)
    (base : ℕ → PairedDirectionPoint A₀ B₀ roots C₀) (M : ℕ → ℕ) (X η j : ℕ → ℝ)
    (large : Tendsto X atTop atTop) (w : ℝ) (wp : 0 < w) (mesh : ∀ n, (X n)^w ≤ (M n:ℝ))
    (k : ℕ → ℕ) (incr : StrictMono k) (c : Fin 5 → ℂ)
    (conv : ∀ i, Tendsto (fun n => fibreSurfaceGridRatios right (base (k n)) i) atTop (𝓝 (c i)))
    (m : Fin 5 → Fin 2 → ℕ) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (dimJ : affineDimension (fibreCentreCoefficientIdeal
      (fun n => fibreCentreSurfaceIdeal (if right then (D (k n)).b else (D (k n)).a)))=3)
    (centre : fibreCentreSchemeCentreBound (fibreCentreCoefficientIdeal
      (fun n => fibreCentreSurfaceIdeal (if right then (D (k n)).b else (D (k n)).a))) Q.val e m)
    (a b : ℕ) (ap : 0 < a) (bp : 0 < b) (h ρ : ℝ) (cutoff : ℝ → ℝ → ℝ)
    (strict : fibreSurfaceCentreCap e m=0 ∨ (1+1/(3:ℝ))*h/(mixedVolume 3 d 1 ((b:ℝ)/a))^(1/3:ℝ)-
      (w^2/(fibreSurfaceCentreCap e m:ℝ))^(1/3:ℝ) < ρ)
    (heights : ∀ n, (η n+((b:ℝ)/a)*(5-2*η n))/5 ≤ h ∧ ρ ≤ cutoff (η n) (j n)) :
    FibreSequenceBudget T θ cutoff 2 right D base M X η j := by
  let I n := fibreCentreSurfaceIdeal (if right then (D (k n)).b else (D (k n)).a)
  let cap := fibreSurfaceCentreCap e m
  let degree := mixedIntegralVolume 3 d a b
  have degreePos : 0 < degree := by
    apply (Nat.cast_pos (α := ℝ)).mp
    change 0 < (mixedIntegralVolume 3 d a b:ℝ)
    rw [mixedIntegralVolume_cast]
    exact mixedVolume_pos vol (Nat.cast_pos.mpr ap) (Nat.cast_pos.mpr bp)
  have compare := mixedIntegralVolume_slope 3 d a b ap
  obtain ⟨ε,ep,columns⟩ := fibreSurfaceRayColumns a b degree ap bp degreePos h ρ w wp cap
    (by simpa only [degree,compare] using strict)
  have hom (n : ℕ) (P : MvPolynomial (Fin 5) ℂ) (mem : P ∈ I n) (q : ℕ) : homogeneousComponent q P ∈ I n :=
    fibreCentreSurfaceHomogeneous _ P mem q
  obtain ⟨R,rone,analytic⟩ := fibreSurfaceConjugateGridBounds T θ hA hB one right I
    (base ∘ k) c conv hom dimJ centre w wp (M ∘ k)
  obtain ⟨W,_,grid⟩ := analytic ε ep
  obtain ⟨n,_,lp,margin,select⟩ := (columns W).exists
  let A := a*n
  let B := b*n
  let ℓ := projectedBlockLength (Fintype.card ((Fin a → Fin 5) × (Fin b → Fin 5))) 3 degree n
  let saving := fibreSurfaceTaylorSaving ℓ cap ε w W
  let δ := ρ*monomialWeight 3 ℓ - ((ℓ:ℝ)*(A:ℝ)*h-saving)
  have dp : 0 < δ := sub_pos.mpr margin
  obtain ⟨C,cp,stable⟩ := grid (a := A) (b := B) (ℓ := ℓ) lp
  have tend : Tendsto (X ∘ k) atTop atTop := large.comp incr.tendsto_atTop
  refine ⟨k,A,B,ℓ,ρ,saving,δ,C,incr,lp,dp,cp,?_⟩
  filter_upwards [stable,tend.eventually (eventually_ge_atTop R)] with t bounds atScale
  have atScale' : R ≤ X (k t) := atScale
  have fit := heights (k t)
  have height : (A:ℝ)*(η (k t)/5)+(B:ℝ)*((5-2*η (k t))/5) ≤ (A:ℝ)*h := by
    have eqn : (A:ℝ)*(η (k t)/5)+(B:ℝ)*((5-2*η (k t))/5) =
        (A:ℝ)*((η (k t)+((b:ℝ)/a)*(5-2*η (k t)))/5) := by
      dsimp only [A,B]
      push_cast
      field_simp [show (a:ℝ) ≠ 0 by exact_mod_cast ap.ne']
    rw [eqn]
    exact mul_le_mul_of_nonneg_left fit.1 (Nat.cast_nonneg _)
  have finite : (ℓ:ℝ)*((A:ℝ)*(η (k t)/5)+(B:ℝ)*((5-2*η (k t))/5))-saving+δ ≤
      ρ*monomialWeight 3 ℓ := by
    have := mul_le_mul_of_nonneg_left height (Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)
    dsimp only [δ]
    linarith only [this]
  obtain ⟨rows,member,ind⟩ := select (K (k t)) (D (k t)) d (dim (k t)) (mixed (k t)) rfl
  refine ⟨rone.trans atScale',fit.2,finite,rows,member,ind,fun p α β ok ra rb => ?_⟩
  exact bounds (X (k t)) atScale' (mesh (k t)) p α β ok ra rb rows member

/-- For any sequence of threefolds with a fixed surface degree and mixed
degree profile, one subsequence admits a single finite bidegree and column
length. The strict exponent budget and the bounds at all embeddings then
apply to those original columns on every paired cell on the tail. -/
theorem fibreSurfaceSequenceBudget {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) {A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ}
    (hA : IsUnit A₀.det) (hB : IsUnit B₀.det) {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀)
    (row : LowMiddleWindowRow) (right : Bool) (K : ℕ → Type)
    [Kfield : ∀ n, Field (K n)] [Kalg : ∀ n, Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0 < e) (d : ℕ → ℕ) (vol : 0 < mixedVolume 3 d 1 1)
    (dim : ∀ n,Algebra.trdeg ℂ (K n)=3) (mixed : ∀ n,MixedDegrees (D n) 3 d)
    (surface : ∀ n,projectedDegree (if right then (D n).b else (D n).a) 2 e)
    (base : ℕ → PairedDirectionPoint A₀ B₀ roots C₀) (M : ℕ → ℕ) (X η j : ℕ → ℝ)
    (large : Tendsto X atTop atTop) (mesh : ∀ n, (X n)^(0.15605:ℝ) ≤ (M n:ℝ))
    (window : ∀ n,windowParentRowContains row (η n)) :
    FibreWindowSequenceBudget T θ row 2 right D base M X η j := by
  obtain ⟨r,c,hr,conv⟩ := fibreGridCentreSubsequence one right base
  have geometry : ∃ (s : ℕ → ℕ) (m : Fin 5 → Fin 2 → ℕ)
      (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      let I := fun n => fibreCentreSurfaceIdeal (if right then (D (r (s n))).b else (D (r (s n))).a)
      let weight := ∑ j,∑ i,m i j
      let cap := if e < weight then e-1 else e
      StrictMono s ∧ affineDimension (fibreCentreCoefficientIdeal I)=3 ∧
      fibreCentreSchemeCentreBound (fibreCentreCoefficientIdeal I) Q.val e m ∧
      (right=false → 0 < cap → fibreCentreWindowAt d e weight cap) ∧
      (right=true → 0 < cap →
        (2/3:ℝ)/(mixedVolume 3 d 1 (1/2))^(1/3:ℝ)-(0.15605^2/cap)^(1/3:ℝ)<0.0652) := by
    cases right
    · obtain ⟨s,m,Q,incr,dimJ,centre,budget⟩ := @fibreCentreDirectionTaylorInput
        (fun n => K (r n)) (fun n => Kfield (r n)) (fun n => Kalg (r n))
        (fun n => D (r n)) e he (fun n => surface (r n))
        (fun _ => d) (fun n => dim (r n)) (fun n => mixed (r n))
      exact ⟨s,m,Q,incr,dimJ,centre,fun _ pos => budget pos 0,fun h => (Bool.noConfusion h)⟩
    · obtain ⟨s,Q,incr,dimJ,_,_,centre⟩ := @fibreCentreCofactorTaylorInput
        (fun n => K (r n)) (fun n => Kfield (r n)) (fun n => Kalg (r n))
        (fun n => D (r n)) e he (fun n => surface (r n))
        (fun _ => d) (fun n => dim (r n)) (fun n => mixed (r n))
      refine ⟨s,fun _ _ => 0,Q,incr,dimJ,centre,fun h => (Bool.noConfusion h),fun _ _ => ?_⟩
      simp only [sum_const_zero,Nat.not_lt_zero,ite_false]
      exact cofactorBranchFibreWindow (D 0) e d (dim 0) (mixed 0) (surface 0) he e (Nat.cast_pos.mpr he) le_rfl
  obtain ⟨s,m,Q,hs,dimJ,centre,leftBound,rightBound⟩ := geometry
  let k := r ∘ s
  let w : ℝ := 0.15605
  have wp : 0 < w := by norm_num [w]
  let weight := ∑ j,∑ i,m i j
  let cap := if e < weight then e-1 else e
  obtain ⟨a,b,h,ρ,ap,bp,strict,heights⟩ := fibreSurfaceWindowRay row right d e weight cap leftBound rightBound
  exact fibreSurfaceSequenceBudgetOfCentre T θ hA hB one right K D e d vol dim mixed base M X η j large w wp mesh
    k (hr.comp hs) c (fun i => (conv i).comp hs.tendsto_atTop) m Q dimJ centre a b ap bp h ρ _
    strict (fun n => heights (η n) (j n) (window n))

end
end SquareFreeQuintic
