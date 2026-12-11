/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Grid.QuinticWindowMinor

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- A lifted filtered section in all five conjugate coordinates. Dividing
by its fixed column constant gives exactly the normalized analytic column. -/
def fullFilteredSection {h A B n : ℕ} (roots : Fin h → ℂ) (I : Fin h ↪ Fin 5) (o j : Fin h)
    (e : FilteredSectionIndex h A B) (u v : Fin n → Fin 5) : BiPoly 5 :=
  C (((roots o-roots j)^e.1.val)⁻¹)*integralFieldColumn 1 1 I o j e u v

theorem fullFilteredSectionDegree {h A B n : ℕ} (roots : Fin h → ℂ) (I : Fin h ↪ Fin 5) (o j : Fin h)
    (e : FilteredSectionIndex h A B) (menu : e ∈ filteredSectionMenu h A B) (u v : Fin n → Fin 5) :
    bidegree (fullFilteredSection roots I o j e u v) (A+n) (B+n) := by
  intro m hm
  rw [fullFilteredSection,← smul_eq_C_mul] at hm
  exact integralFieldColumnDegree _ _ I o j e menu u v m (support_smul hm)

/-- Simultaneous evaluation in the analytic coefficient field or in the
generic-point field of the original branch. -/
theorem fullFilteredSectionValue {F : Type*} [Field F] [Algebra ℂ F] {h A B n : ℕ}
    (a b : Fin 5 → F) (roots : Fin h → ℂ) (I : Fin h ↪ Fin 5) (o j : Fin h) (distinct : roots o ≠ roots j)
    (e : FilteredSectionIndex h A B) (u v : Fin n → Fin 5) :
    aeval (Sum.elim a b) (fullFilteredSection roots I o j e u v) =
      ((∏ z, a (u z))*(∏ z, b (v z)))*
      aeval (Sum.elim (a ∘ I) (b ∘ I)) ((pairedBoundarySection roots o j)^e.1.val*filteredSectionMonomial e) := by
  let φ := algebraMap ℂ F
  have idmat : φ.mapMatrix (1 : Matrix (Fin 5) (Fin 5) ℂ) = 1 := by ext i j; simp [RingHom.mapMatrix_apply,Matrix.one_apply]
  rw [fullFilteredSection,map_mul,aeval_C,aeval_eq_eval₂Hom]
  change φ _ * eval₂ φ (Sum.elim a b) _ = _
  rw [integralFieldColumnEval,idmat,Matrix.one_mulVec,Matrix.one_mulVec,fieldColumnNumeratorValue a b roots I o j distinct]
  have nz : φ ((roots o-roots j)^e.1.val) ≠ 0 := (map_ne_zero φ).mpr (pow_ne_zero _ (sub_ne_zero.mpr distinct))
  rw [map_inv₀,← map_pow]
  change (φ _)⁻¹*(φ _*_*_) = _
  rw [mul_assoc (φ _),inv_mul_cancel_left₀ nz]

private theorem genericIndependence {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F) {ℓ : ℕ}
    (polys : Fin ℓ → BiPoly 5) (ind : LinearIndependent ℂ (fun i => aeval (Sum.elim Z.a Z.b) (polys i))) :
    LinearIndependent ℂ (fun i => Ideal.Quotient.mk (imageIdeal Z (Function.Embedding.refl _)) (polys i)) := by
  let I := imageIdeal Z (Function.Embedding.refl _)
  let ev := aeval (R := ℂ) (Sum.elim Z.a Z.b)
  let lift : BiPoly 5 ⧸ I →ₐ[ℂ] F := Ideal.Quotient.liftₐ I ev (by
    intro P hp
    change eval₂Hom _ _ P = 0 at hp
    have evalOne := congrArg (eval (fun _ : Bool => (1:F))) hp
    rw [map_zero,MvPolynomial.map_eval₂Hom] at evalOne
    change aeval _ P = 0
    rw [aeval_eq_eval₂Hom]
    refine Eq.trans ?_ evalOne
    apply eval₂Hom_congr
    · exact RingHom.ext fun c => by simp
    · funext i; cases i <;> simp
    · rfl)
  exact LinearIndependent.of_comp lift.toLinearMap ind

/-- From vanishing on all row selections to a genuine bihomogeneous cut of
the original five-coordinate branch, even when the projected image has
smaller function field. The section contains every point in the sample. -/
theorem fullFilteredSectionCut {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F) {h A B n ℓ : ℕ}
    (hℓ : 0 < ℓ) (I : Fin h ↪ Fin 5) (o j : Fin h) (different : o ≠ j)
    (e : Fin ℓ → FilteredSectionIndex h A B) (menu : ∀ i, e i ∈ filteredSectionMenu h A B)
    (u v : Fin ℓ → Fin n → Fin 5) (pts : Finset ((Fin 5 → ℂ) × (Fin 5 → ℂ))) :
    let roots := Z.θ ∘ I
    let L := pairedBoundarySection roots o j
    (LinearIndependent ℂ (fun i => aeval (Sum.elim (Z.a ∘ I) (Z.b ∘ I)) (L^(e i).1.val*filteredSectionMonomial (e i))*
      ((∏ z, Z.a (u i z))*(∏ z, Z.b (v i z))))) →
    (∀ pick : Fin ℓ → pts, (Matrix.of fun i t =>
      ((∏ z, (pick i).val.1 (u t z))*(∏ z, (pick i).val.2 (v t z)))*
      eval (Sum.elim ((pick i).val.1 ∘ I) ((pick i).val.2 ∘ I)) (L^(e t).1.val*filteredSectionMonomial (e t))).det = 0) →
    ∃ P : BiPoly 5, bidegree P (A+n) (B+n) ∧ P ∉ imageIdeal Z (Function.Embedding.refl _) ∧
      ∀ x ∈ pts, eval (Sum.elim x.1 x.2) P = 0 := by
  intro roots L ind minors
  let P i := fullFilteredSection roots I o j (e i) (u i) (v i)
  have diff : roots o ≠ roots j := fun h => different (I.injective (Z.distinct h))
  apply sectionCutOfMinors Z (Function.Embedding.refl _) (A+n) (B+n) hℓ P pts
    (fun i => fullFilteredSectionDegree roots I o j (e i) (menu i) (u i) (v i))
  · apply genericIndependence
    simpa only [P,fullFilteredSectionValue _ _ roots I o j diff,L,mul_comm] using ind
  · intro pick
    have val (i t) := fullFilteredSectionValue (pick i).val.1 (pick i).val.2 roots I o j diff (e t) (u t) (v t)
    simp only [aeval_eq_eval] at val
    exact (congrArg Matrix.det (Matrix.ext val)).trans (minors pick)

/-- A finite sample of integral representatives on the original branch.
Vanishing of the minors formed over the normal closure cuts its conjugate
points by a genuine full-coordinate section of the stated bidegree. -/
theorem integralWindowSectionCut {K : Type} {F ι : Type*} [Field K] [NumberField K] [Field F] [Algebra ℂ F]
    [Fintype ι] (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (σ : gridCoefficientField K →+* ℂ) (Z : Branch F) (root : ∀ i, Z.θ i = σ (gridFieldEmbeddings T i (θ:K)))
    {h A B n ℓ : ℕ} (hℓ : 0 < ℓ) (l b : Fin 5) (I : Fin h ↪ Fin 5) (o j : Fin h) (diff : o ≠ j)
    (e : Fin ℓ → FilteredSectionIndex h A B) (menu : ∀ i, e i ∈ filteredSectionMenu h A B)
    (u v : Fin ℓ → Fin n → Fin 5) (points : ι → PrimitiveGridBlock × PrimitiveGridBlock)
    (s t : ι → ℤ) (α β : ι → 𝓞 K) (an : ∀ i, α i ≠ 0) (bn : ∀ i, β i ≠ 0)
    (repA : ∀ i z, s i*(points i).1.val z = T.coord (α i) (Equiv.swap 0 l z))
    (repB : ∀ i z, t i*(points i).2.val z = T.coord (β i) (Equiv.swap 0 b z)) :
    let L := pairedBoundarySection (Z.θ ∘ I) o j
    let P := fun i => integralFieldColumn (integralConjugateMatrix T l) (integralConjugateMatrix T b) I o j (e i) (u i) (v i)
    LinearIndependent ℂ (fun i => aeval (Sum.elim (Z.a ∘ I) (Z.b ∘ I)) (L^(e i).1.val*filteredSectionMonomial (e i))*
      ((∏ z, Z.a (u i z))*(∏ z, Z.b (v i z)))) →
    (∀ pick : Fin ℓ → ι, (gridSectionMatrix (points ∘ pick) (s ∘ pick) (t ∘ pick) P).det = 0) →
    ∃ Q : BiPoly 5, bidegree Q (A+n) (B+n) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
      ∀ i, eval (Sum.elim (gridConjugateRatio T σ (α i)) (gridConjugateRatio T σ (β i))) Q = 0 := by
  classical
  intro L P ind zero
  let cloud i := (gridConjugateRatio T σ (α i),gridConjugateRatio T σ (β i))
  let S := univ.image cloud
  have nonzero (a : 𝓞 K) (ha : a ≠ 0) : σ (gridFieldEmbeddings T 0 (a:K)) ≠ 0 :=
    (map_ne_zero σ).mpr ((map_ne_zero _).mpr (by exact_mod_cast ha))
  have roots : Z.θ ∘ I = fun t => σ (gridFieldEmbeddings T (I t) (θ:K)) := funext (fun t => root (I t))
  obtain ⟨Q,degree,proper,vanish⟩ := fullFilteredSectionCut Z hℓ I o j diff e menu u v S ind (by
    intro sample
    choose pick _ point using fun i => mem_image.mp (sample i).property
    have identity := quinticIntegralMinorIdentity T θ model l b I o j diff e menu u v (points ∘ pick) (s ∘ pick) (t ∘ pick)
      (α ∘ pick) (β ∘ pick) (fun i => an (pick i)) (fun i => bn (pick i)) (fun i => repA (pick i)) (fun i => repB (pick i)) σ
    dsimp only at identity
    rw [zero pick] at identity
    have axes : (∏ i, σ (gridFieldEmbeddings T 0 (α (pick i):K))^(A+n)*σ (gridFieldEmbeddings T 0 (β (pick i):K))^(B+n)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ (nonzero _ (an (pick i)))) (pow_ne_zero _ (nonzero _ (bn (pick i))))
    have rootdiff := sub_ne_zero.mpr (fun neq => diff (I.injective (gridConjugateRootsInjective T θ model σ neq)))
    have vanished : (conjugateFilteredMatrix T θ σ I o j e u v (α ∘ pick) (β ∘ pick)).det = 0 :=
      (mul_eq_zero.mp (identity.symm.trans (by simp))).resolve_left (mul_ne_zero axes (pow_ne_zero _ rootdiff))
    simpa only [← point,cloud,roots,conjugateFilteredMatrix,Function.comp_apply] using vanished)
  exact ⟨Q,degree,proper,fun i => vanish (cloud i) (mem_image_of_mem cloud (mem_univ i))⟩

end
end SquareFreeQuintic
