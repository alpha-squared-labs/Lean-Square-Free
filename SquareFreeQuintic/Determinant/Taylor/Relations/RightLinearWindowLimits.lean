/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowNormalization

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Classical Topology NumberField
noncomputable section
universe u

/-- Realization by a branch with fixed roots and a fixed birational
projection. The function field varies over the realized equations. -/
def birationalWindowRealized (r l s : ℕ) (θ : Fin 5 → ℂ) (I : Fin (r+1) ↪ Fin 5) (P : BiPoly (r+1)) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : Algebra ℂ F) (Z : Branch F),
    Z.θ = θ ∧ fullProjections Z r ∧ birationalSection Z I P l s

/-- Realization by a branch with fixed roots and a fixed birational
projection. The function field varies over the realized equations. -/
def rightLinearWindowRealized (r l : ℕ) (θ : Fin 5 → ℂ) (I : Fin (r+1) ↪ Fin 5) (P : BiPoly (r+1)) : Prop :=
  birationalWindowRealized.{u} r l 1 θ I P

/-- Realization by a threefold with fixed roots and a fixed birational
projection. The function field varies over the realized equations. -/
def quadraticWindowRealized (θ : Fin 5 → ℂ) (I : Fin 4 ↪ Fin 5) (P : BiPoly 4) : Prop :=
  rightLinearWindowRealized.{u} 3 2 θ I P

/-- Transfer any uniform boundary order to the normalized coefficient
closure of a realized family of right-linear pencils. -/
theorem rightLinearWindowLimitOrderOfContact {r l d : ℕ} (S : Set (BiPoly (r+1)))
    (contact : windowFamilyBoundaryOrder (l := l) (s := 1) S d) (roots : Fin (r+1) → ℂ)
    (H w ξ : ℝ) (one : 1 ≤ H) (hw : 0 ≤ w) (W : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ)))
    (data : ∀ q ∈ W, (q.1 ∈ S ∧ bidegree q.1 l 1 ∧ q.1 ≠ 0) ∧ ‖q.2.1‖ ≤ H ∧
      ∀ j, 1/H ≤ ‖q.2.2 j‖ ∧ ‖q.2.2 j‖ ≤ H) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation l 1 roots) (realizedWindowParameters l 1 W),
      ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin r => w)) m ≤ max (d*w) (1-ξ+((l-2:ℕ):ℝ)*w) ∧ v m ≠ 0 := by
  intro v hv
  obtain ⟨x,hx,conv⟩ := mem_closure_iff_seq_limit.mp hv
  have lift (n : ℕ) : ∃ q ∈ W,
      let p := windowEquationParameter (l := l) (s := 1) q.1 q.2.1 q.2.2
      let f := map (eval p) (windowClearedEquation l 1 roots)
      f ≠ 0 ∧ normalizedTaylorCoefficients f = x n := by
    obtain ⟨_,⟨_,⟨⟨q,hq,rfl⟩,nz⟩,rfl⟩,eqn⟩ := hx n
    exact ⟨q,hq,nz,eqn⟩
  choose q hq qn eqn using lift
  exact rightLinearWindowNormalizedLimit S contact (fun t => (q t).1) (fun t => (data _ (hq t)).1.1)
    (fun t => (data _ (hq t)).1.2.1) (fun t => (data _ (hq t)).1.2.2) (fun t => (q t).2.1) (fun t => (q t).2.2)
    roots H w ξ one hw (fun t => (data _ (hq t)).2.1) (fun t => (data _ (hq t)).2.2) v qn (by simpa only [eqn] using conv)

/-- Transfer any uniform boundary order to the normalized coefficient
closure of a realized family of (2,1) pencils. -/
theorem quadraticWindowLimitOrderOfContact {d : ℕ} (S : Set (BiPoly 4))
    (contact : windowFamilyBoundaryOrder (l := 2) (s := 1) S d) (roots : Fin 4 → ℂ)
    (H w ξ : ℝ) (one : 1 ≤ H) (hw : 0 ≤ w) (W : Set (BiPoly 4 × ℂ × (Fin 3 → ℂ)))
    (data : ∀ q ∈ W, (q.1 ∈ S ∧ bidegree q.1 2 1 ∧ q.1 ≠ 0) ∧ ‖q.2.1‖ ≤ H ∧
      ∀ j, 1/H ≤ ‖q.2.2 j‖ ∧ ‖q.2.2 j‖ ≤ H) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation 2 1 roots) (realizedWindowParameters 2 1 W),
      ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ max (d*w) (1-ξ) ∧ v m ≠ 0 := by
  intro v hv
  obtain ⟨x,hx,conv⟩ := mem_closure_iff_seq_limit.mp hv
  have lift (n : ℕ) : ∃ q ∈ W,
      let p := windowEquationParameter (l := 2) (s := 1) q.1 q.2.1 q.2.2
      let f := map (eval p) (windowClearedEquation 2 1 roots)
      f ≠ 0 ∧ normalizedTaylorCoefficients f = x n := by
    obtain ⟨_,⟨_,⟨⟨q,hq,rfl⟩,nz⟩,rfl⟩,eqn⟩ := hx n
    exact ⟨q,hq,nz,eqn⟩
  choose q hq qn eqn using lift
  exact quadraticWindowNormalizedLimit S contact (fun t => (q t).1) (fun t => (data _ (hq t)).1.1)
    (fun t => (data _ (hq t)).1.2.1) (fun t => (data _ (hq t)).1.2.2) (fun t => (q t).2.1) (fun t => (q t).2.2)
    roots H w ξ one hw (fun t => (data _ (hq t)).2.1) (fun t => (data _ (hq t)).2.2) v qn (by simpa only [eqn] using conv)

/-- The sharp order bound on the whole coefficient closure,
including specializations whose boundary polynomial vanishes. -/
theorem quadraticWindowLimitOrder (θ : Fin 5 → ℂ) (I : Fin 4 ↪ Fin 5) (roots : Fin 4 → ℂ)
    (H w ξ : ℝ) (one : 1 ≤ H) (hw : 0 ≤ w) (W : Set (BiPoly 4 × ℂ × (Fin 3 → ℂ)))
    (data : ∀ q ∈ W, quadraticWindowRealized.{u} θ I q.1 ∧ ‖q.2.1‖ ≤ H ∧
      ∀ j, 1/H ≤ ‖q.2.2 j‖ ∧ ‖q.2.2 j‖ ≤ H) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation 2 1 roots) (realizedWindowParameters 2 1 W),
      ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ max (4*w) (1-ξ) ∧ v m ≠ 0 := by
  let S : Set (BiPoly 4) := {P | quadraticWindowRealized.{u} θ I P}
  refine quadraticWindowLimitOrderOfContact S ?_ roots H w ξ one hw W ?_
  · intro P mem z c A bounds lim
    choose K fld alg D same full sec using mem
    exact @quadraticBoundaryContact K fld alg D I P z c A (fun t => ⟨(same t).trans (same 0).symm,full t,sec t⟩) bounds lim
  · intro q hq
    obtain ⟨realized,sc,ct⟩ := data q hq
    obtain ⟨F,_,_,Z,_,_,sec⟩ := realized
    exact ⟨⟨(data q hq).1,sec.1.1,fun hz => sec.1.2.1 (hz ▸ Ideal.zero_mem _)⟩,sc,ct⟩

/-- The unrestricted (2,1) row uses degree-five interpolation. It
applies to every nonzero (2,1) biform and all its normalized limits. -/
theorem quadraticWindowInterpolationOrder (roots : Fin 4 → ℂ) (H w ξ : ℝ) (one : 1 ≤ H) (hw : 0 ≤ w)
    (W : Set (BiPoly 4 × ℂ × (Fin 3 → ℂ))) (data : ∀ q ∈ W,
      bidegree q.1 2 1 ∧ q.1 ≠ 0 ∧ ‖q.2.1‖ ≤ H ∧ ∀ j, 1/H ≤ ‖q.2.2 j‖ ∧ ‖q.2.2 j‖ ≤ H) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation 2 1 roots) (realizedWindowParameters 2 1 W),
      ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ max (5*w) (1-ξ) ∧ v m ≠ 0 := by
  let S : Set (BiPoly 4) := {P | bidegree P 2 1}
  refine quadraticWindowLimitOrderOfContact (d := 5) S ?_ roots H w ξ one hw W ?_
  · intro P deg z c A _ lim
    exact movingWindowInterpolation (boundaryInterpolation 2 1).2.2.2.1 P deg z c A lim
  · intro q hq
    obtain ⟨deg,nz,sc,ct⟩ := data q hq
    exact ⟨⟨deg,deg,nz⟩,sc,ct⟩

/-- A single permutation for each embedding transports every realized
birational section, independent of its function field. -/
theorem conjugateBirationalWindowRealized {r l s : ℕ} {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (I : Fin (r+1) ↪ Fin 5)
    (σ : gridCoefficientField K →+* ℂ) :
    ∃ J : Fin (r+1) ↪ Fin 5, ∀ P : BiPoly (r+1), birationalWindowRealized.{u} r l s (fun i => T.σ i (θ:K)) I P →
      birationalWindowRealized.{u} r l s (fun i => T.σ i (θ:K)) J (map (gridComplexExtension σ).toRingHom P) := by
  obtain ⟨π,emb⟩ := gridFieldPermutation T σ
  refine ⟨I.trans π.toEmbedding,?_⟩
  rintro P ⟨F,fld,alg,Z,same,full,sec⟩
  obtain ⟨π',co,rel,rank,_,_⟩ := windowConjugateEquation T Z θ (congrFun same) I P sec.1 σ
  have perm : π' = π := by
    apply Equiv.ext; intro i; apply Z.distinct
    exact (co i).trans ((emb i _).trans (congrFun same (π i)).symm)
  subst π'
  exact ⟨F,fld,alg,Z,same,full,rel,IntermediateField.finrank_eq_one_iff_eq_top.mp
    (rank.symm.trans (IntermediateField.finrank_eq_one_iff_eq_top.mpr sec.2))⟩


/-- A single permutation for each embedding transports every realized
birational section, independent of its function field. -/
theorem conjugateRightLinearWindowRealized {r l : ℕ} {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (I : Fin (r+1) ↪ Fin 5)
    (σ : gridCoefficientField K →+* ℂ) :
    ∃ J : Fin (r+1) ↪ Fin 5, ∀ P : BiPoly (r+1), rightLinearWindowRealized.{u} r l (fun i => T.σ i (θ:K)) I P →
      rightLinearWindowRealized.{u} r l (fun i => T.σ i (θ:K)) J (map (gridComplexExtension σ).toRingHom P) :=
  conjugateBirationalWindowRealized.{u} (r := r) (l := l) (s := 1) T θ I σ

/-- A single permutation for each embedding transports every realized
birational section, independent of its function field. -/
theorem conjugateQuadraticWindowRealized {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (I : Fin 4 ↪ Fin 5)
    (σ : gridCoefficientField K →+* ℂ) :
    ∃ J : Fin 4 ↪ Fin 5, ∀ P : BiPoly 4, quadraticWindowRealized.{u} (fun i => T.σ i (θ:K)) I P →
      quadraticWindowRealized.{u} (fun i => T.σ i (θ:K)) J (map (gridComplexExtension σ).toRingHom P) :=
  conjugateRightLinearWindowRealized.{u} (r := 3) (l := 2) T θ I σ

end
end SquareFreeQuintic
