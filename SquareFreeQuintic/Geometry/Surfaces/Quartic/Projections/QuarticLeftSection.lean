/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.BirationalAffineFibre
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftBaseLocus
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The actual scheme section off a left projection centre. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- The hyperplane imposing one of the two target coordinates of a left triple. -/
def tripleFibreHyperplane (I : Fin 3 ↪ Fin 5) (s : Fin 2 → ℂ) (i : Fin 2) : A₅ :=
  X (I i.succ) - C (s i) * X (I 0)

theorem tripleFibreHyperplaneHomogeneous (I : Fin 3 ↪ Fin 5) (s : Fin 2 → ℂ) (i : Fin 2) :
    (tripleFibreHyperplane I s i).IsHomogeneous 1 :=
  (isHomogeneous_X ..).sub (isHomogeneous_C_mul_X (s i) (I 0))

/-- The scheme cut out by the two target equations on the original cone. -/
def tripleFibreSection (J : Ideal A₅) (I : Fin 3 ↪ Fin 5) (s : Fin 2 → ℂ) : Ideal A₅ :=
  (J ⊔ Ideal.span {tripleFibreHyperplane I s 0}) ⊔ Ideal.span {tripleFibreHyperplane I s 1}

theorem tripleFibreSection_atInfinity (J : Ideal A₅) (I : Fin 3 ↪ Fin 5) (s : Fin 2 → ℂ)
    (w : Fin 5 → ℂ) (inf : w (I 0) = 0) :
    w ∈ zeroLocus ℂ (tripleFibreSection J I s) ↔
      w ∈ zeroLocus ℂ J ∧ ∀ i : Fin 3, w (I i) = 0 := by
  have cut (i : Fin 2) : w ∈ zeroLocus ℂ (Ideal.span {tripleFibreHyperplane I s i}) ↔ w (I i.succ) = 0 := by
    change Ideal.span {_} ≤ RingHom.ker (aeval w).toRingHom ↔ _
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [tripleFibreHyperplane,inf]
  change tripleFibreSection J I s ≤ RingHom.ker (aeval w).toRingHom ↔ _
  rw [tripleFibreSection,sup_le_iff,sup_le_iff]
  change (w ∈ zeroLocus ℂ J ∧ w ∈ zeroLocus ℂ (Ideal.span {tripleFibreHyperplane I s 0})) ∧
    w ∈ zeroLocus ℂ (Ideal.span {tripleFibreHyperplane I s 1}) ↔ _
  rw [cut,cut]
  constructor
  · rintro ⟨⟨point,h₀⟩,h₁⟩
    refine ⟨point,?_⟩
    intro i
    fin_cases i
    · exact inf
    · exact h₀
    · exact h₁
  · rintro ⟨point,all⟩
    exact ⟨⟨point,all (0 : Fin 2).succ⟩,all (1 : Fin 2).succ⟩

/-- On a nonempty principal open of the target plane, the pivot chart of
the homogeneous section has exactly the evaluation ideal of one point. -/
theorem birationalTripleOutsideFibre {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (I : Fin 3 ↪ Fin 5) (live : x (I 0) ≠ 0)
    (ind : AlgebraicIndependent ℂ (fun i : Fin 2 => x (I i.succ) / x (I 0)))
    (gen : IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => x (I i.succ) / x (I 0))) = ⊤) :
    ∃ d : MvPolynomial (Fin 2) ℂ, d ≠ 0 ∧ ∀ s : Fin 2 → ℂ, aeval s d ≠ 0 →
      ∃ z : Fin 4 → ℂ,
        (tripleFibreSection (fibreCentreSurfaceIdeal x) I s).map
            (TauCeti.dehomogenize (R := ℂ) (I 0)).toRingHom =
          RingHom.ker (aeval (R := ℂ) z).toRingHom := by
  let p := I 0
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let a (j : Fin 4) := x (p.succAbove j) / x p
  let ι (j : Fin 2) := (finSuccAboveEquiv p).symm ⟨I j.succ,I.injective.ne (Fin.succ_ne_zero j)⟩
  have axes (i : Fin 2) : p.succAbove (ι i) = I i.succ := by
    exact congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨I i.succ,_⟩)
  have coordinates : a ∘ ι = fun i : Fin 2 => x (I i.succ) / x (I 0) := by
    funext i
    change x (p.succAbove (ι i)) / x p = _
    rw [axes]
  obtain ⟨d,nd,fibre⟩ := birationalAffineFibre a ι (coordinates.symm ▸ ind) (coordinates.symm ▸ gen)
  refine ⟨d,nd,fun s ns => ?_⟩
  obtain ⟨z,_,eqn⟩ := fibre s ns
  refine ⟨z,?_⟩
  have cut (i : Fin 2) : δ (tripleFibreHyperplane I s i) = X (ι i) - C (s i) := by
    rw [tripleFibreHyperplane,map_sub,map_mul]
    have first : δ (X (I i.succ)) = X (ι i) := by
      rw [←axes i]
      exact (TauCeti.dehomogenize_X p _).trans (Fin.insertNth_apply_succAbove p _ _ _)
    have pivot : δ (X (I 0)) = 1 := by
      change δ (X p) = 1
      simp [δ]
    simp [first,pivot]
  have chart : (fibreCentreSurfaceIdeal x).map δ.toRingHom = RingHom.ker (aeval (R := ℂ) a).toRingHom := by
    rw [fibreCentreSurfaceChart x p live]
    let f := fibreBoundaryBaseEvaluation x p
    let j := (blockField x).val
    have h : j.comp f = aeval a := by
      apply algHom_ext
      intro i
      simp only [AlgHom.comp_apply,aeval_X]
      change j (aeval _ (X i)) = _
      rw [aeval_X]
      rfl
    change RingHom.ker f.toRingHom = _
    rw [←h]
    exact (RingHom.ker_comp_of_injective f.toRingHom j.injective).symm
  change (tripleFibreSection _ I s).map δ.toRingHom = _
  rw [tripleFibreSection,Ideal.map_sup,Ideal.map_sup,chart,Ideal.map_span,Ideal.map_span,
    Set.image_singleton,Set.image_singleton]
  change RingHom.ker (aeval a).toRingHom ⊔ Ideal.span {δ (tripleFibreHyperplane I s 0)} ⊔
    Ideal.span {δ (tripleFibreHyperplane I s 1)} = _
  have range : Set.range (fun i => X (ι i) - C (s i)) =
      {X (ι 0) - C (s 0), X (ι 1) - C (s 1)} := by
    ext Q
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [cut,cut,sup_assoc,←Ideal.span_union,←Set.insert_eq,←range,eqn]

/-- The two ratios of every retained left triple on a full surface are independent. -/
theorem leftTripleRatioIndependent {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) :
    AlgebraicIndependent ℂ (fun i : Fin 2 => D.a (I i.succ) / D.a (I 0)) := by
  let S := univ.map I
  let idx (i : Fin 3) : S := ⟨I i,mem_map_of_mem _ (mem_univ i)⟩
  have cone := ((branchCoordinates D D.a (Or.inl rfl) 2 full.2.1).1 S (by simp [S])).comp idx
    (fun _ _ h => I.injective (congrArg Subtype.val h))
  exact surfaceTripleRatioIndependent (D.a ∘ I) (D.unitCoords (I 0)).1 cone

/-- A hyperplane specifying a ratio of the retained coordinates does not
contain the full left image. -/
theorem tripleFibreHyperplane_notMem {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) (s : Fin 2 → ℂ) (i : Fin 2) :
    tripleFibreHyperplane I s i ∉ fibreCentreSurfaceIdeal D.a := by
  intro mem
  have van := (fibreCentreSurfaceEquation D.a _ (tripleFibreHyperplaneHomogeneous I s i)).mp mem
  simp only [tripleFibreHyperplane,map_sub,map_mul,aeval_X,aeval_C,sub_eq_zero] at van
  have ratio := (div_eq_iff (D.unitCoords (I 0)).1).mpr van
  let B : MvPolynomial (Fin 2) ℂ := X i - C (s i)
  have nv : B ≠ 0 := by
    intro zero
    have test := congrArg (aeval (R := ℂ) (fun _ : Fin 2 => (Polynomial.X : Polynomial ℂ))) zero
    exact Polynomial.X_sub_C_ne_zero (s i) (by simpa [B,Polynomial.algebraMap_apply] using test)
  have ev : aeval (fun j : Fin 2 => D.a (I j.succ) / D.a (I 0)) B = 0 := by
    simp only [B,map_sub,aeval_X,aeval_C,ratio,sub_self]
  exact nv ((algebraicIndependent_iff_injective_aeval.mp (leftTripleRatioIndependent D full I))
    (ev.trans (map_zero _).symm))

/-- The outside part of a general centre cut of the actual left image
in the double orbit is one reduced point. -/
theorem quarticLeftOutsideFibre {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (I : Fin 3 ↪ Fin 5) :
    ∃ d : MvPolynomial (Fin 2) ℂ, d ≠ 0 ∧ ∀ s : Fin 2 → ℂ, aeval s d ≠ 0 →
      ∃ z : Fin 4 → ℂ,
        (tripleFibreSection (fibreCentreSurfaceIdeal D.a) I s).map
            (TauCeti.dehomogenize (R := ℂ) (I 0)).toRingHom =
          RingHom.ker (aeval (R := ℂ) z).toRingHom := by
  exact birationalTripleOutsideFibre D.a I (D.unitCoords (I 0)).1 (leftTripleRatioIndependent D full I)
    ((doubleOrbitLeftProjection D full mixed rows).1 I)

end
end SquareFreeQuintic
