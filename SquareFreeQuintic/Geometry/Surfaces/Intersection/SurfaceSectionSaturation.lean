/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceSectionHilbert
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import all SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
import Mathlib.Tactic

/-! An additional left curve contributes to the same section degree. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- A residue chart with a transcendental left ratio contributes one
unit of left slope to a graded piece. -/
theorem surfaceSectionCurveColumns {h : ℕ} {E : Type*} [Field E] [Algebra ℂ E]
    (I : Ideal (BiPoly h)) (ev : BiPoly h →ₐ[ℂ] E) (kills : I ≤ RingHom.ker ev.toRingHom)
    (p q t : Fin h) (left : ev (X (.inl p)) = 1) (right : ev (X (.inr q)) = 1)
    (tr : Transcendental ℂ (ev (X (.inl t)))) (n k b : ℕ) :
    (n:ℝ)+1 ≤ conePieceDimension I (((n+k : ℕ):ℤ),b) := by
  let d : ℤ × ℤ := (((n+k : ℕ):ℤ),b)
  let col (j : Fin (n+1)) : BiPoly h := X (.inl p)^(n+k-j.val)*X (.inl t)^j.val*X (.inr q)^b
  have degree (j : Fin (n+1)) : col j ∈ coneDegreeSpace h d := by
    have x (i : Fin h) := isWeightedHomogeneous_X ℂ coneBlockWeight (.inl i)
    have y (i : Fin h) := isWeightedHomogeneous_X ℂ coneBlockWeight (.inr i)
    have di := (((x p).pow (n+k-j.val)).mul ((x t).pow j.val)).mul ((y q).pow b)
    change IsWeightedHomogeneous coneBlockWeight (col j) d
    convert di using 1
    have hj : j.val ≤ n+k := by have := j.isLt; omega
    ext <;> simp [d,coneBlockWeight,Nat.cast_sub hj]
  let qI := Ideal.Quotient.mkₐ ℂ I
  let W := coneQuotientPiece I d
  let v (j : Fin (n+1)) : W := ⟨qI (col j),Submodule.mem_map_of_mem (degree j)⟩
  let e := Ideal.Quotient.liftₐ I ev kills
  let g : W →ₗ[ℂ] E := e.toLinearMap.comp W.subtype
  have value (j : Fin (n+1)) : (g ∘ v) j = (ev (X (.inl t)))^j.val := by
    change ev (col j) = _
    simp [col,left,right]
  have ind : LinearIndependent ℂ v := LinearIndependent.of_comp g (by
    simp only [show (g ∘ v) = _ from funext value]
    exact powers_independent tr (n+1))
  have bound := ind.fintype_card_le_finrank
  rw [Fintype.card_fin] at bound
  change (n:ℝ)+1 ≤ (Module.finrank ℂ W:ℝ)
  exact_mod_cast bound

set_option maxHeartbeats 1100000 in
/-- A separator preserves the known columns in the cut quotient.
An additional curve in the shifted colon quotient raises the left
coefficient of the original section by at least one. -/
theorem surfaceSectionExtraLeftDegree {K E : Type*} [Field K] [Algebra ℂ K]
    [Field E] [Algebra ℂ E] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (u v : ℕ) (f : BiPoly 5) (hom : f ∈ coneDegreeSpace 5 (u,v))
    (nonzero : coneScaleEval D.a D.b f ≠ 0)
    (S : BiPoly 5) (s : ℕ) (sd : S ∈ coneDegreeSpace 5 (s,0)) (k c : ℕ)
    (ev : BiPoly 5 →ₐ[ℂ] E) (p q t : Fin 5)
    (left : ev (X (.inl p)) = 1) (right : ev (X (.inr q)) = 1)
    (tr : Transcendental ℂ (ev (X (.inl t)))) :
    let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {f}
    (∀ n b : ℕ, (c:ℝ)*(n+1) ≤ conePieceDimension (J ⊔ Ideal.span {S}) (((n+k : ℕ):ℤ),b)) →
    J.colon {S} ≤ RingHom.ker ev.toRingHom →
    ((c+1 : ℕ):ℝ) ≤ u*(d 0:ℝ)+v*d 1 := by
  intro J known kills
  have Jh : J.IsHomogeneous (coneDegreeSpace 5) := (coneScaleKernelHomogeneous D.a D.b).sup
    (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,hom⟩))
  apply surfaceSectionLeftDegree D dim mixed u v f hom nonzero (s+k) (c+1)
  intro n b
  have degree : (((n+(s+k) : ℕ):ℤ),(b:ℤ)) - ((s:ℤ),(0:ℤ)) = (((n+k : ℕ):ℤ),(b:ℤ)) := by
    rw [Prod.mk_sub_mk]
    ext <;> simp; omega
  have sum := conePieceColonCut J Jh sd (((n+(s+k) : ℕ):ℤ),b)
  rw [degree] at sum
  have first := known (n+s) b
  rw [Nat.add_assoc] at first
  have move : (n:ℝ)+1 ≤ ((n+s:ℕ):ℝ)+1 := by
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have extra := surfaceSectionCurveColumns (J.colon {S}) ev kills p q t left right tr n k b
  change ((c+1 : ℕ):ℝ)*((n:ℝ)+1) ≤ conePieceDimension J (((n+(s+k) : ℕ):ℤ),b)
  calc
    _ = (c:ℝ)*((n:ℝ)+1) + ((n:ℝ)+1) := by push_cast; ring
    _ ≤ _ := (add_le_add ((mul_le_mul_of_nonneg_left move (Nat.cast_nonneg c)).trans first) extra).trans_eq sum.symm

end
end SquareFreeQuintic
