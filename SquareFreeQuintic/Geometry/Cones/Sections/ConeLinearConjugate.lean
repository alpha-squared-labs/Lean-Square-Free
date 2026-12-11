/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceOrdering
import Mathlib.Tactic

/-! Semilinear invariance of the section's two Hilbert coefficients. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Submodule Module
noncomputable section

variable {h : ℕ}

private theorem conjugateBiSectionInverse (σ : ℂ ≃+* ℂ) (η : Equiv.Perm (Fin h)) :
    (conjugateBiSection σ η).symm = conjugateBiSection σ.symm η.symm := by
  apply RingEquiv.toRingHom_injective
  apply ringHom_ext
  · intro c
    simp [conjugateBiSection]
  · rintro (i|i) <;> simp [conjugateBiSection]

/-- Renumbering the two blocks and acting on their coefficients preserve
the dimension of each actual homogeneous quotient piece. -/
theorem conePieceDimensionConjugate (I : Ideal (BiPoly h)) (σ : ℂ ≃+* ℂ) (η : Equiv.Perm (Fin h))
    (a b : ℕ) :
    conePieceDimension (I.map (conjugateBiSection σ η).toRingHom) (a,b) =
      conePieceDimension I (a,b) := by
  let g := conjugateBiSection σ η
  let J := I.map g.toRingHom
  let q := Ideal.quotientEquiv I J g rfl
  let W := coneDegreeSpace h ((a:ℤ),(b:ℤ))
  let U := coneQuotientPiece I ((a:ℤ),(b:ℤ))
  let V := coneQuotientPiece J ((a:ℤ),(b:ℤ))
  have q_mk (f : BiPoly h) : q (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J (g f) :=
    Ideal.quotientEquiv_mk I J g rfl f
  have q_symm_mk (f : BiPoly h) : q.symm (Ideal.Quotient.mk J f) = Ideal.Quotient.mk I (g.symm f) :=
    Ideal.quotientEquiv_symm_mk I J g rfl f
  have deg (s : ℂ ≃+* ℂ) (e : Equiv.Perm (Fin h)) {f : BiPoly h} (hf : f ∈ W) :
      conjugateBiSection s e f ∈ W :=
    (bidegree_iff_coneWeight _).mp (conjugateBiSection_degree s e f ((bidegree_iff_coneWeight _).mpr hf))
  have toV (x) (hx : x ∈ U) : q x ∈ V := by
    obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp hx
    change q (Ideal.Quotient.mk I f) ∈ V
    rw [q_mk]
    exact Submodule.mem_map_of_mem (deg σ η hf)
  have toU (y) (hy : y ∈ V) : q.symm y ∈ U := by
    obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp hy
    change q.symm (Ideal.Quotient.mk J f) ∈ U
    rw [q_symm_mk]
    apply Submodule.mem_map_of_mem
    exact (conjugateBiSectionInverse σ η).symm ▸ deg σ.symm η.symm hf
  let e : U ≃+ V :=
    { toFun := fun x => ⟨q x,toV x x.property⟩
      invFun := fun y => ⟨q.symm y,toU y y.property⟩
      left_inv := fun x => Subtype.ext (q.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (q.apply_symm_apply y)
      map_add' := fun x y => Subtype.ext (map_add q (x : BiPoly h ⧸ I) (y : BiPoly h ⧸ I)) }
  have cst (c : ℂ) : q (algebraMap ℂ (BiPoly h ⧸ I) c) = algebraMap ℂ (BiPoly h ⧸ J) (σ c) := by
    change q (Ideal.Quotient.mk I (C c)) = Ideal.Quotient.mk J (C (σ c))
    rw [q_mk]
    congr 1
    simp [g,conjugateBiSection]
  have smul (c : ℂ) (x : U) : e (c • x) = σ c • e x := by
    apply Subtype.ext
    change q (c • (x : BiPoly h ⧸ I)) = σ c • q x
    rw [Algebra.smul_def c (x : BiPoly h ⧸ I),Algebra.smul_def (σ c) (q x),map_mul,cst]
  have rank := rank_eq_of_equiv_equiv σ e σ.bijective smul
  change ((finrank ℂ V : ℕ) : ℝ) = ↑(finrank ℂ U)
  unfold finrank
  rw [rank]

/-- The left and right coefficients belonging to the original section are
preserved when the ideal is transported by the semilinear coordinate action. -/
theorem coneLinearDegreesConjugate (I : Ideal (BiPoly h)) {l r : ℕ}
    (linear : coneLinearHilbert I l r) (σ : ℂ ≃+* ℂ) (η : Equiv.Perm (Fin h)) :
    coneLinearDegrees (I.map (conjugateBiSection σ η).toRingHom) = (l,r) := by
  apply coneLinearDegreesOfHilbert
  apply coneLinearHilbertOfNat
  obtain ⟨M,C,eq⟩ := linear
  refine ⟨M.natAbs,C,fun a b ha hb => ?_⟩
  rw [conePieceDimensionConjugate]
  simpa only [Int.cast_natCast] using eq a b (by omega) (by omega)

end
end SquareFreeQuintic
