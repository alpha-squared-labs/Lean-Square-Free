/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import Mathlib.Tactic

/-! Multiplication on a bihomogeneous ideal subquotient. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem modularPiece {h : ℕ} {I J : Ideal (BiPoly h)}
    (hi : I.IsHomogeneous (coneDegreeSpace h)) (hj : J.IsHomogeneous (coneDegreeSpace h)) (d : ℤ × ℤ) :
    conePieceDimension (I⊔J) d + conePieceDimension (I⊓J) d = conePieceDimension I d + conePieceDimension J d := by
  let V := coneDegreeSpace h d
  let K (L : Ideal (BiPoly h)) : Submodule ℂ V := (L.restrictScalars ℂ).comap V.subtype
  have split (L : Ideal (BiPoly h)) : conePieceDimension L d + (Module.finrank ℂ (K L) : ℝ) = Module.finrank ℂ V := by
    let f := (Ideal.Quotient.mkₐ ℂ L).toLinearMap.domRestrict V
    have ker : f.ker=K L := by ext x; exact Ideal.Quotient.eq_zero_iff_mem
    have dims := LinearMap.finrank_range_add_finrank_ker f
    rw [ker,LinearMap.range_domRestrict] at dims
    unfold conePieceDimension
    exact_mod_cast dims
  have sum : K (I⊔J) = K I ⊔ K J := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,b,hb,eqn⟩ := Submodule.mem_sup.mp (show x.val ∈ I⊔J from hx)
      let proj := DirectSum.decompose (coneDegreeSpace h)
      refine Submodule.mem_sup.mpr ⟨proj a d,hi d ha,proj b d,hj d hb,?_⟩
      apply Subtype.ext
      have eq := congrArg (GradedRing.proj (coneDegreeSpace h) d) eqn
      rw [map_add,GradedRing.proj_apply,GradedRing.proj_apply,GradedRing.proj_apply,
        DirectSum.decompose_of_mem_same (coneDegreeSpace h) x.property] at eq
      exact eq
    · rintro hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨a.val,ha,b.val,hb,rfl⟩
  have lattice := Submodule.finrank_sup_add_finrank_inf_eq (K I) (K J)
  rw [←sum,show K I⊓K J=K (I⊓J) from rfl] at lattice
  have realSum : (Module.finrank ℂ (K (I⊔J)):ℝ)+Module.finrank ℂ (K (I⊓J))=
      Module.finrank ℂ (K I)+Module.finrank ℂ (K J) := by exact_mod_cast lattice
  linarith only [realSum,split I,split J,split (I⊔J),split (I⊓J)]

private theorem colonProductSup {R : Type*} [CommRing R] (I J : Ideal R) (f : R) :
    (I ⊔ Ideal.span {f}*J).colon {f}=(I.colon {f})⊔J := by
  ext r
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  constructor
  · intro hr
    obtain ⟨a,ha,b,hb,eqn⟩ := Submodule.mem_sup.mp hr
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
    refine Submodule.mem_sup.mpr ⟨r-z,Submodule.mem_colon_singleton.mpr ?_,z,hz,sub_add_cancel ..⟩
    change (r-z)*f ∈ I
    rwa [show (r-z)*f=a by linear_combination -eqn]
  · intro hr
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hr
    rw [add_mul]
    exact Submodule.mem_sup.mpr ⟨a*f,Submodule.mem_colon_singleton.mp ha,b*f,
      Ideal.mem_span_singleton_mul.mpr ⟨b,hb,mul_comm ..⟩,rfl⟩

/-- Difference across multiplication by f on J/I. The quotient of J/I by f
is J/(I+fJ); its multiplication kernel is (J ∩ (I:f))/I. -/
theorem coneSubquotientCut {h : ℕ} (I J : Ideal (BiPoly h)) (hi : I.IsHomogeneous (coneDegreeSpace h))
    (hj : J.IsHomogeneous (coneDegreeSpace h)) {f : BiPoly h} {u : ℤ × ℤ} (hf : f ∈ coneDegreeSpace h u) (d : ℤ × ℤ) :
    (conePieceDimension I d-conePieceDimension J d) -
      (conePieceDimension I (d-u)-conePieceDimension J (d-u)) =
    (conePieceDimension (I ⊔ Ideal.span {f}*J) d-conePieceDimension J d) -
      (conePieceDimension I (d-u)-conePieceDimension ((I.colon {f})⊓J) (d-u)) := by
  let T := I ⊔ Ideal.span {f}*J
  have hom : T.IsHomogeneous (coneDegreeSpace h) := hi.sup
    ((Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨u,hf⟩)).mul hj)
  have same : T ⊔ Ideal.span {f} = I ⊔ Ideal.span {f} := by
    rw [show T = I ⊔ Ideal.span {f}*J from rfl,sup_assoc,Ideal.mul_right_self_sup]
  have step := conePieceColonCut T hom hf d
  rw [same,colonProductSup] at step
  linarith only [step,conePieceColonCut I hi hf d,modularPiece (colonHomogeneous hi hf) hj (d-u)]

end
end SquareFreeQuintic
