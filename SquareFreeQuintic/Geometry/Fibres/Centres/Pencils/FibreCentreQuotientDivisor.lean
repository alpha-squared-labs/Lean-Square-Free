/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreGenericDivisor
import Mathlib.Tactic

/-! Specializing the characteristic divisor on a free chart to any
surjective image of the closed fibre. -/

@[expose] public section
namespace SquareFreeQuintic
open Algebra
open scoped TensorProduct
noncomputable section

private theorem quotientChar {A S : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ S]
    (q : A →ₐ[ℂ] S) (sur : Function.Surjective q) (a : A) :
    (Algebra.lmul ℂ S (q a)).charpoly ∣ (Algebra.lmul ℂ A a).charpoly := by
  let f := Algebra.lmul ℂ A a
  let g := Algebra.lmul ℂ S (q a)
  let h := q.toLinearMap
  have stable : LinearMap.ker h ≤ (LinearMap.ker h).comap f := by
    intro x hx
    change q (a*x)=0
    rw [map_mul,show q x=0 from hx,mul_zero]
  let W := LinearMap.ker h
  have hs : Function.Surjective h := sur
  let e := h.quotKerEquivOfSurjective hs
  have conj : e.conj (W.mapQ W f stable)=g := by
    ext y
    obtain ⟨x,rfl⟩ := sur y
    change e (W.mapQ W f stable (e.symm (h x)))=g (h x)
    have back : e.symm (h x)=Submodule.Quotient.mk x := h.quotKerEquivOfSurjective_symm_apply hs x
    rw [back]
    exact (h.quotKerEquivOfSurjective_apply_mk hs (f x)).trans (q.map_mul a x)
  refine ⟨(f.restrict stable).charpoly,?_⟩
  change f.charpoly=g.charpoly*_
  rw [←conj,LinearEquiv.charpoly_conj,mul_comm]
  apply Polynomial.funext
  intro t
  simp only [Polynomial.eval_mul,LinearMap.eval_charpoly]
  let T := algebraMap ℂ (Module.End ℂ A) t - f
  have st : W ≤ W.comap T := fun x hx => W.sub_mem (W.smul_mem t hx) (stable hx)
  rw [show (algebraMap ℂ (Module.End ℂ A) t - f).det=_ from LinearMap.det_eq_det_mul_det W T st]
  have sub : T.restrict st=algebraMap ℂ (Module.End ℂ W) t - f.restrict stable := rfl
  have quot : W.mapQ W T st=algebraMap ℂ (Module.End ℂ (A ⧸ W)) t - W.mapQ W f stable := by
    ext x
    rfl
  rw [sub,quot]

/-- A surjection from the special fibre onto the section algebra is
enough to carry its entire characteristic divisor, even if the section
contains nilpotents. -/
theorem fibreCentreQuotientDivisor {R B S : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B] [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ S]
    [Algebra R ℂ] [Algebra R S] [IsScalarTower R ℂ S] (q : B →ₐ[R] S) (sur : Function.Surjective q)
    (t : B) (F : Polynomial R) (div : (Algebra.lmul R B t).charpoly ∣ F) :
    (Algebra.lmul ℂ S (q t)).charpoly ∣ F.map (algebraMap R ℂ) := by
  let B₀ := ℂ ⊗[R] B
  let q₀ := AlgHom.liftEquiv R ℂ B S q
  have onto : Function.Surjective q₀ := by
    intro y
    obtain ⟨b,rfl⟩ := sur y
    exact ⟨1 ⊗ₜ[R] b,by simp [q₀]⟩
  have lift := quotientChar q₀ onto (1 ⊗ₜ[R] t)
  rw [show q₀ (1 ⊗ₜ[R] t)=q t by simp [q₀],←Algebra.baseChange_lmul,LinearMap.charpoly_baseChange] at lift
  exact lift.trans (Polynomial.map_dvd _ div)

end
end SquareFreeQuintic
