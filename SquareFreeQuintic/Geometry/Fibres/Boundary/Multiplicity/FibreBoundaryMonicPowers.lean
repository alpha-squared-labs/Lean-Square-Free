/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryVariablePowers
import Mathlib.RingTheory.AdjoinRoot

/-! All powers of the actual monic support equation in the boundary chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

private theorem monicParameterQuotient {R : Type} [CommRing R] (L : Ideal R[X]) (a : R) (h : ℕ) :
    let F := X^h-C a
    let s := aeval (R := R) F
    let G := (X^h-C (Ideal.Quotient.mk L (X+C a)) : (R[X] ⧸ L)[X])
    Nonempty ((R[X] ⧸ L.map s.toRingHom) ≃ₐ[R] AdjoinRoot G) := by
  intro F s G
  let K := L.map s.toRingHom
  let q := Ideal.Quotient.mkₐ R K
  let l := Ideal.Quotient.mkₐ R L
  let b := AdjoinRoot.ofAlgHom R G
  let t := AdjoinRoot.root G
  let v := aeval (R := R) t
  have equation : t^h = b (l (X+C a)) := by
    have eqn := AdjoinRoot.eval₂_root G
    apply sub_eq_zero.mp
    simpa [G,t,b,l] using eqn
  have parameter : v F = b (l X) := by
    change v (X^h-C a) = _
    rw [map_sub,map_pow,aeval_X,aeval_C,equation,map_add,map_add]
    have scalar : b (l (C a)) = algebraMap R _ a := (b.comp l).commutes a
    rw [scalar,add_sub_cancel_right]
  have diagram : v.comp s = b.comp l := Polynomial.algHom_ext (by simpa [s] using parameter)
  have vanish : K ≤ RingHom.ker v.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro u hu
    change (v.comp s) u = 0
    rw [diagram]
    exact (congrArg b (show l u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu)).trans (map_zero b)
  let f := Ideal.Quotient.liftₐ K v vanish
  have killed : L ≤ RingHom.ker (q.comp s).toRingHom := fun _ hu =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem s.toRingHom hu)
  let c := Ideal.Quotient.liftₐ L (q.comp s) killed
  have relation : G.eval₂ c.toRingHom (q X) = 0 := by
    change (X^h - C (l (X+C a))).eval₂ c.toRingHom (q X) = 0
    simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
    change q X ^ h - q (s (X+C a)) = 0
    simp [s,F]
  let g := AdjoinRoot.liftAlgHom G c (q X) relation
  have back : g t = q X := AdjoinRoot.liftAlgHom_root ..
  have front : f (q X) = t := aeval_X t
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply AdjoinRoot.algHom_ext'
    · apply Ideal.Quotient.algHom_ext R
      apply Polynomial.algHom_ext
      change f (g (b (l X))) = b (l X)
      rw [show g (b (l X)) = c (l X) from AdjoinRoot.liftAlgHom_of ..]
      change f (q (s X)) = _
      rw [show s X = F from aeval_X _]
      exact parameter
    · exact (congrArg f back).trans front
  · apply Ideal.Quotient.algHom_ext R
    apply Polynomial.algHom_ext
    exact (congrArg g front).trans back

/-- For every positive monic exponent, adjoining the boundary equation
multiplies the full power-sum of colengths by the exponent. The base and
its parameter ideal may be singular. -/
theorem fibreBoundaryMonicParameterLength {R : Type} [CommRing R] (I : Ideal R) (a : R)
    (h : ℕ) (pos : 0<h) (n : ℕ) :
    let K := I.map (C : R →+* R[X]) ⊔ Ideal.span {X^h-C a}
    Module.length R (R[X] ⧸ K^n) = h * ∑ k : Fin n, Module.length R (R ⧸ I^(n-k.val)) := by
  intro K
  let s := aeval (R := R) (X^h-C a)
  let J := I.map (C : R →+* R[X]) ⊔ Ideal.span {X}
  have mapped : J.map s.toRingHom = K := by
    rw [Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton]
    exact congrArg₂ (· ⊔ ·) (congrArg I.map (RingHom.ext (fun x => aeval_C _ x))) (by simp [s])
  let L := J^n
  have identical : L.map s.toRingHom = K^n := (Ideal.map_pow _ _ _).trans (congrArg (·^n) mapped)
  obtain ⟨e⟩ := monicParameterQuotient L a h
  let G := (X^h - C (Ideal.Quotient.mk L (X+C a)) : (R[X] ⧸ L)[X])
  have lengths : Module.length R (AdjoinRoot G) = h * Module.length R (R[X] ⧸ L) := by
    cases subsingleton_or_nontrivial (R[X] ⧸ L) with
    | inl trivial =>
      have : Subsingleton (AdjoinRoot G) := Module.subsingleton (R[X] ⧸ L) _
      simp [Module.length_eq_zero]
    | inr live =>
      let coord := (AdjoinRoot.powerBasisAux' (g := G) (monic_X_pow_sub_C _ pos.ne')).equivFun
      rw [(coord.restrictScalars R).length_eq,Module.length_pi_of_fintype]
      have degree : G.natDegree = h := natDegree_X_pow_sub_C _
      simp [degree]
  rw [←identical,e.toLinearEquiv.length_eq,lengths]
  exact congrArg (fun z : ℕ∞ => (h:ℕ∞)*z) (fibreBoundaryVariableLengthSum I n)

end
end SquareFreeQuintic
