/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
public import SquareFreeQuintic.Geometry.Branches.BranchGeometry

/-! The two projected ideals on actual cone points and the bounded mixed degree profile. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

/-- Projecting a point of the paired cone to either block preserves all
equations of the corresponding homogeneous surface ideal. -/
theorem fibreSurfaceIdealAtPoint {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (right : Bool) (a b : Fin 5 → ℂ)
    (point : Sum.elim a b ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)))
    (P : MvPolynomial (Fin 5) ℂ) (mem : P ∈ fibreCentreSurfaceIdeal (if right then D.b else D.a)) :
    eval (if right then b else a) P = 0 := by
  let u : Fin 5 → Fin 5 ⊕ Fin 5 := if right then Sum.inr else Sum.inl
  let x := if right then D.b else D.a
  let source := (aeval (R := K) (fun j => Polynomial.C (x j)*Polynomial.X)).toRingHom.comp
    (MvPolynomial.map (algebraMap ℂ K))
  let toPair := Polynomial.eval₂RingHom (MvPolynomial.C (σ := Bool)) (MvPolynomial.X right : MvPolynomial Bool K)
  let target := eval₂Hom (MvPolynomial.C.comp (algebraMap ℂ K))
    (Sum.elim (fun i => C (D.a i)*X false) (fun i => C (D.b i)*X true))
  have commute : target.comp (rename u).toRingHom = toPair.comp source := by
    apply ringHom_ext
    · intro c
      simp [source,target,toPair]
    · intro k
      cases right <;> simp [source,target,toPair,u,x]
  have hmem : rename u P ∈ imageIdeal D (Function.Embedding.refl _) := by
    change target (rename u P) = 0
    have sz : source P = 0 := mem
    change (target.comp (rename u).toRingHom) P = 0
    rw [commute,RingHom.comp_apply,sz,map_zero]
  have zero := point (rename u P) hmem
  rw [aeval_eq_eval,eval_rename] at zero
  cases right <;> exact zero

/-- A diagonal volume bound controls each of the finitely many mixed
coefficients that occur in the volume polynomial. -/
theorem mixedDegreeCoefficientBound {r cap : ℕ} {d : ℕ → ℕ}
    (bound : mixedVolume r d 1 1 ≤ (cap:ℝ)) (i : Fin (r+1)) : d i ≤ cap := by
  have one : 1 ≤ r.choose i := Nat.choose_pos (by omega : i.val ≤ r)
  have term : (d i:ℝ) ≤ (r.choose i:ℝ)*(d i:ℝ) := by
    exact_mod_cast (show d i ≤ r.choose i*d i by simpa only [one_mul] using Nat.mul_le_mul_right (d i) one)
  have summand := single_le_sum (s := range (r+1)) (f := fun i => (r.choose i:ℝ)*(d i:ℝ))
    (fun i _ => by positivity) (mem_range.mpr i.isLt)
  have total : (d i:ℝ) ≤ mixedVolume r d 1 1 := by
    unfold mixedVolume
    simpa only [one_pow,mul_one] using term.trans summand
  exact_mod_cast total.trans bound

end
end SquareFreeQuintic
