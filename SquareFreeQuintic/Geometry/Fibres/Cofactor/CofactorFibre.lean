/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.NumberTheory.Multiquadratic.Degree
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.RatFunc.Basic

/-! The four quadratic radicals of the generic cofactor fibre. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
open TauCeti.Place
noncomputable section

/-- On the normalized cofactor chart the four squared direction coordinates
are constant multiples of ratios of distinct linear polynomials in n. -/
def cofactorRadicand {k : Type*} [Field k] (θ : Fin 5 → k) (b : Fin 4 → k) (i : Fin 4) : RatFunc k :=
  (RatFunc.X - RatFunc.C (θ i.succ))/((RatFunc.X-RatFunc.C (θ 0))*RatFunc.C (b i))

/-- Each nonempty subset product has order one at any of its four selected
zeros. This applies over every extension of the coefficient field. -/
theorem cofactorRadicandsIndependent {k : Type*} [Field k] (θ : Fin 5 → k) (hθ : Function.Injective θ)
    (b : Fin 4 → k) (hb : ∀ i, b i ≠ 0) (S : Finset (Fin 4)) (hs : S.Nonempty) :
    ¬ IsSquare (∏ i ∈ S, cofactorRadicand θ b i) := by
  classical
  obtain ⟨j,hj⟩ := hs
  let P := adicOfIrreducible (irreducible_X_sub_C (θ j.succ))
  have outside (i : Fin 5) (hi : i ≠ j.succ) : P.ord (RatFunc.X-RatFunc.C (θ i)) = 0 := by
    apply ord_adicOfIrreducible_X_sub_C_of_not_associated
    intro assoc
    have eqn := eq_of_monic_of_associated (monic_X_sub_C _) (monic_X_sub_C _) assoc
    exact hi ((hθ (C_injective (sub_right_inj.mp eqn))).symm)
  have bn (i) : RatFunc.C (b i) ≠ 0 := by simpa using (RatFunc.C : k →+* RatFunc k).injective.ne (hb i)
  have den (i) := mul_ne_zero (TauCeti.RatFunc.X_sub_C_ne_zero (θ 0)) (bn i)
  have nz (i) : cofactorRadicand θ b i ≠ 0 := div_ne_zero (TauCeti.RatFunc.X_sub_C_ne_zero _) (den i)
  have val (i) : P.ord (cofactorRadicand θ b i) = if i = j then 1 else 0 := by
    rw [cofactorRadicand,P.ord_div (TauCeti.RatFunc.X_sub_C_ne_zero _) (den i),
      P.ord_mul (TauCeti.RatFunc.X_sub_C_ne_zero _) (bn i),outside 0 (Fin.succ_ne_zero j).symm,
      show P.ord (RatFunc.C (b i)) = 0 from P.ord_algebraMap (b i),add_zero,sub_zero]
    split_ifs with eqn
    · subst i; exact ord_adicOfIrreducible_X_sub_C_self _
    · exact outside _ (fun e => eqn (Fin.succ_inj.mp e))
  rintro ⟨z,hz⟩
  have order := congrArg P.ord hz
  rw [P.ord_prod S (fun i _ => nz i),← sq,P.ord_pow] at order
  simp only [val,sum_ite_eq',hj,ite_true, Nat.cast_ofNat] at order
  omega

/-- The geometric generic fibre has the full degree sixteen over the n-line
after any extension of constants of characteristic zero. -/
theorem cofactorRadicalDegree {k : Type*} [Field k] [CharZero k] (θ : Fin 5 → k) (hθ : Function.Injective θ)
    (b : Fin 4 → k) (hb : ∀ i, b i ≠ 0) {L : Type*} [Field L] [Algebra (RatFunc k) L]
    (a : Fin 4 → L) (ha : ∀ i, a i^2 = algebraMap (RatFunc k) L (cofactorRadicand θ b i)) :
    Module.finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) (Set.range a)) = 16 := by
  simpa using TauCeti.Multiquadratic.finrank_adjoin_range ha (cofactorRadicandsIndependent θ hθ b hb)

/-- After any extension of constants, square roots in an algebraic closure
of the new rational function field still generate an extension of degree 16. -/
theorem cofactorGeometricRadicalDegree {k k' : Type*} [Field k] [Field k'] [CharZero k'] [Algebra k k']
    (θ : Fin 5 → k) (hθ : Function.Injective θ) (b : Fin 4 → k) (hb : ∀ i, b i ≠ 0) :
    let f := algebraMap k k'
    let L := AlgebraicClosure (RatFunc k')
    ∃ a : Fin 4 → L, (∀ i, a i^2 = algebraMap (RatFunc k') L (cofactorRadicand (f ∘ θ) (f ∘ b) i)) ∧
      Module.finrank (RatFunc k') (IntermediateField.adjoin (RatFunc k') (Set.range a)) = 16 := by
  intro f L
  choose a ha using fun i : Fin 4 => IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc k') L (cofactorRadicand (f ∘ θ) (f ∘ b) i)) (n := 2) (by decide)
  refine ⟨a,ha,cofactorRadicalDegree _ (f.injective.comp hθ) _ (fun i => ?_) a ha⟩
  exact (map_ne_zero_iff f f.injective).mpr (hb i)

/-- Specialization of the sixteen-sheeted extension at a transcendental
element of the branch field. -/
theorem cofactorAdjoinDegree {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
    (θ : Fin 5 → k) (hθ : Function.Injective θ) (b : Fin 4 → k) (hb : ∀ i, b i ≠ 0)
    (n : L) (hn : Transcendental k n) (a : Fin 4 → L)
    (ha : ∀ i, a i^2 = (n-algebraMap k L (θ i.succ))/((n-algebraMap k L (θ 0))*algebraMap k L (b i))) :
    let E := IntermediateField.adjoin k {n}
    Module.finrank E (IntermediateField.adjoin E (Set.range a)) = 16 := by
  classical
  intro E
  let e := RatFunc.algEquivOfTranscendental n hn
  let c := cofactorRadicand θ b
  let rad (i : Fin 4) : E := e (c i)
  have val (i) : (rad i : L) = (n-algebraMap k L (θ i.succ))/((n-algebraMap k L (θ 0))*algebraMap k L (b i)) := by
    dsimp only [rad,c,cofactorRadicand]
    rw [map_div₀,map_sub,map_mul,map_sub]
    have constant (x : k) : e (RatFunc.C x) = algebraMap k E x := e.commutes x
    simp only [constant]
    change ((e RatFunc.X : L)-algebraMap k L (θ i.succ))/(((e RatFunc.X : L)-algebraMap k L (θ 0))*algebraMap k L (b i)) = _
    rw [show (e RatFunc.X : L) = n from RatFunc.algEquivOfTranscendental_X n hn]
  have roots (i) : a i^2 = algebraMap E L (rad i) := (ha i).trans (val i).symm
  have indep (S : Finset (Fin 4)) (hs : S.Nonempty) : ¬ IsSquare (∏ i ∈ S, rad i) := by
    rintro ⟨v,eqn⟩
    apply cofactorRadicandsIndependent θ hθ b hb S hs
    refine ⟨e.symm v,?_⟩
    simpa only [map_prod,map_mul,rad,AlgEquiv.symm_apply_apply] using congrArg e.symm eqn
  simpa using TauCeti.Multiquadratic.finrank_adjoin_range roots indep

end
end SquareFreeQuintic
