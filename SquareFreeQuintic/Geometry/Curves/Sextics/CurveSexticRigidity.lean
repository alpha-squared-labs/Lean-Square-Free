/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurvePoleDegree
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.Smooth.Field
public import TauCeti.RingTheory.Kaehler.BaseChange
public import Mathlib.LinearAlgebra.Vandermonde

/-! Rigidity of the monic centered sextics. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial KaehlerDifferential
open scoped IntermediateField nonZeroDivisors
noncomputable section

/-- Evaluation of the monic sextic after removal of the fifth-degree term. -/
def sexticValue {R : Type*} [CommRing R] (c : Fin 5 → R) (t : R) : R :=
  t^6+c 4*t^4+c 3*t^3+c 2*t^2+c 1*t+c 0

/-- The derivative with respect to the input, with coefficients fixed. -/
def sexticSlope {R : Type*} [CommRing R] (c : Fin 5 → R) (t : R) : R :=
  6*t^5+4*c 4*t^3+3*c 3*t^2+2*c 2*t+c 1

private theorem detectsTranscendence {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
    {x : F} (tr : Transcendental k x) : ∃ d : Derivation k F F, d x=1 := by
  let incl := k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x tr).toAlgHom
  let := incl.toRingHom.toAlgebra
  let : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun a => (incl.commutes a).symm
  have variableValue : algebraMap (RatFunc k) F RatFunc.X=x := by
    change ((RatFunc.algEquivOfTranscendental x tr RatFunc.X : k⟮x⟯) : F)=_
    rw [RatFunc.algEquivOfTranscendental_X]
  have live : D k (RatFunc k) RatFunc.X≠0 := by
    intro zero
    let m := KaehlerDifferential.map k k k[X] (RatFunc k)
    have vanished : m (D k k[X] X)=0 := by simpa [m,map_D,RatFunc.algebraMap_X] using zero
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors k[X]) m).mp vanished
    have hs' := congrArg (KaehlerDifferential.polynomialEquiv k) hs
    have bad : s.val=0 := by simp [Submonoid.smul_def,KaehlerDifferential.polynomialEquiv_D] at hs'
    exact nonZeroDivisors.ne_zero s.property bad
  have inject := TauCeti.injective_kaehlerDifferential_map_of_subsingleton_h1Cotangent k (RatFunc k) F
  have nonzero : D k F x≠0 := by simpa only [map_D,variableValue,map_zero] using inject.ne live
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F nonzero
  exact ⟨l.compDer (D k F),hl⟩

/-- With the five distinct critical values fixed, every centered coefficient
is algebraic, even at a generic point over a field extension of the base. -/
theorem sexticCriticalCoefficientsAlgebraic {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
    (θ : Fin 5 → k) (distinct : Function.Injective θ) (c z : Fin 5 → F)
    (values : ∀ i,sexticValue c (z i)=algebraMap k F (θ i)) (crit : ∀ i,sexticSlope c (z i)=0) :
    ∀ j, IsAlgebraic k (c j) := by
  have inj : Function.Injective z := by
    intro i j eqn
    apply distinct
    apply (algebraMap k F).injective
    rw [←values,←values,eqn]
  intro j
  by_contra tr
  obtain ⟨δ,unit⟩ := detectsTranscendence tr
  have row (i) : ∑ h : Fin 5,(z i)^h.val*δ (c h)=0 := by
    have d := congrArg δ (values i)
    simp only [sexticValue,map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Derivation.map_algebraMap] at d
    have zero := crit i
    dsimp only [sexticSlope] at zero
    rw [Fin.sum_univ_five]
    norm_num at d ⊢
    linear_combination d-δ (z i)*zero
  have all := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero inj row
  exact one_ne_zero (unit ▸ congrFun all j)

end
end SquareFreeQuintic
