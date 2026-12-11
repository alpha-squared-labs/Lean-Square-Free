/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreFilterRegular
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreChartDegree
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! A filter-regular hyperplane conserves the Hilbert degree in positive projective dimension. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

private theorem equalPiece (I J : Ideal A) (le : I≤J) (n : ℕ)
    (back : ∀ p : A,p.IsHomogeneous n → p∈J → p∈I) :
    let U (K : Ideal A) := (homogeneousSubmodule (Fin r) ℂ n).map (Ideal.Quotient.mkₐ ℂ K).toLinearMap
    Module.finrank ℂ (U I)=Module.finrank ℂ (U J) := by
  intro U
  let ρ := (Ideal.Quotient.factorₐ ℂ le).toLinearMap
  let L := ρ.domRestrict (U I)
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨_,⟨p,deg,rfl⟩⟩ hz
    apply Subtype.ext
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact back p deg (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk J p=0 from hz))
  have rangeL : L.range=U J := by
    rw [LinearMap.range_domRestrict,←Submodule.map_comp]; rfl
  have h := (LinearEquiv.ofInjective L inj).finrank_eq
  rwa [rangeL] at h

/-- The Hilbert polynomial contribution of the annihilator of a filter-regular
linear form is constant in the cumulative degree filtration. -/
theorem fibreCentreFilterRegularCorrection (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (x : A) (hx : x.IsHomogeneous 1) (reg : fibreCentreFilterRegular I x) :
    ∃ c : ℚ,coordinateHilbert I-coordinateHilbert (I.colon {x})=Polynomial.C c := by
  let J := I.colon {x}
  obtain ⟨B,regular⟩ := reg
  have hj (p : A) (hp : p∈J) (n : ℕ) : homogeneousComponent n p∈J := by
    have mem := hom (p*x) (Submodule.mem_colon_singleton.mp hp) (n+1)
    rw [hx.homogeneousComponent_mul_right,ite_eq_left (by omega),Nat.add_sub_cancel] at mem
    exact Submodule.mem_colon_singleton.mpr mem
  have balance (n) (hn : B≤n) : fibreCentreHilbert I n+fibreCentreHilbert J B=fibreCentreHilbert J n+fibreCentreHilbert I B := by
    induction n,hn using Nat.le_induction with
    | base => exact Nat.add_comm ..
    | succ n hn ih =>
      have piece := equalPiece I J Ideal.le_colon (n+1) (fun p hp h =>
        regular _ (by omega) p hp (Submodule.mem_colon_singleton.mp h))
      have hi := fibreCentreGradedIncrement I hom n
      have hj' := fibreCentreGradedIncrement J hj n
      dsimp only at hi hj' piece
      omega
  refine ⟨(fibreCentreHilbert I B : ℚ)-fibreCentreHilbert J B,?_⟩
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [eventually_ge_atTop B,coordinateHilbert_eventually I,coordinateHilbert_eventually J] with n hn hi hj'
  have sum : (fibreCentreHilbert I n:ℚ)+fibreCentreHilbert J B=fibreCentreHilbert J n+fibreCentreHilbert I B := by exact_mod_cast balance n hn
  rw [Polynomial.eval_sub,Polynomial.eval_C,←hi,←hj']
  change (fibreCentreHilbert I n:ℚ)-fibreCentreHilbert J n=_
  linarith

/-- In the cumulative Hilbert polynomial the hyperplane cut is the first
difference, up to the constant contribution supported at the vertex. -/
theorem fibreCentreFilterRegularHilbert (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (x : A) (hx : x.IsHomogeneous 1) (reg : fibreCentreFilterRegular I x) :
    ∃ c : ℚ,coordinateHilbert (I⊔Ideal.span {x})=
      (coordinateHilbert I-Polynomial.taylor (-1) (coordinateHilbert I))+Polynomial.C c := by
  let P := coordinateHilbert I
  let J := I⊔Ideal.span {x}
  obtain ⟨c,corr⟩ := fibreCentreFilterRegularCorrection I hom x hx reg
  have colon : coordinateHilbert (I.colon {x}) = P-Polynomial.C c := by
    change P-_=Polynomial.C c at corr; rw [←corr]; abel
  have eqn := congrArg (Polynomial.taylor (-1 : ℚ)) (fibreCentreHilbertColonPolynomial I hom hx)
  rw [map_add,colon,map_sub,Polynomial.taylor_C] at eqn
  simp only [Nat.cast_one,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero] at eqn
  have form : coordinateHilbert J=(P-Polynomial.taylor (-1) P)+Polynomial.C c := by
    change P=coordinateHilbert J+_ at eqn; linear_combination -eqn
  exact ⟨c,form⟩

/-- The dimension bound also holds at the last cut of a lower-dimensional
component, where a constant vertex contribution may remain. -/
theorem fibreCentreFilterRegularDimension (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (x : A) (hx : x.IsHomogeneous 1) (reg : fibreCentreFilterRegular I x) (h : ℕ) (dim : affineDimension I≤h+1) :
    affineDimension (I⊔Ideal.span {x})≤h := by
  obtain ⟨c,form⟩ := fibreCentreFilterRegularHilbert I hom x hx reg
  rw [affineDimension,form]
  exact (Polynomial.natDegree_add_le ..).trans (max_le (hilbert_difference_degree _ _ h dim) (by simp))

/-- Cutting a cone of dimension h+1 by a filter-regular linear form gives
dimension h and preserves its degree whenever h is positive. -/
theorem fibreCentreFilterRegularDegree (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (x : A) (hx : x.IsHomogeneous 1) (reg : fibreCentreFilterRegular I x) {h : ℕ}
    (pos : 0<h) (dim : affineDimension I=h+1) :
    affineDimension (I⊔Ideal.span {x})=h ∧ affineDegree (I⊔Ideal.span {x})=affineDegree I := by
  let P := coordinateHilbert I
  let J := I⊔Ideal.span {x}
  obtain ⟨c,form⟩ := fibreCentreFilterRegularHilbert I hom x hx reg
  change coordinateHilbert J=(P-Polynomial.taylor (-1) P)+Polynomial.C c at form
  have upper : (coordinateHilbert J).natDegree≤h := by
    rw [form]; exact (Polynomial.natDegree_add_le ..).trans (max_le
      (hilbert_difference_degree P (-1) h dim.le) (by simp))
  have coeff : (coordinateHilbert J).coeff h=(h+1:ℕ)*P.coeff (h+1) := by
    rw [form,Polynomial.coeff_add,Polynomial.coeff_C_of_ne_zero pos.ne',add_zero,hilbert_difference_coeff P 1 h dim.le]
    push_cast; ring
  have live : P.coeff (h+1)≠0 := by
    rw [←show P.natDegree=h+1 from dim,Polynomial.coeff_natDegree]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    rintro hz
    have bad : P.natDegree=h+1 := dim
    simp [hz] at bad
  have dp : affineDimension J=h := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero upper (coeff ▸ mul_ne_zero (by positivity) live)
  refine ⟨dp,?_⟩
  change affineDegree J=affineDegree I
  rw [affineDegree,affineDegree,dp,dim,coeff,Nat.factorial_succ]
  push_cast; ring

end
end SquareFreeQuintic
