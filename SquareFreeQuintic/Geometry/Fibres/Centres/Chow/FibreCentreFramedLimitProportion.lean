/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreMovingSectionProduct
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreFramedSourceNorm
import Mathlib.Tactic

/-! Cross multiplication of Chow values on two lines of the same full-degree plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

private theorem pivotLive (I : Ideal A₅) [I.IsPrime] (i : Fin 5) (live : X i∉I) : genericPoint I i≠0 :=
  fun zero => live ((aeval_genericPoint_eq_zero_iff I _).mp (by simpa using zero))

/-- If the affine norms specialize with the generic cycle weights, the
Chow values on any two lines of the same regular full-degree plane have the
required cross-product identity, even when one of those values vanishes. -/
theorem fibreCentreFramedLimitProportion (I : ℕ → Ideal A₅) [∀ n,(I n).IsPrime]
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n) (e : ℕ)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (degree : ∀ n,(P n).val.IsHomogeneous e) (inc : ∀ n,fibreCentreLineIncidence (I n) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    {κ : Type} [Fintype κ] (G : Pl) (Z : FibreCentreSurfaceCycle κ G) (prodG : G=∏ p,(Z.form p)^(Z.weight p))
    (i : Fin 5) (live : ∀ n,X i∉I n) (partsLive : ∀ p,X i∉Z.ideal p)
    (x y : A₅) (B : FibreCentreAffinePlaneFrame i x y)
    (src : ∀ n,fibreCentreSectionHasDegree (I n) i x y e ∧ fibreCentreCutsRegular (I n⊔Ideal.span {X i-1}) [x,y])
    (part : ∀ p,fibreCentreSectionHasDegree (Z.ideal p) i x y (Z.degree p) ∧
      fibreCentreCutsRegular (Z.ideal p⊔Ideal.span {X i-1}) [x,y]) :
    let slice := fun U => fibreCentreAffineSectionIdeal U i x y
    (∀ f : A₄,Tendsto (fun n => Algebra.norm ℂ (Ideal.Quotient.mk (slice (I n)) f)) atTop
      (𝓝 (∏ p,(Algebra.norm ℂ (Ideal.Quotient.mk (slice (Z.ideal p)) f))^(Z.weight p)))) →
    let b := fibreCentreFrameBasis B
    let R := aeval (R := ℂ) (fibreCentreLineRestriction b)
    ∀ u v : Fin 3 → ℂ,eval u (R Q.val)*eval v (R G)=eval u (R G)*eval v (R Q.val) := by
  intro slice norm b R
  let a := aeval (R := ℂ) (fibreCentrePlaneMinor b 1 2)
  let test (u : Fin 3 → ℂ) := fibreCentreCoordinateTest (B.free 0) (B.free 1) u
  let N (u : Fin 3 → ℂ) := ∏ p,(Algebra.norm ℂ (Ideal.Quotient.mk (slice (Z.ideal p)) (test u)))^(Z.weight p)
  have coeff (L : Pl →ₗ[ℂ] ℂ) : Tendsto (fun n => L (P n).val) atTop (𝓝 (L Q.val)) :=
    fibreCentreCoefficientFunctional L _ _ (fun n => (mem_restrictTotalDegree ..).mp (P n).property)
      ((mem_restrictTotalDegree ..).mp Q.property) conv
  have limit (u) : eval u (R Q.val)=a Q.val*N u := by
    apply tendsto_nhds_unique (coeff ((aeval (R := ℂ) u).toLinearMap.comp R.toLinearMap))
    apply ((coeff a.toLinearMap).mul (norm (test u))).congr'
    exact Eventually.of_forall fun n => (fibreCentreFramedSourceNorm (I n) (P n).val (inc n) e (degree n)
      (hom n) i (pivotLive _ i (live n)) x y B (src n).1 (src n).2 u).symm
  have comp (u) : eval u (R G)=a G*N u := by
    rw [prodG,map_prod,map_prod,map_prod]
    simp only [map_pow]
    change (∏ p,(eval u (R (Z.form p)))^Z.weight p)=(∏ p,(a (Z.form p))^Z.weight p)*_
    rw [←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    let _ := Z.prime p
    have atLine := fibreCentreFramedSourceNorm (Z.ideal p) (Z.form p) (Z.incidence p) (Z.degree p)
      (Z.formDegree p) (Z.homogeneous p) i (pivotLive _ i (partsLive p)) x y B (part p).1 (part p).2 u
    change eval u (R (Z.form p))=a (Z.form p)*_ at atLine
    rw [atLine,mul_pow]
  intro u v
  rw [limit,limit,comp,comp]; ring

end
end SquareFreeQuintic
