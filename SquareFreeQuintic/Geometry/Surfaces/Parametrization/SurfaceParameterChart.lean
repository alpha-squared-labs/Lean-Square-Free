/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterProducts
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertCoordinates
import Mathlib.Tactic

/-! Dehomogenization on each bidegree of the parameter ring. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial Submodule
noncomputable section
local notation "R₄" => MvPolynomial (Fin 4) ℂ
local notation "w" => diagonalParameterWeights
local notation "Box" => diagonalParameterBox ℂ

/-- The usual affine parameters with the second and third homogeneous coordinates set to one. -/
def diagonalParameterChart : R₄ →ₐ[ℂ] ℂ[X][X] :=
  MvPolynomial.aeval ![C X,1,1,X]

private theorem chartMonomial (d : Fin 4 →₀ ℕ) (c : ℂ) :
    diagonalParameterChart (MvPolynomial.monomial d c) = monomial (d 3) (monomial (d 0) c) := by
  rw [diagonalParameterChart,MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  change C (C c)*(C X^(d 0)*1^(d 1)*1^(d 2)*X^(d 3))=_
  simp only [one_pow,mul_one,←C_mul_X_pow_eq_monomial,map_mul,map_pow]
  ring

private theorem chartInjective (p q : ℕ) {f : R₄} (hom : f∈Box p q) (zero : diagonalParameterChart f=0) :
    f=0 := by
  classical
  have wt (d) (hd : d∈f.support) : d 0+d 1=p ∧ d 2+d 3=q := by
    simpa only [diagonalParameterMonomialWeight,Prod.mk.injEq] using
      (show f.IsWeightedHomogeneous w (p,q) from hom) (MvPolynomial.mem_support_iff.mp hd)
  rw [f.as_sum,map_sum] at zero
  ext d
  by_contra h
  have hd : d∈f.support := MvPolynomial.mem_support_iff.mpr (by simpa using h)
  have e := congrArg (fun t : ℂ[X][X] => (t.coeff (d 3)).coeff (d 0)) zero
  simp only [finsetSum_coeff,chartMonomial,coeff_zero] at e
  rw [sum_eq_single d] at e
  · exact (MvPolynomial.mem_support_iff.mp hd) (by simpa using e)
  · intro b hb ne
    by_cases eq₃ : b 3=d 3
    · have eq₀ : b 0 ≠ d 0 := by
        intro he
        have hd' := wt d hd
        have hb' := wt b hb
        apply ne
        ext i
        fin_cases i
        · exact he
        · change b 1=d 1; omega
        · change b 2=d 2; omega
        · exact eq₃
      simp [eq₃,eq₀]
    · simp [eq₃]
  · exact fun hn => False.elim (hn hd)

/-- The affine chart preserves the rank of every subspace of a fixed parameter rectangle. -/
theorem diagonalParameterChartRank (p q : ℕ) (W : Submodule ℂ R₄) (hom : W≤Box p q) :
    Module.finrank ℂ W=Module.finrank ℂ (W.map diagonalParameterChart.toLinearMap) := by
  let f := diagonalParameterChart.toLinearMap.domRestrict W
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr
    (fun z hz => Subtype.ext (chartInjective p q (hom z.property) hz))
  rw [←LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective f inj).finrank_eq

/-- The chart sends both homogeneous systems, with their full product spans,
to the two affine coordinate systems used in the Hilbert function. -/
theorem diagonalParameterChartProducts (θ A B : Fin 5 → ℂ) (l s : ℕ) :
    let a := diagonalSurfaceSections θ A B
    (diagonalParameterProducts θ A B l s).map diagonalParameterChart.toLinearMap =
      (span ℂ (Set.range a.1))^l * (span ℂ (Set.range a.2))^s := by
  intro a
  simp only [diagonalParameterProducts,Submodule.map_mul,Submodule.map_pow,Submodule.map_span,← Set.range_comp]
  congr 3 <;> apply congrArg Set.range <;> funext i <;>
    simp [diagonalParameterChart,surfaceClearedRatios,diagonalParameterForms,
      a,diagonalSurfaceSections,Polynomial.algebraMap_apply]

end
end SquareFreeQuintic
