/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Lines.SurfaceLineRestriction
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-! Gluing the two affine charts of the projective line. -/

@[expose] public section
namespace SquareFreeQuintic

noncomputable section

private theorem ratFuncDegreeAtRegularInfinity {k : Type*} [Field k]
    (x : RatFunc k) (f g : Polynomial k) (live : g.eval 0 ≠ 0)
    (value : x = Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ f /
      Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ g) :
    x.intDegree ≤ 0 := by
  by_cases zero : x = 0
  · simp [zero]
  let n := max f.natDegree g.natDegree
  let t : RatFunc k := RatFunc.X
  let ι := algebraMap (Polynomial k) (RatFunc k)
  have tn : t ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero tn)
  have evalT (p : Polynomial k) : Polynomial.aeval t p = ι p := by
    let a := IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)
    have ht : a Polynomial.X = t := RatFunc.algebraMap_X
    rw [← ht, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
    rfl
  have reversed (p : Polynomial k) (degree : p.natDegree ≤ n) :
      Polynomial.aeval t⁻¹ p = ι (p.reflect n) / t^n := by
    have h := Polynomial.eval₂_reflect_mul_pow (algebraMap k (RatFunc k)) t⁻¹ n p degree
    simpa only [invOf_eq_inv, inv_inv, ← Polynomial.aeval_def, evalT, inv_pow, div_eq_mul_inv] using h.symm
  have fraction : x = ι (f.reflect n) / ι (g.reflect n) := by
    change x = _ at value
    rw [value, reversed f (le_max_left _ _), reversed g (le_max_right _ _),
      div_div_div_cancel_right₀ (pow_ne_zero _ tn)]
  have fn : ι (f.reflect n) ≠ 0 := fun h => zero (by rw [fraction, h, zero_div])
  have gn : ι (g.reflect n) ≠ 0 := fun h => zero (by rw [fraction, h, div_zero])
  have fb : (f.reflect n).natDegree ≤ n :=
    Polynomial.natDegree_reflect_le.trans (max_eq_left (le_max_left _ _)).le
  have gb : (g.reflect n).natDegree = n := by
    apply le_antisymm (Polynomial.natDegree_reflect_le.trans (max_eq_left (le_max_right _ _)).le)
    apply Polynomial.le_natDegree_of_ne_zero
    rwa [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
  rw [fraction, RatFunc.intDegree_div fn gn, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, gb]
  exact sub_nonpos.mpr (by exact_mod_cast fb)

/-- A rational expression in a transcendental parameter is scalar if it
is regular at every finite point and has a regular expression in the
inverse parameter at zero. -/
theorem scalarOfRegularLineCharts {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (t x : L) (trans : Transcendental k t)
    (finiteChart : ∀ u : k, ∃ g h : Polynomial k, h.eval u ≠ 0 ∧
      x = Polynomial.aeval t g / Polynomial.aeval t h)
    (inverseChart : ∃ g h : Polynomial k, h.eval 0 ≠ 0 ∧
      x = Polynomial.aeval t⁻¹ g / Polynomial.aeval t⁻¹ h) :
    ∃ c : k, x = algebraMap k L c := by
  let ev : Polynomial k →ₐ[k] L := Polynomial.aeval t
  let regular := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ev
    (transcendental_iff_injective.mp trans)
  let E := RatFunc.liftAlgHom ev regular
  have poly (g h : Polynomial k) :
      E (algebraMap (Polynomial k) (RatFunc k) g / algebraMap (Polynomial k) (RatFunc k) h) =
        Polynomial.aeval t g / Polynomial.aeval t h :=
    RatFunc.liftAlgHom_apply_div ev regular g h
  have EX : E (RatFunc.X : RatFunc k) = t := by
    rw [← RatFunc.algebraMap_X]
    simpa only [map_one, div_one, Polynomial.aeval_X, Polynomial.aeval_one] using poly Polynomial.X 1
  obtain ⟨g, h, _, gh⟩ := finiteChart 0
  let r := algebraMap (Polynomial k) (RatFunc k) g / algebraMap (Polynomial k) (RatFunc k) h
  have er : E r = x := (poly g h).trans gh.symm
  have finite (u : k) : ∃ g h : Polynomial k, h.eval u ≠ 0 ∧
      r = algebraMap (Polynomial k) (RatFunc k) g / algebraMap (Polynomial k) (RatFunc k) h := by
    obtain ⟨g', h', nonzero, eq⟩ := finiteChart u
    exact ⟨g', h', nonzero, E.injective (er.trans (eq.trans (poly g' h').symm))⟩
  obtain ⟨g', h', live, value⟩ := inverseChart
  have evalInv (p : Polynomial k) :
      E (Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ p) = Polynomial.aeval t⁻¹ p := by
    rw [← Polynomial.aeval_algHom_apply, map_inv₀, EX]
  have reverse : r = Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ g' /
      Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ h' := by
    apply E.injective
    change E r = E (Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ g' /
      Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ h')
    rw [er, map_div₀, evalInv, evalInv]
    exact value
  obtain ⟨c, hc⟩ := ratFuncConstantOfRegularLine r finite
    (ratFuncDegreeAtRegularInfinity r g' h' live reverse)
  exact ⟨c, er.symm.trans ((congrArg E hc).trans (E.commutes c))⟩

end
end SquareFreeQuintic
