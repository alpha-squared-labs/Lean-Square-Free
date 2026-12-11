/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.DeterminantMethod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace SquareFreeQuintic
open intervalIntegral
noncomputable section

/-- The numerator for the fivefold, in the range
where the integration endpoint is 1/2. -/
theorem middleAmbientFiltrationMean (t : ℝ) (ht : 1/2 ≤ t) :
    filtrationMean ambientVolume t = (10*t^4+40/3*t^3+5/2*t^2)/ambientVolume 1 t := by
  have integrand : (fun u : ℝ => ambientVolume (1-2*u) (t-u)) = fun u =>
      ambientVolume 1 t - (5+160*t+720*t^2+640*t^3+80*t^4)*u^1 +
      (100+1200*t+2400*t^2+800*t^3)*u^2 - (600+3200*t+2400*t^2)*u^3 +
      (1400+2800*t)*u^4 - 1120*u^5 := by funext u; unfold ambientVolume; ring
  rw [filtrationMean,min_eq_left ht,integrand]
  congr 1
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_add,integral_sub,integral_const_mul,integral_pow,integral_const]
  norm_num [ambientVolume]; ring

/-- The three mixed degrees of the surface model. -/
def middleModelDegree (e h d i : ℕ) : ℕ := [e,h,d].getD i 0

theorem middleModelVolume (e h d : ℕ) (A B : ℝ) :
    mixedVolume 2 (middleModelDegree e h d) A B = e*A^2+2*h*A*B+d*B^2 := by
  norm_num [mixedVolume,Finset.sum_range_succ,middleModelDegree,List.getD]

/-- Obtained by integrating the actual quadratic mixed volume.
It also holds at the limiting ray t=0 for positive e. -/
theorem middleModelFiltrationMean (e h d : ℕ) (t : ℝ) (ht : t ≤ 1/2)
    (nz : (e:ℝ)+2*h*t+d*t^2 ≠ 0) :
    filtrationMean (mixedVolume 2 (middleModelDegree e h d)) t =
      t/3 + (e*(2/3*t*(1-t)*(1-2*t))+h*(1/3*t^2*(1-2*t)))/((e:ℝ)+2*h*t+d*t^2) := by
  have integrand : (fun u : ℝ => mixedVolume 2 (middleModelDegree e h d) (1-2*u) (t-u)) = fun u =>
      ((e:ℝ)+2*h*t+d*t^2) - (4*e+2*h*(1+2*t)+2*d*t)*u^1 + (4*e+4*h+(d:ℝ))*u^2 := by
    funext u; rw [middleModelVolume]; ring
  rw [filtrationMean,min_eq_right ht,integrand,middleModelVolume]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_add,integral_sub,integral_const_mul,integral_pow,integral_const]
  simp only [one_pow,mul_one,sub_zero]
  field_simp
  ring

end
end SquareFreeQuintic
