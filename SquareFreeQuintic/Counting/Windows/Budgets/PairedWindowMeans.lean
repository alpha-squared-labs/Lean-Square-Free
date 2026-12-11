/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace SquareFreeQuintic
open intervalIntegral

/-- On the t≥1/2 side for the two paired volumes.
The denominator is kept as the volume appearing. -/
theorem pairedWindowFiltrationMeans (l s : ℕ) (t : ℝ) (ht : 1/2 ≤ t) :
    filtrationMean (pairedVolume 2 l s) t = (l*t^2+s*t)/pairedVolume 2 l s 1 t ∧
    filtrationMean (pairedVolume 3 l s) t =
      (l*(2*t^3+3/2*t^2)+s*(3*t^2+t))/pairedVolume 3 l s 1 t := by
  have surface : (fun u : ℝ => pairedVolume 2 l s (1-2*u) (t-u)) = fun u =>
      pairedVolume 2 l s 1 t - (l*(2+8*t)+s*(8+8*t))*u^1 + (6*l+12*(s:ℝ))*u^2 := by
    funext u; norm_num [pairedVolume]; ring
  have threefold : (fun u : ℝ => pairedVolume 3 l s (1-2*u) (t-u)) = fun u =>
      pairedVolume 3 l s 1 t - (l*(3+36*t+36*t^2)+s*(18+72*t+24*t^2))*u^1 +
      (l*(24+72*t)+s*(72+96*t))*u^2 - (40*l+80*(s:ℝ))*u^3 := by
    funext u; norm_num [pairedVolume]; ring
  constructor
  · rw [filtrationMean,min_eq_left ht,surface]
    congr 1
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [integral_add,integral_sub,integral_const_mul,integral_pow,integral_const]
    norm_num [pairedVolume]; ring
  · rw [filtrationMean,min_eq_left ht,threefold]
    congr 1
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [integral_add,integral_sub,integral_const_mul,integral_pow,integral_const]
    norm_num [pairedVolume]; ring

end SquareFreeQuintic
