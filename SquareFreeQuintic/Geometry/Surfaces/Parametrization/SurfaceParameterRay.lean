/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertTwist
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterProducts
import all SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterProducts
import Mathlib.Tactic

/-! A fixed parameter twist suffices along each ray of the two coordinate systems. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Submodule Filter
open scoped Pointwise
noncomputable section
local notation "R₄" => MvPolynomial (Fin 4) ℂ
local notation "w" => diagonalParameterWeights
local notation "Box" => diagonalParameterBox ℂ

/-- A diagonal parameter rectangle is the corresponding power of the (1,1) rectangle. -/
theorem diagonalParameterBoxPower (k : ℕ) : (Box 1 1)^k=Box k k := by
  let L := Box 1 0
  let U := Box 0 1
  have blocks (k : ℕ) : L^k*U^k=Box k k := by
    apply le_antisymm
    · rw [←mul_pow]
      have incl : L*U≤Box 1 1 := boxProduct 1 0 0 1
      induction k with
      | zero => rw [pow_zero,Submodule.one_le]; exact isWeightedHomogeneous_one ℂ w
      | succ k ih => rw [pow_succ]; exact (mul_le_mul' ih incl).trans (boxProduct k k 1 1)
    · intro f hf
      rw [f.as_sum]
      apply Submodule.sum_mem
      intro d hd
      have wt := (show f.IsWeightedHomogeneous w (k,k) from hf) (mem_support_iff.mp hd)
      rw [diagonalParameterMonomialWeight,Prod.mk.injEq] at wt
      have xn := isWeightedHomogeneous_X (R := ℂ) w
      have pair (Z : Submodule ℂ R₄) (i j : Fin 4) (hi : X i∈Z) (hj : X j∈Z)
          (n : d i+d j=k) : (X i : R₄)^(d i)*X j^(d j)∈Z^k := by
        rw [←n,pow_add]
        exact mul_mem_mul (Z.pow_mem_pow hi _) (Z.pow_mem_pow hj _)
      have mem := mul_mem_mul (pair L 0 1 (xn 0) (xn 1) wt.1) (pair U 2 3 (xn 2) (xn 3) wt.2)
      rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
      simpa only [Algebra.smul_def,algebraMap_eq,mul_assoc] using (L^k*U^k).smul_mem (f.coeff d) mem
  rw [←blocks k,←blocks 1,pow_one,pow_one,mul_pow]

theorem diagonalParameterProductsBox (θ A B : Fin 5 → ℂ) (l s : ℕ) :
    diagonalParameterProducts θ A B l s ≤ Box (l+4*s) (4*l+2*s) := by
  simp only [diagonalParameterProducts,span_pow,span_mul_span]
  exact span_le.mpr (generatorDegrees θ A B l s)

/-- For fixed ray weights one parameter twist M works for all k ≥ M.
The loss is at most the sum of the five local staircase lengths at (lk,sk). -/
theorem diagonalParameterRayTwist (θ A B : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (det : ∀ i j,i≠j → A i*B j-A j*B i≠0) (l s : ℕ) :
    let p := l+4*s
    let q := 4*l+2*s
    let V := diagonalParameterProducts θ A B l s
    ∃ M : ℕ,∀ k≥M,(p*k+M+1)*(q*k+M+1) ≤ Module.finrank ℂ (Box M M * V^k) +
      5*(∑ i ∈ range (l*k+s*k),diagonalBaseThreshold (l*k) (s*k) i) := by
  intro p q V
  have inc := diagonalParameterProductsBox θ A B l s
  let : Module.Finite ℂ V := Module.Finite.of_injective (Submodule.inclusion inc) (Submodule.inclusion_injective _)
  have eqn (k : ℕ) : V^k=diagonalParameterProducts θ A B (l*k) (s*k) := by
    simp only [V,diagonalParameterProducts,mul_pow,←pow_mul]
  obtain ⟨M,hM⟩ := hilbertFixedTwist (Box 1 1) V (Module.Finite.iff_fg.mp inferInstance)
    (Module.Finite.iff_fg.mp inferInstance) p q (fun k => 5*∑ i ∈ range (l*k+s*k),diagonalBaseThreshold (l*k) (s*k) i) (by
      intro k
      obtain ⟨M,est⟩ := diagonalParameterTwistedRank θ A B distinct det (l*k) (s*k)
      filter_upwards [eventually_ge_atTop M] with h hh
      dsimp only
      rw [diagonalParameterBoxPower h,eqn k]
      simpa only [p,q,add_mul,mul_assoc] using est h h hh hh)
  refine ⟨M,fun k hk => ?_⟩
  rw [←diagonalParameterBoxPower M]
  exact hM k hk

end
end SquareFreeQuintic
