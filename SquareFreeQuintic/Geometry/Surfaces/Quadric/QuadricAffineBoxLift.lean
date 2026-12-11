/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineBox
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
import Mathlib.Tactic

/-! The affine rectangle comes from original homogeneous left sections. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

set_option maxHeartbeats 1300000 in
/-- In the Segre chart the entire square of affine monomials of separate
degrees at most (n) lifts to homogeneous left degree (n). -/
theorem quadricAffineBoxLift (φ : BiPoly 5 →ₐ[ℂ] A)
    (basis : ∀ j, quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i))))) (n : ℕ) :
    quadricAffineBox n n ≤ (coneDegreeSpace 5 (n,0)).map φ.toLinearMap := by
  classical
  have span : Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))) ≤
      (coneDegreeSpace 5 (1,0)).map φ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_map_of_mem (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl i))
  choose P degree value using fun j => Submodule.mem_map.mp (span (basis j))
  change restrictSupport ℂ _ ≤ _
  rw [restrictSupport_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨d,hd,rfl⟩
  have bound₀ : d 0 ≤ n := hd.1
  have bound₁ : d 1 ≤ n := hd.2
  let k := min (d 0) (d 1)
  let l := max (d 0) (d 1)
  have allowed : l ≤ n := max_le bound₀ bound₁
  let G := P 0^k*P 1^(d 0-k)*P 2^(d 1-k)*P 3^(n-l)
  have grade : G ∈ coneDegreeSpace 5 (n,0) := by
    have h := (((degree 0).pow k).mul ((degree 1).pow (d 0-k))).mul ((degree 2).pow (d 1-k))
    have h' := h.mul ((degree 3).pow (n-l))
    have count : k+(d 0-k)+(d 1-k)+(n-l) = n := by
      have h₀ : k ≤ d 0 := min_le_left _ _
      have h₁ : k ≤ d 1 := min_le_right _ _
      have h := min_add_max (d 0) (d 1)
      change k+l=d 0+d 1 at h
      omega
    have sumDegree : k • ((1:ℤ),(0:ℤ)) + (d 0-k) • ((1:ℤ),(0:ℤ)) +
        (d 1-k) • ((1:ℤ),(0:ℤ)) + (n-l) • ((1:ℤ),(0:ℤ)) = ((n:ℤ),0) := by
      have scalar (j : ℕ) : j • ((1:ℤ),(0:ℤ)) = ((j:ℤ),0) := by
        induction j with
        | zero => rfl
        | succ j ih => rw [succ_nsmul,ih]; simp [Nat.cast_succ]
      simp only [scalar]
      apply Prod.ext
      · simp only [Prod.fst_add]
        exact_mod_cast count
      · simp
    change G.IsWeightedHomogeneous coneBlockWeight ((n:ℤ),0)
    rw [sumDegree] at h'
    exact h'
  refine ⟨G,grade,?_⟩
  have f (j : Fin 4) : φ (P j) = quadricAffineSegrePoint (X : Fin 2 → A) j := value j
  change φ (P 0^k*P 1^(d 0-k)*P 2^(d 1-k)*P 3^(n-l)) = monomial d (1:ℂ)
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,f,f,f,f]
  change (X (0:Fin 2)*X 1)^k*X 0^(d 0-k)*X 1^(d 1-k)*1^(n-l) = monomial d 1
  rw [one_pow,mul_one,mul_pow]
  have group : (X (0:Fin 2):A)^k*X 1^k*X 0^(d 0-k)*X 1^(d 1-k) =
      (X 0^k*X 0^(d 0-k))*(X 1^k*X 1^(d 1-k)) := by ring
  have indices : Finsupp.single (0:Fin 2) (d 0)+Finsupp.single 1 (d 1)=d := by
    ext j
    fin_cases j <;> simp
  rw [group,← pow_add,← pow_add,Nat.add_sub_of_le (min_le_left _ _),Nat.add_sub_of_le (min_le_right _ _)]
  conv_rhs => rw [← indices,monomial_add_single,← C_mul_X_pow_eq_monomial]
  simp

end
end SquareFreeQuintic
