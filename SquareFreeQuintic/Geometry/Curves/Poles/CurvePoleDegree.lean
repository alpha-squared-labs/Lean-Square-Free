/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Curves.CurvePairs

/-! The ramification count at the finite roots in the single-pole case. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
noncomputable section

/-- On any affine polynomial parametrization obtained by putting the sole pole
at infinity, the five left coordinates are pairwise coprime and their product
divides the derivative of the input polynomial. -/
theorem curvePoleDerivative {k : Type*} [Field k] (θ : Fin 5 → k) (distinct : Function.Injective θ)
    (A B : Fin 5 → k[X]) (n : k[X]) (inc : ∀ i,A i^2*B i=n-C (θ i)) :
    (Pairwise fun i j => IsCoprime (A i) (A j)) ∧ (∏ i,A i) ∣ n.derivative := by
  have cop : Pairwise fun i j => IsCoprime (A i) (A j) := by
    intro i j ne
    have live := sub_ne_zero.mpr (distinct.ne ne.symm)
    let u := C (θ j-θ i)⁻¹
    have diff : A i^2*B i-A j^2*B j=C (θ j-θ i) := by rw [inc,inc,map_sub]; ring
    refine ⟨u*A i*B i,-(u*A j*B j),?_⟩
    calc
      _ = u*(A i^2*B i-A j^2*B j) := by ring
      _ = 1 := by rw [diff,←C_mul,inv_mul_cancel₀ live,C_1]
  refine ⟨cop,Fintype.prod_dvd_of_coprime cop ?_⟩
  intro i
  have div : A i^2 ∣ n-C (θ i) := inc i ▸ dvd_mul_right _ _
  simpa using pow_sub_one_dvd_derivative_of_pow_dvd div

/-- The degree inequality includes multiplicities and all five root fibres.
With one projection linear, the only possible degrees have da=1, db≥4. -/
theorem curveSinglePoleDegrees {k : Type*} [Field k] [CharZero k] (θ : Fin 5 → k)
    (distinct : Function.Injective θ) (A B : Fin 5 → k[X]) (n : k[X]) (a b : ℕ)
    (pos : 0<a) (posB : 0<b) (left : ∀ i,(A i).natDegree=a) (right : ∀ i,(B i).natDegree=b)
    (inc : ∀ i,A i^2*B i=n-C (θ i)) :
    n.natDegree=2*a+b ∧ 3*a+1≤b ∧ ((a=1 ∨ b=1) → a=1 ∧ 4≤b) := by
  have live (i) : A i≠0 := by intro h; simpa [h] using (left i).trans_ne pos.ne'
  have nonzero : B 0≠0 := by intro h; simpa [h] using (right 0).trans_ne posB.ne'
  have d : (n-C (θ 0)).natDegree=2*a+b := by
    rw [←inc,Polynomial.natDegree_mul (pow_ne_zero _ (live 0)) nonzero,natDegree_pow,left,right]
  have dn : n.natDegree=2*a+b := by
    have big : 0 < (n-C (θ 0)).natDegree := d ▸ (by omega)
    rw [show n=(n-C (θ 0))+C (θ 0) by abel,natDegree_add_eq_left_of_natDegree_lt (by simpa using big)]
    exact d
  have pd := (curvePoleDerivative θ distinct A B n inc).2
  have size := natDegree_le_of_dvd pd (derivative_ne_zero.mpr (by omega))
  rw [Polynomial.natDegree_prod _ _ (fun i _ => live i),natDegree_derivative,dn] at size
  simp only [left,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at size
  exact ⟨dn,by omega,by omega⟩

end
end SquareFreeQuintic
