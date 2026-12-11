/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The double-line factor comparison for the two exterior roots. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private theorem reciprocalChoice {a b x y : ℂ}
    (an : a≠0) (bn : b≠0) (xn : x≠0) (yn : y≠0)
    (forward : a*(2+x)=b*(2+y)) (reverse : a⁻¹*(2+x⁻¹)=b⁻¹*(2+y⁻¹)) :
    y=x ∨ y=x⁻¹ := by
  have product : (2+x)*(2+x⁻¹)=(2+y)*(2+y⁻¹) := by
    calc
      _ = (a*(2+x))*(a⁻¹*(2+x⁻¹)) := by rw [mul_mul_mul_comm,mul_inv_cancel₀ an,one_mul]
      _ = (b*(2+y))*(b⁻¹*(2+y⁻¹)) := by rw [forward,reverse]
      _ = _ := by rw [mul_mul_mul_comm,mul_inv_cancel₀ bn,one_mul]
  field_simp [xn,yn] at product
  have split : (y-x)*(y*x-1)=0 := by linear_combination -product/2
  exact (mul_eq_zero.mp split).imp sub_eq_zero.mp (fun h => eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h))

private theorem sameFactorRatio {a b x : ℂ}
    (forward : a*(2+x)=b*(2+x)) (reverse : a⁻¹*(2+x⁻¹)=b⁻¹*(2+x⁻¹)) : a=b := by
  by_cases live : 2+x≠0
  · exact mul_right_cancel₀ live forward
  · have value : x=-2 := by linear_combination not_ne_iff.mp live
    have invLive : 2+x⁻¹≠0 := by rw [value]; norm_num
    exact inv_injective (mul_right_cancel₀ invLive reverse)

private theorem ratioChain (b : Fin 3 → ℂ) (live : ∀ j,b j≠0) (i j k : Fin 3) :
    (b j/b i)*(b k/b j)=b k/b i := by
  rw [mul_comm]
  exact div_mul_div_cancel₀ (live j)

/-- For two cubics of the form `L²M`, equality of the normalized mixed
coefficients in both directions forces equality of at least one ratio of
pure-cube coefficients. All linear coefficients are assumed nonzero.
The vectors `r,r'` are the coefficientwise quotients `M/L,M'/L'`. -/
theorem crossedCubicDoubleFactors (L L' r r' : Fin 3 → ℂ)
    (l : ∀ i,L i≠0) (l' : ∀ i,L' i≠0) (rn : ∀ i,r i≠0) (rn' : ∀ i,r' i≠0)
    (rows : ∀ i j : Fin 3,i≠j → L j/L i*(2+r j/r i)=L' j/L' i*(2+r' j/r' i)) :
    ∃ i j : Fin 3,i≠j ∧ (L j/L i)^3*(r j/r i)=(L' j/L' i)^3*(r' j/r' i) := by
  let a (i j : Fin 3) := L j/L i
  let b (i j : Fin 3) := L' j/L' i
  let x (i j : Fin 3) := r j/r i
  let y (i j : Fin 3) := r' j/r' i
  have an (i j : Fin 3) : a i j≠0 := div_ne_zero (l j) (l i)
  have bn (i j : Fin 3) : b i j≠0 := div_ne_zero (l' j) (l' i)
  have xn (i j : Fin 3) : x i j≠0 := div_ne_zero (rn j) (rn i)
  have yn (i j : Fin 3) : y i j≠0 := div_ne_zero (rn' j) (rn' i)
  have forward (i j : Fin 3) (ne : i≠j) : a i j*(2+x i j)=b i j*(2+y i j) := rows i j ne
  have reverse (i j : Fin 3) (ne : i≠j) :
      (a i j)⁻¹*(2+(x i j)⁻¹)=(b i j)⁻¹*(2+(y i j)⁻¹) := by
    simpa only [a,b,x,y,inv_div] using rows j i ne.symm
  by_contra absent
  have differs (i j : Fin 3) (ne : i≠j) : y i j≠x i j := by
    intro eq
    have f := forward i j ne
    have g := reverse i j ne
    rw [eq] at f g
    have same := sameFactorRatio f g
    apply absent
    refine ⟨i,j,ne,?_⟩
    change (a i j)^3*x i j=(b i j)^3*y i j
    rw [same,eq]
  have inverted (i j : Fin 3) (ne : i≠j) : y i j=(x i j)⁻¹ :=
    (reciprocalChoice (an i j) (bn i j) (xn i j) (yn i j) (forward i j ne) (reverse i j ne)).resolve_left (differs i j ne)
  have notOne (i j : Fin 3) (ne : i≠j) : x i j≠1 := by
    intro eq
    apply differs i j ne
    rw [inverted i j ne,eq,inv_one]
  let q (i j : Fin 3) := b i j/a i j
  have qChain : q 0 1*q 1 2=q 0 2 := by
    dsimp only [q]
    rw [div_mul_div_comm,show b 0 1*b 1 2=b 0 2 from ratioChain L' l' 0 1 2,
      show a 0 1*a 1 2=a 0 2 from ratioChain L l 0 1 2]
  have normalization (i j : Fin 3) (ne : i≠j) :
      q i j*(1+2*x i j)=x i j*(2+x i j) := by
    have h := forward i j ne
    rw [inverted i j ne] at h
    dsimp only [q]
    field_simp [an i j,xn i j] at h ⊢
    linear_combination -h
  have eqn : (1+2*x 0 2)*(x 0 1*(2+x 0 1))*(x 1 2*(2+x 1 2))=
      (x 0 2*(2+x 0 2))*(1+2*x 0 1)*(1+2*x 1 2) := by
    rw [←normalization 0 1 (by decide),←normalization 1 2 (by decide),
      ←normalization 0 2 (by decide),←qChain]
    ring
  have chain : x 0 1*x 1 2=x 0 2 := ratioChain r rn 0 1 2
  rw [←chain] at eqn
  have z : x 0 1*x 1 2*(x 0 1-1)*(x 1 2-1)*(x 0 2-1)=0 := by
    rw [←chain]
    linear_combination -eqn/2
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (xn 0 1) (xn 1 2))
    (sub_ne_zero.mpr (notOne 0 1 (by decide)))) (sub_ne_zero.mpr (notOne 1 2 (by decide))))
    (sub_ne_zero.mpr (notOne 0 2 (by decide)))) z

/-- At two distinct exterior root values, the crossed-row coefficient
rules out double linear factors in both reciprocal cubics.
The supplied pure and mixed expressions are exactly the
coefficients of `u_i³` and `u_i²u_j` for the proposed factors. -/
theorem crossedCubicExteriorDoubleFactors
    (θ D : Fin 3 → ℂ) (distinct : Function.Injective θ) (Dn : ∀ i,D i≠0)
    (t : Fin 2 → ℂ) (separate : t 0≠t 1) (outside : ∀ v i,t v≠θ i)
    (C : Fin 3 → Fin 3 → ℂ) (L M : Fin 2 → Fin 3 → ℂ)
    (pure : ∀ v i,(L v i)^2*M v i=(t v-θ i)*D i)
    (mixed : ∀ v i j,i≠j → (L v i)^2*M v j+2*L v i*L v j*M v i=(t v-θ i)*C i j) : False := by
  have all (v : Fin 2) (i : Fin 3) : (L v i)^2*M v i≠0 := by
    rw [pure]
    exact mul_ne_zero (sub_ne_zero.mpr (outside v i)) (Dn i)
  have ln (v : Fin 2) (i : Fin 3) : L v i≠0 := by
    intro h
    exact all v i (by rw [h,zero_pow (by decide : 2≠0),zero_mul])
  have mn (v : Fin 2) (i : Fin 3) : M v i≠0 := fun h => all v i (by rw [h,mul_zero])
  let r (v : Fin 2) (i : Fin 3) := M v i/L v i
  have rn (v : Fin 2) (i : Fin 3) : r v i≠0 := div_ne_zero (mn v i) (ln v i)
  have gradient (v : Fin 2) (i j : Fin 3) (ne : i≠j) :
      L v j/L v i*(2+r v j/r v i)=C i j/D i := by
    calc
      _ = ((L v i)^2*M v j+2*L v i*L v j*M v i)/((L v i)^2*M v i) := by
        dsimp only [r]
        field_simp [ln,mn]
        ring
      _ = _ := by rw [mixed v i j ne,pure,mul_div_mul_left _ _ (sub_ne_zero.mpr (outside v i))]
  obtain ⟨i,j,ne,eq⟩ := crossedCubicDoubleFactors (L 0) (L 1) (r 0) (r 1) (ln 0) (ln 1)
    (rn 0) (rn 1) (fun i j ne => (gradient 0 i j ne).trans (gradient 1 i j ne).symm)
  have cube (v : Fin 2) :
      (L v j/L v i)^3*(r v j/r v i)=((t v-θ j)*D j)/((t v-θ i)*D i) := by
    rw [←pure,←pure]
    dsimp only [r]
    field_simp [ln,mn]
  rw [cube 0,cube 1] at eq
  field_simp [sub_ne_zero.mpr (outside 0 i),sub_ne_zero.mpr (outside 1 i),Dn i] at eq
  have z : (t 1-t 0)*(θ i-θ j)*D j=0 := by linear_combination eq
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr separate.symm)
    (sub_ne_zero.mpr (distinct.ne ne))) (Dn j)) z

end
end SquareFreeQuintic
