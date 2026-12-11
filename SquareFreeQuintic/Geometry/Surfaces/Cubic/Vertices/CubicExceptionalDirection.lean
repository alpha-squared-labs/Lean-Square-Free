/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic

/-! The cofactor direction on the exceptional line. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

private theorem binarySquares {a b c d e f x y z : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (independent : a*d-b*c ≠ 0)
    (eqn : C x * (C a+C b*X)^2 + C y * (C c+C d*X)^2 +
      C z * (C e+C f*X)^2 = 0) : False := by
  have expand (k l m : ℂ) :
      C k * (C l+C m*X)^2 = C (k*l^2)+C (2*k*l*m)*X+C (k*m^2)*X^2 := by
    simp only [map_mul,map_pow,map_ofNat]
    ring
  simp only [expand] at eqn
  have left : x*a^2+y*c^2 + z*e^2 = 0 := by
    have h := congrArg (fun P : ℂ[X] => P.coeff 0) eqn
    simpa only [coeff_add,coeff_C_zero,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_zero,
      show (0:ℕ) ≠ 1 by decide, show (0:ℕ) ≠ 2 by decide,ite_false,add_zero] using h
  have middle : x*a*b+y*c*d + z*e*f = 0 := by
    have h := congrArg (fun P : ℂ[X] => P.coeff 1) eqn
    norm_num only [coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_zero] at h
    simp only [ite_true,ite_false,add_zero,zero_add] at h
    linear_combination h / 2
  have right : x*b^2+y*d^2 + z*f^2 = 0 := by
    have h := congrArg (fun P : ℂ[X] => P.coeff 2) eqn
    norm_num only [coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_zero] at h
    simpa only [ite_true,ite_false,add_zero,zero_add] using h
  apply mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero 2 independent)
  calc
    x*y*(a*d-b*c)^2 =
      (x*a^2+y*c^2)*(x*b^2+y*d^2)-(x*a*b+y*c*d)^2 := by ring
    _ = 0 := by
      rw [eq_neg_of_add_eq_zero_left left,eq_neg_of_add_eq_zero_left right]
      have h : x*a*b+y*c*d=-(z*e*f) := by linear_combination middle
      rw [h]
      ring

private theorem threeLive {E : Type*} [Field E] (p : Fin 5) (b : Fin 5 → E)
    (oneZero : ∀ i j, i≠p → j≠p → b i=0 → b j=0 → i=j) :
    ∃ i j k : Fin 5, i≠p ∧ j≠p ∧ k≠p ∧ i≠j ∧ i≠k ∧ j≠k ∧
      b i≠0 ∧ b j≠0 ∧ b k≠0 := by
  classical
  let S : Finset (Fin 5) := Finset.univ.erase p
  let T := S.filter fun i => b i≠0
  have mem (i : Fin 5) : i ∈ T ↔ i≠p ∧ b i≠0 := by simp [T,S]
  have four : S.card=4 := by simp [S,Finset.card_erase_of_mem]
  have three : 3 ≤ T.card := by
    by_cases ex : ∃ i : Fin 5, i≠p ∧ b i=0
    · obtain ⟨q,qp,zq⟩ := ex
      have qS : q∈S := Finset.mem_erase.mpr ⟨qp,Finset.mem_univ _⟩
      have count : (S.erase q).card=3 := by rw [Finset.card_erase_of_mem qS,four]
      rw [← count]
      apply Finset.card_le_card
      intro i hi
      obtain ⟨iq,is⟩ := Finset.mem_erase.mp hi
      have ip := (Finset.mem_erase.mp is).1
      exact (mem i).mpr ⟨ip,fun zi => iq (oneZero i q ip qp zi zq)⟩
    · have same : T=S := Finset.filter_true_of_mem fun i hi zi =>
        ex ⟨i,(Finset.mem_erase.mp hi).1,zi⟩
      rw [same,four]
      decide
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  have next := Finset.card_erase_of_mem hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(T.erase i).card by omega)
  have last := Finset.card_erase_of_mem hj
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0<((T.erase i).erase j).card by omega)
  obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨kj,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨ki,hk⟩ := Finset.mem_erase.mp hk
  exact ⟨i,j,k,(mem i).mp hi |>.1,(mem j).mp hj |>.1,(mem k).mp hk |>.1,
    ji.symm,ki.symm,kj.symm,(mem i).mp hi |>.2,(mem j).mp hj |>.2,(mem k).mp hk |>.2⟩

/-- At a blown-up coordinate vertex, the four first forms are nonzero and
any three include an independent pair. If the cofactor coordinates satisfy
the initial incidence relations for a projective input `[N:L]`, their
direction is nonconstant. This also permits a pole of the input or one
vanishing cofactor coordinate among the four. -/
theorem cubicExceptionalDirection {E : Type*} [Field E] [Algebra ℂ E] (t : E)
    (trans : Transcendental ℂ t) (p : Fin 5) (θ a b : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (B : Fin 5 → E) (N L : E) (live : N≠0 ∨ L≠0)
    (span : ∀ i j k : Fin 5, i≠p → j≠p → k≠p → i≠j → i≠k → j≠k →
      a i*b j-b i*a j≠0 ∨ a i*b k-b i*a k≠0 ∨ a j*b k-b j*a k≠0)
    (inc : ∀ i ≠ p, B i * (algebraMap ℂ E (a i)+algebraMap ℂ E (b i)*t)^2 =
      N-algebraMap ℂ E (θ i)*L) :
    ∃ i j : Fin 5, i≠p ∧ j≠p ∧ B j≠0 ∧ Transcendental ℂ (B i/B j) := by
  let c := algebraMap ℂ E
  have oneZero (i j : Fin 5) (ip : i≠p) (jp : j≠p) (zi : B i=0) (zj : B j=0) : i=j := by
    by_contra apart
    have hi := inc i ip
    have hj := inc j jp
    rw [zi,zero_mul] at hi
    rw [zj,zero_mul] at hj
    have prod : (c (θ i)-c (θ j))*L=0 := by linear_combination hi-hj
    have ln : L=0 := (mul_eq_zero.mp prod).resolve_left
      (sub_ne_zero.mpr (c.injective.ne (distinct.ne apart)))
    exact live.elim (fun nz => nz (by simpa [ln] using hi.symm)) (fun nz => nz ln)
  by_contra absent
  have const (i j : Fin 5) (ip : i≠p) (jp : j≠p) (nz : B j≠0) :
      ∃ x : ℂ, B i=c x*B j := by
    have algebraic : IsAlgebraic ℂ (B i/B j) :=
      Classical.not_not.mp (fun trans => absent ⟨i,j,ip,jp,nz,trans⟩)
    obtain ⟨P,hP,root⟩ := algebraic
    have atRoot : (P.map c).IsRoot (B i/B j) := by
      rw [Polynomial.IsRoot,eval_map_algebraMap]
      exact root
    obtain ⟨x,hx⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hP atRoot
    exact ⟨x,(div_eq_iff nz).mp hx.symm⟩
  have contradiction (i j k : Fin 5) (ip : i≠p) (jp : j≠p) (kp : k≠p)
      (ik : i≠k) (jk : j≠k) (ni : B i≠0) (nj : B j≠0) (det : a i*b j-b i*a j≠0) : False := by
    obtain ⟨u,hu⟩ := const i j ip jp nj
    obtain ⟨v,hv⟩ := const k j kp jp nj
    have un : u≠0 := by
      intro h
      apply ni
      simp [hu,h,c]
    let x := (θ j-θ k)*u
    let y := θ k-θ i
    let z := (θ i-θ j)*v
    let form (l : Fin 5) : ℂ[X] := C (a l)+C (b l)*X
    have val (l : Fin 5) : aeval t (form l) = c (a l)+c (b l)*t := by simp [form,c]
    have iden : C x*(form i)^2 + C y*(form j)^2 + C z*(form k)^2 = 0 := by
      apply (transcendental_iff_injective.mp trans)
      simp only [map_add,map_mul,map_pow,aeval_C,map_zero,val]
      change c x*(c (a i)+c (b i)*t)^2+c y*(c (a j)+c (b j)*t)^2+
        c z*(c (a k)+c (b k)*t)^2=0
      apply mul_left_cancel₀ nj
      have hi := inc i ip
      have hj := inc j jp
      have hk := inc k kp
      change B i*(c (a i)+c (b i)*t)^2=N-c (θ i)*L at hi
      change B j*(c (a j)+c (b j)*t)^2=N-c (θ j)*L at hj
      change B k*(c (a k)+c (b k)*t)^2=N-c (θ k)*L at hk
      rw [hu] at hi
      rw [hv] at hk
      dsimp only [x,y,z]
      simp only [map_sub,map_mul]
      linear_combination (c (θ j)-c (θ k))*hi+(c (θ k)-c (θ i))*hj+
        (c (θ i)-c (θ j))*hk
    exact binarySquares (mul_ne_zero (sub_ne_zero.mpr (distinct.ne jk)) un)
      (sub_ne_zero.mpr (distinct.ne ik.symm)) det iden
  obtain ⟨i,j,k,ip,jp,kp,ij,ik,jk,ni,nj,nk⟩ := threeLive p B oneZero
  rcases span i j k ip jp kp ij ik jk with det|det|det
  · exact contradiction i j k ip jp kp ik jk ni nj det
  · exact contradiction i k j ip kp jp ij jk.symm ni nk det
  · exact contradiction j k i jp kp ip ij.symm ik.symm nj nk det

end
end SquareFreeQuintic
