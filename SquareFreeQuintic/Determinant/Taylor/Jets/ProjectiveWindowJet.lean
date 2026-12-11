/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.MovingBoundary

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section
open scoped Classical

/-- The binomial basis row at a Laurent exponent. -/
def windowBinomialRow {h : ℕ} (e : Fin h → ℤ) (u : Fin h → ℕ) : ℂ :=
  ∏ i, ((Ring.choose (e i) (u i) : ℤ) : ℂ)

private theorem updateSum {r : ℕ} (u : Fin r → ℕ) (i : Fin r) :
    ∑ j, Function.update u i (u i+1) j = (∑ j, u j)+1 := by
  rw [← add_sum_erase univ (Function.update u i (u i+1)) (mem_univ i),
    ← add_sum_erase univ u (mem_univ i)]
  have rest : ∑ j ∈ univ.erase i, Function.update u i (u i+1) j = ∑ j ∈ univ.erase i, u j :=
    sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) ..
  rw [rest,Function.update_self]; omega

/-- A nonzero binomial moment of total order at most d remains detectable
after expressing the exponent coordinates as affine functions of chart
exponents. Only the support of the coefficient vector matters. -/
theorem affineWindowBinomialJet {ι : Type*} [Fintype ι] {h r d : ℕ} (c : ι → ℂ)
    (y : ι → Fin h → ℤ) (x : ι → Fin r → ℤ) (offset : Fin h → ℂ) (a : Fin h → Fin r → ℂ)
    (affine : ∀ e, c e ≠ 0 → ∀ i, (y e i : ℂ) = offset i + ∑ j, a i j*(x e j:ℂ))
    (jet : ∃ u : Fin h → ℕ, (∑ i, u i) ≤ d ∧ ∑ e, c e*windowBinomialRow (y e) u ≠ 0) :
    ∃ v : Fin r → ℕ, (∑ j, v j) ≤ d ∧ ∑ e, c e*windowBinomialRow (x e) v ≠ 0 := by
  by_contra! vanish
  let M (u : Fin h → ℕ) (v : Fin r → ℕ) :=
    ∑ e, c e*windowBinomialRow (y e) u*windowBinomialRow (x e) v
  have all (n : ℕ) : ∀ (u : Fin h → ℕ), (∑ i, u i) = n → ∀ (v : Fin r → ℕ), n+(∑ j, v j) ≤ d → M u v = 0 := by
    induction n with
    | zero =>
      intro u total v bound
      have uz : u = 0 := funext (fun i => Nat.eq_zero_of_le_zero
        ((single_le_sum (f := u) (fun j _ => Nat.zero_le _) (mem_univ i)).trans_eq total))
      simpa [M,uz,windowBinomialRow] using vanish v (by omega)
    | succ n ih =>
      intro u total v bound
      obtain ⟨i,pi⟩ : ∃ i, 0 < u i := by
        by_contra! bad; simp [fun i => Nat.eq_zero_of_le_zero (bad i)] at total
      let b := Function.update u i (u i-1)
      have bi : b i+1 = u i := by simp [b]; omega
      have back : Function.update b i (b i+1) = u := by
        rw [bi]; funext j; by_cases eqn : j=i <;> simp [b,eqn]
      have bn : (∑ j, b j) = n := by have eqn := updateSum b i; rw [back,total] at eqn; omega
      have z := ih b bn v (by omega)
      let term e := c e*windowBinomialRow (y e) b*windowBinomialRow (x e) v
      have lin (j : Fin r) : ∑ e, term e*(x e j:ℂ) = 0 := by
        let v' := Function.update v j (v j+1)
        have raised := ih b bn v' (by have := updateSum v j; dsimp [v']; omega)
        calc
          _ = (v j:ℂ)*M b v+((v j:ℂ)+1)*M b v' := by
            simp only [M,mul_sum,← sum_add_distrib]
            apply sum_congr rfl; intro e _
            have stepEq := binomialJet_mul_coordinate (x e) v j
            change (x e j:ℂ)*windowBinomialRow (x e) v = _*windowBinomialRow (x e) v+_*windowBinomialRow (x e) v' at stepEq
            dsimp [term]
            linear_combination c e*windowBinomialRow (y e) b*stepEq
          _ = 0 := by rw [z,raised]; ring
      have yl : ∑ e, term e*(y e i:ℂ) = 0 := by
        calc
          _ = ∑ e, (offset i*term e + ∑ j, a i j*(term e*(x e j:ℂ))) := by
            apply sum_congr rfl; intro e _
            by_cases ce : c e = 0
            · simp [term,ce]
            · rw [affine e ce i,mul_add,mul_sum,mul_comm (term e) (offset i)]
              congr 1; apply sum_congr rfl; intro j _; ring
          _ = offset i*M b v + ∑ j, a i j*(∑ e, term e*(x e j:ℂ)) := by
            rw [sum_add_distrib,sum_comm (f := fun e j => a i j*(term e*(x e j:ℂ)))]
            simp only [M,term,mul_sum]
          _ = 0 := by simp [z,lin]
      have eqn : ∑ e, term e*(y e i:ℂ) = (b i:ℂ)*M b v+((b i:ℂ)+1)*M u v := by
        simp only [M,mul_sum,← sum_add_distrib]
        apply sum_congr rfl; intro e _
        have stepEq := binomialJet_mul_coordinate (y e) b i
        change (y e i:ℂ)*windowBinomialRow (y e) b = _*windowBinomialRow (y e) b+_*windowBinomialRow (y e) _ at stepEq
        rw [back] at stepEq
        dsimp [term]
        linear_combination c e*windowBinomialRow (x e) v*stepEq
      rw [yl,z,mul_zero,zero_add] at eqn
      exact (mul_eq_zero.mp eqn.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero (b i))
  obtain ⟨u,hu,nz⟩ := jet
  exact nz (by simpa [M,windowBinomialRow] using all _ u rfl 0 (by simpa using hu))

/-- On a fixed homogeneous Laurent slice the omitted coordinate is
determined by the others. Clearing the coordinate denominator shifts each
retained exponent by 2s. The resulting ordinary binomial rows detect the
homogeneous jet without increasing its order. -/
theorem projectiveWindowBoundaryJet {r l s d : ℕ} (c : ExponentBox (r+1) l s → ℂ)
    (slice : ∀ e, c e ≠ 0 → (∑ i, exponent (l := l) (s := s) e i) = (l:ℤ)-2*s)
    (jet : HasJet (l := l) (s := s) c d) :
    ∃ u : Fin r → ℕ, (∑ j, u j) ≤ d ∧
      ∑ e, c e*(∏ j, ((e j.succ).val.choose (u j):ℂ)) ≠ 0 := by
  let x (e : ExponentBox (r+1) l s) (j : Fin r) : ℤ := (e j.succ).val
  let off : Fin (r+1) → ℂ := Fin.cons ((l:ℂ)-2*s+(r:ℂ)*(2*s)) (fun _ => -(2*(s:ℂ)))
  let A : Fin (r+1) → Fin r → ℂ := Fin.cons (fun _ => -1) (fun i j => if i=j then 1 else 0)
  have affine e (he : c e ≠ 0) i : (exponent (l := l) (s := s) e i:ℂ) = off i+∑ j, A i j*(x e j:ℂ) := by
    cases i using Fin.cases with
    | zero =>
      have eqn := slice e he
      rw [Fin.sum_univ_succ] at eqn
      have h : (exponent (l := l) (s := s) e 0:ℂ)+∑ j : Fin r,
          (exponent (l := l) (s := s) e j.succ:ℂ) = l-2*(s:ℂ) := by exact_mod_cast eqn
      simp only [exponent,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat] at h ⊢
      simp only [off,A,x,Fin.cons_zero,Int.cast_natCast,neg_one_mul,sum_neg_distrib,sum_sub_distrib,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h ⊢
      linear_combination h
    | succ i => simp [off,A,x,exponent,ite_mul]; ring
  obtain ⟨u,order,h⟩ := affineWindowBinomialJet c (exponent (l := l) (s := s)) x off A affine jet
  exact ⟨u,order,by simpa [windowBinomialRow,x,Ring.choose_natCast] using h⟩

end
end SquareFreeQuintic
