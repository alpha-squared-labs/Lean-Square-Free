/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Cubic vanishing of the primitive pencil at a transverse triple point. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => Fin 2 → ℂ
local notation "S" => MvPowerSeries (Fin 2) ℂ

/-- Translation puts the ideal of a point at the coordinate origin. -/
theorem quadricTaylorMemIdealOfVars (f : A) (x : P) :
    taylor x f ∈ idealOfVars (Fin 2) ℂ ↔ eval x f=0 := by
  rw [← pow_one (idealOfVars (Fin 2) ℂ),mem_pow_idealOfVars_iff',
    ← constantCoeff_taylor,constantCoeff_eq]
  simp [Finsupp.degree_eq_zero_iff]

/-- Two distinct scalar members of the pencil in an ideal put both
generators in that ideal. -/
theorem quadricPencilGeneratorsInIdeal (I : Ideal A) (N L : A) (u v : ℂ) (apart : u ≠ v)
    (hu : N-C u*L ∈ I) (hv : N-C v*L ∈ I) : N ∈ I ∧ L ∈ I := by
  have diff : C (v-u)*L ∈ I := by
    rw [map_sub,show (C v-C u)*L=(N-C u*L)-(N-C v*L) by ring]
    exact I.sub_mem hu hv
  have live : IsUnit (C (v-u) : A) := (IsUnit.mk0 _ (sub_ne_zero.mpr apart.symm)).map C
  have hL := (I.unit_mul_mem_iff_mem live).mp diff
  have hn := I.add_mem hu (I.mul_mem_left (C u) hL)
  rw [sub_add_cancel] at hn
  exact ⟨hn,hL⟩

/-- At any common point of two left coordinates, their squared root
divisibilities force both time generators into the square of the point ideal. -/
theorem quadricPencilPairOrderTwo (N L f g : A) (u v : ℂ) (apart : u ≠ v)
    (rootF : f^2 ∣ N-C u*L) (rootG : g^2 ∣ N-C v*L) (x : P)
    (zf : eval x f = 0) (zg : eval x g = 0) :
    (2:ℕ∞) ≤ N.orderAt x ∧ (2:ℕ∞) ≤ L.orderAt x := by
  let m := idealOfVars (Fin 2) ℂ
  have rootMem (p : A) (t : ℂ) (zero : eval x p = 0) (sq : p^2 ∣ N-C t*L) :
      taylor x N-C t*taylor x L ∈ m^2 := by
    have mem : taylor x p ∈ m := (quadricTaylorMemIdealOfVars p x).mpr zero
    obtain ⟨q,eq⟩ := sq
    have val : taylor x (N-C t*L) ∈ m^2 := by
      rw [eq,map_mul,map_pow]
      exact (m^2).mul_mem_right _ (Ideal.pow_mem_pow mem 2)
    simpa only [map_sub,map_mul,taylor_C] using val
  obtain ⟨hn,hl⟩ := quadricPencilGeneratorsInIdeal (m^2) (taylor x N) (taylor x L) u v apart
    (rootMem f u zf rootF) (rootMem g v zg rootG)
  have compare (p : A) (hp : taylor x p ∈ m^2) : (2:ℕ∞) ≤ p.orderAt x := by
    apply le_orderAt_iff.mpr
    intro d hd
    exact (mem_pow_idealOfVars_iff' 2 (taylor x p)).mp hp d (by exact_mod_cast hd)
  exact ⟨compare N hn,compare L hl⟩

private theorem taylorComponentMul (f g : A) (x : P) (a b : ℕ)
    (hf : (a:ℕ∞) ≤ f.orderAt x) (hg : (b:ℕ∞) ≤ g.orderAt x) :
    homogeneousComponent (a+b) (taylor x (f*g)) =
      homogeneousComponent a (taylor x f)*homogeneousComponent b (taylor x g) := by
  rw [map_mul]
  apply MvPolynomial.coe_injective
  have left : (a:ℕ∞) ≤ (taylor x f : S).order := by rw [← orderAt_def]; exact hf
  have right : (b:ℕ∞) ≤ (taylor x g : S).order := by rw [← orderAt_def]; exact hg
  simpa only [MvPolynomial.coe_mul,coe_homogeneousComponent] using
    MvPowerSeries.homogeneousComponent_mul_of_le_order left right

private theorem taylorRootQuadratic (a b : A) (x : P) (zero : eval x a = 0) :
    homogeneousComponent 2 (taylor x (a^2*b)) =
      C (eval x b) * (homogeneousComponent 1 (taylor x a))^2 := by
  have order : (1:ℕ∞) ≤ a.orderAt x := Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr zero)
  have twice : (2:ℕ∞) ≤ (a^2).orderAt x := by
    rw [pow_two,orderAt_mul,show (2:ℕ∞)=1+1 from by norm_num]
    exact add_le_add order order
  have pair := taylorComponentMul a a x 1 1 order order
  change homogeneousComponent 2 (taylor x (a*a)) =
    homogeneousComponent 1 (taylor x a)*homogeneousComponent 1 (taylor x a) at pair
  rw [← pow_two,← pow_two] at pair
  have low : homogeneousComponent 0 (taylor x b) = C (eval x b) := by
    rw [homogeneousComponent_zero,← constantCoeff_eq,constantCoeff_taylor]
  rw [taylorComponentMul _ b x 2 0 twice (show (0:ℕ∞) ≤ b.orderAt x from zero_le),
    pair,low,mul_comm]

set_option maxHeartbeats 1000000 in
private theorem independentSquareCoefficients (u v d : Fin 3 → ℂ)
    (different : ∀ i j, i ≠ j → u i*v j-v i*u j ≠ 0)
    (eq : ∑ i, C (d i)*(C (u i)*X 0+C (v i)*X 1)^2 = (0:A)) :
    ∀ i, d i = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of (fun k i => if k=0 then (u i)^2 else if k=1 then 2*u i*v i else (v i)^2)
  have det : M.det = 2*(u 0*v 1-v 0*u 1)*(u 0*v 2-v 0*u 2)*(u 1*v 2-v 1*u 2) := by
    rw [Matrix.det_fin_three]
    norm_num [M]
    ring
  have nz : M.det ≠ 0 := by
    rw [det]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (different 0 1 (by decide)))
      (different 0 2 (by decide))) (different 1 2 (by decide))
  have val (x y : ℂ) : ∑ i, d i*(u i*x+v i*y)^2 = 0 := by
    have hv := congrArg (eval (![x,y] : P)) eq
    simpa only [map_sum,map_mul,map_pow,map_add,eval_C,eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one,map_zero] using hv
  have uu : ∑ i, (u i)^2*d i = 0 := by
    simpa only [mul_one,mul_zero,add_zero,mul_comm] using val 1 0
  have vv : ∑ i, (v i)^2*d i = 0 := by
    simpa only [mul_one,mul_zero,zero_add,mul_comm] using val 0 1
  have uv : ∑ i, 2*u i*v i*d i = 0 := by
    have both := val 1 1
    simp only [Fin.sum_univ_three,mul_one] at both uu vv ⊢
    linear_combination both - uu - vv
  have eq₀ : M.mulVec d = M.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext k
    rcases (show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) k with rfl | rfl | rfl
    · simpa [M,Matrix.mulVec,dotProduct] using uu
    · simpa [M,Matrix.mulVec,dotProduct] using uv
    · simpa [M,Matrix.mulVec,dotProduct,show (2:Fin 3)≠1 by decide] using vv
  exact fun i => congrFun (Matrix.mulVec_injective_of_det_ne_zero nz eq₀) i

private theorem orderThreeOfQuadraticZero (p : A) (x : P) (two : (2:ℕ∞) ≤ p.orderAt x)
    (zero : homogeneousComponent 2 (taylor x p) = 0) : (3:ℕ∞) ≤ p.orderAt x := by
  apply le_orderAt_iff.mpr
  intro d hd
  by_cases low : (d.degree:ℕ∞) < 2
  · exact le_orderAt_iff.mp two d low
  · have h₂ : 2 ≤ d.degree := by exact_mod_cast (le_of_not_gt low)
    have h₃ : d.degree < 3 := by exact_mod_cast hd
    have d₂ : d.degree = 2 := by omega
    have out := congrArg (fun f : A => f.coeff d) zero
    change (homogeneousComponent 2 (taylor x p)).coeff d = (0:A).coeff d at out
    rw [coeff_homogeneousComponent,ite_eq_left d₂] at out
    exact out.trans (by simp)

set_option maxHeartbeats 1550000 in
/-- At a triple coordinate zero with pairwise independent tangents,
both primitive pencil generators vanish to order at least three. -/
theorem quadricPencilTripleOrderThree (θ : Fin 3 → ℂ) (distinct : Function.Injective θ)
    (a : Fin 3 → A) (N L : A) (square : ∀ i, (a i)^2 ∣ N-C (θ i)*L) (x : P)
    (zero : ∀ i, eval x (a i) = 0)
    (different : ∀ i j, i ≠ j →
      eval x (pderiv 0 (a i))*eval x (pderiv 1 (a j)) -
      eval x (pderiv 1 (a i))*eval x (pderiv 0 (a j)) ≠ 0) :
    (3:ℕ∞) ≤ N.orderAt x ∧ (3:ℕ∞) ≤ L.orderAt x := by
  let u (i : Fin 3) := eval x (pderiv 0 (a i))
  let v (i : Fin 3) := eval x (pderiv 1 (a i))
  let f (i : Fin 3) := N-C (θ i)*L
  choose b roots using square
  have quadratic (i : Fin 3) : homogeneousComponent 2 (taylor x (f i)) =
      C (eval x (b i))*(C (u i)*X 0+C (v i)*X 1)^2 := by
    rw [show f i = (a i)^2*b i from roots i,taylorRootQuadratic _ _ x (zero i),
      homogeneousComponent_one_taylor,Fin.sum_univ_two]
    simp only [smul_eq_C_mul,u,v]
  let δ (i : Fin 3) : ℂ := if i=0 then θ 1-θ 2 else if i=1 then θ 2-θ 0 else θ 0-θ 1
  have live (i : Fin 3) : δ i ≠ 0 := by
    rcases (show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) i with rfl | rfl | rfl
    · exact sub_ne_zero.mpr (distinct.ne (by decide))
    · exact sub_ne_zero.mpr (distinct.ne (by decide))
    · exact sub_ne_zero.mpr (distinct.ne (by decide))
  have relation : ∑ i, C (δ i)*f i = 0 := by
    simp [Fin.sum_univ_three,δ,f,show (2:Fin 3)≠1 by decide,map_sub]
    ring
  have squares : ∑ i, C (δ i*eval x (b i))*(C (u i)*X 0+C (v i)*X 1)^2 = (0:A) := by
    have h := congrArg (fun G : A => homogeneousComponent 2 (taylor x G)) relation
    simp only [map_sum,map_mul,taylor_C,homogeneousComponent_C_mul,quadratic,map_zero] at h
    simpa only [map_mul,mul_assoc] using h
  have off (i : Fin 3) : eval x (b i) = 0 :=
    (mul_eq_zero.mp (independentSquareCoefficients u v (fun j => δ j*eval x (b j))
      different squares i)).resolve_left (live i)
  have component (i : Fin 3) : homogeneousComponent 2 (taylor x (f i)) = 0 := by
    rw [quadratic,off,map_zero,zero_mul]
  let H := homogeneousComponent 2 (taylor x N)
  let J := homogeneousComponent 2 (taylor x L)
  have rel (i : Fin 3) : H-C (θ i)*J ∈ (⊥ : Ideal A) := by
    rw [Ideal.mem_bot]
    have h := component i
    change homogeneousComponent 2 (taylor x (N-C (θ i)*L))=0 at h
    rwa [map_sub,map_mul,taylor_C,map_sub,homogeneousComponent_C_mul] at h
  obtain ⟨hz,jz⟩ := quadricPencilGeneratorsInIdeal (⊥ : Ideal A) H J (θ 0) (θ 1)
    (distinct.ne (by decide)) (rel 0) (rel 1)
  obtain ⟨hn,hl⟩ := quadricPencilPairOrderTwo N L (a 0) (a 1) (θ 0) (θ 1)
    (distinct.ne (by decide)) ⟨b 0,roots 0⟩ ⟨b 1,roots 1⟩ x (zero 0) (zero 1)
  exact ⟨orderThreeOfQuadraticZero N x hn (Ideal.mem_bot.mp hz),
    orderThreeOfQuadraticZero L x hl (Ideal.mem_bot.mp jz)⟩

end
end SquareFreeQuintic
