/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexValuation
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalLayers
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalLayers
import all SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-! Independent homogeneous columns detected by valuations at omitted vertices. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule IsLocalRing
noncomputable section

private theorem complexConstantOfAlgebraic {E : Type*} [Field E] [Algebra ℂ E] {x : E}
    (hx : IsAlgebraic ℂ x) : ∃ c : ℂ, x = algebraMap ℂ E c := by
  have monic := minpoly.monic hx.isIntegral
  have degree := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hx.isIntegral)
  have ev := minpoly.aeval ℂ x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one degree,monic,Polynomial.C_1,one_mul,map_add,
    Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg,←map_neg] at ev
  exact ⟨_,ev⟩

private theorem regularPowerLayers {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra ℂ R]
    (u θ : R) (nonzero : u ≠ 0) (small : u ∈ maximalIdeal R)
    (tr : Transcendental ℂ (residue R θ)) (m n : ℕ) (c : Fin m → Fin n → ℂ)
    (divides : u^m ∣ ∑ i : Fin m,u^i.val * ∑ j : Fin n,c i j • θ^j.val) :
    ∀ i j,c i j = 0 := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    let row (i : Fin (m+1)) := ∑ j : Fin n,c i j • θ^j.val
    let tail := ∑ i : Fin m,u^i.val * row i.succ
    obtain ⟨y,hy⟩ := divides
    change (∑ i : Fin (m+1),u^i.val * row i) = u^(m+1)*y at hy
    have split : (∑ i : Fin (m+1),u^i.val * row i) = row 0+u*tail := by
      rw [Fin.sum_univ_succ]
      simp only [tail,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,Finset.mul_sum]
    rw [split] at hy
    let f : R →ₐ[ℂ] ResidueField R := IsScalarTower.toAlgHom ℂ R (ResidueField R)
    have fu : f u = 0 := (residue_eq_zero_iff u).mpr small
    have fv : f θ = residue R θ := rfl
    have hres := congrArg f hy
    rw [map_add,map_mul,fu,zero_mul,add_zero,map_mul,map_pow,fu,zero_pow m.succ_ne_zero,zero_mul] at hres
    have first : ∀ j,c 0 j = 0 := (Fintype.linearIndependent_iff.mp (powers_independent tr n)) _
      (by simpa only [row,map_sum,map_smul,map_pow,fv] using hres)
    have rowZero : row 0 = 0 := Finset.sum_eq_zero fun j _ => by rw [first j,zero_smul]
    rw [rowZero,zero_add,pow_succ',mul_assoc] at hy
    have rest : u^m ∣ ∑ i : Fin m,u^i.val * ∑ j : Fin n,c i.succ j • θ^j.val :=
      ⟨y,mul_left_cancel₀ nonzero hy⟩
    exact fun i => Fin.cases first (ih (fun i => c i.succ) rest) i

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- Sections whose quotient by a given scale belongs to a valuation ring. -/
private def valuationScaledModule (V : ValuationSubring K) (constant : ∀ c : ℂ,algebraMap ℂ K c ∈ V)
    (d : K) : Submodule ℂ K where
  carrier := {x | x/d ∈ V}
  zero_mem' := by change (0 : K) / d ∈ V; rw [zero_div]; exact V.zero_mem
  add_mem' := by
    intro a b ha hb
    change (a+b)/d ∈ V
    rw [add_div]
    exact V.add_mem _ _ ha hb
  smul_mem' := by
    intro c x hx
    change (c • x) / d ∈ V
    rw [Algebra.smul_def,mul_div_assoc]
    exact V.mul_mem _ _ (constant c) hx

private theorem valuationScaledMul (V : ValuationSubring K) (constant : ∀ c : ℂ,algebraMap ℂ K c ∈ V)
    (r s : K) :
    valuationScaledModule V constant r * valuationScaledModule V constant s ≤
      valuationScaledModule V constant (r*s) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  change (x*y)/(r*s) ∈ V
  rw [←div_mul_div_comm]
  exact V.mul_mem _ _ hx hy

set_option maxHeartbeats 600000 in
private theorem valuationScaledPow (V : ValuationSubring K) (constant : ∀ c : ℂ,algebraMap ℂ K c ∈ V)
    (r : K) (m : ℕ) :
    (valuationScaledModule V constant r)^m ≤ valuationScaledModule V constant (r^m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact Submodule.one_le.mpr (show (1:K)/1 ∈ V by rw [div_one]; exact V.one_mem)
  | succ m ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ valuationScaledModule V constant (r^m) * valuationScaledModule V constant r :=
        mul_le_mul' ih le_rfl
      _ ≤ _ := valuationScaledMul V constant (r^m) r

private theorem valuationLayerCoefficients (V : ValuationSubring K)
    (constant : ∀ c : ℂ,algebraMap ℂ K c ∈ V) (u θ : V)
    (live : (u:K) ≠ 0) (small : (u:K) ∈ V.nonunits)
    (varying : ∀ c : ℂ,(θ:K)-algebraMap ℂ K c ∉ V.nonunits)
    (d : K) (nonzero : d ≠ 0) (m n : ℕ) (c : Fin m → Fin n → ℂ)
    (rel : (∑ i : Fin m,∑ j : Fin n,c i j • (d*((u:K)^i.val*(θ:K)^j.val))) ∈
      valuationScaledModule V constant (d*(u:K)^m)) :
    ∀ i j,c i j = 0 := by
  let e := (algebraMap ℂ K).codRestrict V constant
  let _ : Algebra ℂ V := e.toAlgebra
  let _ : IsScalarTower ℂ V K := IsScalarTower.of_algebraMap_eq' rfl
  let f : V →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ V K
  have tr : Transcendental ℂ (residue V θ) := by
    intro alg
    obtain ⟨z,hz⟩ := complexConstantOfAlgebraic alg
    have zero : residue V (θ - e z) = 0 := by
      rw [map_sub,sub_eq_zero,hz]
      rfl
    exact varying z (V.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp zero))
  let g := ∑ i : Fin m,u^i.val * ∑ j : Fin n,c i j • θ^j.val
  have rewriteSum : (∑ i : Fin m,∑ j : Fin n,c i j • (d*((u:K)^i.val*(θ:K)^j.val))) = d*f g := by
    have coe (x : V) : f x = (x:K) := rfl
    simp only [g,map_sum,map_mul,map_pow,map_smul]
    simp only [coe,Finset.mul_sum,Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h : f g / (u:K)^m ∈ V := by
    change _ / (d*(u:K)^m) ∈ V at rel
    rw [rewriteSum,mul_div_mul_left _ _ nonzero] at rel
    exact rel
  refine regularPowerLayers u θ (fun hz => live (congrArg Subtype.val hz)) (V.coe_mem_nonunits_iff.mp small)
    tr m n c ⟨⟨_,h⟩,?_⟩
  apply (show Function.Injective f from Subtype.val_injective)
  change f g = (u:K)^m*(f g/(u:K)^m)
  exact (mul_div_cancel₀ _ (pow_ne_zero m live)).symm

private theorem twoBlockPowerMem (A B : Submodule ℂ K) {x y s t : K}
    (hx : x ∈ A) (hy : y ∈ A) (hs : s ∈ B) (ht : t ∈ B)
    (m n k l : ℕ) (hk : k ≤ m) (hl : l ≤ n) :
    (x^(m-k)*y^k)*(s^(n-l)*t^l) ∈ A^m*B^n := by
  have left := Submodule.mul_mem_mul (A.pow_mem_pow hx (m-k)) (A.pow_mem_pow hy k)
  have right := Submodule.mul_mem_mul (B.pow_mem_pow hs (n-l)) (B.pow_mem_pow ht l)
  rw [←pow_add,Nat.sub_add_cancel hk] at left
  rw [←pow_add,Nat.sub_add_cancel hl] at right
  exact Submodule.mul_mem_mul left right

omit [Algebra ℂ K] in
private theorem compensatedPower (x y : K) (hx : x ≠ 0) (m k : ℕ) (hk : k ≤ m) :
    x^(m-k)*y^k = x^m*(y/x)^k := by
  conv_lhs => rw [←mul_div_cancel₀ y hx]
  rw [mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hk]

variable {L : Type} [Field L] [Algebra ℂ L]

set_option maxHeartbeats 1000000 in
/-- Each omitted vertex with varying right residue contributes `m` independent
left powers, with `n+1` columns per power in bidegree `(m,n)`. -/
theorem quarticVertexHilbertAugmentation (a b : Fin 5 → L) (liveA : ∀ i,a i≠0) (liveB : ∀ i,b i≠0)
    (S : Finset (Fin 5)) {ι : Type*} [Fintype ι] (p : ι ↪ Fin 5) (omitted : ∀ u,p u∉S)
    (t : ι → Fin 5) (kept : ∀ u,t u∈S) (Q : ∀ u,VertexRightValuation a b (p u))
    (minimum : ∀ u i,i≠p u → a i/a (t u)∈(Q u).ring) (m n : ℕ) :
    biHilbert (cubicRetainedLeft a S) b m n+Fintype.card ι*(m*(n+1)) ≤ biHilbert a b m n := by
  classical
  let A := span ℂ (Set.range a)
  let B := span ℂ (Set.range b)
  let Y := A^m*B^n
  let R := span ℂ (Set.range (cubicRetainedLeft a S))
  let W := R^m*B^n
  have leftLe : R^m ≤ A^m := pow_le_pow_left' (retainedSpanLe a S) m
  have WY : W≤Y := mul_le_mul' leftLe (le_rfl : B^n ≤ B^n)
  let _ : Module.Finite ℂ Y := Module.Finite.of_fg
    (((Submodule.fg_span (Set.finite_range a)).pow m).mul ((Submodule.fg_span (Set.finite_range b)).pow n))
  let C (u : ι) (d : L) := valuationScaledModule (Q u).ring (Q u).constants d
  let cutoff (u : ι) := a (t u)^m*b (Q u).rightPivot^n
  have incLeft (u : ι) (i : Fin 5) (hi : i≠p u) : a i∈C u (a (t u)) := minimum u i hi
  have incRight (u : ι) (i : Fin 5) : b i∈C u (b (Q u).rightPivot) := (Q u).rightIntegral i
  have leftSpan (u : ι) : span ℂ (Set.range (cubicRetainedLeft a S)) ≤ C u (a (t u)) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i∈S
    · simp only [cubicRetainedLeft,hi,ite_true]
      exact incLeft u i (fun e => omitted u (e ▸ hi))
    · simp only [cubicRetainedLeft,hi,ite_false]
      exact (C u _).zero_mem
  have rightSpan (u : ι) : B≤C u (b (Q u).rightPivot) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact incRight u i
  have scalePowers (u : ι) : (C u (a (t u)))^m*(C u (b (Q u).rightPivot))^n ≤ C u (cutoff u) :=
    (mul_le_mul' (valuationScaledPow _ _ _ _) (valuationScaledPow _ _ _ _)).trans (valuationScaledMul _ _ _ _)
  have inside (u : ι) : W ≤ C u (cutoff u) :=
    (mul_le_mul' (pow_le_pow_left' (leftSpan u) m) (pow_le_pow_left' (rightSpan u) n)).trans (scalePowers u)
  let J := ι × Fin m × Fin (n+1)
  let col (v : J) := (a (p v.1)^(m-v.2.1.val)*a (t v.1)^v.2.1.val)*
    (b (Q v.1).rightPivot^(n-v.2.2.val)*b (Q v.1).rightIndex^v.2.2.val)
  have inY (v : J) : col v∈Y :=
    twoBlockPowerMem A B (subset_span (Set.mem_range_self _)) (subset_span (Set.mem_range_self _))
      (subset_span (Set.mem_range_self _)) (subset_span (Set.mem_range_self _))
      m n _ _ v.2.1.isLt.le (Nat.le_of_lt_succ v.2.2.isLt)
  have other (u : ι) (v : J) (hu : v.1≠u) : col v∈C u (cutoff u) :=
    scalePowers u (twoBlockPowerMem _ _ (incLeft u _ (p.injective.ne hu))
      (incLeft u _ (fun e => omitted u (e ▸ kept v.1))) (incRight u _) (incRight u _)
      m n _ _ v.2.1.isLt.le (Nat.le_of_lt_succ v.2.2.isLt))
  let f := W.mkQ.comp Y.subtype
  let cols (v : J) : f.range := ⟨W.mkQ (col v),⟨⟨col v,inY v⟩,rfl⟩⟩
  have independence : LinearIndependent ℂ cols := by
    apply LinearIndependent.of_comp f.range.subtype
    apply Fintype.linearIndependent_iff.mpr
    intro c eq v
    have rel : (∑ w : J,c w • col w)∈W := by
      apply (Submodule.Quotient.mk_eq_zero W).mp
      change W.mkQ (∑ w : J,c w • col w)=0
      change (∑ w : J,c w • W.mkQ (col w))=0 at eq
      simpa only [map_sum,map_smul] using eq
    let u := v.1
    let M := C u (cutoff u)
    have whole : (∑ w : J,c w • col w)∈M := inside u rel
    have cross : (∑ w ∈ univ.erase u,∑ j : Fin m × Fin (n+1),c (w,j.1,j.2) • col (w,j.1,j.2))∈M := by
      apply M.sum_mem
      intro w hw
      exact M.sum_mem fun j _ => M.smul_mem _ (other u (w,j.1,j.2) (mem_erase.mp hw).1)
    rw [Fintype.sum_prod_type,←Finset.add_sum_erase _ _ (mem_univ u)] at whole
    have own := M.sub_mem whole cross
    rw [add_sub_cancel_right,Fintype.sum_prod_type] at own
    let V := (Q u).ring
    have small : a (t u)/a (p u)∈V.nonunits :=
      (Q u).leftVanishing _ (fun e => omitted u (e ▸ kept u))
    let x : V := ⟨_,V.nonunits_subset small⟩
    let y : V := ⟨_,(Q u).rightIntegral (Q u).rightIndex⟩
    let d := a (p u)^m*b (Q u).rightPivot^n
    have atVertex (i : Fin m) (j : Fin (n+1)) :
        col (u,i,j)=d*((x:L)^i.val*(y:L)^j.val) := by
      change (a (p u)^(m-i.val)*a (t u)^i.val)*(b (Q u).rightPivot^(n-j.val)*b (Q u).rightIndex^j.val)=_
      rw [compensatedPower _ _ (liveA _) m _ i.isLt.le,
        compensatedPower _ _ (liveB _) n _ (Nat.le_of_lt_succ j.isLt)]
      dsimp only [d,x,y]
      ring
    have scaleEq : cutoff u=d*(x:L)^m := by
      change a (t u)^m*b (Q u).rightPivot^n=
        (a (p u)^m*b (Q u).rightPivot^n)*(a (t u)/a (p u))^m
      rw [mul_right_comm,←mul_pow,mul_div_cancel₀ _ (liveA _)]
    change (∑ i : Fin m,∑ j : Fin (n+1),c (u,i,j) • col (u,i,j))∈C u (cutoff u) at own
    simp only [atVertex,scaleEq] at own
    exact valuationLayerCoefficients V (Q u).constants x y (div_ne_zero (liveA _) (liveA _))
      small (Q u).rightNonconstant d (mul_ne_zero (pow_ne_zero _ (liveA _)) (pow_ne_zero _ (liveB _)))
      m (n+1) (fun i j => c (u,i,j)) own v.2.1 v.2.2
  have dim := f.finrank_range_add_finrank_ker
  have ker : f.ker=W.comap Y.subtype := by
    ext x
    exact Submodule.Quotient.mk_eq_zero W
  rw [ker,(Submodule.comapSubtypeEquivOfLe WY).finrank_eq] at dim
  have count := independence.fintype_card_le_finrank
  simp only [J,Fintype.card_prod,Fintype.card_fin] at count
  rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers]
  change Module.finrank ℂ W+_≤Module.finrank ℂ Y
  omega

end
end SquareFreeQuintic
