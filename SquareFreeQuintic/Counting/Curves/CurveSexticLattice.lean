/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Curves.CurvePairs
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Analysis.Polynomial.Basic

/-! Counting integral values of a fixed rational sextic on rational inputs. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
open scoped nonZeroDivisors
noncomputable section

/-- A common integer clears every rational input at which a fixed
nonconstant rational polynomial takes an integer value. -/
theorem curveRationalInputDenominator (p : ℚ[X]) (pos : 0<p.natDegree) :
    ∃ d : ℤ,d≠0 ∧ ∀ (n : ℕ) (t : ℚ), p.eval t=n → ∃ s : ℤ,(s:ℚ)=d*t := by
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  obtain ⟨b,nb,rep⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  change P.map (algebraMap ℤ ℚ)=b • p at rep
  have eqn : P.natDegree=p.natDegree := by
    have h := congrArg natDegree rep
    rwa [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),←Int.cast_smul_eq_zsmul ℚ,natDegree_smul _ (by exact_mod_cast nonZeroDivisors.ne_zero nb)] at h
  have nd : P.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at eqn; omega)
  refine ⟨P.leadingCoeff,nd,?_⟩
  intro n t ht
  have atRoot : aeval t (P-C (b*(n:ℤ)))=0 := by
    have h := congrArg (eval t) rep
    simp only [eval_map_algebraMap,zsmul_eq_mul] at h
    rw [map_sub,aeval_C,h,eval_mul,ht]
    simp
  have div := den_dvd_of_is_root atRoot
  have smaller : (C (b*(n:ℤ)) : ℤ[X]).degree<P.degree :=
    lt_of_le_of_lt degree_C_le (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp nd)]; exact_mod_cast eqn ▸ pos)
  rw [leadingCoeff_sub_of_degree_lt smaller] at div
  obtain ⟨r,hr⟩ := div
  refine ⟨(IsFractionRing.num ℤ t)*r,?_⟩
  rw [hr,Int.cast_mul,Int.cast_mul]
  have id := IsFractionRing.mk'_num_den' ℤ t
  have nz : (((IsFractionRing.den ℤ t:ℤ):ℚ))≠0 := by exact_mod_cast nonZeroDivisors.ne_zero (IsFractionRing.den ℤ t).property
  change ((IsFractionRing.num ℤ t:ℤ):ℚ)/(((IsFractionRing.den ℤ t:ℤ):ℚ))=t at id
  have hnum := (div_eq_iff nz).mp id
  linear_combination (r:ℚ)*hnum

/-- Coercivity with its actual sixth-root exponent, uniform on the rational
inputs of this polynomial. -/
theorem curveSexticInputHeight (p : ℚ[X]) (degree : p.natDegree=6) (A : ℝ) (pos : 0≤A) :
    ∃ B : ℝ,0<B ∧ ∀ X : ℝ,1≤X → ∀ n : ℕ,(n:ℝ)≤2*A*X → ∀ t : ℚ,p.eval t=n →
      |(t:ℝ)|≤B*X^(1/6:ℝ) := by
  let P := p.map (algebraMap ℚ ℝ)
  have deg : P.natDegree=6 := (natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _).trans degree
  have comp : (Polynomial.X^6 : ℝ[X]).degree≤P.degree := by
    rw [degree_X_pow,degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0<P.natDegree)),deg]
  obtain ⟨C,cp,h⟩ := (isBigO_cobounded_of_degree_le comp).exists_pos
  obtain ⟨b,_,large⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp h.bound
  let B := max (max 1 b) ((2*A*C)^(1/6:ℝ))
  have live : 1≤B := (le_max_left 1 b).trans (le_max_left ..)
  refine ⟨B,zero_lt_one.trans_le live,?_⟩
  intro X one n bound t eqn
  have pX := Real.one_le_rpow one (by norm_num : 0≤(1/6:ℝ))
  by_cases small : |(t:ℝ)|<b
  · exact small.le.trans (((le_max_right 1 b).trans (le_max_left ..)).trans (le_mul_of_one_le_right (zero_le_one.trans live) pX))
  have val : P.eval (t:ℝ)=(n:ℝ) := by
    have ev := Polynomial.eval_map_apply (p := p) (algebraMap ℚ ℝ) t
    simpa [P,eqn] using ev
  have big := large (x := (t:ℝ)) (show b≤‖(t:ℝ)‖ from le_of_not_gt small)
  simp only [eval_pow,eval_X,val,Real.norm_eq_abs,abs_pow,abs_of_nonneg (show (0:ℝ)≤n by positivity)] at big
  have bound6 : |(t:ℝ)|^6≤(2*A*C)*X := big.trans (by nlinarith [mul_le_mul_of_nonneg_left bound cp.le])
  have v := Real.rpow_le_rpow (by positivity) bound6 (by norm_num : 0≤(1/6:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _),show ((6:ℕ):ℝ)*(1/6)=1 by norm_num,Real.rpow_one,Real.mul_rpow (by positivity) (zero_le_one.trans one)] at v
  exact v.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans pX))

/-- The natural input values obtained from one fixed rational sextic in the
original height interval. -/
def curveSexticValues (p : ℚ[X]) (A X : ℝ) : Set ℕ :=
  {n | (n:ℝ)≤2*A*X ∧ ∃ t : ℚ,p.eval t=n}

/-- Counting the common denominator lattice gives the sixth-root bound with
a single constant for all scales. -/
theorem curveSexticValueCount (p : ℚ[X]) (degree : p.natDegree=6) (A : ℝ) (pos : 0≤A) :
    ∃ B : ℝ,0<B ∧ ∀ X : ℝ,1≤X → ((curveSexticValues p A X).ncard:ℝ)≤B*X^(1/6:ℝ) := by
  classical
  obtain ⟨d,nd,den⟩ := curveRationalInputDenominator p (by omega)
  obtain ⟨H,hH,height⟩ := curveSexticInputHeight p degree A pos
  let B := 2* |(d:ℝ)| *H+3
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro X one
  let W := X^(1/6:ℝ)
  have oneW : 1≤W := Real.one_le_rpow one (by norm_num)
  let V := |(d:ℝ)| *H*W
  have nonneg : 0≤V := by dsimp [V]; positivity
  let R := ⌈V⌉₊
  let I := Finset.Icc (-(R:ℤ)) (R:ℤ)
  let image := I.image (fun s : ℤ => p.eval ((s:ℚ)/d))
  have maps : Set.MapsTo (Nat.cast : ℕ → ℚ) (curveSexticValues p A X) (image:Set ℚ) := by
    rintro n ⟨hn,t,eqn⟩
    obtain ⟨s,hs⟩ := den n t eqn
    have hs' : (s:ℝ)=(d:ℝ)*(t:ℝ) := by exact_mod_cast hs
    have bound : |(s:ℝ)|≤R := calc
      _ = |(d:ℝ)| * |(t:ℝ)| := by rw [hs',abs_mul]
      _ ≤ V := by simpa only [V,mul_assoc] using mul_le_mul_of_nonneg_left (height X one n hn t eqn) (abs_nonneg (d:ℝ))
      _ ≤ (R:ℝ) := Nat.le_ceil _
    have mem : s∈I := by
      apply Finset.mem_Icc.mpr
      exact_mod_cast abs_le.mp bound
    apply Finset.mem_image.mpr
    refine ⟨s,mem,?_⟩
    rw [hs,mul_div_cancel_left₀ _ (by exact_mod_cast nd),eqn]
  have le := Set.ncard_le_ncard_of_injOn (Nat.cast : ℕ → ℚ) maps Nat.cast_injective.injOn image.finite_toSet
  rw [Set.ncard_coe_finset] at le
  have card : I.card=2*R+1 := by simp [I,Int.card_Icc]; omega
  have count : (curveSexticValues p A X).ncard≤2*R+1 :=
    (le.trans (Finset.card_image_le)).trans_eq card
  have cast : ((curveSexticValues p A X).ncard:ℝ)≤2*(R:ℝ)+1 := by exact_mod_cast count
  have ceil : (R:ℝ)≤V+1 := (Nat.ceil_lt_add_one nonneg).le
  change _≤B*W
  dsimp only [V] at ceil
  dsimp only [B]
  linarith

end
end SquareFreeQuintic
