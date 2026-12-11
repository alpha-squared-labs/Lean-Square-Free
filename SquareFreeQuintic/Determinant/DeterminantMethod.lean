/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ResidueRelations
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped BigOperators
noncomputable section

open Finset in
/-- The grid boxes with a nonzero short-vector witness number at most `(2*T+1)^5`. -/
theorem shortLatticeBoxes (M T : ℕ) (hp : M.Prime) (hT : T < M) :
    let boxes := {c : Fin 4 → ZMod M | ∃ v : Fin 5 → ℤ, v ≠ 0 ∧
      (∀ i, (v i).natAbs ≤ T) ∧ ∀ i, (v i.succ : ZMod M) = -c i * (v 0 : ZMod M)}
    boxes.ncard ≤ (2*T+1)^5 := by
  let : Fact M.Prime := ⟨hp⟩
  let I := Icc (-(T : ℤ)) (T : ℤ)
  let decode (v : Fin 5 → I) (i : Fin 4) : ZMod M := -((v i.succ).val : ZMod M)/((v 0).val : ZMod M)
  have hcard : Fintype.card (Fin 5 → I) = (2*T+1)^5 := by
    simp [I, Int.card_Icc]; omega
  have range_card : (Set.range decode).ncard ≤ (2*T+1)^5 := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (f := decode) Set.finite_univ).trans_eq ((Set.ncard_univ _).trans (Nat.card_eq_fintype_card.trans hcard))
  apply le_trans _ range_card
  refine Set.ncard_le_ncard ?_ (Set.finite_range decode)
  rintro c ⟨v,hv,hbound,hcong⟩
  have hsmall (i : Fin 5) (h : (v i : ZMod M) = 0) : v i = 0 := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hnat : M ∣ (v i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    by_contra hne
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hne) ((hbound i).trans_lt hT)) hnat
  have h0 : (v 0 : ZMod M) ≠ 0 := by
    intro h
    apply hv; funext i
    refine Fin.cases (hsmall 0 h) (fun k => hsmall k.succ ?_) i
    rw [hcong, h, mul_zero]
  let w (i : Fin 5) : I := ⟨v i, mem_Icc.mpr (abs_le.mp (by
    rw [← Int.natCast_natAbs]; exact_mod_cast hbound i))⟩
  refine ⟨w, ?_⟩
  funext i
  change -((v i.succ : ℤ) : ZMod M) / (v 0 : ZMod M) = c i
  rw [div_eq_iff h0, hcong]; ring

open OAI.QuarticPowerFree in
/-- The deletion argument underlying the adaptive prime pools. At each size k, sum
over all uniformly sampled k-subsets and uniformly chosen deleted elements. A
monotone integer code bounded by B changes with probability at most B/T on average. -/
theorem adaptiveDeletion {α : Type*} [DecidableEq α] (pool : Finset α) (code : Finset α → ℕ)
    (B k₀ T : ℕ) (hT : 0 < T) (hk : k₀+T ≤ pool.card)
    (hb : ∀ s ⊆ pool, code s ≤ B) (hmono : Antitone code) :
    (∑ j ∈ Finset.range T,
      let k := k₀+j+1
      let subsets := pool.powersetCard k
      (∑ s ∈ subsets, ((s.filter fun a => code (s.erase a) ≠ code s).card : ℝ)) /
        (subsets.card * (k : ℝ))) ≤ B := by
  classical
  let mean (j : ℕ) := subsetMean pool (k₀+j) (fun s => (code s : ℝ))
  have step (j : ℕ) (hj : j ∈ Finset.range T) :
      let k := k₀+j+1
      let sets := pool.powersetCard k
      (∑ s ∈ sets, ((s.filter fun a => code (s.erase a) ≠ code s).card : ℝ)) /
        (sets.card * (k : ℝ)) ≤ mean j - mean (j+1) := by
    dsimp only
    have ht : k₀+j < pool.card := by have := Finset.mem_range.mp hj; omega
    calc
      _ ≤ (∑ s ∈ pool.powersetCard (k₀+j+1), ∑ a ∈ s,
            ((code (s.erase a) : ℝ) - code s)) /
            (((k₀+j+1 : ℕ) : ℝ) * (pool.powersetCard (k₀+j+1)).card) := by
        rw [mul_comm ((pool.powersetCard _).card : ℝ)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro s _
        rw [← Finset.sum_boole]
        apply Finset.sum_le_sum
        intro a _
        have hle := hmono (s.erase_subset a)
        split_ifs with h
        · have hlt : code s + 1 ≤ code (s.erase a) := by omega
          have hR : (code s : ℝ) + 1 ≤ code (s.erase a) := by exact_mod_cast hlt
          linarith
        · exact sub_nonneg.mpr (Nat.cast_le.mpr hle)
      _ = _ := by
        simp only [Finset.sum_sub_distrib, sub_div]
        rw [subset_deletion_mean pool (k₀+j) ht (fun s => (code s : ℝ)),
          subset_marked_mean pool (k₀+j) (fun s => (code s : ℝ))]
        simp only [mean,Nat.add_assoc]
  have hsum := Finset.sum_le_sum step
  rw [Finset.sum_range_sub'] at hsum
  have hb₀ := (subsetMean_record_bounds pool k₀ (by omega) code B hb).2
  have hlast := (subsetMean_record_bounds pool (k₀+T) hk code B hb).1
  exact hsum.trans ((sub_le_self _ hlast).trans (by simpa [mean] using hb₀))

/-- Sum of the ℓ smallest total degrees of monomials in r positive-dimensional variables,
by counting how many of the first ℓ have degree greater than k. -/
def monomialWeight (r ℓ : ℕ) : ℕ :=
  ∑ k ∈ Finset.range ℓ, (ℓ - (k+r).choose r)

open Finset in
/-- Split the degree sum at the least k for which there are at least ℓ monomials
of degree at most k. The second and third bounds control the incomplete layer. -/
theorem monomialWeightCutoff (r ℓ : ℕ) (hr : 0 < r) :
    ∃ k ≤ ℓ, ℓ ≤ (k+r).choose r ∧ k^r ≤ r.factorial*ℓ ∧
      monomialWeight r ℓ + (k+r).choose (r+1) = k*ℓ ∧
      k*ℓ ≤ (r+1)*((k+r).choose (r+1)) ∧ (r+1)*((k+r).choose (r+1)) ≤ (k+r)*ℓ := by
  have enough : ℓ ≤ (ℓ+r).choose r := by
    rw [← Nat.choose_symm_add]
    have h := Nat.choose_le_choose ℓ (show ℓ+1 ≤ ℓ+r by omega)
    simpa [Nat.add_comm] using (Nat.le_trans (Nat.le_succ ℓ) (by simpa using h : ℓ+1 ≤ (ℓ+r).choose ℓ))
  have existsCut : ∃ j : ℕ, ℓ ≤ (j+r).choose r := ⟨ℓ,enough⟩
  let k := Nat.find existsCut
  have hk : k ≤ ℓ := Nat.find_min' existsCut enough
  have hlo : ℓ ≤ (k+r).choose r := Nat.find_spec existsCut
  have prev (i : ℕ) (hi : i < k) : (i+r).choose r < ℓ := lt_of_not_ge (Nat.find_min existsCut hi)
  have mult : (r+1)*((k+r).choose (r+1)) = k*((k+r).choose r) := by
    have eq := Nat.choose_succ_right_eq (k+r) r
    simpa [Nat.mul_comm, Nat.add_sub_cancel] using eq
  have weight : monomialWeight r ℓ + (k+r).choose (r+1) = k*ℓ := by
    have cut : monomialWeight r ℓ = ∑ i ∈ range k, (ℓ-(i+r).choose r) := by
      apply Finset.sum_subset_zero_on_sdiff (range_mono hk) _ (fun _ _ => rfl) |>.symm
      intro i hi
      obtain ⟨_,hi'⟩ := mem_sdiff.mp hi
      exact Nat.sub_eq_zero_of_le (hlo.trans (Nat.choose_le_choose r (by simp at hi'; omega)))
    have hockey : ∑ i ∈ range k, (i+r).choose r = (k+r).choose (r+1) := by
      cases k with
      | zero => simp
      | succ j => simpa [Nat.succ_add, Nat.succ_eq_add_one] using Nat.sum_range_add_choose j r
    rw [cut, ← hockey, ← Finset.sum_add_distrib]
    simpa using Finset.sum_congr (s₁ := range k) (s₂ := range k) rfl
      (fun i hi => Nat.sub_add_cancel (prev i (mem_range.mp hi)).le)
  refine ⟨k,hk,hlo,?_,weight,mult ▸ Nat.mul_le_mul_left k hlo,?_⟩
  · cases hk' : k with
    | zero => simp [hr.ne']
    | succ j =>
      have hp := prev j (by omega)
      have hpow := Nat.pow_le_choose (α := ℝ) r (j+r)
      rw [show j+r+1-r = j+1 by omega] at hpow
      have hnat : (j+1)^r ≤ (j+r).choose r * r.factorial := by
        exact_mod_cast (div_le_iff₀ (by exact_mod_cast r.factorial_pos)).mp hpow
      exact hnat.trans ((Nat.mul_le_mul_right _ hp.le).trans_eq (Nat.mul_comm ..))
  · rw [mult]
    cases hk' : k with
    | zero => simp
    | succ j =>
      have hprev := prev j (by omega)
      have link := Nat.choose_mul_succ_eq (j+r) r
      rw [show j+r+1-r = j+1 by omega] at link
      calc
        _ = (j+r).choose r * (j+r+1) := by simpa [Nat.succ_add, Nat.mul_comm] using link.symm
        _ ≤ _ := by simpa [Nat.succ_add, Nat.mul_comm] using Nat.mul_le_mul_right (j+r+1) hprev.le

/-- The error is bounded by O_r(ℓ). -/
theorem monomialWeightEstimate (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ ℓ : ℕ, |(monomialWeight r ℓ : ℝ) -
      (r : ℝ)/(r+1) * (r.factorial : ℝ)^(1/(r : ℝ)) * (ℓ : ℝ)^(1+1/(r : ℝ))| ≤ C*ℓ := by
  refine ⟨r+1,?_⟩
  intro ℓ
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h : (0:ℝ) < 1 + 1/(r:ℝ) := by positivity
    simp only [Nat.cast_zero, Real.zero_rpow h.ne', mul_zero, monomialWeight, Finset.range_zero, Finset.sum_empty, sub_zero, abs_zero, le_refl]
  obtain ⟨k,_,hcount,hpow,hw,hl,hu⟩ := monomialWeightCutoff r ℓ hr
  let t : ℝ := ((r.factorial:ℝ)*ℓ)^(1/(r:ℝ))
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast r.factorial_pos
  have hlR : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htpow : t^r = (r.factorial:ℝ)*ℓ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (r.factorial:ℝ)*ℓ)]
    simp [hrR.ne']
  have htk : (k:ℝ) ≤ t := by
    apply (pow_le_pow_iff_left₀ (by positivity) ht hr.ne').mp
    rw [htpow]; exact_mod_cast hpow
  have hkt : t ≤ (k:ℝ) + r := by
    apply (pow_le_pow_iff_left₀ ht (by positivity) hr.ne').mp
    rw [htpow]
    have h := (Nat.cast_le (α := ℝ)).mpr hcount |>.trans (Nat.choose_le_pow_div r (k+r))
    simpa [mul_comm] using (le_div_iff₀ hf).mp h
  have hmain : (r:ℝ)/(r+1)*(r.factorial:ℝ)^(1/(r:ℝ))*(ℓ:ℝ)^(1+1/(r:ℝ)) =
      (r:ℝ)/(r+1)*t*ℓ := by
    rw [Real.rpow_add hlR,Real.rpow_one]
    dsimp only [t]; rw [Real.mul_rpow hf.le hlR.le]; ring
  have hwR : (monomialWeight r ℓ:ℝ) + ((k+r).choose (r+1):ℝ) = k*ℓ := by exact_mod_cast hw
  have hlower : (k:ℝ)*ℓ ≤ (r+1:ℝ)*((k+r).choose (r+1):ℝ) := by exact_mod_cast hl
  have hupper : (r+1:ℝ)*((k+r).choose (r+1):ℝ) ≤ ((k:ℝ)+r)*ℓ := by exact_mod_cast hu
  rw [hmain, abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkt hlR.le) hrR.le,
      congrArg (fun z : ℝ => ((r:ℝ)+1)*z) hwR]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htk hlR.le) hrR.le,
      congrArg (fun z : ℝ => ((r:ℝ)+1)*z) hwR, mul_nonneg (sq_nonneg (r:ℝ)) hlR.le]

/-- A truncated integral local expansion for each column, on one good residue class.
The statement applies in particular to the valuation ring at a prime above q. -/
theorem localDeterminantDivisibility {R : Type*} [CommRing R] (q : R) (r ℓ : ℕ) (_hr : 0 < r)
    (M : Matrix (Fin ℓ) (Fin ℓ) R) (z : Fin ℓ → Fin r → R) (P : Fin ℓ → MvPolynomial (Fin r) R)
    (hz : ∀ i k, q ∣ z i k)
    (hM : ∀ i j, q^(monomialWeight r ℓ) ∣ M i j - MvPolynomial.eval (z i) (P j)) :
    q^(monomialWeight r ℓ) ∣ M.det := by
  classical
  let deg := OAI.QuarticPowerFree.monomialOrder (ι := Fin r)
  have weight (f : Fin ℓ → (Fin r →₀ ℕ)) (hf : Function.Injective f) :
      monomialWeight r ℓ ≤ ∑ i, deg (f i) := by
    calc
      _ ≤ ∑ k ∈ Finset.range ℓ, (Finset.univ.filter fun i => k < deg (f i)).card := by
        apply Finset.sum_le_sum
        intro k _
        have hc : (Finset.univ.filter fun i => deg (f i) ≤ k).card ≤ (k+r).choose r := by
          rw [← Fintype.card_fin r, ← OAI.QuarticPowerFree.card_monomialsUpTo]
          apply Finset.card_le_card_of_injOn f
          · intro i hi
            exact OAI.QuarticPowerFree.mem_monomialsUpTo.mpr (Finset.mem_filter.mp hi).2
          · exact hf.injOn
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun i => k < deg (f i))
        simp only [not_lt,Finset.card_univ,Fintype.card_fin] at htot
        omega
      _ = ∑ i, min (deg (f i)) ℓ :=
        (OAI.QuarticPowerFree.sum_min_eq_sum_card_filter _ _ _).symm
      _ ≤ _ := Finset.sum_le_sum (fun i _ => min_le_left _ _)
  let E : Matrix (Fin ℓ) (Fin ℓ) R := fun i j => MvPolynomial.eval (z i) (P j)
  have hd : q^(monomialWeight r ℓ) ∣ E.det := by
    rw [← Matrix.det_transpose]
    exact OAI.QuarticPowerFree.determinant_dvd_polynomial_eval q _ P z hz weight
  let I := Ideal.span {q^(monomialWeight r ℓ)}
  let φ := Ideal.Quotient.mk I
  have he : φ.mapMatrix M = φ.mapMatrix E := by
    ext i j
    change φ (M i j) = φ (E i j)
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hM i j))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change φ M.det = 0
  rw [RingHom.map_det, he, ← RingHom.map_det]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)

/-- Divisibility by Q^s bounds the absolute norm below by Q to s times the field degree. -/
theorem determinantNormLowerBound {L : Type*} [Field L] [NumberField L]
    (Δ : NumberField.RingOfIntegers L) (Q s : ℕ) (h : Δ ≠ 0)
    (hd : (Q : NumberField.RingOfIntegers L)^s ∣ Δ) :
    Q^(Module.finrank ℚ L * s) ≤ (Algebra.norm ℤ Δ).natAbs := by
  have hdiv := (Algebra.norm ℤ).map_dvd hd
  rw [map_pow, Algebra.norm_natCast, NumberField.RingOfIntegers.rank, ← pow_mul] at hdiv
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr h))
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)

open Matrix Module in
open scoped InnerProductSpace in
/-- A rank-k approximant has a kernel vector in the span of the first k+1
right singular vectors. An entrywise error of ε thus bounds singular value k. -/
theorem singularValueOfEntryApprox {ℓ : ℕ} (A B : Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (k : Fin ℓ) (hr : B.rank ≤ k.val) (ε : ℝ) (he : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    (toEuclideanLin A).singularValues k ≤ ℓ * ε := by
  classical
  let T := toEuclideanLin A
  let U := toEuclideanLin B
  have hd : finrank ℂ (EuclideanSpace ℂ (Fin ℓ)) = ℓ := by simp
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  let V := b.spanIndices (↑(Finset.Iic k) : Set (Fin ℓ))
  have hV : finrank ℂ V = k.val+1 := by exact (b.finrank_spanIndices _).trans (Fin.card_Iic k)
  have hU : finrank ℂ U.range ≤ k.val := by
    have e : U = (WithLp.linearEquiv 2 ℂ (Fin ℓ → ℂ)).symm.toLinearMap ∘ₗ
        B.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin ℓ → ℂ)).toLinearMap := rfl
    rwa [e, LinearMap.range_comp, LinearEquiv.range_comp, LinearEquiv.finrank_map_eq,
      Matrix.finrank_range_mulVecLin]
  have hdims := U.finrank_range_add_finrank_ker
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.inf_ne_bot_of_finrank_lt (V := V) (W := U.ker) (by omega))
  obtain ⟨hxV,hxU⟩ := Submodule.mem_inf.mp hx
  have hparseval : (∑ i, ‖b.repr x i‖ ^ 2) = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  let eigen := T.isSymmetric_adjoint_comp_self.eigenvalues hd
  have hquad : ‖T x‖ ^ 2 = ∑ i, eigen i * ‖b.repr x i‖ ^ 2 := by
    have iden : ⟪(LinearMap.adjoint T ∘ₗ T) x,x⟫_ℂ =
        ((∑ i, eigen i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      have coord := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply hd x i
      change b.repr ((LinearMap.adjoint T ∘ₗ T) x) i = (eigen i : ℂ) * b.repr x i at coord
      rw [RCLike.inner_apply]
      change b.repr x i * (starRingEnd ℂ) (b.repr ((LinearMap.adjoint T ∘ₗ T) x) i) = _
      rw [coord, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj]
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simpa only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq,
      Complex.ofReal_re, RCLike.re_to_complex] using congrArg RCLike.re iden
  have hlow : T.singularValues k * ‖x‖ ≤ ‖T x‖ := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp
    rw [mul_pow, T.sq_singularValues_fin hd k, ← hparseval, hquad, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ Finset.Iic k
    · exact mul_le_mul_of_nonneg_right (T.isSymmetric_adjoint_comp_self.eigenvalues_antitone hd (Finset.mem_Iic.mp hi)) (sq_nonneg _)
    · rw [b.repr_eq_zero_of_mem_spanIndices hxV hi]; simp
  have hbnd := Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := A-B) he x
  have hBx : U x = 0 := hxU
  simp only [map_sub, LinearMap.sub_apply, show toEuclideanLin B x = 0 from hBx, sub_zero, Fintype.card_fin] at hbnd
  exact le_of_mul_le_mul_right (hlow.trans hbnd) (norm_pos_iff.mpr hne)

open Matrix in
/-- Determinant bound obtained by multiplying the singular-value bounds
from rank-k approximations, with all constants uniform in the scale. -/
theorem realDeterminantBound {ℓ : ℕ} (M : ℝ → Matrix (Fin ℓ) (Fin ℓ) ℂ) (s : Fin ℓ → ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ k : Fin ℓ,
      ∃ B : Matrix (Fin ℓ) (Fin ℓ) ℂ, B.rank ≤ k.val ∧ ∀ i j, ‖M X i j - B i j‖ ≤ C*X^(-s k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ‖(M X).det‖ ≤ C*X^(-(∑ k, s k)) := by
  obtain ⟨C,hC,h⟩ := h
  let D := ((ℓ : ℝ) + 1)*C
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D^ℓ, pow_pos hD _, ?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with X hx hX
  have bound (k : Fin ℓ) : (toEuclideanLin (M X)).singularValues k ≤ D*X^(-s k) := by
    obtain ⟨B,hr,he⟩ := hx k
    have hε := singularValueOfEntryApprox (M X) B k hr _ he
    rw [← mul_assoc] at hε
    exact hε.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (Real.rpow_pos_of_pos hX _).le)
  have hdet : ‖(M X).det‖ = ∏ k : Fin ℓ, (toEuclideanLin (M X)).singularValues k := by
    rw [← LinearMap.det_toLpLin 2 (M X), ← LinearMap.normDet_eq_norm_det,
      LinearMap.normDet_eq_prod_singularValues, finrank_euclideanSpace, Fintype.card_fin,
      Fin.prod_univ_eq_prod_range]
  rw [hdet, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hX]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin ℓ))) (fun k _ => (toEuclideanLin (M X)).singularValues_nonneg k) (fun k _ => bound k)

open intervalIntegral in
theorem filtrationMeanHalf (r : ℕ) (d : ℕ → ℕ) (hV : 0 < mixedVolume r d 1 (1/2)) :
    filtrationMean (mixedVolume r d) (1/2) = 1/(2*((r : ℝ)+1)) := by
  let V := mixedVolume r d 1 (1/2)
  have heq (u : ℝ) : mixedVolume r d (1-2*u) (1/2-u) = (1-2*u)^r * V := by
    convert mixedVolume_homogeneous r d (1-2*u) 1 (1/2) using 2 <;> ring
  rw [filtrationMean, min_self]
  simp_rw [heq]
  rw [integral_mul_const, integral_comp_sub_mul (fun u : ℝ => u^r) (by norm_num : (2:ℝ) ≠ 0) 1, integral_pow]
  change _ / V = _
  norm_num [V] at hV ⊢
  field_simp

def jointThreshold (r : ℕ) (V height ξ γ w Dξ : ℝ) : ℝ :=
  (1 + 1/(r : ℝ))*(height - ξ*γ)/V^(1/(r : ℝ)) - w*((1-ξ)/Dξ)^(1/(r : ℝ))

/-- The determinant threshold using short-lattice height exponents in both coordinate blocks. -/
def shortLatticeThreshold (r : ℕ) (d : ℕ → ℕ) (U V t : ℝ) : ℝ :=
  (1 + 1/(r : ℝ)) * (U + t*V - (2*U+V) * filtrationMean (mixedVolume r d) t) /
    (mixedVolume r d 1 t)^(1/(r : ℝ))

theorem shortLatticeThresholdHalf (r : ℕ) (hr : 0 < r) (d : ℕ → ℕ) (U V : ℝ)
    (hV : 0 < mixedVolume r d 1 (1/2)) :
    shortLatticeThreshold r d U V (1/2) = (2*U+V)/(mixedVolume r d 2 1)^(1/(r : ℝ)) := by
  have vol : mixedVolume r d 2 1 = 2^r * mixedVolume r d 1 (1/2) := by
    convert mixedVolume_homogeneous r d 2 1 (1/2) using 2 <;> norm_num
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have root : ((2:ℝ)^r)^(1/(r:ℝ)) = 2 := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_one_div_cancel hr', Real.rpow_one]
  rw [shortLatticeThreshold, filtrationMeanHalf r d hV, vol, Real.mul_rpow (by positivity) hV.le, root]
  field_simp
  ring

/-- The local and archimedean exponents have the same positive weight `W`.
A strict exponent gap forces the determinant norm to vanish eventually. -/
theorem jointDeterminantCut (r : ℕ) (V height ξ γ w Dξ ρ W : ℝ) (hW : 0 < W)
    (hρ : jointThreshold r V height ξ γ w Dξ < ρ) (normDet : ℝ → ℤ)
    (lower : ∀ᶠ X : ℝ in atTop, normDet X ≠ 0 → X^(W*ρ) ≤ |(normDet X : ℝ)|)
    (upper : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |(normDet X : ℝ)| ≤ C*X^(W*(jointThreshold r V height ξ γ w Dξ + ε))) :
    ∀ᶠ X : ℝ in atTop, normDet X = 0 := by
  let t := jointThreshold r V height ξ γ w Dξ
  let δ := (ρ-t)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hρ)
  obtain ⟨C,_,hu⟩ := upper δ hδ
  have gap : 0 < W*ρ-W*(t+δ) := by dsimp [δ]; nlinarith [mul_pos hW (sub_pos.mpr hρ)]
  filter_upwards [lower,hu,(tendsto_rpow_atTop gap).eventually_gt_atTop C,eventually_gt_atTop (0:ℝ)]
    with X hl hu hpow hx
  by_contra hn
  rw [Real.rpow_sub hx] at hpow
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp hpow |>.not_ge <| (hl hn).trans hu

/-- Vanishing of all maximal evaluation minors actually cuts the branch: there is a
bihomogeneous section through every sampled point and outside its image ideal. -/
theorem sectionCutOfMinors {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {h ℓ : ℕ} (ι : Fin h ↪ Fin 5) (l s : ℕ) (_hℓ : 0 < ℓ) (sections : Fin ℓ → BiPoly h)
    (points : Finset ((Fin h → ℂ) × (Fin h → ℂ)))
    (hdeg : ∀ i, bidegree (sections i) l s)
    (hind : LinearIndependent ℂ (fun i => Ideal.Quotient.mk (imageIdeal D ι) (sections i)))
    (hminor : ∀ pick : Fin ℓ → points, Matrix.det (fun i j =>
      MvPolynomial.eval (Sum.elim (pick i).val.1 (pick i).val.2) (sections j)) = 0) :
    ∃ P : BiPoly h, bidegree P l s ∧ P ∉ imageIdeal D ι ∧
      ∀ x ∈ points, MvPolynomial.eval (Sum.elim x.1 x.2) P = 0 := by
  classical
  let M : Matrix points (Fin ℓ) ℂ := fun a j => MvPolynomial.eval (Sum.elim a.val.1 a.val.2) (sections j)
  have dep : ¬ LinearIndependent ℂ M.col := by
    intro hcol
    obtain ⟨κ,pick,hinj,hspan,hrows⟩ := exists_linearIndependent' ℂ M.row
    let := Fintype.ofInjective pick hinj
    have hcard : Fintype.card κ = ℓ := calc
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (M.row ∘ pick))) := (finrank_span_eq_card hrows).symm
      _ = M.rank := hspan ▸ M.finrank_span_range_row
      _ = ℓ := M.finrank_span_range_col.symm.trans (by simpa using finrank_span_eq_card hcol)
    let e := (Fintype.equivFinOfCardEq hcard).symm
    let A : Matrix (Fin ℓ) (Fin ℓ) ℂ := fun i j => M (pick (e i)) j
    have hu : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.mp (hrows.comp e e.injective)
    exact (A.isUnit_iff_isUnit_det.mp hu).ne_zero (hminor (pick ∘ e))
  obtain ⟨v,hv,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let P := ∑ j, v j • sections j
  refine ⟨P, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    exact hdeg j m (MvPolynomial.support_smul hj)
  · intro hP
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hP
    have hsum : ∑ j, v j • Ideal.Quotient.mk (imageIdeal D ι) (sections j) = 0 := by
      simpa only [P, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sum, map_smul] using hz
    exact hi (Fintype.linearIndependent_iff.mp hind v hsum i)
  · intro x hx
    have hx' := congrFun hv ⟨x,hx⟩
    have entry (j : Fin ℓ) : M.col j ⟨x,hx⟩ = MvPolynomial.eval (Sum.elim x.1 x.2) (sections j) := rfl
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, entry] at hx'
    simpa only [P, map_sum, MvPolynomial.smul_eval] using hx'

/-- The five free variables have weights (w,w,w,w,1−ξ). -/
def ambientThreshold (t height ξ w : ℝ) : ℝ :=
  (6/5)*(height - ξ*filtrationMean ambientVolume t)/(ambientVolume 1 t)^(1/5 : ℝ) -
    (w^4*(1-ξ))^(1/5 : ℝ)

open intervalIntegral in
/-- The initial five-dimensional cut uses the filtration mean at unit slope. -/
theorem ambientMeanAtOne : filtrationMean ambientVolume 1 = 31/270 := by
  have integrand : (fun u : ℝ => ambientVolume (1-2*u) (1-u)) =
      fun u => 225 - 1605*u^1 + 4500*u^2 - 6200*u^3 + 4200*u^4 - 1120*u^5 := by
    funext u; unfold ambientVolume; ring
  rw [filtrationMean, min_eq_left (by norm_num : (1/2:ℝ) ≤ 1), integrand]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_sub, integral_add, integral_const_mul, integral_pow, integral_const]
  norm_num [ambientVolume]

/-- The coefficient of the complete-intersection series,
including small degrees in which some shifted pieces vanish. -/
theorem ambientHilbertFunction {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (h : imageIdeal D (Function.Embedding.refl _) = ambientIdeal D.θ (Function.Embedding.refl _))
    (a b : ℕ) : (biHilbert D.a D.b a b : ℝ) =
      coneCutDifference (coneBoxCount 4 a b) [(2,1),(2,1),(2,1)] 0 0 := by
  let ι := Function.Embedding.refl (Fin 5)
  change (biHilbert (D.a ∘ ι) (D.b ∘ ι) a b : ℝ) = _
  rw [← branchConePieceDimension D ι,h]
  simpa using incidenceHilbertFunction (h := 4) D.θ ι 0 1
    (fun e => (by decide : (1 : Fin 5) ≠ 0) (D.distinct e)) a b 0 0

/-- Leading Hilbert term of the (2,1) complete intersection in ℙ⁴ × ℙ⁴. The quotient
dimension is taken in each bidegree via the generic point of the ambient branch. -/
theorem ambientHilbert {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (h : imageIdeal D (Function.Embedding.refl _) = ambientIdeal D.θ (Function.Embedding.refl _))
    (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun k : ℕ => (120 : ℝ) * biHilbert D.a D.b (k*A) (k*B) / (k : ℝ)^5)
      atTop (nhds (ambientVolume A B)) := by
  simp_rw [ambientHilbertFunction D h]
  exact ambientDifferenceLimit A B hA hB

def cumulativeExponent (ρ : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (Finset.Ici i).sup' ⟨i, Finset.mem_Ici.mpr le_rfl⟩ ρ

def layerBudget (m j : ℝ) (ρ : Fin 5 → ℝ) : ℝ :=
  m - 5*j + ∑ i, cumulativeExponent ρ i

/-- Telescope the five actual fanout inequalities at one scale. The
threshold vector, the level counts and the layer may all depend on P and X. -/
theorem countTreeAtScale (m j ε X A C : ℝ) (ρ : Fin 5 → ℝ) (N : ℕ → ℕ) (hX : 0<X) (hC : 0≤C)
    (hB : (N 5:ℝ) ≤ A*X^(m-5*j))
    (hL : ∀ i : Fin 5, let next := if h : i.val+1<5 then cumulativeExponent ρ ⟨i.val+1,h⟩ else 0
      (N i.val:ℝ) ≤ N (i.val+1)*C*X^(((i.val:ℝ)+1)*(cumulativeExponent ρ i-next)+ε/5)) :
    (N 0:ℝ) ≤ A*C^5*X^(layerBudget m j ρ+ε) := by
  let E := cumulativeExponent ρ
  let w (i : Fin 5) : ℝ := ((i.val : ℝ)+1) *
    (E i - (if h : i.val+1 < 5 then E ⟨i.val+1,h⟩ else 0)) + ε/5
  have descend (i : Fin 5) {D a : ℝ} (h : (N (i.val+1) : ℝ) ≤ D*X^a) :
      (N i.val : ℝ) ≤ (D*C)*X^(a+w i) := by
    calc
      _ ≤ (N (i.val+1) : ℝ)*C*X^(w i) := hL i
      _ ≤ (D*X^a)*C*X^(w i) := by gcongr
      _ = _ := by rw [Real.rpow_add hX a (w i)]; ring
  have bound := descend 0 (descend 1 (descend 2 (descend 3 (descend 4 hB))))
  have telescope : m-5*j+w 4+w 3+w 2+w 1+w 0 = layerBudget m j ρ + ε := by
    simp [layerBudget, w, E, Fin.sum_univ_succ, Fin.reduceFinMk]
    ring
  rw [telescope] at bound
  exact bound.trans_eq (by ring)

/-- For each level one may keep the whole active set of nodes. The fanout
bounds absorb the exceptional primes and all X^ε losses. Level 0 counts
leaves, level 5 counts initial boxes. Constants are uniform over each level. -/
theorem countTreeBudget (m j : ℝ) (ρ : Fin 5 → ℝ) (N : ℕ → ℝ → ℕ)
    (boxes : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, (N 5 X : ℝ) ≤ C*X^(m-5*j))
    (levels : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ i : Fin 5,
      let next := if h : i.val+1 < 5 then cumulativeExponent ρ ⟨i.val+1, h⟩ else 0
      (N i.val X : ℝ) ≤ N (i.val+1) X * C *
        X^(((i.val : ℝ)+1)*(cumulativeExponent ρ i - next) + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (N 0 X : ℝ) ≤ C*X^(layerBudget m j ρ + ε) := by
  intro ε hε
  obtain ⟨A,hA,hboxes⟩ := boxes
  obtain ⟨C,hC,hlevels⟩ := levels (ε/5) (by positivity)
  refine ⟨A*C^5,by positivity,?_⟩
  filter_upwards [hboxes,hlevels,eventually_gt_atTop (0 : ℝ)] with X hB hL hX
  exact countTreeAtScale m j ε X A C ρ (fun i => N i X) hX hC.le hB hL

/-- The j = ε = 0 budget, where δ = η − 3/2. -/
def centralBudget (δ : ℝ) : ℝ :=
  0.79898 - 0.081*δ + 2*max 0.10045 (0.09002 + 0.100*δ)

/-- The central budget is bounded by its left endpoint on the full
interval and by its right endpoint on the restricted interval. -/
theorem centralBudgetEndpoints :
    centralBudget 0 = 0.99988 ∧ centralBudget (5/3 - 3/2) = 37457/37500 ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 5/3 - 3/2 → centralBudget δ ≤ centralBudget 0) ∧
    (∀ δ : ℝ, 127/80 - 3/2 ≤ δ → δ ≤ 5/3 - 3/2 →
      centralBudget δ ≤ centralBudget (5/3 - 3/2)) := by
  have left : centralBudget 0 = 0.99988 := by norm_num [centralBudget, max_def]
  have right : centralBudget (5/3 - 3/2) = 37457/37500 := by norm_num [centralBudget, max_def]
  refine ⟨left, right, ?_, ?_⟩
  · intro δ h₁ h₂
    rw [left, centralBudget, max_def]
    split <;> linarith
  · intro δ h₁ h₂
    rw [right, centralBudget, max_def]
    split <;> linarith

/-- Uniform numerical budget comparisons above the two stronger prime cutoffs. -/
theorem restrictedBudgets :
    (∀ δ : ℝ, 127/80 - 3/2 ≤ δ → δ ≤ 5/3 - 3/2 →
      0.79898 - 0.081*δ + 2*max 0.10045 (0.09002 + 0.100*δ) + 0.00002 ≤ 0.99888) ∧
    (∀ δ : ℝ, 1.76 - 5/3 ≤ δ → δ ≤ 2.10 - 5/3 →
      max (0.998 - 0.2*δ) 0.97956 = 0.97956) := by
  constructor
  · intro δ hlo hhi
    have h := centralBudgetEndpoints.2.2.2 δ hlo hhi
    rw [centralBudgetEndpoints.2.1] at h
    change centralBudget δ + 0.00002 ≤ 0.99888
    linarith
  · intro δ hlo _
    exact max_eq_right (by linarith)

end
end SquareFreeQuintic
