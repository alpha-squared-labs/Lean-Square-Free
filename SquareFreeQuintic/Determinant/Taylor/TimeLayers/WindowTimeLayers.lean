/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimePencil
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBoundaryInterpolation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
open scoped Classical
noncomputable section

abbrev WindowTimeOrder (l s : ℕ) := Fin (min (l/2) s+1)

/-- The cleared relation in terms of its scaled quotient coefficients.
The factors still present in the right block have time-constant term one. -/
def windowTimeLayerPolynomial {R : Type*} [CommRing R] {r l s : ℕ}
    (roots : Fin (r+1) → R) (scale : R) (center : Fin r → R)
    (v : WindowTimeOrder l s → ExponentBox (r+1) l s → R) : MvPolynomial (Option (Fin r)) R :=
  ∑ k : WindowTimeOrder l s, X none^k.val * ∑ e : ExponentBox (r+1) l s,
    C (v k e) * (∏ i, (1-C (roots i)*(C scale*X none))^windowTimePole (l := l) (s := s) e i) *
      ∏ j : Fin r, (C (center j)+X (some j))^(e j.succ).val

theorem windowTimeLayerPolynomialMap {R S : Type*} [CommRing R] [CommRing S]
    {r l s : ℕ} (φ : R →+* S) (roots : Fin (r+1) → R) (scale : R) (center : Fin r → R)
    (v : WindowTimeOrder l s → ExponentBox (r+1) l s → R) :
    map φ (windowTimeLayerPolynomial (l := l) (s := s) roots scale center v) =
      windowTimeLayerPolynomial (l := l) (s := s) (φ ∘ roots) (φ scale) (φ ∘ center) (fun k e => φ (v k e)) := by
  simp only [windowTimeLayerPolynomial,map_sum,map_mul,map_pow,map_X,map_C,map_prod,
    map_sub,map_one,map_add,Function.comp_apply]

/-- The displayed time layers are exactly the original cleared equation,
including variation of the equation, time scale, and affine center. -/
theorem windowTimeLayerChart {r l s : ℕ} (roots : Fin (r+1) → ℂ)
    (p : windowEquationParameters r l s → ℂ) :
    let P := map (eval p) (windowEquationFamily r l s)
    let a := p (.inl none)
    let b (i : Fin r) := p (.inl (some i))
    let v (k : WindowTimeOrder l s) (e : ExponentBox (r+1) l s) :=
      a^k.val*(windowTimeQuotient (l := l) (s := s) roots P e).coeff k.val
    map (eval p) (windowClearedEquation l s roots) =
      windowTimeLayerPolynomial (l := l) (s := s) roots a b v := by
  intro P a b v
  let U : Fin (r+1) → MvPolynomial (Option (Fin r)) ℂ := Fin.cons 1 (fun j => C (b j)+X (some j))
  let t : MvPolynomial (Option (Fin r)) ℂ := C a*X none
  let Q (e : ExponentBox (r+1) l s) := windowTimeQuotient (l := l) (s := s) roots P e
  let dp := windowEquationFamilyDegree r l s p
  rw [windowClearedEquation,pairedTaylorSpecialization]
  simp only [eval_X]
  change eval₂Hom C (Sum.elim U _ ) P = _
  rw [windowTimePencilExpansion C roots P dp U t]
  have time (e : ExponentBox (r+1) l s) :
      (windowTimeQuotient (l := l) (s := s) roots P e).eval₂ C t =
        ∑ k : WindowTimeOrder l s, (X none)^k.val*C (v k e) := by
    change (Q e).eval₂ C t = _
    conv_lhs => rw [(Q e).as_sum_range_C_mul_X_pow' (windowTimeQuotientDegree roots P dp e)]
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => Polynomial.C ((Q e).coeff k)*Polynomial.X^k)]
    simp only [Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_pow,Polynomial.eval₂_X,t,mul_pow,← map_pow,v,Q]
    apply sum_congr rfl
    intro k hk
    rw [map_mul]
    ring
  have pole (e : ExponentBox (r+1) l s) :
      (windowTimePoleProduct (l := l) (s := s) roots e).eval₂ C t =
        ∏ i, (1-C (roots i)*t)^windowTimePole (l := l) (s := s) e i := by
    let f := Polynomial.eval₂RingHom C t
    change f _ = _
    simp only [windowTimePoleProduct,map_prod,map_pow,windowTimeFactor,map_sub,map_mul,map_one,
      f,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
  have spatial (e : ExponentBox (r+1) l s) :
      ∏ i, U i^(e i).val = ∏ j : Fin r, (C (b j)+X (some j))^(e j.succ).val := by
    rw [Fin.prod_univ_succ]
    simp [U]
  simp only [windowTimeLayerPolynomial,Polynomial.eval₂_mul,time,pole,spatial,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- If every preceding quotient layer vanishes, the first surviving
coefficient in time is precisely the spatial polynomial of that layer. -/
theorem windowTimeLayerFirstCoeff {r l s : ℕ} (roots : Fin (r+1) → ℂ)
    (scale : ℂ) (center : Fin r → ℂ) (v : WindowTimeOrder l s → ExponentBox (r+1) l s → ℂ)
    (k : WindowTimeOrder l s) (lower : ∀ j : WindowTimeOrder l s, j.val < k.val → ∀ e, v j e = 0)
    (u : Fin r →₀ ℕ) :
    (windowTimeLayerPolynomial (l := l) (s := s) roots scale center v).coeff (u.optionElim k.val) =
      (∑ e : ExponentBox (r+1) l s, C (v k e) * ∏ j : Fin r, (C (center j)+X j)^(e j.succ).val).coeff u := by
  let φ := optionEquivLeft ℂ (Fin r)
  let B (j : WindowTimeOrder l s) : MvPolynomial (Option (Fin r)) ℂ :=
    ∑ e : ExponentBox (r+1) l s,
      C (v j e) * (∏ i, (1-C (roots i)*(C scale*X none))^windowTimePole (l := l) (s := s) e i) *
        ∏ h : Fin r, (C (center h)+X (some h))^(e h.succ).val
  rw [← optionEquivLeft_coeff_coeff]
  change (((φ (∑ j, (X none)^j.val*B j)).coeff k.val).coeff u) = _
  simp only [map_sum,map_mul,map_pow,show φ (X none) = Polynomial.X from optionEquivLeft_X_none ..,
    Polynomial.finsetSum_coeff]
  rw [sum_eq_single k]
  · rw [Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [φ,B]
    simp [Polynomial.eval_finsetSum,Polynomial.eval_prod]
  · intro j _ ne
    rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun eq => ne (Fin.ext eq)) with h | h
    · have zero : B j = 0 := by simp [B,lower j h]
      simp [zero]
    · rw [Polynomial.coeff_X_pow_mul',ite_eq_right (not_le.mpr h)]
  · simp

/-- On the nonzero support of a homogeneous layer the retained Laurent
indices determine the pivot, and the two residual budgets decrease under
projection. A moment on the projected support extends by order zero at the pivot. -/
theorem homogeneousWindowInterpolationMoment {r l s a b d : ℕ}
    (fit : Interpolates r a b d) (c : ExponentBox (r+1) l s → ℂ)
    (supported : ∀ e, c e ≠ 0 → exponent (l := l) (s := s) e ∈ laurentSupport (r+1) a b ∧
      (∑ i, exponent (l := l) (s := s) e i) = (l:ℤ)-2*s)
    (live : c ≠ 0) : HasJet (l := l) (s := s) c d := by
  let active := univ.filter (fun e => c e ≠ 0)
  have nonzero (e : active) : c e.val ≠ 0 := (mem_filter.mp e.property).2
  let tail : active ↪ (Fin r → ℤ) := ⟨fun e j => exponent (l := l) (s := s) e.val j.succ, by
    intro x y same
    apply Subtype.ext
    have rest (j : Fin r) : exponent (l := l) (s := s) x.val j.succ = exponent (l := l) (s := s) y.val j.succ :=
      congrFun same j
    have xsum := (supported x.val (nonzero x)).2
    have ysum := (supported y.val (nonzero y)).2
    rw [Fin.sum_univ_succ] at xsum ysum
    simp_rw [rest] at xsum
    have pivot : exponent (l := l) (s := s) x.val 0 = exponent (l := l) (s := s) y.val 0 := by omega
    funext i
    have atIndex := Fin.cases (motive := fun i =>
      exponent (l := l) (s := s) x.val i = exponent (l := l) (s := s) y.val i) pivot rest i
    apply Fin.ext
    simpa only [exponent,sub_left_inj,Int.ofNat_inj] using atIndex⟩
  have support (e : active) : tail e ∈ laurentSupport r a b := by
    obtain ⟨A,B,left,right,eq⟩ := (supported e.val (nonzero e)).1
    rw [Fin.sum_univ_succ] at left right
    have leftTail : (∑ j : Fin r, A j.succ)≤a := by omega
    have rightTail : (∑ j : Fin r, B j.succ)≤b := by omega
    exact ⟨fun j => A j.succ,fun j => B j.succ,leftTail,rightTail,fun j => eq j.succ⟩
  have activeLive : (fun e : active => c e.val) ≠ 0 := by
    intro zero
    apply live
    funext e
    by_contra ne
    exact ne (congrFun zero ⟨e,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
  obtain ⟨u,degree,moment⟩ := windowInterpolationMoment fit tail (fun e => c e.val)
    (fun e off => (off (support e)).elim) activeLive
  refine ⟨Fin.cons 0 u,by simpa [Fin.sum_univ_succ] using degree,?_⟩
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Ring.choose_zero_right,Int.cast_one,one_mul]
  have value : (∑ e : active, c e.val * ∏ j, ((Ring.choose (tail e j) (u j) : ℤ) : ℂ)) =
      ∑ e, c e * ∏ j, ((Ring.choose (exponent (l := l) (s := s) e j.succ) (u j) : ℤ) : ℂ) := by
    change (∑ e : active, c e.val * ∏ j, ((Ring.choose (exponent (l := l) (s := s) e.val j.succ) (u j) : ℤ) : ℂ)) = _
    refine (sum_coe_sort active (fun e => c e * ∏ j,
      ((Ring.choose (exponent (l := l) (s := s) e j.succ) (u j) : ℤ) : ℂ))).trans ?_
    exact sum_filter_of_ne (fun _ _ h => left_ne_zero_of_mul h)
  rwa [← value]

/-- A live first layer contributes a coefficient in the original
centered relation. Interpolation can use either all Laurent indices or
the affine indices on its homogeneous support. -/
theorem windowTimeLayerJetOfInterpolation {r l s d : ℕ} (roots : Fin (r+1) → ℂ)
    (scale : ℂ) (center : Fin r → ℂ) (units : ∀ j, center j ≠ 0)
    (v : WindowTimeOrder l s → ExponentBox (r+1) l s → ℂ)
    (k : WindowTimeOrder l s) (lower : ∀ j : WindowTimeOrder l s, j.val < k.val → ∀ e, v j e = 0)
    (live : ∃ e, v k e ≠ 0)
    (supported : ∀ e, v k e ≠ 0 →
      exponent (l := l) (s := s) e ∈ laurentSupport (r+1) (l-2*k.val) (s-k.val) ∧
      (∑ i, exponent (l := l) (s := s) e i) = (l:ℤ)-2*s)
    (fit : Interpolates (r+1) (l-2*k.val) (s-k.val) d ∨ Interpolates r (l-2*k.val) (s-k.val) d) :
    ∃ u : Fin r →₀ ℕ, (∑ j, u j) ≤ d ∧
      (windowTimeLayerPolynomial (l := l) (s := s) roots scale center v).coeff (u.optionElim k.val) ≠ 0 := by
  let ex : ExponentBox (r+1) l s ↪ (Fin (r+1) → ℤ) :=
    ⟨exponent (l := l) (s := s),fun x y same => by
      funext i
      have eq := congrFun same i
      apply Fin.ext
      simp only [exponent,sub_left_inj,Int.ofNat_inj] at eq
      exact eq⟩
  let c (e : ExponentBox (r+1) l s) := v k e*∏ j : Fin r, (center j)^(e j.succ).val
  obtain ⟨e₀,ne⟩ := live
  have cn : c ≠ 0 := fun zero => (mul_ne_zero ne (prod_ne_zero_iff.mpr
      (fun j _ => pow_ne_zero _ (units j)))) (congrFun zero e₀)
  have base (e) (hn : c e ≠ 0) : v k e ≠ 0 := left_ne_zero_of_mul hn
  have jet : HasJet (l := l) (s := s) c d := by
    rcases fit with fit | fit
    · exact windowInterpolationMoment fit ex c
        (fun e off => by by_contra nz; exact off (supported e (base e nz)).1) cn
    · exact homogeneousWindowInterpolationMoment fit c (fun e nz => supported e (base e nz)) cn
  obtain ⟨u,order,hc⟩ := projectiveWindowBoundaryJet c (fun e hn => (supported e (base e hn)).2) jet
  let m : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm u
  refine ⟨m,order,?_⟩
  rw [windowTimeLayerFirstCoeff roots scale center v k lower]
  have factor (j : Fin r) :
      C (center j)+X j = C (center j)*(1+C (center j)⁻¹*X (R := ℂ) j) := by
    rw [mul_add,mul_one,← mul_assoc,← map_mul,mul_inv_cancel₀ (units j),map_one,one_mul]
  simp only [coeff_sum,factor,mul_pow,prod_mul_distrib,← map_pow,← map_prod,← mul_assoc,
    ← map_mul,coeff_C_mul,windowBinomialCoefficient,prod_mul_distrib]
  have atM (j : Fin r) : m j = u j := rfl
  simp only [atM,c] at hc ⊢
  rw [← sum_mul]
  exact mul_ne_zero hc (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (inv_ne_zero (units j)))

/-- The time-layer jet obtained from interpolation in all Laurent indices. -/
theorem windowTimeLayerJet {r l s d : ℕ} (roots : Fin (r+1) → ℂ)
    (scale : ℂ) (center : Fin r → ℂ) (units : ∀ j, center j ≠ 0)
    (v : WindowTimeOrder l s → ExponentBox (r+1) l s → ℂ)
    (k : WindowTimeOrder l s) (lower : ∀ j : WindowTimeOrder l s, j.val < k.val → ∀ e, v j e = 0)
    (live : ∃ e, v k e ≠ 0)
    (supported : ∀ e, v k e ≠ 0 →
      exponent (l := l) (s := s) e ∈ laurentSupport (r+1) (l-2*k.val) (s-k.val) ∧
      (∑ i, exponent (l := l) (s := s) e i) = (l:ℤ)-2*s)
    (fit : Interpolates (r+1) (l-2*k.val) (s-k.val) d) :
    ∃ u : Fin r →₀ ℕ, (∑ j, u j) ≤ d ∧
      (windowTimeLayerPolynomial (l := l) (s := s) roots scale center v).coeff (u.optionElim k.val) ≠ 0 :=
  windowTimeLayerJetOfInterpolation roots scale center units v k lower live supported (Or.inl fit)

end
end SquareFreeQuintic
