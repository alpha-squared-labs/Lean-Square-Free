/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBoundaryInterpolation
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBinomialColumn
public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowPencil

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
open scoped Classical Topology
noncomputable section

/-- The boundary and time-linear coefficient vectors of a right-linear pencil. -/
def rightLinearWindowLayers {r l : ℕ} (b : Fin r → ℂ) (A B : ExponentBox (r+1) l 1 → ℂ) :
    MvPolynomial (Option (Fin r)) ℂ :=
  ∑ e, (C (A e)+X none*C (B e))*windowBinomialColumn b e

/-- If the boundary disappears, a nonzero time coefficient has only
nonnegative Laurent exponents, of total degree l−2. -/
theorem rightLinearWindowTimeSupport {h l : ℕ} (P : ℕ → BiPoly h) (degree : ∀ n, bidegree (P n) l 1)
    (z : ℕ → Fin h → ℂ) (roots : Fin h → ℂ) (c s : ℕ → ℂ) (s₀ B : ℂ) (scale : Tendsto s atTop (𝓝 s₀))
    (e : Fin h → ℤ) (zero : Tendsto (fun n => c n*boundaryCoefficient (P n) (z n) e) atTop (𝓝 0))
    (time : Tendsto (fun n => -(s n)*(c n*externalCoefficient (P n) (z n) roots e)) atTop (𝓝 B)) (bn : B ≠ 0) :
    (∑ i, e i) = (l:ℤ)-2 ∧ ∀ i, 0 ≤ e i := by
  constructor
  · by_contra off
    have van n := windowLaurentSlice (P n) (degree n) (z n) roots e (by simpa using off)
    exact bn (tendsto_nhds_unique time (by simp [van]))
  · intro i
    by_contra! pole
    have lim := scale.neg.mul (externalPoleLimit P degree z roots c e i pole zero)
    exact bn (tendsto_nhds_unique time (by simpa using lim))

private theorem spatialMoment {r l d : ℕ} (A : ExponentBox (r+1) l 1 → ℂ)
    (b : Fin r → ℂ) (units : ∀ j, b j ≠ 0) (w : ℝ) (hw : 0 ≤ w)
    (slice : ∀ e, A e ≠ 0 → ∑ i, exponent (l := l) (s := 1) e i = (l:ℤ)-2)
    (jet : HasJet (l := l) (s := 1) A d) :
    ∃ m : Option (Fin r) →₀ ℕ, m none = 0 ∧ (∀ τ : ℝ,
      Finsupp.weight (Option.elim' τ (fun _ : Fin r => w)) m ≤ d*w) ∧
      (∑ e, C (A e)*windowBinomialColumn b e).coeff m ≠ 0 := by
  obtain ⟨u,degree,hn⟩ := projectiveWindowBoundaryJet (r := r) A (by simpa using slice) jet
  let m : Option (Fin r) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Option.elim' 0 u)
  have time : m none = 0 := rfl
  have direction (i) : m (some i) = u i := rfl
  refine ⟨m,time,fun τ => ?_,?_⟩
  · rw [Finsupp.weight_eq_sum,Fintype.sum_option]
    simp only [time,direction,Option.elim'_some,Option.elim'_none,nsmul_eq_mul,Nat.cast_zero,zero_mul,zero_add,← sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (show ((∑ j, u j : ℕ):ℝ) ≤ d by exact_mod_cast degree) hw
  · simp only [coeff_sum,coeff_C_mul,windowBinomialColumnCoeff,time,ite_true,direction,← mul_assoc,← sum_mul]
    exact mul_ne_zero hn (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (units i)))

/-- The full moving pencil has weight at most max(dw,1−ξ+(l−2)w).
The boundary layer uses its own geometric or interpolation bound d. -/
theorem rightLinearWindowMovingJet {r l d : ℕ} (P : ℕ → BiPoly (r+1)) (degree : ∀ t, bidegree (P t) l 1)
    (z : ℕ → Fin (r+1) → ℂ) (c s : ℕ → ℂ) (s₀ : ℂ) (roots : Fin (r+1) → ℂ)
    (b : Fin r → ℂ) (A B : ExponentBox (r+1) l 1 → ℂ) (w ξ : ℝ) (hw : 0 ≤ w)
    (jet : A ≠ 0 → HasJet (l := l) (s := 1) A d) (units : ∀ j, b j ≠ 0) (scale : Tendsto s atTop (𝓝 s₀))
    (boundary : ∀ e, Tendsto (fun t => c t*boundaryCoefficient (P t) (z t) (exponent (l := l) (s := 1) e)) atTop (𝓝 (A e)))
    (external : ∀ e, Tendsto (fun t => -(s t)*(c t*externalCoefficient (P t) (z t) roots (exponent (l := l) (s := 1) e))) atTop (𝓝 (B e)))
    (survives : A ≠ 0 ∨ B ≠ 0) :
    ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin r => w)) m ≤ max (d*w) (1-ξ+((l-2:ℕ):ℝ)*w) ∧
      (rightLinearWindowLayers b A B).coeff m ≠ 0 := by
  have layers : rightLinearWindowLayers b A B =
      (∑ e, C (A e)*windowBinomialColumn b e)+ X none*(∑ e, C (B e)*windowBinomialColumn b e) := by
    simp only [rightLinearWindowLayers,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  by_cases an : A ≠ 0
  · have slice e (ne : A e ≠ 0) : ∑ i, exponent (l := l) (s := 1) e i = (l:ℤ)-2 := by
      by_contra off
      have van t := windowLaurentSlice (P t) (degree t) (z t) 1 _ (by simpa using off)
      have zero t : boundaryCoefficient (P t) (z t) (exponent (l := l) (s := 1) e) = 0 := by
        simpa [externalCoefficient,boundaryCoefficient] using van t
      exact ne (tendsto_nhds_unique (boundary e) (by simp [zero]))
    obtain ⟨m,tm,wt,nz⟩ := spatialMoment A b units w hw slice (jet an)
    exact ⟨m,(wt _).trans (le_max_left ..),by simpa [layers,coeff_X_mul',Finsupp.mem_support_iff,tm] using nz⟩
  · have az := not_not.mp an
    have bn := survives.resolve_left an
    let f : ExponentBox (r+1) l 1 ↪ (Fin (r+1) → ℤ) := ⟨exponent (l := l) (s := 1),by
      intro a b same; funext i; apply Fin.ext; have atI := congrFun same i
      simpa only [exponent,sub_left_inj,Int.ofNat_inj] using atI⟩
    have support (e) (ne : B e ≠ 0) := rightLinearWindowTimeSupport P degree z roots c s s₀ (B e) scale (f e)
      (by change Tendsto (fun t => c t*boundaryCoefficient (P t) (z t) (exponent (l := l) (s := 1) e)) atTop (𝓝 0); simpa only [az,Pi.zero_apply] using boundary e) (external e) ne
    have pure (e) (bad : f e ∉ laurentSupport (r+1) (l-2) 0) : B e = 0 := by
      by_contra hn
      obtain ⟨total,pos⟩ := support e hn
      apply bad
      refine ⟨fun i => (f e i).toNat,0,?_,by simp,fun i => ?_⟩
      · have cast : ((∑ i, (f e i).toNat : ℕ):ℤ) = (l:ℤ)-2 := by
          simpa only [Nat.cast_sum,Int.toNat_of_nonneg (pos _)] using total
        change (∑ i, (f e i).toNat) ≤ l-2
        omega
      · simp [Int.toNat_of_nonneg (pos i)]
    obtain ⟨m,_,wt,nz⟩ := spatialMoment B b units w hw (fun e ne => (support e ne).1)
      (windowInterpolationMoment (pureBoundaryUpper (r+1) (l-2) 0).1 f B pure bn)
    refine ⟨Finsupp.single none 1+m,?_,?_⟩
    · apply le_trans _ (le_max_right ..)
      simpa only [map_add,Finsupp.weight_single,one_nsmul,Option.elim'_none] using add_le_add_right (wt (1-ξ)) (1-ξ)
    · rw [layers,az]
      simpa only [Pi.zero_apply,map_zero,zero_mul,sum_const_zero,zero_add,coeff_X_mul] using nz

end
end SquareFreeQuintic
