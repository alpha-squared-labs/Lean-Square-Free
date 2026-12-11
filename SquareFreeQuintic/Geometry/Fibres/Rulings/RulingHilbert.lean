/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Rulings.RulingLocal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Restrict products of ruling coordinates to a hyperplane section. -/

@[expose] public section
namespace SquareFreeQuintic
open TauCeti TauCeti.AlgebraicGeometry Polynomial Filter
open scoped Pointwise Topology
noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- Restriction to a rational point of the generic ruling gives a lower
bound for the first difference of the surface Hilbert function. -/
theorem rulingRestrictionStep {ι : Type*} [Finite ι] (f : ι → F[X]) (x : F)
    (w : F[X]) (nz : w ≠ 0) (hw : w ∈ Submodule.span ℂ (Set.range f)) (root : w.eval x = 0) (k : ℕ) :
    let W := Submodule.span ℂ (Set.range f)
    let U := Submodule.span ℂ (Set.range (fun i => (f i).eval x))
    Module.finrank ℂ (W^k : Submodule ℂ F[X]) + Module.finrank ℂ (U^(k+1) : Submodule ℂ F) ≤
      Module.finrank ℂ (W^(k+1) : Submodule ℂ F[X]) := by
  intro W U
  have finite (j : ℕ) : Module.Finite ℂ (W^j : Submodule ℂ F[X]) :=
    Module.Finite.of_fg ((Submodule.fg_span (Set.finite_range f)).pow j)
  let ev := (aeval (R := F) x).restrictScalars ℂ
  let T := W^(k+1)
  let restr := ev.toLinearMap.comp T.subtype
  have ran : LinearMap.range restr = U^(k+1) := by
    rw [LinearMap.range_comp,Submodule.range_subtype,show T = W^(k+1) from rfl,Submodule.map_pow]
    congr 1
    rw [show W = Submodule.span ℂ (Set.range f) from rfl,Submodule.map_span,← Set.range_comp]
    rfl
  let L := (LinearMap.mulLeft ℂ w).comp (W^k : Submodule ℂ F[X]).subtype
  have lm (p : (W^k : Submodule ℂ F[X])) : L p ∈ T := by
    rw [show T = W*W^k from pow_succ' ..]
    exact Submodule.mul_mem_mul hw p.property
  let M := L.codRestrict T lm
  have mker (p) : M p ∈ LinearMap.ker restr := by
    change (aeval x : F[X] →ₐ[F] F) (w*p.val) = 0
    rw [map_mul,coe_aeval_eq_eval,root,zero_mul]
  let N := M.codRestrict (LinearMap.ker restr) mker
  have inj : Function.Injective N := fun p q h => Subtype.ext (mul_left_cancel₀ nz
    (congrArg (fun y : LinearMap.ker restr => (y.val.val : F[X])) h))
  let : Module.Finite ℂ T := finite (k+1)
  have ker := LinearMap.finrank_le_finrank_of_injective inj
  have eqn := restr.finrank_range_add_finrank_ker
  rw [ran] at eqn
  change _ + _ ≤ Module.finrank ℂ T
  omega

/-- Summing the lower bound on successive differences transfers the
linear Hilbert slope of a curve section to a quadratic leading coefficient. -/
theorem rulingLeadingLower (H h : ℕ → ℕ) (d V : ℝ)
    (step : ∀ k, H k + h (k+1) ≤ H (k+1))
    (curve : Tendsto (fun k : ℕ => (h k:ℝ)/k) atTop (𝓝 d))
    (surface : Tendsto (fun k : ℕ => 2*(H k:ℝ)/(k:ℝ)^2) atTop (𝓝 V)) : d ≤ V := by
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (curve.eventually (lt_mem_nhds ht))
  let C := t*N*((N:ℝ)+1)
  have sum (k : ℕ) (hk : N ≤ k) : t*k*((k:ℝ)+1) - C ≤ 2*H k := by
    induction k, hk using Nat.le_induction with
    | base => simp [C]
    | succ k hk ih =>
      have h := hN (k+1) (by omega)
      have lo := (lt_div_iff₀ (by positivity : (0:ℝ) < ↑(k+1))).mp h
      have inc := (Nat.cast_le (α := ℝ)).mpr (step k)
      push_cast at inc lo ⊢
      linarith only [ih,lo,inc]
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun k : ℕ => t+t*(k:ℝ)⁻¹-C*((k:ℝ)⁻¹)^2) atTop (𝓝 t) := by
    simpa using ((tendsto_const_nhds (x := t)).add (inv.const_mul t)).sub ((inv.pow 2).const_mul C)
  apply le_of_tendsto_of_tendsto lim surface
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with k hN hk
  apply (le_div_iff₀ (by positivity)).mpr
  convert sum k hN using 1
  field_simp

private theorem rulingPowerDegree {ι : Type*} (f : ι → F[X]) (small : ∀ i, (f i).natDegree ≤ 1) (k : ℕ) :
    (Submodule.span ℂ (Set.range f))^k ≤ (degreeLE F k).restrictScalars ℂ := by
  have sub : Submodule.span ℂ (Set.range f) ≤ (degreeLE F 1).restrictScalars ℂ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun i => mem_degreeLE.mpr (degree_le_of_natDegree_le (small i))))
  induction k with
  | zero =>
    rw [pow_zero]
    exact Submodule.one_le.mpr (mem_degreeLE.mpr (by simp))
  | succ k ih =>
    rw [pow_succ]
    apply Submodule.mul_le.mpr
    intro a ha b hb
    apply mem_degreeLE.mpr
    exact (degree_mul_le ..).trans (by exact_mod_cast add_le_add (mem_degreeLE.mp (ih ha)) (mem_degreeLE.mp (sub hb)))

/-- Filtration by the number of hyperplane factors w. The restriction of
each quotient has at most (k-h) deg Ω + 1 independent coefficients. -/
theorem rulingFilteredRank {ι : Type*} [Finite ι] (f : ι → F[X]) (small : ∀ i, (f i).natDegree ≤ 1)
    (hF : IsFunctionField ℂ F) (Ω : Divisor ℂ F) (eff : 0 ≤ Ω) (x a : F) (an : a ≠ 0)
    (w : F[X]) (deg : w.natDegree = 1) (root : w.eval x = 0)
    (value : ∀ n h q, w^h*q ∈ (Submodule.span ℂ (Set.range f))^(n+h) →
      q.eval x / a^n ∈ riemannRochSpace (n • Ω)) (k : ℕ) :
    let W := Submodule.span ℂ (Set.range f)
    2*Module.finrank ℂ (W^k : Submodule ℂ F[X]) ≤
      (Divisor.degree Ω).toNat*k*(k+1) + 2*(k+1) := by
  classical
  intro W
  let d := (Divisor.degree Ω).toNat
  have degree : (d:ℤ) = Divisor.degree Ω := Int.toNat_of_nonneg (Divisor.degree_nonneg eff)
  have wn : w ≠ 0 := fun z => by simp [z] at deg
  have finite (j : ℕ) : Module.Finite ℂ (W^j : Submodule ℂ F[X]) :=
    Module.Finite.of_fg ((Submodule.fg_span (Set.finite_range f)).pow j)
  let T (n h : ℕ) := (W^(n+h)).comap (LinearMap.mulLeft ℂ (w^h))
  have fin (n h) : Module.Finite ℂ (T n h) := by
    let L := (LinearMap.mulLeft ℂ (w^h)).comp (T n h).subtype
    let G := L.codRestrict (W^(n+h)) (fun p => p.property)
    exact Module.Finite.of_injective G (fun p q he => Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ wn)
      (congrArg (fun z : (W^(n+h) : Submodule ℂ F[X]) => z.val) he)))
  let ev := ((aeval x : F[X] →ₐ[F] F).restrictScalars ℂ).toLinearMap
  let A (n h) := (LinearMap.mulLeft ℂ (a^n)⁻¹).comp (ev.comp (T n h).subtype)
  have av (n h) (p : T n h) : A n h p = p.val.eval x / a^n := by
    change (a^n)⁻¹ * (aeval x) p.val = _
    rw [coe_aeval_eq_eval,div_eq_mul_inv,mul_comm]
  have rankA (n h) : Module.finrank ℂ (A n h).range ≤ n*d+1 := by
    have : Module.Finite ℂ (riemannRochSpace (n • Ω)) := finiteDimensional_riemannRochSpace hF _
    have inc : (A n h).range ≤ riemannRochSpace (n • Ω) := by
      rintro _ ⟨p,rfl⟩
      rw [av]
      exact value n h p p.property
    have est := Divisor.dim_le_degree_posPart_add_one hF isIntegrallyClosedIn_of_isAlgClosed (n • Ω)
    rw [posPart_eq_self.mpr (nsmul_nonneg eff _),map_nsmul,← degree,nsmul_eq_mul,Divisor.dim_def] at est
    exact (Submodule.finrank_mono inc).trans (by exact_mod_cast est)
  have divw (q : F[X]) (zero : q.eval x = 0) : w ∣ q := by
    have form := eq_X_add_C_of_natDegree_le_one deg.le
    have eqn := congrArg (eval x) form
    simp only [root,eval_add,eval_mul,eval_X,eval_C] at eqn
    have lead : w.coeff 1 ≠ 0 := by rw [← deg]; exact leadingCoeff_ne_zero.mpr wn
    have shape : w = C (w.coeff 1) * (X-C x) := by
      calc
        w = _ := form
        _ = _ := by rw [show w.coeff 0 = -(w.coeff 1*x) by linear_combination eqn.symm,map_neg,map_mul]; ring
    obtain ⟨q',eq'⟩ := dvd_iff_isRoot.mpr zero
    refine ⟨C (w.coeff 1)⁻¹*q',?_⟩
    calc
      q = (X-C x)*q' := eq'
      _ = (C (w.coeff 1 * (w.coeff 1)⁻¹)) * ((X-C x)*q') := by simp [lead]
      _ = (C (w.coeff 1)*(X-C x)) * (C (w.coeff 1)⁻¹*q') := by rw [map_mul]; ring
      _ = _ := congrArg (· * (C (w.coeff 1)⁻¹*q')) shape.symm
  have upper (n h : ℕ) : 2*Module.finrank ℂ (T n h) ≤ d*n*(n+1) + 2*(n+1) := by
    induction n generalizing h with
    | zero =>
      have constant (p : T 0 h) : p.val = C (p.val.eval x) := by
        by_cases z : p.val = 0
        · simp [z]
        have mem := rulingPowerDegree f small (0+h) p.property
        have le : (w^h*p.val).natDegree ≤ 0+h := natDegree_le_of_degree_le (mem_degreeLE.mp mem)
        rw [natDegree_mul (pow_ne_zero _ wn) z,natDegree_pow,deg,mul_one] at le
        have eqn := eq_C_of_natDegree_eq_zero (by omega : p.val.natDegree = 0)
        have e := congrArg (eval x) eqn
        rw [eval_C] at e
        exact eqn.trans (congrArg C e.symm)
      have inj : Function.Injective (A 0 h) := by
        intro p q he
        simp only [av,pow_zero,div_one] at he
        exact Subtype.ext ((constant p).trans ((congrArg C he).trans (constant q).symm))
      have s := rankA 0 h
      rw [LinearMap.finrank_range_of_inj inj] at s
      simpa using Nat.mul_le_mul_left 2 s
    | succ n ih =>
      let L := (LinearMap.mulLeft ℂ w).comp (T n (h+1)).subtype
      let M := L.codRestrict (T (n+1) h) (fun p => by
        have hm := p.property
        change w^(h+1)*p.val ∈ W^(n+(h+1)) at hm
        change w^h*(w*p.val) ∈ W^(n+1+h)
        rwa [pow_succ,mul_assoc,show n+(h+1) = n+1+h by omega] at hm)
      have inc : (A (n+1) h).ker ≤ M.range := by
        intro p hp
        have z : (A (n+1) h) p = 0 := hp
        rw [av,div_eq_zero_iff] at z
        obtain ⟨q,hq⟩ := divw p (z.resolve_right (pow_ne_zero _ an))
        have hm := p.property
        change w^h*p.val ∈ W^(n+1+h) at hm
        rw [hq,← mul_assoc,← pow_succ] at hm
        refine ⟨⟨q,?_⟩,Subtype.ext hq.symm⟩
        change w^(h+1)*q ∈ W^(n+(h+1))
        simpa only [show n+(h+1) = n+1+h by omega] using hm
      have ker := (Submodule.finrank_mono inc).trans M.finrank_range_le
      have dimensions := (A (n+1) h).finrank_range_add_finrank_ker
      have seq := ih (h+1)
      have bound := rankA (n+1) h
      nlinarith only [ker,dimensions,seq,bound]
  have eqT : T k 0 = W^k := by simp [T]
  rw [← eqT]
  exact upper k 0

private theorem rulingLeadingUpper (H : ℕ → ℕ) (d : ℕ) (V : ℝ)
    (est : ∀ k, 2*H k ≤ d*k*(k+1) + 2*(k+1))
    (lim : Tendsto (fun k : ℕ => 2*(H k:ℝ)/(k:ℝ)^2) atTop (𝓝 V)) : V ≤ d := by
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have upper : Tendsto (fun k : ℕ => (d:ℝ)+(d+2:ℝ)*(k:ℝ)⁻¹+2*((k:ℝ)⁻¹)^2) atTop (𝓝 (d:ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (d:ℝ))).add (inv.const_mul ((d:ℝ)+2))).add ((inv.pow 2).const_mul 2)
  apply le_of_tendsto_of_tendsto lim upper
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have h := (Nat.cast_le (α := ℝ)).mpr (est k)
  push_cast at h
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp
  linarith

/-- For a hyperplane primitive at every place, restriction supplies the
lower Hilbert coefficient and the successive quotient bounds supply the upper.
The latter uses the curve function field even when a chosen row has zeros. -/
theorem rulingHilbertDegree {ι : Type*} [Finite ι] (o : ι) (hF : IsFunctionField ℂ F)
    (Δ : Divisor ℂ F) (f : ι → F[X]) (small : ∀ i, (f i).natDegree ≤ 1) {w : F[X]} {x : F}
    (hw : w ∈ Submodule.span ℂ (Set.range f)) (lead : w.coeff 1 ≠ 0) (root : w.eval x = 0)
    (det : ∀ i, rulingDet w (f i) = w.coeff 1*(f i).eval x)
    (non : ∀ i, rulingDet w (f i) ≠ 0 ∧ rulingDet w (f i) ∈ riemannRochSpace Δ)
    (tight : ∀ P : Place ℂ F, ∃ i, P.ord (rulingDet w (f i)) = -Δ.coeff P)
    (bound : ∀ i j, rulingDet (f i) (f j) ∈ riemannRochSpace Δ)
    (curve : Tendsto (fun k : ℕ => (Module.finrank ℂ ((Submodule.span ℂ (Set.range
      (fun i => (f i).eval x)))^k : Submodule ℂ F) : ℝ)/k) atTop (𝓝 (Divisor.degree Δ : ℝ)))
    (V : ℝ) (surface : Tendsto (fun k : ℕ => 2*(Module.finrank ℂ ((Submodule.span ℂ (Set.range f))^k :
      Submodule ℂ F[X]) : ℝ)/(k:ℝ)^2) atTop (𝓝 V)) : V = Divisor.degree Δ := by
  let z := Units.mk0 (rulingDet w (f o)) (non o).1
  let Ω := Divisor.principal hF z + Δ
  have eff : 0 ≤ Ω := (mem_riemannRochSpace_units_iff hF).mp (non o).2
  have degΩ : Divisor.degree Ω = Divisor.degree Δ := by simp [Ω]
  have degw : w.natDegree = 1 := by
    have inc : Submodule.span ℂ (Set.range f) ≤ (degreeLE F 1).restrictScalars ℂ :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun i => mem_degreeLE.mpr (degree_le_of_natDegree_le (small i))))
    exact (natDegree_le_of_degree_le (mem_degreeLE.mp (inc hw))).antisymm (le_natDegree_of_ne_zero lead)
  have wn : w ≠ 0 := fun h => lead (h ▸ coeff_zero ..)
  have an : (f o).eval x ≠ 0 := fun h => (non o).1 (by rw [det,h,mul_zero])
  have upper := rulingFilteredRank f small hF Ω eff x _ an w degw root
    (rulingQuotientValue o hF Δ f small degw.le lead root det non tight bound)
  have hi := rulingLeadingUpper _ _ V upper surface
  have eqn : ((Divisor.degree Ω).toNat : ℤ) = Divisor.degree Δ := (Int.toNat_of_nonneg
    (Divisor.degree_nonneg eff)).trans degΩ
  exact le_antisymm (hi.trans_eq (by exact_mod_cast eqn))
    (rulingLeadingLower _ _ _ _ (rulingRestrictionStep f x w wn hw root) curve surface)

end
end SquareFreeQuintic
