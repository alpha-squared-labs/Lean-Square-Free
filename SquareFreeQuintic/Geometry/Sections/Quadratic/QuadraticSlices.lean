/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.QuadraticJets
public import SquareFreeQuintic.Geometry.Sections.RightLinear.QuarticExternalChart
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
open scoped PowerSeries Topology
noncomputable section

private abbrev QBox := ExponentBox 4 2 1

/-- At the normalized shared direction β = 1 this is the x^i y^j
coefficient of the cleared external section. -/
def quadraticSliceCoefficient (w : ExponentBox 4 2 1 → ℂ) (i j : ℕ) : ℂ :=
  ∑ e, if (e 0).val = i ∧ (e 1).val = j then w e else 0

private def axisEntry (c : Fin 37) (i j : ℕ) (a : Fin 3) : ℤ :=
  if (quadraticBoundaryColumn c 0).val = i ∧ (quadraticBoundaryColumn c 1).val = j then
    quadraticEdgeCoefficient c a else 0

private theorem axisWeights : ∀ a : Fin 3,
    (∑ c, axisEntry c 0 4 a) = (if a = 0 then 1 else 0) ∧
    (∑ c, axisEntry c 0 3 a) = 0 ∧
    (∑ c, axisEntry c 0 2 a) = (if a = 0 then -1 else 0) ∧
    (∑ c, axisEntry c 2 0 a) = (if a = 0 then 1 else 0) := by decide

/-- Two rows control the residue and tangent quadratics. Evaluating the
other shared direction at one uses the zero row sums of the square terms. -/
theorem quadraticAxisLimits (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 2 1)
    (z : ℕ → Fin 4 → ℂ) (q : Fin 4 → ℂ) (s : ℕ → ℂ) (v : ExponentBox 4 2 1 → ℂ) (d : Fin 3 → ℂ)
    (lim : ∀ e, Tendsto (fun t => s t * boundaryCoefficient (P t) (z t) (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v e)))
    (form : ∀ c, v (quadraticBoundaryColumn c) = ∑ a, (quadraticEdgeCoefficient c a : ℂ)*d a) :
    let w t e := s t * externalCoefficient (P t) (z t) q (exponent (l := 2) (s := 1) e)
    let A t := quadraticSliceCoefficient (w t)
    Tendsto (fun t => A t 0 4) atTop (𝓝 (q 0*d 0)) ∧
    Tendsto (fun t => A t 0 3) atTop (𝓝 0) ∧
    Tendsto (fun t => A t 0 2) atTop (𝓝 (-(q 0*d 0))) ∧
    Tendsto (fun t => A t 2 0) atTop (𝓝 (q 1*d 0)) := by
  classical
  intro w A
  have supp := quadraticBoundarySupport P hP z s v lim
  have inj : Function.Injective quadraticBoundaryColumn := by decide
  have axis (i j : ℕ) (p : Fin 4) (pole : ∀ e : QBox, (e 0).val = i → (e 1).val = j → exponent (l := 2) (s := 1) e p < 0) :
      Tendsto (fun t => A t i j) atTop
        (𝓝 (q p * ∑ a, (↑(∑ c, axisEntry c i j a) : ℂ) * d a)) := by
    have L : Tendsto (fun t => A t i j) atTop (𝓝 (∑ e : QBox,
        if (e 0).val = i ∧ (e 1).val = j then q p * v e else 0)) := by
      apply tendsto_finsetSum
      intro e _
      split_ifs with h
      · exact externalPoleLimit P hP z q s _ p (pole e h.1 h.2) (lim e)
      · exact tendsto_const_nhds
    convert L using 2
    symm
    calc
      _ = ∑ c : Fin 37, if (quadraticBoundaryColumn c 0).val = i ∧ (quadraticBoundaryColumn c 1).val = j then q p * v (quadraticBoundaryColumn c) else 0 := by
        symm
        apply Fintype.sum_of_injective quadraticBoundaryColumn inj
        · intro e he; simp [supp e he]
        · intro c; rfl
      _ = q p * ∑ c, ∑ a, (axisEntry c i j a : ℂ)*d a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : (quadraticBoundaryColumn c 0).val = i ∧ (quadraticBoundaryColumn c 1).val = j <;> simp [axisEntry,h,form]
      _ = _ := by rw [Finset.sum_comm]; simp only [Int.cast_sum,Finset.sum_mul]
  have px (k : ℕ) (e : QBox) (h : (e 0).val = 0) (_ : (e 1).val = k) : exponent (l := 2) (s := 1) e 0 < 0 := by simp [exponent,h]
  have py (e : QBox) (_ : (e 0).val = 2) (h : (e 1).val = 0) : exponent (l := 2) (s := 1) e 1 < 0 := by simp [exponent,h]
  exact ⟨by simpa [fun a => (axisWeights a).1] using axis 0 4 0 (px 4),
    by simpa [fun a => (axisWeights a).2.1] using axis 0 3 0 (px 3),
    by simpa [fun a => (axisWeights a).2.2.1] using axis 0 2 0 (px 2),
    by simpa [fun a => (axisWeights a).2.2.2] using axis 2 0 1 py⟩

private def qChart (w : QBox → ℂ) (t : ℕ) : ℂ⟦X⟧[X] :=
  ∑ e, monomial (e 1).val (PowerSeries.C (w e) * PowerSeries.X^((e 0).val + t*(e 1).val - 2*t))

set_option maxHeartbeats 1000000 in
private theorem qChartIdentity (w : QBox → ℂ) (noPole : ∀ e : QBox, (e 0).val < 2 → (e 1).val < 2 → w e = 0) :
    (qChart w 0).comp (C PowerSeries.X*X) = C (PowerSeries.X^2)*qChart w 1 := by
  simp only [qChart,zero_mul,one_mul,two_mul,Nat.add_zero,Nat.sub_zero,Polynomial.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (e 0).val + (e 1).val < 2
  · simp [noPole e (by omega) (by omega)]
  rw [monomial_comp]
  simp only [mul_pow,← map_pow,← C_mul_X_pow_eq_monomial,← mul_assoc,← C_mul]
  apply congrArg (fun v : ℂ⟦X⟧ => C v * X^(e 1).val)
  rw [mul_assoc,← pow_add,mul_comm (PowerSeries.X^2) (PowerSeries.C _),mul_assoc,← pow_add,
    show 1+1 = 2 by decide,Nat.add_sub_of_le (by omega)]

private def qPoly (a b c : ℂ) : ℂ[X] := C a*X^2 + C b*X + C c

private theorem twoRoots (a b c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0) (disc : b^2-4*a*c ≠ 0) :
    ∃ u : Fin 2 ↪ ℂ, ∀ i, u i ≠ 0 ∧ (qPoly a b c).IsRoot (u i) ∧
      (qPoly a b c).derivative.eval (u i) ≠ 0 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (by decide : 0 < 2)
  have sn : s ≠ 0 := fun h => disc (by simpa [h] using hs.symm)
  let r : Fin 2 → ℂ := ![(-b+s)/(2*a),(-b-s)/(2*a)]
  have den : (2:ℂ)*a ≠ 0 := mul_ne_zero (by norm_num) ha
  have dist : (-b+s)/(2*a) ≠ (-b-s)/(2*a) := by
    intro he
    have eq := (div_left_inj₀ den).mp he
    exact sn (by linear_combination eq / 2)
  have inj : Function.Injective r := by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all [r,Ne.symm dist]
  refine ⟨⟨r,inj⟩,fun i => ?_⟩
  have sq : discrim a b c = s*s := by unfold discrim; linear_combination -hs
  have root : (qPoly a b c).IsRoot (r i) := by
    simp only [IsRoot,qPoly,eval_add,eval_mul,eval_C,eval_X,pow_two]
    rw [quadratic_eq_zero_iff ha sq]; fin_cases i <;> simp [r]
  have deriv : (qPoly a b c).derivative.eval (r i) ≠ 0 := by
    simp only [qPoly,derivative_add,derivative_C,derivative_C_mul,derivative_pow,derivative_X,
      eval_add,eval_mul,eval_C,eval_pow,eval_X]
    fin_cases i <;> simp [r] <;> intro he <;> apply sn <;> field_simp [ha] at he <;> first | linear_combination he | linear_combination -he
  change (r i ≠ 0) ∧ _
  exact ⟨fun h => hc (by simpa [IsRoot,qPoly,h] using root),root,deriv⟩

private theorem qChartResidues (w : QBox → ℂ) (noPole : ∀ e : QBox, (e 0).val < 2 → (e 1).val < 2 → w e = 0) :
    let A := quadraticSliceCoefficient w
    (qChart w 0).map PowerSeries.constantCoeff = X^2*qPoly (A 0 4) (A 0 3) (A 0 2) ∧
    (qChart w 1).map PowerSeries.constantCoeff = qPoly (A 0 2) 0 (A 2 0) := by
  intro A
  have term (e : QBox) (k t : ℕ) (ht : t ≤ 1) :
      ((monomial (e 1).val (PowerSeries.C (w e)*PowerSeries.X^((e 0).val+t*(e 1).val-2*t))).map PowerSeries.constantCoeff).coeff k =
      if (e 0).val+t*(e 1).val = 2*t ∧ (e 1).val = k then w e else 0 := by
    rw [map_monomial,map_mul,map_pow,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,coeff_monomial_apply]
    rcases lt_trichotomy ((e 0).val+t*(e 1).val) (2*t) with h|h|h
    · interval_cases t
      · omega
      · norm_num at h; simp [noPole e (by omega) (by omega)]
    · simp [h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h),h.ne']
  have cf (k t : ℕ) (ht : t ≤ 1) : ((qChart w t).map PowerSeries.constantCoeff).coeff k =
      ∑ e : QBox, if (e 0).val+t*(e 1).val = 2*t ∧ (e 1).val = k then w e else 0 := by
    simp only [qChart,Polynomial.map_sum,finsetSum_coeff,term _ _ _ ht]
  have low (i j : ℕ) (hi : i < 2) (hj : j < 2) : A i j = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with h
    · exact noPole e (h.1 ▸ hi) (h.2 ▸ hj)
    · rfl
  have outer (k) : ((qChart w 0).map PowerSeries.constantCoeff).coeff k = A 0 k := by
    simp [cf k 0 (by decide),A,quadraticSliceCoefficient]
  have inner (k) : ((qChart w 1).map PowerSeries.constantCoeff).coeff k = if k ≤ 2 then A (2-k) k else 0 := by
    rw [cf k 1 (by decide)]
    simp only [Nat.one_mul,Nat.mul_one]
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro e _; apply if_congr _ rfl rfl; omega
    · apply Finset.sum_eq_zero; intro e _; exact ite_eq_right (by omega)
  constructor
  · ext k
    rw [outer]
    by_cases hk : k ≤ 4
    · have eqn : X^2*qPoly (A 0 4) (A 0 3) (A 0 2) =
          C (A 0 4)*X^4 + C (A 0 3)*X^3 + C (A 0 2)*X^2 := by unfold qPoly; ring
      rw [eqn]
      interval_cases k <;> norm_num [coeff_C_mul,coeff_X_pow,low 0 0 (by decide) (by decide),
        low 0 1 (by decide) (by decide)]
    · have az : A 0 k = 0 := Finset.sum_eq_zero (fun e _ => ite_eq_right (by have := (e 1).isLt; omega))
      rw [az,coeff_eq_zero_of_natDegree_lt (by dsimp [qPoly]; compute_degree; omega)]
  · ext k
    rw [inner]
    by_cases h : k ≤ 2
    · interval_cases k <;> simp [qPoly,coeff_C_mul,coeff_X_pow,low 1 1 (by decide) (by decide)]
    · rw [ite_eq_right h,coeff_eq_zero_of_natDegree_lt (by dsimp [qPoly]; compute_degree; omega)]

/-- For all sufficiently late actual (2,1) sections the generic external
polynomial has degree four, nonzero constant term and four simple geometric roots.
Only the two pole rows are used in testing the slice β = 1. -/
theorem quadraticExternalGeneric (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 2 1)
    (z : ℕ → Fin 4 → ℂ) (q : Fin 4 → ℂ) (hq : q 0 ≠ 0 ∧ q 1 ≠ 0)
    (s : ℕ → ℂ) (v : ExponentBox 4 2 1 → ℂ) (d : Fin 3 → ℂ) (hd : d 0 ≠ 0)
    (lim : ∀ e, Tendsto (fun t => s t * boundaryCoefficient (P t) (z t)
      (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v e)))
    (form : ∀ c, v (quadraticBoundaryColumn c) = ∑ k, (quadraticEdgeCoefficient c k : ℂ)*d k) :
    ∀ᶠ t in atTop, let F := (externalParameterPolynomial (P t) (z t) q (s t) 2).map
                      (algebraMap ℂ[X][X] (FractionRing ℂ[X][X]))
                  F.natDegree = 4 ∧ F.coeff 0 ≠ 0 ∧ F.Separable := by
  let w t (e : QBox) := s t * externalCoefficient (P t) (z t) q (exponent (l := 2) (s := 1) e)
  let A t := quadraticSliceCoefficient (w t)
  obtain ⟨L4,L3,L2,L0⟩ := quadraticAxisLimits P hP z q s v d lim form
  have discr := (L3.pow 2).sub (((tendsto_const_nhds (x := (4:ℂ))).mul L4).mul L2)
  have hn : (0:ℂ)^2 - 4*(q 0*d 0)*(-(q 0*d 0)) ≠ 0 := by simp [hq.1,hd]
  filter_upwards [discr.eventually_ne hn,L4.eventually_ne (mul_ne_zero hq.1 hd),
    L2.eventually_ne (neg_ne_zero.mpr (mul_ne_zero hq.1 hd)),L0.eventually_ne (mul_ne_zero hq.2 hd)]
    with t ds lead mid bot
  let G := qChart (w t) 0
  let H := qChart (w t) 1
  have noPole (e : QBox) (x : (e 0).val < 2) (y : (e 1).val < 2) : w t e = 0 := by
    simp [w,noDoublePole (P t) (hP t) (z t) q e x y]
  obtain ⟨a,ha⟩ := twoRoots (A t 0 4) (A t 0 3) (A t 0 2) lead mid ds
  obtain ⟨b,hb⟩ := twoRoots (A t 0 2) 0 (A t 2 0) mid bot (by simp [show A t 0 2 ≠ 0 from mid,show A t 2 0 ≠ 0 from bot])
  obtain ⟨axis,tangent⟩ := qChartResidues (w t) noPole
  change G.map PowerSeries.constantCoeff = X^2*qPoly (A t 0 4) (A t 0 3) (A t 0 2) at axis
  change H.map PowerSeries.constantCoeff = qPoly (A t 0 2) 0 (A t 2 0) at tangent
  have chart : G.comp (C PowerSeries.X*X) = C (PowerSeries.X^2)*H := qChartIdentity (w t) noPole
  obtain ⟨y,hy⟩ := simpleRootsFromScaledCharts G H a b PowerSeries.X (PowerSeries.X^2)
    PowerSeries.X_ne_zero (by simp) (pow_ne_zero _ PowerSeries.X_ne_zero)
    (fun i => by
      obtain ⟨nz,root,der⟩ := ha i
      rw [axis]
      change (qPoly _ _ _).eval (a i) = 0 at root
      exact ⟨nz,by simp [IsRoot,root],by simp [derivative_mul,root,nz,der]⟩) (fun i => tangent ▸ (hb i).2) chart
  let L := FractionRing ℂ⟦X⟧
  let j := algebraMap ℂ⟦X⟧ L
  have ji : Function.Injective j := IsFractionRing.injective _ _
  let : CharZero ℂ⟦X⟧ := charZero_of_injective_ringHom (PowerSeries.C_injective (R := ℂ))
  let : CharZero L := charZero_of_injective_ringHom ji
  let roots := y.trans ⟨j,ji⟩
  have simple (i) : (G.map j).IsRoot (roots i) ∧ (G.map j).derivative.eval (roots i) ≠ 0 := by
    change (G.map j).eval (j (y i)) = 0 ∧ (G.map j).derivative.eval (j (y i)) ≠ 0
    rw [derivative_map,eval_map_apply,eval_map_apply]
    exact ⟨(map_eq_zero_iff j ji).mpr (hy i).1,fun h => (hy i).2 ((map_eq_zero_iff j ji).mp h)⟩
  let F := externalParameterPolynomial (P t) (z t) q (s t) 2
  let π := j.comp ((eval₂RingHom (PowerSeries.C : ℂ →+* ℂ⟦X⟧) PowerSeries.X).comp
    (evalRingHom (1 : ℂ[X])))
  have eqn : F.map π = G.map j := by
    simp only [F,externalParameterPolynomial,G,qChart,π,Polynomial.map_sum,map_monomial,
      RingHom.comp_apply,eval_monomial,one_pow,mul_one,coe_evalRingHom,coe_eval₂RingHom,
      eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,w]
  have degree : F.natDegree ≤ 4 := by
    apply natDegree_sum_le_of_forall_le
    intro e _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (e 1).isLt)
  have up : (G.map j).natDegree ≤ 4 := eqn ▸ natDegree_map_le.trans degree
  have gn : G.map j ≠ 0 := by rintro he; simpa [he] using (simple (Sum.inl 0)).2
  have sub : (Finset.univ.map roots).val ⊆ (G.map j).roots := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (show a ∈ Finset.univ.map roots from ha)
    exact (mem_roots gn).mpr (simple i).1
  have deg : (G.map j).natDegree = 4 := le_antisymm up (by simpa using card_le_degree_of_subset_roots sub)
  have bH : H.coeff 0 ≠ 0 := by
    intro h
    have c := congrArg (fun f : ℂ[X] => f.coeff 0) tangent
    change (H.map PowerSeries.constantCoeff).coeff 0 = _ at c
    rw [coeff_map,h,map_zero] at c
    exact bot (by simpa [qPoly,coeff_zero_eq_eval_zero] using c.symm)
  have bG : (G.map j).coeff 0 ≠ 0 := by
    rw [coeff_map]
    apply (map_eq_zero_iff j ji).not.mpr
    have c := congrArg (fun f : ℂ⟦X⟧[X] => f.eval 0) chart
    have eq : G.coeff 0 = PowerSeries.X^2*H.coeff 0 := by
      simpa [eval_comp,← coeff_zero_eq_eval_zero] using c
    exact eq.trans_ne (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) bH)
  apply fullDegreeFromResidue (n := 3) F π _ (IsFractionRing.injective _ _) degree
  · rwa [eqn]
  · rwa [eqn]
  · rw [eqn]; exact separableOfSimpleRootCount _ roots simple (by simp [deg])

end
end SquareFreeQuintic
