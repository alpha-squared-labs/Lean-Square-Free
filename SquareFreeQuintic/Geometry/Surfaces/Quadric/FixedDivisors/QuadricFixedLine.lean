/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCycle
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeLinearHilbert
import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.Tactic

/-! Projection of a unit fixed contribution to a coordinate line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Module MvPolynomial Submodule TauCeti TauCeti.AlgebraicGeometry OAI.QuarticPowerFree
open scoped Pointwise Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

set_option maxHeartbeats 1000000 in
private theorem oneBlockLinearSpan {E : Type} [Field E] [Algebra ℂ E]
    (z : Fin 5 → E) (pivot : Fin 5) (one : z pivot = 1) (units : ∀ i, z i ≠ 0)
    (C : ℝ) (eventual : ∀ᶠ n : ℕ in atTop, (biHilbert z (fun _ => 1) n 0 : ℝ) = n+C) :
    finrank ℂ (span ℂ (Set.range z)) = 2 := by
  let F := blockField z
  let w (i : Fin 5) : F := ⟨z i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  let v (i : Fin 5) : Fˣ := Units.mk0 (w i) (fun he => units i (congrArg Subtype.val he))
  have wn : w pivot = 1 := Subtype.ext one
  have vn : v pivot = 1 := Units.ext wn
  have gen : IntermediateField.adjoin ℂ (Set.range w) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let _ : Algebra.EssFiniteType ℂ F := by unfold F blockField; infer_instance
  obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℂ F)
  have gen' : IntermediateField.adjoin ℂ (Set.range w ∪ Set.range (fun _ : Fin 5 => (1:F))) = ⊤ := by
    apply top_unique
    rw [← gen]
    exact IntermediateField.adjoin.mono ℂ _ _ Set.subset_union_left
  obtain ⟨P,pdeg,_,tail⟩ := diagonalHilbertPolynomial w (fun _ => 1) pivot ⟨wn,rfl⟩ hr gen'
  have same (n b : ℕ) : biHilbert w (fun _ => 1) n b = biHilbert z (fun _ => 1) n 0 := by
    rw [biHilbertScaledImage F.val F.val.injective w (fun _ => 1) z (fun _ => 1)
      1 1 one_ne_zero one_ne_zero (fun _ => (one_mul _).symm) (fun _ => by simp),
      biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,pow_zero,mul_one]
    have h : span ℂ (Set.range (fun _ : Fin 5 => (1:E))) = 1 := by simp [Set.range_const,one_eq_span]
    rw [h,one_pow,mul_one]
  obtain ⟨n₀,hn₀⟩ := eventual.exists
  let c : ℚ := (biHilbert z (fun _ => 1) n₀ 0 : ℚ)-n₀
  have cval : (c : ℝ) = C := by simp only [c,Rat.cast_sub,Rat.cast_natCast]; linarith only [hn₀]
  have eqP : P = Polynomial.X+Polynomial.C c := by
    apply polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [tail,eventual] with n hn he
    rw [← hn,same,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    apply (Rat.cast_injective (α := ℝ))
    simpa only [Rat.cast_add,Rat.cast_natCast,cval] using he
  have dim : Algebra.trdeg ℂ F = 1 := by
    rw [eqP,Polynomial.natDegree_X_add_C] at pdeg
    rw [hr,← pdeg, Nat.cast_one]
  let hF : IsFunctionField ℂ F := isFunctionField_iff_trdeg_eq_one.mpr dim
  let W := span ℂ (Set.range w)
  have power (n : ℕ) : finrank ℂ (W^n : Submodule ℂ F) = biHilbert z (fun _ => 1) n 0 := by
    rw [←same n 0,biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
  have slope : Tendsto (fun n : ℕ => (finrank ℂ (W^n : Submodule ℂ F):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have limit := (tendsto_const_div_atTop_nhds_zero_nat C).const_add 1
    rw [add_zero] at limit
    apply limit.congr'
    filter_upwards [eventual,eventually_gt_atTop (0:ℕ)] with n he hn
    rw [power,he]
    field_simp
  obtain ⟨m,_,degree,upper,lower⟩ := curveCoordinateHilbertBounds hF v vn gen
  have mSlope := curveCoordinateHilbertSlope hF v vn gen
  change Tendsto (fun n : ℕ => (finrank ℂ (W^n : Submodule ℂ F):ℝ)/(n:ℝ)) atTop _ at mSlope
  rw [degree,Int.cast_natCast] at mSlope
  have mOne : m = 1 := by exact_mod_cast tendsto_nhds_unique mSlope slope
  have le₂ := upper 1
  change finrank ℂ (W^1 : Submodule ℂ F) ≤ 1*m+1 at le₂
  rw [Submodule.pow_one,mOne] at le₂
  have ge₂ := lower 1 mOne.le
  change m*(1-m+2) ≤ finrank ℂ (W^1 : Submodule ℂ F) at ge₂
  rw [Submodule.pow_one,mOne] at ge₂
  have atOne := power 1
  rw [Submodule.pow_one,biHilbert,biMonomialSpanPowers,pow_zero,mul_one,Submodule.pow_one] at atOne
  exact atOne.symm.trans (Nat.le_antisymm le₂ ge₂)

set_option maxHeartbeats 1100000 in
/-- The left image of a homogeneous curve with unit left Hilbert slope
and a right coordinate vertex spans a projective line. The assertion
uses the coordinates at the actual component's generic point. -/
theorem quadricFixedComponentProjectedLine (P : Ideal (BiPoly 5)) [P.IsPrime]
    (hom : P.IsHomogeneous (coneDegreeSpace 5)) {r : ℕ} (linear : coneLinearHilbert P 1 r)
    (i j : Fin 5) (apart : j ≠ i)
    (left : ∀ k, X (.inl k) ∈ P ↔ k = i) (right : ∀ k, X (.inr k) ∈ P ↔ k ≠ i) :
    let E := FractionRing (BiPoly 5 ⧸ P)
    let ev : BiPoly 5 →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (BiPoly 5 ⧸ P) E).comp (Ideal.Quotient.mkₐ ℂ P)
    finrank ℂ (span ℂ (Set.range (fun k : Fin 5 => ev (X (.inl k))))) = 2 := by
  intro E ev
  let x (k : Fin 5) := ev (X (.inl k))
  let y (k : Fin 5) := ev (X (.inr k))
  have value : RingHom.ker (coneScaleEval x y) = P := normalizedOrRawPrimePoint P hom
  have vanish (f : BiPoly 5) : ev f = 0 ↔ f ∈ P := by
    change algebraMap (BiPoly 5 ⧸ P) E (Ideal.Quotient.mk P f) = 0 ↔ f ∈ P
    rw [map_eq_zero_iff _ (IsFractionRing.injective (BiPoly 5 ⧸ P) E),Ideal.Quotient.eq_zero_iff_mem]
  have nx : x j ≠ 0 := fun eq => apart ((left j).mp ((vanish _).mp eq))
  have ny : y i ≠ 0 := fun eq => (right i).mp ((vanish _).mp eq) rfl
  let a (k : Fin 5) := x k/x j
  let b (k : Fin 5) := y k/y i
  let z (k : Fin 5) := if k=i then (1:E) else a k
  have aj : a j = 1 := div_self nx
  have ai : a i = 0 := by simp [a,x,(vanish _).mpr ((left i).mpr rfl)]
  have zOne : z j = 1 := (ite_eq_right apart).trans aj
  have zLive (k : Fin 5) : z k ≠ 0 := by
    by_cases h : k=i
    · simp [z,h]
    · exact (ite_eq_right h).trans_ne (div_ne_zero (fun eq => h ((left k).mp ((vanish _).mp eq))) nx)
  have bs : span ℂ (Set.range b) = 1 := by
    apply le_antisymm _ (Submodule.one_le.mpr ((div_self ny) ▸ subset_span (Set.mem_range_self i)))
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    by_cases h : k=i
    · subst k; simp [b,ny]
    · have zero : y k = 0 := (vanish _).mpr ((right k).mpr h)
      simp [b,zero]
  have az : span ℂ (Set.range a) = span ℂ (Set.range z) := by
    apply le_antisymm <;> apply span_le.mpr <;> rintro _ ⟨k,rfl⟩
    · by_cases h : k=i
      · subst k; rw [ai]; exact zero_mem _
      · rw [← show z k = a k from ite_eq_right h]; exact subset_span (Set.mem_range_self k)
    · by_cases h : k=i
      · rw [show z k=1 from ite_eq_left h,←aj]; exact subset_span (Set.mem_range_self j)
      · rw [show z k = a k from ite_eq_right h]; exact subset_span (Set.mem_range_self k)
  have pieces (n m : ℕ) : conePieceDimension P (n,m) = biHilbert z (fun _ => 1) n 0 := by
    conv_lhs => rw [← value]
    rw [coneScaleKernelDimension,
      biHilbertScaledImage (AlgHom.id ℂ E) Function.injective_id x y a b (x j) (y i) nx ny
        (fun k => (mul_div_cancel₀ _ nx).symm) (fun k => (mul_div_cancel₀ _ ny).symm),
      biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,az,bs,one_pow,pow_zero,mul_one]
  obtain ⟨M,C,values⟩ := linear
  let N : ℕ := M.natAbs+1
  have Nlarge : M < (N:ℤ) := by dsimp [N]; omega
  have eventual : ∀ᶠ n : ℕ in atTop, (biHilbert z (fun _ => 1) n 0 : ℝ) = n+((r:ℝ)*N+C) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := values n N (Nlarge.trans_le (by exact_mod_cast hn)) Nlarge
    rw [pieces] at h
    push_cast at h
    linarith
  have rank := oneBlockLinearSpan z j zOne zLive _ eventual
  have scale := scaledCoordinatePowerRank x a (x j) nx (fun k => (mul_div_cancel₀ _ nx).symm) 1
  rw [Submodule.pow_one,Submodule.pow_one,az] at scale
  exact scale.trans rank

end
end SquareFreeQuintic
