/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricPairSections
import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreChartDegree
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-! The coordinate divisors in the actual affine chart of a quadric surface. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Module MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ

private theorem unitOfZeroAxisDegrees (G : A) (live : G ≠ 0) (zero : ∀ k, G.degreeOf k = 0) :
    IsUnit G := by
  have d : G.totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [totalDegree]
    apply Finset.sup_le
    intro m hm
    have all : m = 0 := by
      ext k
      exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support k hm).trans_eq (zero k))
    simp [all]
  apply isUnit_iff_totalDegree_of_isReduced.mpr
  refine ⟨isUnit_iff_ne_zero.mpr ?_,d⟩
  intro dead
  exact live (by rw [totalDegree_eq_zero_iff_eq_C.mp d,dead,map_zero])

private theorem polynomialAxisDegreeZero (i j : Fin 2) (off : j ≠ i) (P : Polynomial ℂ) :
    (P.toMvPolynomial i).degreeOf j = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le j _ _).trans_eq (by rw [hP,hQ,max_self]))
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul,map_pow,Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X]
    exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans_eq (degreeOf_X_pow_of_ne n off))

set_option maxHeartbeats 1200000 in
private theorem quadricCoordKernelInChart {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K) (a : Fin 5 → A)
    (value : ∀ i, aeval p (a i) = s*x i) : fibreCentreSurfaceIdeal x ≤ RingHom.ker (aeval a).toRingHom := by
  intro P hP
  change aeval a P = 0
  apply ind
  rw [map_zero,comp_aeval_apply,show (fun i => aeval p (a i)) = s • x from funext value]
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum]
  apply sum_eq_zero
  intro n _
  rw [(homogeneousComponent_isHomogeneous n P).aeval_smul_of_algebra,
    (fibreCentreSurfaceEquation x _ (homogeneousComponent_isHomogeneous n P)).mp
      (fibreCentreSurfaceHomogeneous x P hP n), smul_zero]

set_option maxHeartbeats 1600000 in
/-- The original coordinate hyperplanes have no common curve on the
quadric, so their two chart polynomials are relatively prime. -/
theorem quadricAffineCoordinatesRelPrime {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K) (snz : s ≠ 0) (a : Fin 5 → A)
    (value : ∀ i, aeval p (a i) = s*D.a i)
    (one : (1 : A) ∈ Submodule.span ℂ (Set.range a))
    (axes : ∀ j : Fin 2, (X j : A) ∈ Submodule.span ℂ (Set.range a))
    (i j : Fin 5) (apart : i ≠ j) : IsRelPrime (a i) (a j) := by
  classical
  intro G left right
  by_contra notUnit
  have live (k : Fin 5) : a k ≠ 0 := by
    intro h
    exact mul_ne_zero snz (D.unitCoords k).1 (by rw [← value,h,map_zero])
  have liveG : G ≠ 0 := fun h => live i (zero_dvd_iff.mp (h ▸ left))
  obtain ⟨axis, pos⟩ : ∃ k, 0 < G.degreeOf k := by
    by_contra! all
    exact notUnit (unitOfZeroAxisDegrees G liveG (fun k => Nat.eq_zero_of_le_zero (all k)))
  let other := axis+1
  have off : axis ≠ other := by fin_cases axis <;> decide
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {G})
  let f := q.comp (Polynomial.toMvPolynomial other)
  have inject : Function.Injective f := (injective_iff_map_eq_zero f).mpr (by
    intro S dead
    by_contra liveS
    have live' := (map_ne_zero_iff _ (Polynomial.toMvPolynomial_injective other)).mpr liveS
    have hd : G ∣ S.toMvPolynomial other :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp dead)
    obtain ⟨Z,eq⟩ := hd
    have nz : Z ≠ 0 := fun hz => live' (by rw [eq,hz,mul_zero])
    have z := polynomialAxisDegreeZero other axis off S
    rw [eq, degreeOf_mul_eq liveG nz] at z
    omega)
  let I := fibreCentreSurfaceIdeal D.a
  let J := I ⊔ Ideal.span {X i,X j}
  let φ : B →ₐ[ℂ] A := aeval a
  have contained : J ≤ RingHom.ker (q.comp φ).toRingHom := by
    apply sup_le
    · intro P hP
      have h := quadricCoordKernelInChart D.a p ind s a value hP
      change φ P = 0 at h
      change q (φ P) = 0
      rw [h,map_zero]
    · apply Ideal.span_le.mpr
      intro P hp
      rcases hp with hi | hj
      · rw [hi]
        change q (φ (X i)) = 0
        rw [show φ (X i) = a i from aeval_X a i]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr left)
      · rw [hj]
        change q (φ (X j)) = 0
        rw [show φ (X j) = a j from aeval_X a j]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr right)
  let γ := Ideal.Quotient.liftₐ J (q.comp φ) contained
  let d := Ideal.Quotient.mkₐ ℂ J
  have span : Submodule.span ℂ (Set.range a) ≤ (homogeneousSubmodule (Fin 5) ℂ 1).map φ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨X k, isHomogeneous_X ℂ k, aeval_X a k⟩
  obtain ⟨U,hU,valU⟩ := Submodule.mem_map.mp (span one)
  obtain ⟨V,hV,valV⟩ := Submodule.mem_map.mp (span (axes other))
  have bound (n : ℕ) :
      n+2 ≤ finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ (n+1)).map d.toLinearMap) := by
    let W := (homogeneousSubmodule (Fin 5) ℂ (n+1)).map d.toLinearMap
    let _ : Module.Finite ℂ (homogeneousSubmodule (Fin 5) ℂ (n+1)) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
    let pol (k : Fin (n+2)) := V^k.val*U^(n+1-k.val)
    have hom (k : Fin (n+2)) : (pol k).IsHomogeneous (n+1) := by
      have hd := (hV.pow k.val).mul (hU.pow (n+1-k.val))
      simpa only [one_mul,Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] using hd
    let col (k : Fin (n+2)) : W := ⟨d (pol k),Submodule.mem_map_of_mem (hom k)⟩
    let η := γ.toLinearMap.comp W.subtype
    have images (k : Fin (n+2)) : η (col k) = f (Polynomial.X ^ k.val) := by
      change q (φ (V^k.val*U^(n+1-k.val))) = q ((Polynomial.toMvPolynomial other) (Polynomial.X^k.val))
      simp only [map_mul,map_pow,show φ U=1 from valU,show φ V=X other from valV,
        one_pow,mul_one,Polynomial.toMvPolynomial_X]
    have independent := ((Polynomial.basisMonomials ℂ).linearIndependent.map' f.toLinearMap
      (LinearMap.ker_eq_bot.mpr inject)).comp (fun k : Fin (n+2) => k.val) Fin.val_injective
    have cols : LinearIndependent ℂ col := by
      apply LinearIndependent.of_comp η
      rw [show η ∘ col = (fun k => f (Polynomial.X^k.val)) from funext images]
      simpa only [Function.comp_def,Polynomial.coe_basisMonomials,
        Polynomial.monomial_one_right_eq_X_pow,AlgHom.toLinearMap_apply] using independent
    simpa only [Fintype.card_fin] using cols.fintype_card_le_finrank
  have hom : ∀ P∈J, ∀ n, homogeneousComponent n P∈J := by
    have h := fibreCentreLinearCutHomogeneous (I ⊔ Ideal.span {X i})
      (fibreCentreLinearCutHomogeneous I (fibreCentreSurfaceHomogeneous D.a) (X i) (isHomogeneous_X ℂ i))
      (X j) (isHomogeneous_X ℂ j)
    simpa only [J,Ideal.span_insert,sup_assoc] using h
  let H := coordinateHilbert J
  have small : H.natDegree ≤ 1 := quadricLeftNoCommonCoordinateCurve D full degree i j apart
  have linear := Polynomial.eq_X_add_C_of_natDegree_le_one small
  obtain ⟨M,hM⟩ := eventually_atTop.mp (coordinateHilbert_eventually J)
  obtain ⟨N,hN⟩ := exists_nat_gt (H.coeff 1)
  let n := max M N
  have ge : M ≤ n := le_max_left ..
  have lt : H.coeff 1 < (n:ℚ) := hN.trans_le (by exact_mod_cast le_max_right M N)
  have inc := fibreCentreGradedIncrement J hom n
  change fibreCentreHilbert J n + _ = fibreCentreHilbert J (n+1) at inc
  have dif := congrArg (fun x : ℕ => (x:ℚ)) inc
  rw [Nat.cast_add, show (fibreCentreHilbert J n:ℚ) = H.eval (n:ℚ) from hM n ge,
    show (fibreCentreHilbert J (n+1):ℚ) = H.eval ((n+1:ℕ):ℚ) from hM (n+1) (ge.trans (Nat.le_succ _))] at dif
  rw [linear] at dif
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Nat.cast_add,Nat.cast_one] at dif
  have b : (n:ℚ)+2 ≤ (finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ (n+1)).map d.toLinearMap):ℚ) := by
    exact_mod_cast bound n
  linarith only [dif,b,lt]

end
end SquareFreeQuintic
