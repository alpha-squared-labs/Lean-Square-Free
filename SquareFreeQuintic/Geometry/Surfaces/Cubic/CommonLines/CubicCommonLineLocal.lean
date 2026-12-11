/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonAffineEquation
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonAffineEquation
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.Tactic

/-! Localizing the actual left image at the generic point of a common line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing
noncomputable section

local notation "P₃" => MvPolynomial (Fin 3) ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ
local notation "δ" => TauCeti.dehomogenize (R := ℂ) (3 : Fin 4)

/-- The local ring of a common line of the cubic, with its affine ratios
in the original function field and a coordinate parameter on its residue line. -/
structure CubicCommonLineChart {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (r : Equiv.Perm (Fin 5)) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [base : Algebra ℂ R]
  [fieldAlgebra : Algebra R K]
  [tower : IsScalarTower ℂ R K]
  [fraction : IsFractionRing R K]
  [dvr : IsDiscreteValuationRing R]
  left : Fin 5 → R
  ratios : ∀ i, algebraMap R K (left i) = D.a i / D.a (r 4)
  pivot : left (r 4) = 1
  support : ∀ i, left i ∈ maximalIdeal R ↔ i = r 0 ∨ i = r 1
  uniformizer : Ideal.span {left (r 0)} = maximalIdeal R
  parameter : Transcendental ℂ (residue R (left (r 2)))

attribute [instance] CubicCommonLineChart.ring CubicCommonLineChart.domain CubicCommonLineChart.base
  CubicCommonLineChart.fieldAlgebra CubicCommonLineChart.tower CubicCommonLineChart.fraction CubicCommonLineChart.dvr

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem threeAffineRatios (D : Branch K) (gen : blockField D.a = ⊤)
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (r 3) ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) :
    let U := cubicCommonPlaneCoordinates r
    let b (j : Fin 3) := D.a (U ((3 : Fin 4).succAbove j)) / D.a (r 4)
    IntermediateField.adjoin ℂ (Set.range b) = ⊤ ∧
      ∀ i, aeval b (cubicCommonAffineCoordinates r c i) = D.a i / D.a (r 4) := by
  intro U b
  let w (i : Fin 5) := D.a i/D.a (r 4)
  have onH : ∑ k,algebraMap ℂ K (c k)*w k = 0 := by
    simp_rw [w,←mul_div_assoc]
    rw [←sum_div,show ∑ k,algebraMap ℂ K (c k)*D.a k = 0 from by
      simpa only [Algebra.smul_def] using relation,zero_div]
  have coords : (3 : Fin 4).insertNth 1 b = w ∘ U := by
    funext j
    refine Fin.succAboveCases (3 : Fin 4) ?_ (fun j => ?_) j
    · rw [Fin.insertNth_apply_same]
      change 1 = D.a (r 4)/D.a (r 4)
      exact (div_self (D.unitCoords _).1).symm
    · rw [Fin.insertNth_apply_succAbove]
      rfl
  have back := cubicCommonSpaceLiftReconstruct r c live w onH
  let E := IntermediateField.adjoin ℂ (Set.range b)
  let inc : E →ₐ[ℂ] K := E.val
  let b' (j : Fin 3) : E := ⟨b j,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)⟩
  have norm : inc ∘ (3 : Fin 4).insertNth 1 b' = w ∘ U := by
    rw [←coords]
    funext j
    refine Fin.succAboveCases (3 : Fin 4) ?_ (fun j => ?_) j
    · simp [inc]
    · simp only [Function.comp_apply,Fin.insertNth_apply_succAbove]
      rfl
  have image : inc ∘ cubicCommonSpaceLift r c ((3 : Fin 4).insertNth 1 b') = w := by
    rw [cubicCommonSpaceLiftMap,norm,back]
  refine ⟨top_unique ?_,fun i => ?_⟩
  · have mem (i : Fin 5) : w i ∈ E := congrFun image i ▸ (cubicCommonSpaceLift r c ((3 : Fin 4).insertNth 1 b') i).property
    change ⊤ ≤ E
    rw [←gen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have inside := E.div_mem (mem i) (mem 0)
    rwa [show w i / w 0 = D.a i / D.a 0 from div_div_div_cancel_right₀ (D.unitCoords _).1 _ _,
      D.normalized.1,div_one] at inside
  · have value : (aeval b : P₃ →ₐ[ℂ] K) ∘ ((3 : Fin 4).insertNth 1 (X : Fin 3 → P₃)) = w ∘ U := by
      rw [←coords]
      funext j
      refine Fin.succAboveCases (3 : Fin 4) ?_ (fun j => ?_) j
      · simp
      · simp only [Function.comp_apply,Fin.insertNth_apply_succAbove,aeval_X]
    have all : (aeval b : P₃ →ₐ[ℂ] K) ∘ cubicCommonAffineCoordinates r c = w := by
      change (aeval b : P₃ →ₐ[ℂ] K) ∘ cubicCommonSpaceLift r c ![X 0,X 1,X 2,1] = w
      rw [cubicCommonSpaceLiftMap]
      have tuple : (![X 0,X 1,X 2,1] : Fin 4 → P₃) = (3 : Fin 4).insertNth 1 X := by
        funext j
        fin_cases j <;> rfl
      rw [tuple,value,back]
    exact congrFun all i

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The actual left chart at the generic point of the common line is a
DVR. The first vanishing coordinate generates its maximal ideal. -/
theorem cubicCommonLineLocalChart (D : Branch K) (gen : blockField D.a = ⊤)
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : ∀ i,c i ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) (F : P₄) (hom : F.IsHomogeneous 3)
    (kernel : ∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates r) P = 0 ↔ F ∣ P)
    (A B : ℂ) (bnz : B ≠ 0)
    (formula : ∀ w : Fin 5 → ℂ, w (r 0) = 0 → (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates r) F = w (r 1)*w (r 4)*(A*w (r 2)+B*w (r 3))) :
    Nonempty (CubicCommonLineChart D r) := by
  let x := D.a ∘ cubicCommonPlaneCoordinates r
  let b (j : Fin 3) := x ((3 : Fin 4).succAbove j)/x 3
  have x3 : x 3 = D.a (r 4) := rfl
  let I := Ideal.span {δ F}
  let L := C A*X (2 : Fin 3)+C B*cubicCommonAffineCoordinates r c (r 3)
  let evalB := aeval (R := ℂ) b
  have Iker : RingHom.ker evalB.toRingHom = I :=
    cubicCommonAffineKernel x (by rw [x3]; exact (D.unitCoords _).1) F hom kernel
  let T := P₃ ⧸ I
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := Ideal.Quotient.liftₐ I evalB Iker.symm.le
  have inj : Function.Injective f := RingHom.lift_injective_of_ker_le_ideal I _ Iker.le
  let _ : I.IsPrime := Iker ▸ RingHom.ker_isPrime evalB.toRingHom
  let _ : IsDomain T := inferInstanceAs (IsDomain (P₃ ⧸ I))
  let _ : Algebra T K := f.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ T K := IsScalarTower.of_algebraMap_eq (fun s => (f.commutes s).symm)
  let _ : FaithfulSMul T K := (faithfulSMul_iff_algebraMap_injective T K).mpr inj
  obtain ⟨generates,values⟩ := threeAffineRatios D gen r c (live _) relation
  let _ : IsFractionRing T K := IsFractionRing.of_field T K (fun t => by
    obtain ⟨a,b',hab⟩ := (IntermediateField.mem_adjoin_range_iff ℂ b t).mp (generates ▸ IntermediateField.mem_top)
    exact ⟨q a,q b',hab⟩)
  obtain ⟨G,hG,unit⟩ := cubicCommonLineAffineFactor r c live F A B bnz formula
  let J : Ideal P₃ := Ideal.span {X (0 : Fin 3),X 1}
  have inc : I ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    rw [hG]
    exact J.add_mem (J.mul_mem_right _ (Ideal.subset_span (by simp)))
      (J.mul_mem_right _ (Ideal.subset_span (by simp)))))
  let rho := Ideal.Quotient.liftₐ I affineLineEvaluation (inc.trans affineLineKernel.symm.le)
  let P := RingHom.ker rho.toRingHom
  let _ : P.IsPrime := RingHom.ker_isPrime _
  have contraction : P.comap q.toRingHom = J := affineLineKernel
  have pq : P = Ideal.span {q (X (0 : Fin 3)),q (X 1)} := by
    rw [←Ideal.map_comap_of_surjective q.toRingHom Ideal.Quotient.mk_surjective P,contraction,
      show J = Ideal.span {X (0 : Fin 3),X 1} from rfl,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
  let S := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  let R : Type := S
  let _ : CommRing R := inferInstanceAs (CommRing S)
  let _ : IsDomain R := inferInstanceAs (IsDomain S)
  let _ : IsLocalization.AtPrime R P := Localization.subalgebra.isLocalization_ofField K _ _
  let _ : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  let _ : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  let _ : Algebra ℂ R := ((algebraMap T R).comp (algebraMap ℂ T)).toAlgebra
  let _ : IsScalarTower ℂ R K := IsScalarTower.of_algebraMap_eq (fun s => (f.commutes s).symm)
  let t : P₃ →ₐ[ℂ] R := { toRingHom := (algebraMap T R).comp q.toRingHom, commutes' := fun _ => rfl }
  have atPoint (g : P₃) : t g ∈ maximalIdeal R ↔ affineLineEvaluation g = 0 := by
    change t g ∈ maximalIdeal R ↔ g ∈ RingHom.ker affineLineEvaluation.toRingHom
    rw [show RingHom.ker affineLineEvaluation.toRingHom = J from affineLineKernel,←contraction]
    change algebraMap T R (q g) ∈ maximalIdeal R ↔ q g ∈ P
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff R P _
  have mEq : maximalIdeal R = Ideal.span {t (X (0 : Fin 3)),t (X 1)} := by
    rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P R,pq,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
  have htL : IsUnit (t L) := notMem_maximalIdeal.mp (fun m => by
    have zero : L ∈ RingHom.ker affineLineEvaluation.toRingHom := (atPoint L).mp m
    exact unit (affineLineKernel ▸ zero))
  have fZero : t (δ F) = 0 := by
    change algebraMap T R (q (δ F)) = 0
    rw [show q (δ F) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),map_zero]
  have mulEq : t (X 1)*t L = -(t (X 0)*t G) := by
    rw [hG,map_add,map_mul,map_mul] at fZero
    linear_combination fZero
  have inSpan : t (X (1 : Fin 3)) ∈ Ideal.span {t (X (0 : Fin 3))} := by
    let N : Ideal R := Ideal.span {t (X (0 : Fin 3))}
    apply (N.unit_mul_mem_iff_mem htL).mp
    rw [mul_comm,mulEq]
    exact N.neg_mem (N.mul_mem_right _ (Ideal.mem_span_singleton_self _))
  have principal : maximalIdeal R = Ideal.span {t (X (0 : Fin 3))} := by
    rw [mEq]
    apply le_antisymm
    · exact Ideal.span_le.mpr (Set.insert_subset (Ideal.mem_span_singleton_self _) (Set.singleton_subset_iff.mpr inSpan))
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))
  let z := t ∘ cubicCommonAffineCoordinates r c
  have zval (i : Fin 5) : algebraMap R K (z i) = D.a i / D.a (r 4) := values i
  have z0 : z (r 0) = t (X (0 : Fin 3)) := congrArg t (affineCoordinateZero r c)
  have z2 : z (r 2) = t (X (2 : Fin 3)) := congrArg t (affineCoordinateTwo r c)
  have notField : ¬IsField R := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq,principal]
    intro zero
    have vanish : t (X (0 : Fin 3)) = 0 := Ideal.mem_bot.mp (zero ▸ Ideal.mem_span_singleton_self _)
    have val := zval (r 0)
    rw [z0,vanish,map_zero] at val
    exact div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1 val.symm
  have principalM : (maximalIdeal R).IsPrincipal := by
    rw [principal]
    infer_instance
  let dvr : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R notField).out 5 1).mp principalM
  let _ : IsDiscreteValuationRing R := dvr
  have support : ∀ i, z i ∈ maximalIdeal R ↔ i = r 0 ∨ i = r 1 := by
    intro i
    obtain ⟨j,rfl⟩ := r.surjective i
    rw [show z (r j) = t (cubicCommonAffineCoordinates r c (r j)) from rfl,atPoint,
      r.injective.eq_iff,r.injective.eq_iff]
    fin_cases j
    · simp [affineCoordinateZero,affineLineEvaluation]
    · simp [affineCoordinateOne,affineLineEvaluation]
    · simp [affineCoordinateTwo,affineLineEvaluation,Polynomial.X_ne_zero]
    · have nz : affineLineEvaluation (cubicCommonAffineCoordinates r c (r 3)) ≠ 0 := by
        rw [missingCoordinate]
        intro zero
        have coef := congrArg (fun f : Polynomial ℂ => f.coeff 0) zero
        simp only [Polynomial.coeff_neg,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_X_zero,
          mul_zero,zero_add,Polynomial.coeff_C_zero,Polynomial.coeff_zero] at coef
        exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (live _)) (live _)) coef
      exact iff_of_false nz (by decide)
    · simp [affineCoordinatePivot]
  let red : R →ₐ[ℂ] ResidueField R := IsScalarTower.toAlgHom ℂ R (ResidueField R)
  have trans : Transcendental ℂ (residue R (z (r 2))) := by
    apply transcendental_iff.mpr
    intro g hg
    have mem : t (Polynomial.aeval (X (2 : Fin 3) : P₃) g) ∈ maximalIdeal R := by
      apply (residue_eq_zero_iff _).mp
      change red (t (Polynomial.aeval (X (2 : Fin 3) : P₃) g)) = 0
      rw [←Polynomial.aeval_algHom_apply t,←Polynomial.aeval_algHom_apply red,←z2]
      exact hg
    have res := (atPoint _).mp mem
    rw [←Polynomial.aeval_algHom_apply affineLineEvaluation,
      show affineLineEvaluation (X (2 : Fin 3)) = Polynomial.X from aeval_X ..,
      Polynomial.aeval_X_left_apply] at res
    exact res
  exact ⟨{
    R := R
    left := z
    ratios := zval
    pivot := by simp [z,affineCoordinatePivot]
    support := support
    uniformizer := by rw [z0,←principal]
    parameter := trans
  }⟩

end
end SquareFreeQuintic
