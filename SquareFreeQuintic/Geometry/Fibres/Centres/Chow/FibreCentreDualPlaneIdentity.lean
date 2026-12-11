/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilInfinity
public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilNorm
import all SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowNorm
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/-! Reconstructing the complete plane Chow restriction from generic pencils. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

private theorem dualDetermined (A B : A₃) (e : ℕ) (ha : A.IsHomogeneous e) (hb : B.IsHomogeneous e)
    (S : Set ℂ) (inf : S.Infinite) (agree : ∀ l∈S,∀ t : ℂ,eval ![t,1,l] A=eval ![t,1,l] B) : A=B := by
  apply TauCeti.dehomogenize_injOn (1 : Fin 3) e ha hb
  apply MvPolynomial.funext
  intro z
  let t := z 0
  let π := aeval (R := ℂ) ![Polynomial.C t,1,Polynomial.X]
  have value (l : ℂ) (F : A₃) : (π F).eval l=eval ![t,1,l] F := by
    have comp : (Polynomial.aeval l).comp π=aeval (R := ℂ) ![t,1,l] := by
      apply algHom_ext
      intro j
      fin_cases j <;> simp [π]
    exact DFunLike.congr_fun comp F
  have eqn := Polynomial.eq_of_infinite_eval_eq (π A) (π B) (inf.mono fun l hl =>
    (value l A).trans ((agree l hl t).trans (value l B).symm))
  have coords : (1 : Fin 3).insertNth (α := fun _ => ℂ) 1 z=![t,1,z 1] := by
    funext j; fin_cases j <;> rfl
  rw [TauCeti.eval_dehomogenize,TauCeti.eval_dehomogenize,coords,←value,←value,eqn]

/-- If the finite section has length e, generic parallel pencil divisibility
determines the full restriction on its dual plane. The scalar is evaluation
on its line at infinity, and the powers are the actual local lengths. -/
theorem fibreCentreDualPlaneIdentity (P : Pl) (e : ℕ) (hom : P.IsHomogeneous e)
    (b : Fin 3 → Fin 5 → ℂ) (J : Ideal A₂) [Module.Finite ℂ (A₂ ⧸ J)] (rank : Module.finrank ℂ (A₂ ⧸ J)=e)
    (S : Set ℂ) (inf : S.Infinite) (div : ∀ l∈S,fibreCentrePencilCharacteristic J l ∣ fibreCentrePencilRestriction b l P)
    (w : (Fin 2 → ℂ) →₀ ℕ) (len : ∀ z,(w z : ℕ∞)=planePointIdealLength z J) :
    aeval (fibreCentreLineRestriction b) P=C (eval (fibreCentrePlaneMinor b 1 2) P)*fibreCentreCycleForm w := by
  classical
  let r := aeval (R := ℂ) (fibreCentreLineRestriction b)
  let scale := eval (fibreCentrePlaneMinor b 1 2) P
  have point (z : Fin 2 → ℂ) : (fibreCentrePointForm z).IsHomogeneous 1 := by
    have eqn : fibreCentrePointForm z=X 0-∑ j : Fin 2,C (z j)*X j.succ := by
      apply MvPolynomial.funext
      intro u
      simp [pointFormEval,fibreCentreDualEquation,mul_comm]
    rw [eqn]
    exact (isHomogeneous_X ℂ _).sub (IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _))
  obtain ⟨w',len',total⟩ := fibreCentreAffineCycle J
  have same : w'=w := Finsupp.ext fun z => by exact_mod_cast (len' z).trans (len z).symm
  rw [same,rank] at total
  have hw : (fibreCentreCycleForm w).IsHomogeneous e := by
    rw [←total]
    exact IsHomogeneous.prod _ _ _ fun z _ => by simpa using (point z).pow (w z)
  apply dualDetermined _ _ e (IsWeightedHomogeneous.aeval hom (fun s => by
    unfold fibreCentreLineRestriction
    simp only [smul_eq_C_mul]
    exact (((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)).add ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _))).add
      ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _))))
    (by simpa only [zero_add] using (isHomogeneous_C (Fin 3) scale).mul hw) S inf
  intro l good t
  let F := fibreCentrePencilRestriction b l P
  let H := fibreCentrePencilCharacteristic J l
  have size : H.natDegree=e := (LinearMap.charpoly_natDegree _).trans rank
  have eqn : F=Polynomial.C scale*H := by
    have top : F.coeff e=scale := fibreCentrePencilTopCoeff P e hom b l
    by_cases zero : F=0
    · rw [←top,zero]; simp
    have deg := fibreCentrePencilDegree b l P hom
    have same : F.natDegree=e := deg.antisymm (size.symm ▸ Polynomial.natDegree_le_of_dvd (div l good) zero)
    rw [←top,←same,Polynomial.coeff_natDegree]
    exact Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (LinearMap.charpoly_monic _) (div l good) (size.symm ▸ deg)
  have ev : F.eval t=eval ![t,1,l] (r P) := by
    have comp : (Polynomial.aeval t).comp (aeval (R := ℂ) ![Polynomial.X,1,Polynomial.C l])=
        aeval (R := ℂ) ![t,1,l] := by
      apply algHom_ext
      intro j
      fin_cases j <;> simp
    exact DFunLike.congr_fun comp (r P)
  rw [←ev,eqn,Polynomial.eval_mul,Polynomial.eval_C,map_mul,eval_C,fibreCentreCycleFormNorm J w len]
  exact congrArg (scale * ·) (fibreCentrePencilCharacteristicEval J l t)

end
end SquareFreeQuintic
