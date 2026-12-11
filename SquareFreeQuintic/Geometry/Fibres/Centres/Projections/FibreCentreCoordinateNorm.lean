/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreDualPlaneIdentity
import all SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreDualPlaneIdentity
import all SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowNorm
import Mathlib.Tactic

/-! The pencil criterion in arbitrary affine coordinates of a finite surface section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The third cutting equation in the two chosen free coordinates. -/
def fibreCentreCoordinateTest (Z W : A) (u : Fin 3 → ℂ) : A :=
  C (u 0)-C (u 1)*Z-C (u 2)*W

/-- Pencil divisibility in an arbitrary finite affine coordinate algebra recovers
the norm identity for every line of the dual plane. -/
theorem fibreCentreCoordinateNorm (P : Pl) (e : ℕ) (hom : P.IsHomogeneous e)
    (B : Fin 3 → Fin 5 → ℂ) (J : Ideal A) [Module.Finite ℂ (A ⧸ J)] (rank : Module.finrank ℂ (A ⧸ J)=e)
    (Z W : A) (S : Set ℂ) (inf : S.Infinite)
    (div : ∀ l∈S,(Algebra.lmul ℂ (A ⧸ J) (Ideal.Quotient.mk J (Z+C l*W))).charpoly ∣ fibreCentrePencilRestriction B l P) :
    ∀ u,eval u (aeval (fibreCentreLineRestriction B) P)=eval (fibreCentrePlaneMinor B 1 2) P *
      Algebra.norm ℂ (Ideal.Quotient.mk J (fibreCentreCoordinateTest Z W u)) := by
  classical
  let R := aeval (R := ℂ) (fibreCentreLineRestriction B)
  let scale := eval (fibreCentrePlaneMinor B 1 2) P
  let π := Ideal.Quotient.mk J
  obtain ⟨w,len,mass⟩ := fibreCentreAffineCycle J
  let L (z : Fin r → ℂ) : MvPolynomial (Fin 3) ℂ := X 0-C (eval z Z)*X 1-C (eval z W)*X 2
  let G := ∏ z∈w.support,(L z)^(w z)
  have value (u : Fin 3 → ℂ) : eval u G=Algebra.norm ℂ (π (fibreCentreCoordinateTest Z W u)) := by
    rw [fibreCentreAffineNorm J w len]
    simp only [G,map_prod,map_pow,L,map_sub,map_mul,eval_C,eval_X,fibreCentreCoordinateTest]
    exact prod_congr rfl fun z _ => by rw [mul_comm (eval z Z),mul_comm (eval z W)]
  have hL (z) : (L z).IsHomogeneous 1 := ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)).sub (isHomogeneous_C_mul_X _ _)
  have degG : G.IsHomogeneous e := by
    rw [←rank,←mass]
    exact IsHomogeneous.prod _ _ _ fun z _ => by simpa using (hL z).pow (w z)
  have id : R P=C scale*G := by
    apply dualDetermined _ _ e (IsWeightedHomogeneous.aeval hom (fun s => by
      unfold fibreCentreLineRestriction
      simp only [smul_eq_C_mul]
      exact (((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)).add ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _))).add
        ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)))) (by simpa using (isHomogeneous_C (Fin 3) scale).mul degG) S inf
    intro l hl t
    let F := fibreCentrePencilRestriction B l P
    let H := (Algebra.lmul ℂ (A ⧸ J) (π (Z+C l*W))).charpoly
    have size : H.natDegree=e := (LinearMap.charpoly_natDegree _).trans rank
    have top : F.coeff e=scale := fibreCentrePencilTopCoeff P e hom B l
    have eqn : F=Polynomial.C scale*H := by
      by_cases zero : F=0
      · rw [←top,zero]; simp
      have deg := fibreCentrePencilDegree B l P hom
      have same : F.natDegree=e := deg.antisymm (size.symm ▸ Polynomial.natDegree_le_of_dvd (div l hl) zero)
      rw [←top,←same,Polynomial.coeff_natDegree]
      exact Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (LinearMap.charpoly_monic _) (div l hl) (size.symm ▸ deg)
    have ev : F.eval t=eval ![t,1,l] (R P) := by
      have comp : (Polynomial.aeval t).comp (aeval (R := ℂ) ![Polynomial.X,1,Polynomial.C l])=aeval (R := ℂ) ![t,1,l] := by
        apply algHom_ext; intro j; fin_cases j <;> simp
      exact DFunLike.congr_fun comp (R P)
    rw [←ev,eqn,Polynomial.eval_mul,Polynomial.eval_C,map_mul,eval_C,value]
    congr 1
    have test : fibreCentreCoordinateTest Z W ![t,1,l]=C t-(Z+C l*W) := by simp [fibreCentreCoordinateTest,sub_sub]
    rw [test,Algebra.norm_apply,map_sub π,map_sub (Algebra.lmul ℂ (A ⧸ J)),show H=_ from rfl,LinearMap.eval_charpoly]
    congr 2
    exact ((Algebra.lmul ℂ (A ⧸ J)).commutes t).symm
  intro u
  change eval u (R P)=_
  rw [id,map_mul,eval_C,value]

end
end SquareFreeQuintic
