/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreBinaryIncidence
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowProjection
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentrePlaneChowForm
import Mathlib.Tactic

/-! Binary equations on the ten ordinary affine charts of the Grassmannian of lines. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The signed minor evaluated on a genuine line frame. -/
theorem fibreCentreOrientedValue (v w : Fin 5 → ℂ) (i j : Fin 5) :
    eval (fibreCentreMinors v w) (fibreCentreOrientedMinor i j) = v i*w j-w i*v j := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · simp [fibreCentreOrientedMinor,lt,fibreCentreMinors]
  · simp [fibreCentreOrientedMinor,mul_comm]
  · simp [fibreCentreOrientedMinor,gt,gt.not_gt,fibreCentreMinors]; ring

/-- An independent pair has at least one live minor. -/
theorem fibreCentreLiveMinor (v w : Fin 5 → ℂ)
    (ind : ∀ a b : ℂ, a • v+b • w=0 → a=0 ∧ b=0) :
    ∃ i j, v i*w j-w i*v j ≠ 0 := by
  by_contra! van
  have vi (i : Fin 5) : v i = 0 := by
    have rel : w i • v+(-v i) • w=0 := by
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      linear_combination -(van i j)
    exact neg_eq_zero.mp (ind _ _ rel).2
  exact one_ne_zero (ind 1 0 (by simpa only [one_smul,zero_smul,add_zero] using (show v=0 from funext vi))).1

/-- On a live chart, restricting ambient polynomials to the binary line is
surjective. The two pivot coordinates restrict to scaled coordinate variables. -/
theorem fibreCentrePivotSurjective (v w : Fin 5 → ℂ) (i j : Fin 5) (D : ℂ)
    (unit : D ≠ 0) (vi : v i=D) (wi : w i=0) (vj : v j=0) (wj : w j=D) :
    Function.Surjective (fibreCentreBinaryRestriction v w) := by
  let ρ := fibreCentreBinaryRestriction v w
  let σ := aeval (R := ℂ) ![C D⁻¹*X i,C D⁻¹*X j]
  have eqn : ρ.comp σ = AlgHom.id ℂ A₂ := by
    apply algHom_ext
    intro k
    fin_cases k <;>
      simp [ρ,σ,fibreCentreBinaryRestriction,vi,wi,vj,wj,←mul_assoc] <;>
      rw [←map_mul,inv_mul_cancel₀ unit,map_one]
  exact fun p => ⟨σ p,DFunLike.congr_fun eqn p⟩

/-- A change of binary parameters on the chart with pivot minor D preserves
the existence of a nonzero point on the cone, in both directions. -/
theorem fibreCentrePivotIncidence (I : Ideal A₅) (v w : Fin 5 → ℂ) (i j : Fin 5)
    (live : v i*w j-w i*v j ≠ 0) :
    let V := fun k => v k*w j-w k*v j
    let W := fun k => v i*w k-w i*v k
    (∃ z : Fin 2 → ℂ, z ≠ 0 ∧ ∀ F∈I, aeval (z 0 • V+z 1 • W) F=0) ↔
      ∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ ∀ F∈I, aeval (a • v+b • w) F=0 := by
  intro V W
  let D := v i*w j-w i*v j
  have expand (s t : ℂ) :
      s • V+t • W=(s*w j-t*w i) • v+(t*v i-s*v j) • w := by
    funext k
    simp only [V,W,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · rintro ⟨z,hz,lies⟩
    refine ⟨_,_,?_,fun F hF => (expand (z 0) (z 1)) ▸ lies F hF⟩
    by_contra! pair
    apply hz
    funext k
    fin_cases k
    · apply (mul_eq_zero.mp (show z 0*D=0 by
        dsimp [D]; linear_combination v i*pair.1 + w i*pair.2)).resolve_right live
    · apply (mul_eq_zero.mp (show z 1*D=0 by
        dsimp [D]; linear_combination v j*pair.1 + w j*pair.2)).resolve_right live
  · rintro ⟨a,b,nonzero,lies⟩
    let s := (a*v i+b*w i)/D
    let t := (a*v j+b*w j)/D
    have first : s*w j-t*w i=a := by
      dsimp only [s,t]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,div_eq_iff (show D≠0 from live)]
      dsimp only [D]; ring
    have second : t*v i-s*v j=b := by
      dsimp only [s,t]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,div_eq_iff (show D≠0 from live)]
      dsimp only [D]; ring
    refine ⟨![s,t],?_,?_⟩
    · intro zero
      have hs : s=0 := congrFun zero 0
      have ht : t=0 := congrFun zero 1
      simp [hs,ht] at first second
      exact nonzero.elim (fun h => h first.symm) (fun h => h second.symm)
    · change ∀ F∈I, aeval (s • V+t • W) F=0
      rwa [expand,first,second]

/-- The binary restriction over the ring of Plücker coordinates on a chart,
without division by the pivot minor. -/
def fibreCentrePluckerBinary (i j : Fin 5) (F : A₅) : MvPolynomial (Fin 2) Pl :=
  eval₂Hom (C.comp (C : ℂ →+* Pl))
    (fun k => C (fibreCentreOrientedMinor k j)*X 0 + C (fibreCentreOrientedMinor i k)*X 1) F

/-- A specialization of the coefficient ring commutes with binary restriction,
even for a tuple not satisfying the Plücker relations. -/
theorem fibreCentrePluckerBinarySpecialize (p : FibreCentrePluckerIndex → ℂ) (i j : Fin 5) (F : A₅) :
    map (eval p) (fibreCentrePluckerBinary i j F) =
      fibreCentreBinaryRestriction (fun k => eval p (fibreCentreOrientedMinor k j))
        (fun k => eval p (fibreCentreOrientedMinor i k)) F := by
  unfold fibreCentrePluckerBinary fibreCentreBinaryRestriction
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F k ih => simp only [map_mul,map_add,eval₂Hom_X',aeval_X,map_X,map_C,ih]

/-- On genuine line coordinates the two columns are the explicit determinant
combinations of the original vectors. -/
theorem fibreCentrePluckerBinaryValue (v w : Fin 5 → ℂ) (i j : Fin 5) (F : A₅) :
    map (eval (fibreCentreMinors v w)) (fibreCentrePluckerBinary i j F) =
      fibreCentreBinaryRestriction (fun k => v k*w j-w k*v j) (fun k => v i*w k-w i*v k) F := by
  simp only [fibreCentrePluckerBinarySpecialize,fibreCentreOrientedValue]

end
end SquareFreeQuintic
