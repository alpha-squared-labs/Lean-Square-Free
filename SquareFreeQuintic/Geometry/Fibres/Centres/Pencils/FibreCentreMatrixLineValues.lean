/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreMatrixPlaneFrame
import Mathlib.Tactic

/-! Relating the two dual-plane evaluations to the minors of three given columns. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Express three columns annihilated by the chosen pair in the oriented
frame, and read their two adjacent lines in the original Plücker coordinates. -/
theorem fibreCentreMatrixLineValues (F : Matrix (Fin 5) (Fin 5) ℂ) (inv : IsUnit F.det)
    (S : Matrix (Fin 5) (Fin 3) ℂ) (ker : ∀ c,(F*S) 1 c=0 ∧ (F*S) 2 c=0)
    (b : Fin 3 → Fin 5 → ℂ) (basis : b=![fun j => F⁻¹ j 0,fun j => -F⁻¹ j 3,fun j => -F⁻¹ j 4])
    (Q G : Pl) (prop : let R := aeval (R := ℂ) (fibreCentreLineRestriction b)
      ∀ u v : Fin 3 → ℂ,eval u (R Q)*eval v (R G)=eval u (R G)*eval v (R Q)) :
    let l := fibreCentreMinors (S.col 0) (S.col 1)
    let m := fibreCentreMinors (S.col 1) (S.col 2)
    eval l Q*eval m G=eval l G*eval m Q := by
  let T := F*S
  let v (c : Fin 3) := ![T 0 c,-T 3 c,-T 4 c]
  have reconstruct (c j) : (∑ k,v c k*b k j)=S j c := by
    have e : F⁻¹*T=S := by dsimp only [T]; rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul F inv,Matrix.one_mul]
    have eqn := congrFun (congrFun e j) c
    change (∑ k,F⁻¹ j k*T k c)=S j c at eqn
    rw [←eqn]
    have h1 : T 1 c=0 := (ker c).1
    have h2 : T 2 c=0 := (ker c).2
    simp [basis,v,Fin.sum_univ_succ,h1,h2]
    ring
  let d (c k : Fin 3) := ![v c 1*v k 2-v c 2*v k 1,v c 2*v k 0-v c 0*v k 2,v c 0*v k 1-v c 1*v k 0]
  let R := aeval (R := ℂ) (fibreCentreLineRestriction b)
  have val (c k : Fin 3) (P : Pl) : eval (d c k) (R P)=eval (fibreCentreMinors (S.col c) (S.col k)) P := by
    change aeval (d c k) (R P)=_
    rw [comp_aeval_apply]
    apply congrArg (fun m => aeval (R := ℂ) m P)
    funext s
    have e := fibreCentreLineMinor b (v c) (v k) s
    simpa only [reconstruct,fibreCentreMinors,Matrix.col_apply,d] using e
  have h := prop (d 0 1) (d 1 2)
  change eval _ (R Q)*eval _ (R G)=eval _ (R G)*eval _ (R Q) at h
  simpa only [val] using h

end
end SquareFreeQuintic
