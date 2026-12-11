/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConic
public import Mathlib.Algebra.Polynomial.Roots
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-! Degree of a homogeneous section on the complete coordinate conic. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section

local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "U" => Polynomial ℂ
local notation "V" => Fin 5 → ℂ

/-- The second parameter chart on the coordinate conic, using `s=1/t`. -/
def quadricTangentConicReciprocalRestriction (i : Fin 5) : B →ₐ[ℂ] U :=
  aeval (quadricTangentConicVector i (1:U) ((Polynomial.X-1)*Polynomial.C (1/2:ℂ)))

private theorem reciprocalRestrictionValue (i : Fin 5) (G : B) (s : ℂ) :
    (quadricTangentConicReciprocalRestriction i G).eval s =
      aeval (quadricTangentConicVector i (1:ℂ) ((s-1)*(1/2:ℂ))) G := by
  change (Polynomial.aeval s : U →ₐ[ℂ] ℂ) (aeval _ G)=_
  rw [comp_aeval_apply]
  apply congrArg (fun x : V => aeval x G)
  have h := tangentConicVectorMap (Polynomial.evalRingHom s) i (1:U)
    ((Polynomial.X-1)*Polynomial.C (1/2:ℂ))
  simpa only [map_one,map_sub,map_mul,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id,Function.comp_def] using h

private theorem conicParameterScale (i : Fin 5) (s u v : ℂ) :
    quadricTangentConicVector i (s*u) (s*v)=s^2 • quadricTangentConicVector i u v := by
  funext j
  change quadricTangentConicBase (s*u) (s*v) (j+(3-i)) = s^2*quadricTangentConicBase u v (j+(3-i))
  generalize j+(3-i)=a
  fin_cases a <;> simp [quadricTangentConicBase] <;> ring

private theorem conicReciprocalReflect (i : Fin 5) {G : B} {k : ℕ} (hom : G.IsHomogeneous k) :
    quadricTangentConicReciprocalRestriction i G = (quadricTangentConicRestriction i G).reflect (2*k) := by
  let L := quadricTangentConicRestriction i G
  have cap : L.natDegree≤2*k := quadricTangentConicRestrictionDegree i hom
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
  intro s sn
  change s≠0 at sn
  change (quadricTangentConicReciprocalRestriction i G).eval s = (L.reflect (2*k)).eval s
  have point : quadricTangentConicVector i (1:ℂ) ((s-1)*(1/2:ℂ)) =
      s^2 • quadricTangentConicAffine i (1/2:ℂ) s⁻¹ := by
    unfold quadricTangentConicAffine
    rw [← conicParameterScale,mul_inv_cancel₀ sn]
    congr 1
    field_simp [sn]
  rw [reciprocalRestrictionValue,point,hom.aeval_smul_of_algebra,smul_eq_mul,← pow_mul,
    ← quadricTangentConicRestrictionValue]
  change s^(2*k)*L.eval s⁻¹=(L.reflect (2*k)).eval s
  let _ : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero sn)
  have reflect := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) s⁻¹ (2*k) L cap
  simp only [invOf_eq_inv,inv_inv,Polynomial.eval₂_id,inv_pow] at reflect
  have quotient : (L.reflect (2*k)).eval s / s^(2*k) = L.eval s⁻¹ := by
    simpa only [div_eq_mul_inv] using reflect
  exact (mul_comm ..).trans ((div_eq_iff (pow_ne_zero (2*k) sn)).mp quotient).symm

/-- The zeros of the homogeneous section on the parameter line have
total order `2*k`, with the omitted point read in the reciprocal chart. -/
theorem quadricTangentConicProjectiveDegree (i : Fin 5) {G : B} {k : ℕ} (hom : G.IsHomogeneous k)
    (live : quadricTangentConicRestriction i G≠0) :
    (quadricTangentConicRestriction i G).roots.card +
      (quadricTangentConicReciprocalRestriction i G).rootMultiplicity 0=2*k := by
  let L := quadricTangentConicRestriction i G
  have cap : L.natDegree≤2*k := quadricTangentConicRestrictionDegree i hom
  have finite : L.roots.card=L.natDegree := (IsAlgClosed.splits L).natDegree_eq_card_roots.symm
  have atInfinity : (L.reflect (2*k)).natTrailingDegree=2*k-L.natDegree := by
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [Polynomial.coeff_reflect,Polynomial.revAt_le (Nat.sub_le _ _),Nat.sub_sub_self cap,
        Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr live
    · apply Polynomial.le_natTrailingDegree (Polynomial.reflect_eq_zero_iff.not.mpr live)
      intro m hm
      rw [Polynomial.coeff_reflect,Polynomial.revAt_le (by omega : m≤2*k)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := L) (by omega)
  rw [conicReciprocalReflect i hom,Polynomial.rootMultiplicity_eq_natTrailingDegree',atInfinity]
  change L.roots.card+(2*k-L.natDegree)=2*k
  omega

end
end SquareFreeQuintic
