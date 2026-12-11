/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricPencilRestriction
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPencilRulingDegree
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! Restricting the tangent time pencil to a straightened coordinate conic. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "U" => Polynomial ℂ

/-- On a coordinate conic made affine-linear by the Segre chart, both
parameters are scalar multiples of the same affine variable. -/
def quadricTangentTrace (v : Fin 2 → ℂ) : A →ₐ[ℂ] U :=
  aeval fun i => Polynomial.C (v i)*Polynomial.X

private theorem tangentTraceKernel (v : Fin 2 → ℂ) (first : v 0≠0) (P : A)
    (dead : quadricTangentTrace v P=0) :
    X 1-C (v 1/v 0)*X 0∣P := by
  let r := v 1/v 0
  let add : A →ₐ[ℂ] A := aeval (![X 0,X 1+C r*X 0] : Fin 2 → A)
  let sub : A →ₐ[ℂ] A := aeval (![X 0,X 1-C r*X 0] : Fin 2 → A)
  let scale : U →ₐ[ℂ] U := Polynomial.aeval (Polynomial.C (v 0)*Polynomial.X)
  have cancel : sub.comp add=AlgHom.id ℂ A := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [add,sub,AlgHom.comp_apply]
  have eval : scale.comp ((quadricPencilRestrict 0 0).comp add) = quadricTangentTrace v := by
    have rEq : r*v 0=v 1 := div_mul_cancel₀ _ first
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · simp [scale,add,quadricPencilRestrict,quadricTangentTrace,AlgHom.comp_apply]
    · simp only [scale,add,quadricPencilRestrict,quadricTangentTrace,AlgHom.comp_apply,aeval_X]
      change Polynomial.aeval (Polynomial.C (v 0)*Polynomial.X)
        (aeval _ (X 1+C r*X 0))=Polynomial.C (v 1)*Polynomial.X
      rw [map_add,map_mul,aeval_C,aeval_X,aeval_X]
      simp only [show (1:Fin 2)≠0 by decide,ite_false,ite_true,Polynomial.C_0,Polynomial.algebraMap_eq]
      change Polynomial.aeval (Polynomial.C (v 0)*Polynomial.X)
        (0+Polynomial.C r*Polynomial.X)=_
      rw [zero_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.algebraMap_eq,
        ← mul_assoc,← Polynomial.C_mul,rEq]
  have nonconstant : Polynomial.C (v 0)*Polynomial.X ≠
      Polynomial.C ((Polynomial.C (v 0)*Polynomial.X).coeff 0) := by
    intro eq
    have h := congrArg (fun f : U => f.coeff 1) eq
    exact first (by simpa [Polynomial.coeff_C_mul,Polynomial.coeff_C] using h)
  have zero : quadricPencilRestrict 0 0 (add P)=0 := by
    have h : scale (quadricPencilRestrict 0 0 (add P))=0 :=
      (AlgHom.congr_fun eval P).trans dead
    change (quadricPencilRestrict 0 0 (add P)).comp (Polynomial.C (v 0)*Polynomial.X)=0 at h
    exact (Polynomial.comp_eq_zero_iff.mp h).resolve_right (fun h => nonconstant h.2)
  have div := (quadricPencilRestrictZero 0 1 (by decide) 0 (add P)).mp zero
  have factor : sub (X 1-C 0)=X 1-C r*X 0 := by simp [sub]
  have result := map_dvd sub div
  rw [factor,show sub (add P)=P from AlgHom.congr_fun cancel P] at result
  exact result

private theorem tangentTraceDegree (v : Fin 2 → ℂ) (L : A) :
    (quadricTangentTrace v L).natDegree ≤ L.degreeOf 0+L.degreeOf 1 := by
  have le : (quadricTangentTrace v L).natDegree ≤ L.totalDegree := by
    simpa only [quadricTangentTrace,aeval_def,Polynomial.algebraMap_eq,RingHom.comp_id,
      Pi.zero_apply,Polynomial.C_0,zero_add,coe_eval₂Hom] using
      L.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id ℂ) 0 v
  apply le.trans
  classical
  rw [totalDegree]
  refine Finset.sup_le fun b hb => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
  exact Nat.add_le_add (le_degreeOf_of_mem_support 0 hb) (le_degreeOf_of_mem_support 1 hb)

set_option maxHeartbeats 1450000 in
/-- The two end tangencies contribute four each, and the central
intersection contributes two, to the actual primitive time denominator. -/
theorem quadricTangentTraceDegreeLower (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (a : Fin 5 → A) (N L : A) (prim : IsRelPrime N L)
    (square : ∀ i, (a i)^2∣N-C (θ i)*L) (ρ : Equiv.Perm (Fin 5))
    (v : Fin 2 → ℂ) (first : v 0≠0) :
    let t := quadricTangentTrace v
    t (a (ρ 3))=0 →
    (Polynomial.X-Polynomial.C (1:ℂ))^2∣t (a (ρ 0)) →
    (Polynomial.X-Polynomial.C (-1:ℂ))^2∣t (a (ρ 1)) →
    (Polynomial.X : U)∣t (a (ρ 2)) →
    10≤(t L).natDegree ∧ (t L).natDegree≤L.degreeOf 0+L.degreeOf 1 := by
  intro t onConic left right middle
  let u := ρ 3
  let l : A := X 1-C (v 1/v 0)*X 0
  have vanish : t (N-C (θ u)*L)=0 := by
    obtain ⟨P,hP⟩ := square u
    rw [hP,map_mul,map_pow,show t (a u)=0 from onConic,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
  have ratio : t N=Polynomial.C (θ u)*t L := by
    rw [map_sub,map_mul,show t (C (θ u))=Polynomial.C (θ u) from t.commutes _] at vanish
    exact sub_eq_zero.mp vanish
  have nonzero : t L≠0 := by
    intro zero
    have num : t N=0 := by rw [ratio,zero,mul_zero]
    have unit : IsUnit l := prim (tangentTraceKernel v first N num) (tangentTraceKernel v first L zero)
    have zeroUnit := unit.map (aeval (0:Fin 2 → ℂ) : A →ₐ[ℂ] ℂ)
    have atZero : (aeval (0:Fin 2 → ℂ) : A →ₐ[ℂ] ℂ) l=0 := by simp [l]
    exact not_isUnit_zero (atZero ▸ zeroUnit)
  have others (j : Fin 5) (ne : (3:Fin 5)≠j) : (t (a (ρ j)))^2∣t L := by
    have h := map_dvd t (square (ρ j))
    have coeff (i : Fin 5) : t (C (θ i))=Polynomial.C (θ i) := t.commutes _
    rw [map_pow,map_sub,map_mul,coeff,ratio,← sub_mul,← Polynomial.C_sub] at h
    exact ((IsUnit.mk0 _ (sub_ne_zero.mpr (distinct.ne (ρ.injective.ne ne)))).map Polynomial.C).dvd_mul_left.mp h
  let roots : Fin 3 → ℂ := ![1,-1,0]
  let orders : Fin 3 → ℕ := ![4,4,2]
  have injective : Function.Injective roots := by
    intro j k eq
    fin_cases j <;> fin_cases k <;> first | rfl | norm_num [roots] at eq
  let f (j : Fin 3) := (Polynomial.X-Polynomial.C (roots j))^(orders j)
  have each (j : Fin 3) : f j∣t L := by
    fin_cases j
    · change (Polynomial.X-Polynomial.C (1:ℂ))^4∣t L
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact (pow_dvd_pow_of_dvd left 2).trans (others 0 (by decide))
    · change (Polynomial.X-Polynomial.C (-1:ℂ))^4∣t L
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact (pow_dvd_pow_of_dvd right 2).trans (others 1 (by decide))
    · change (Polynomial.X-Polynomial.C (0:ℂ))^2∣t L
      rw [Polynomial.C_0,sub_zero]
      exact (pow_dvd_pow_of_dvd middle 2).trans (others 2 (by decide))
  have div : (∏ j,f j)∣t L := Fintype.prod_dvd_of_coprime
    (fun j k ne => (Polynomial.pairwise_coprime_X_sub_C injective ne).pow) each
  have monic (i : Fin 3) : (f i).Monic := (Polynomial.monic_X_sub_C _).pow _
  have d : (∏ j,f j).natDegree=10 := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => (monic j).ne_zero)]
    simp only [f,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
    rfl
  exact ⟨d ▸ Polynomial.natDegree_le_of_dvd div nonzero,tangentTraceDegree v L⟩

end
end SquareFreeQuintic
