/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalLayers
import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveParameterHilbert
import all SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
import Mathlib.Tactic

/-! The cofactor degree of an omitted vertex in the mixed Hilbert comparison. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Submodule Finset
noncomputable section

local notation "E" => RatFunc ℂ

private theorem linearSpanOfDeterminant (u v : Fin 5 → ℂ) (S : Finset (Fin 5))
    (i j : Fin 5) (hi : i∈S) (hj : j∈S) (det : u i*v j-v i*u j≠0) :
    span ℂ (Set.range (fun k => if k∈S then C (u k)+C (v k)*X else 0))=degreeLE ℂ 1 := by
  classical
  let a (k : Fin 5) : ℂ[X] := if k∈S then C (u k)+C (v k)*X else 0
  let W := span ℂ (Set.range a)
  let Δ := u i*v j-v i*u j
  change W=degreeLE ℂ 1
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    have bound : (a k).natDegree≤1 := by
      by_cases hk : k∈S
      · simp only [a,hk,ite_true]
        apply natDegree_add_le_of_degree_le (by simp)
        simpa only [pow_one] using natDegree_C_mul_X_pow_le (v k) 1
      · simp [a,hk]
    exact mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp bound)
  · have incI : C (u i)+C (v i)*X∈W := by
      have mem : a i∈W := subset_span (Set.mem_range_self i)
      rwa [show a i=C (u i)+C (v i)*X by simp [a,hi]] at mem
    have incJ : C (u j)+C (v j)*X∈W := by
      have mem : a j∈W := subset_span (Set.mem_range_self j)
      rwa [show a j=C (u j)+C (v j)*X by simp [a,hj]] at mem
    have oneEq : C Δ=C (v j)*(C (u i)+C (v i)*X)-C (v i)*(C (u j)+C (v j)*X) := by
      simp only [Δ,map_sub,map_mul]
      ring
    have xEq : C Δ*X=C (u i)*(C (u j)+C (v j)*X)-C (u j)*(C (u i)+C (v i)*X) := by
      simp only [Δ,map_sub,map_mul]
      ring
    have oneMem : (1:ℂ[X])∈W := by
      have inc : C Δ∈W := by
        have mem := sub_mem (smul_mem W (v j) incI) (smul_mem W (v i) incJ)
        rwa [smul_eq_C_mul,smul_eq_C_mul,←oneEq] at mem
      have val := smul_mem W Δ⁻¹ inc
      rwa [smul_eq_C_mul,←map_mul,inv_mul_cancel₀ det,map_one] at val
    have xMem : (X:ℂ[X])∈W := by
      have inc : C Δ*X∈W := by
        have mem := sub_mem (smul_mem W (u i) incJ) (smul_mem W (u j) incI)
        rwa [smul_eq_C_mul,smul_eq_C_mul,←xEq] at mem
      have val := smul_mem W Δ⁻¹ inc
      rwa [smul_eq_C_mul,←mul_assoc,←map_mul,inv_mul_cancel₀ det,map_one,one_mul] at val
    change degreeLE ℂ ((1:ℕ):WithBot ℕ)≤W
    rw [degreeLE_eq_span_X_pow]
    apply span_le.mpr
    intro f hf
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hf
    have small : k<2 := Finset.mem_range.mp hk
    interval_cases k
    · simpa using oneMem
    · simpa using xMem

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The three retained first forms span the complete linear system on the
exceptional line. Beyond a fixed transverse order the local residue dimension
is exactly `k+n*d+1` for a cofactor system of degree `d`. -/
theorem cubicExceptionalLayerDegree (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p)
    (I : Fin 3 ↪ Fin 5) (omitted : p∉univ.image I) {d : ℕ}
    (R : CubicExceptionalCofactorSystem Q d) :
    ∃ M,∀ k≥M,∀ n,biHilbert
      (cubicRetainedLeft (fun i => (Q.left i).coeff 1) (univ.image I))
      (fun i => (Q.right i).coeff 0) k n=k+n*d+1 := by
  classical
  let : Field E := inferInstance
  let S := univ.image I
  have member (i : Fin 3) : I i∈S := Finset.mem_image_of_mem _ (mem_univ _)
  have np (i : Fin 3) : I i≠p := fun eq => omitted (eq ▸ member i)
  obtain ⟨u,v,forms,minors⟩ := Q.leftLinearForm
  let a (k : Fin 5) : ℂ[X] := if k∈S then C (u k)+C (v k)*X else 0
  have linear : span ℂ (Set.range a)=degreeLE ℂ 1 := by
    rcases minors (I 0) (I 1) (I 2) (np 0) (np 1) (np 2)
      (I.injective.ne (by decide)) (I.injective.ne (by decide)) (I.injective.ne (by decide)) with h|h|h
    · exact linearSpanOfDeterminant u v S _ _ (member 0) (member 1) h
    · exact linearSpanOfDeterminant u v S _ _ (member 0) (member 2) h
    · exact linearSpanOfDeterminant u v S _ _ (member 1) (member 2) h
  obtain ⟨M,hilbert⟩ := curvePolynomialGraphHilbert a R.coordinate d linear R.bound R.exactDegree R.noCommonRoot
  let f : ℂ[X] →ₐ[ℂ] E := IsScalarTower.toAlgHom ℂ ℂ[X] E
  let A := cubicRetainedLeft (fun i => (Q.left i).coeff 1) S
  have left (i : Fin 5) : f (a i)=1*A i := by
    by_cases h : i∈S
    · have apart : i≠p := fun eq => omitted (eq ▸ h)
      change f (a i)=1*cubicRetainedLeft (fun j => (Q.left j).coeff 1) S i
      simp only [one_mul,cubicRetainedLeft,h,ite_true,forms i apart]
      simp only [a,h,ite_true,f,IsScalarTower.coe_toAlgHom',map_add,map_mul,
        RatFunc.algebraMap_X,RatFunc.algebraMap_C,←RatFunc.algebraMap_eq_C]
    · simp [a,A,cubicRetainedLeft,h]
  refine ⟨M,fun k hk n => ?_⟩
  have same := biHilbertScaledImage f (RatFunc.algebraMap_injective ℂ) a R.coordinate A
    (fun i => (Q.right i).coeff 0) 1 R.scale one_ne_zero R.scale_ne left R.value k n
  exact same.symm.trans (hilbert k hk n)

end
end SquareFreeQuintic
