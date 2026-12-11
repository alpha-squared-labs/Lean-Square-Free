/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicRadialParameters
public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
import SquareFreeQuintic.Geometry.Curves.Poles.CurveProductOrders
import Mathlib.Tactic

/-! The right block on a blowup chart at a cubic coordinate vertex. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
noncomputable section
local notation "E" => RatFunc ℂ
local notation "F" => RatFunc (RatFunc ℂ)
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem inputResidue (m : F) : m.num.coeff 0≠0 ∨ m.denom.coeff 0≠0 := by
  by_contra! both
  obtain ⟨a,b,hab⟩ := RatFunc.isCoprime_num_denom m
  have h := congrArg (constantCoeff : E[X] →+* E) hab
  simp only [map_add,map_mul,map_one,constantCoeff_apply,both.1,both.2,mul_zero,add_zero] at h
  exact zero_ne_one h

/-- Clear denominators directly in the actual branch incidence equations.
After removing the common power of the exceptional parameter, the
cofactor coordinate at the vertex is zero. The other four are governed
by the squares of the first coefficients of the left block and a nonzero
projective pair for the residue of the input. -/
theorem cubicCofactorArc (D : Branch K) (p : Fin 5) (f : K ≃ₐ[ℂ] F)
    (a : Fin 5 → E[X]) (s : F) (sn : s≠0)
    (left : ∀ i, f (D.a i)=s*algebraMap E[X] F (a i))
    (center : ∀ i, (a i).coeff 0=algebraMap ℂ E ((Pi.single p 1 : Fin 5 → ℂ) i))
    (first : ∀ i ≠ p,(a i).coeff 1≠0) :
    ∃ (b : Fin 5 → E[X]) (t : F), t≠0 ∧ (∀ i, f (D.b i)=t*algebraMap E[X] F (b i)) ∧
      (b p).coeff 0=0 ∧ ∃ N L : E,(N≠0 ∨ L≠0) ∧ ∀ i≠p,
        (b i).coeff 0*((a i).coeff 1)^2=N-algebraMap ℂ E (D.θ i)*L := by
  classical
  let : Field F := inferInstance
  let m := f D.n
  let g := algebraMap E[X] F
  let c := algebraMap ℂ E
  let q (i : Fin 5) := m.num-C (c (D.θ i))*m.denom
  let r (i : Fin 5) : E[X] := if i=p then 1 else X
  let t₂ (i : Fin 5) : E[X] := if i=p then X^2 else 1
  have existsFactor (i : Fin 5) : ∃ h : E[X],a i=r i*h := by
    by_cases ip : i=p
    · exact ⟨a i,by simp [r,ip]⟩
    · obtain ⟨h,hh⟩ := X_dvd_iff.mpr (show (a i).coeff 0=0 by
        rw [center i,Pi.single_eq_of_ne ip,map_zero])
      exact ⟨h,by simpa [r,ip] using hh⟩
  choose h hA using existsFactor
  have off (i : Fin 5) (ip : i≠p) : (h i).coeff 0=(a i).coeff 1 := by
    rw [hA i,show r i=X from ite_eq_right ip]
    exact (coeff_X_mul (h i) 0).symm
  have hp : (h p).coeff 0=1 := by
    have val : a p=h p := by simpa [r] using hA p
    rw [←val,center p,Pi.single_eq_same,map_one]
  have hnonzero (i : Fin 5) : (h i).coeff 0≠0 := by
    by_cases ip : i=p
    · simp [ip,hp]
    · rw [off i ip]
      exact first i ip
  let b (i : Fin 5) := t₂ i * q i * ∏ j ∈ univ.erase i,(h j)^2
  let H := ∏ i : Fin 5,(h i)^2
  have factor (i : Fin 5) : b i*(h i)^2=t₂ i*q i*H := by
    dsimp only [b,H]
    rw [mul_assoc,prod_erase_mul _ _ (mem_univ i)]
  have product (i : Fin 5) : (a i)^2*b i=X^2*q i*H := by
    have scale : (r i)^2*t₂ i=X^2 := by
      by_cases ip : i=p <;> simp [r,t₂,ip]
    rw [hA i,mul_pow,show (r i)^2*(h i)^2*b i=(r i)^2*(b i*(h i)^2) by ring,factor i]
    rw [←mul_assoc,←mul_assoc,scale]
  have Hr : H.coeff 0≠0 := by
    change constantCoeff H≠0
    simp only [H,map_prod,map_pow,constantCoeff_apply]
    exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hnonzero i)
  have gInj : Function.Injective g := IsFractionRing.injective E[X] F
  have dg : g m.denom≠0 := (map_ne_zero_iff g gInj).mpr m.denom_ne_zero
  have Hg : g H≠0 := (map_ne_zero_iff g gInj).mpr fun h => Hr (by rw [h,coeff_zero])
  have Xg : g X≠0 := (map_ne_zero_iff g gInj).mpr X_ne_zero
  have value (i : Fin 5) : g (q i)=g m.denom*(m-algebraMap ℂ F (D.θ i)) := by
    have num : g m.num=m*g m.denom := (div_eq_iff dg).mp m.num_div_denom
    simp only [q,map_sub,map_mul,num]
    have Cmap : g (C (c (D.θ i)))=algebraMap ℂ F (D.θ i) := rfl
    rw [Cmap]
    ring
  let δ := (m-algebraMap ℂ F (D.θ 0))*s^2
  have dn : δ≠0 := by
    refine mul_ne_zero ?_ (pow_ne_zero 2 sn)
    have live := f.injective.ne (curveTimeAvoidsRoots D 0)
    simpa only [map_sub,map_zero,AlgEquiv.commutes,m] using live
  let scale := (g X)^2*g m.denom*g H*δ
  have cn : scale≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Xg) dg) Hg) dn
  have right (i : Fin 5) : f (D.b i)=scale⁻¹*g (b i) := by
    apply (eq_inv_mul_iff_mul_eq₀ cn).mpr
    have ag : g (a i)≠0 := by
      intro z
      have u := left i
      rw [z,mul_zero] at u
      exact (D.unitCoords i).1 (f.injective (u.trans (map_zero f).symm))
    have ip := congrArg f (D.incidence i)
    simp only [map_mul,map_sub,map_pow,AlgEquiv.commutes,left,mul_pow] at ip
    change (m-algebraMap ℂ F (D.θ 0))*(s^2*(g (a i))^2)*f (D.b i)=
      m-algebraMap ℂ F (D.θ i) at ip
    have pol := congrArg g (product i)
    simp only [map_mul,map_pow,value] at pol
    apply mul_left_cancel₀ (pow_ne_zero 2 ag)
    dsimp only [scale,δ]
    linear_combination ((g X)^2*g m.denom*g H)*ip-pol
  refine ⟨b,scale⁻¹,inv_ne_zero cn,right,?_,H.coeff 0*m.num.coeff 0,H.coeff 0*m.denom.coeff 0,
    (inputResidue m).imp (mul_ne_zero Hr) (mul_ne_zero Hr),?_⟩
  · change constantCoeff (b p)=0
    simp [b,t₂]
  · intro i ip
    have val := congrArg (constantCoeff : E[X] →+* E) (factor i)
    simp only [map_mul,map_pow,constantCoeff_apply,off i ip] at val
    have one : constantCoeff (t₂ i)=1 := by simp [t₂,ip]
    rw [show (t₂ i).coeff 0=1 from one,one_mul,
      show (q i).coeff 0=m.num.coeff 0-c (D.θ i)*m.denom.coeff 0 by
      change constantCoeff (q i)=_
      simp only [q,map_sub,map_mul,constantCoeff_apply,coeff_C_zero]] at val
    linear_combination val

end
end SquareFreeQuintic
