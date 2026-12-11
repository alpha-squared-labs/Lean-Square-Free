/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentCentreOverlap
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentCentreLengths
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicSum
import Mathlib.Data.ENat.BigOperators
import Mathlib.Tactic

/-! Choosing which two root members to use at each point of the tangent quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "Point" => Fin 2 → ℂ

private theorem centreCoordinateZero (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (k j : Fin 5) (pivot : E (quadricTangentLeftVector ρ c (quadricTangentCentreVector k)) 3≠0) :
    eval (quadricTangentCentrePoint ρ c E k)
      (quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ j))=0 ↔ j≠k ∧ j≠k+1 := by
  let i := k+3
  have mid : i+2=k := by dsimp [i]; fin_cases k <;> decide
  have param : quadricTangentConicParameter false i (1/2:ℂ) 0=(-1/4:ℂ) • quadricTangentCentreVector k := by
    simpa only [mid] using (conicCentreParameters i).2.1
  obtain ⟨nz,point⟩ := projectiveCentrePoint ρ c E i k 0 (-1/4) (by norm_num) pivot param
  have shape := parameterSegreAffine ρ c live E d model i (some 0) nz
  change segreAffineCoordinates (quadricTangentProjectiveSegre ρ c E i (some 0))=
    quadricTangentCentrePoint ρ c E k at point
  rw [point,show quadricTangentProjectiveParameter i (some 0)=_ from param] at shape
  let p := quadricTangentCentrePoint ρ c E k
  let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ j)
  let z := quadricTangentConicSegre ρ c E false i 0
  have h := congrFun shape j
  have atPoint := quadricChartCoordinateValue 1 (quadricTangentCoordinateFrame ρ) c E (ρ j) p
  change aeval p a=cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c (E.symm (quadricAffineSegrePoint p)) (ρ j) at atPoint
  change (-1/4:ℂ)*quadricTangentCentreVector k j=z 3*(c (ρ j)*
    cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c (E.symm (quadricAffineSegrePoint p)) (ρ j)) at h
  rw [←atPoint,aeval_eq_eval] at h
  change eval p a=0 ↔ _
  have gain : z 3 * c (ρ j)≠0 := mul_ne_zero nz (live _)
  have unit : (-1/4:ℂ)≠0 := by norm_num
  rw [←mul_assoc] at h
  rw [← (mul_eq_zero_iff_left gain),←h,mul_eq_zero_iff_left unit]
  have neq : k≠k+1 := by fin_cases k <;> decide
  by_cases e : j=k
  · subst j
    simp [quadricTangentCentreVector,neq]
  · by_cases e' : j=k+1 <;> simp [quadricTangentCentreVector,e,e']

private theorem positivePairChoice (q₀ q₁ q₂ : ℕ) (h₀ : 4≤q₀) (h₁ : 2≤q₁) (h₂ : 4≤q₂)
    (total : q₀+q₁+q₂≤12) : q₁=2 ∨ q₀=4 ∨ q₂=4 := by omega

set_option maxHeartbeats 1300000 in
/-- The sum of the overlap allowances is at most sixty. At each point two
actual root members suffice for the local inequality in the colength bound. -/
theorem quadricTangentCentrePairBudget (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (L : A) (pivots : ∀ k, E (quadricTangentLeftVector ρ c (quadricTangentCentreVector k)) 3≠0) :
    let a (i : Fin 5) := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)
    let P := quadricTangentCentrePoint ρ c E
    let len (p : Point) (i : Fin 5) := planeAffinePointLength p (a i) L
    (∀ k, ∃ u v w : ℕ, len (P k) (k+2)=(u:ℕ∞) ∧ len (P k) (k+3)=(v:ℕ∞) ∧
      len (P k) (k+4)=(w:ℕ∞) ∧ 4≤u ∧ 2≤v ∧ 4≤w ∧ u+v+w≤12) →
    ∃ penalty : Point → ℕ, (∀ T : Finset Point, ∑ p ∈ T, penalty p≤60) ∧
      ∀ p, ∃ (i j : Fin 5), i≠j ∧ planeAffinePointLength p (a i) (a j)≠⊤ ∧
        (∑ k, 2 • len p k)+4 • planeAffinePointLength p (a i) (a j) ≤
          2 • len p i+2 • len p j+(penalty p:ℕ∞) := by
  classical
  intro a P len centres
  let extra (p : Point) : ℕ := if p∈Set.range P then 12 else 0
  refine ⟨extra,fun T => ?_,fun p => ?_⟩
  · have covers : T.filter (· ∈ Set.range P) ⊆ univ.image P := by
      intro p hp
      obtain ⟨i,rfl⟩ := (mem_filter.mp hp).2
      exact mem_image_of_mem P (mem_univ i)
    have count : (T.filter (· ∈ Set.range P)).card≤5 :=
      (card_le_card covers).trans (card_image_le.trans (by simp))
    dsimp only [extra]
    rw [←sum_filter,sum_const]
    exact Nat.mul_le_mul_right 12 count
  · by_cases atCentre : p∈Set.range P
    · obtain ⟨k,rfl⟩ := atCentre
      have small : extra (P k)=12 := by simp [extra]
      have z₀ : len (P k) k=0 := planeAffinePointLengthOff (fun e =>
        ((centreCoordinateZero ρ c live E d model k k (pivots k)).mp e.1).1 rfl)
      have z₁ : len (P k) (k+1)=0 := planeAffinePointLengthOff (fun e =>
        ((centreCoordinateZero ρ c live E d model k (k+1) (pivots k)).mp e.1).2 rfl)
      obtain ⟨u,v,w,eu,ev,ew,hu,hv,hw,tot⟩ := centres k
      have sum : (∑ j, 2 • len (P k) j) = ((2*(u+v+w):ℕ):ℕ∞) := by
        rw [← Equiv.sum_comp (Equiv.addLeft k) (fun j => 2 • len (P k) j)]
        change (∑ j : Fin 5, 2 • len (P k) (k+j))=_
        simp only [Fin.sum_univ_five,add_zero,z₀,z₁,eu,ev,ew,Nat.cast_mul,Nat.cast_add,
          nsmul_eq_mul,mul_add,mul_zero,zero_add]
      obtain ⟨first,last,ends⟩ := quadricTangentCentreCrossLengths ρ c live E d dn model pivots k
      have pair (i j : Fin 5) (x y bound : ℕ) (ij : i≠j) (hx : len (P k) i=(x:ℕ∞))
          (hy : len (P k) j=(y:ℕ∞))
          (cap : planeAffinePointLength (P k) (a i) (a j)≤(bound:ℕ∞))
          (number : 2*(u+v+w)+4*bound≤2*x+2*y+12) :
          planeAffinePointLength (P k) (a i) (a j)≠⊤ ∧
          (∑ j, 2 • len (P k) j)+4 • planeAffinePointLength (P k) (a i) (a j) ≤
            2 • len (P k) i+2 • len (P k) j+(extra (P k):ℕ∞) := by
        refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) cap,?_⟩
        rw [sum,small,hx,hy]
        refine (add_le_add le_rfl (smul_le_smul_of_nonneg_left cap (Nat.zero_le _))).trans ?_
        simp only [nsmul_eq_mul,←ENat.natCast_mul,←ENat.natCast_add]
        exact_mod_cast number
      rcases positivePairChoice u v w hu hv hw tot with h|h|h
      · have ne : k+2≠k+4 := by fin_cases k <;> decide
        exact ⟨k+2,k+4,ne,pair _ _ u w 2 ne eu ew (by simpa using ends) (by omega)⟩
      · have ne : k+3≠k+4 := by fin_cases k <;> decide
        exact ⟨k+3,k+4,ne,pair _ _ v w 1 ne ev ew (by simpa using last.le) (by omega)⟩
      · have ne : k+2≠k+3 := by fin_cases k <;> decide
        exact ⟨k+2,k+3,ne,pair _ _ u v 1 ne eu ev (by simpa using first.le) (by omega)⟩
    · have off (i j : Fin 5) (ne : i≠j) :
          ¬(eval p (a i)=0 ∧ eval p (a j)=0) := fun e => atCentre
        (quadricTangentCoordinatePairCentre ρ c live E d dn model i j ne p e.1 e.2 pivots)
      have select (i j : Fin 5) (ne : i≠j) (s : (∑ k, 2 • len p k)≤2 • len p i+2 • len p j) :
          planeAffinePointLength p (a i) (a j)≠⊤ ∧
          (∑ k, 2 • len p k)+4 • planeAffinePointLength p (a i) (a j)≤
            2 • len p i+2 • len p j+(extra p:ℕ∞) := by
        rw [planeAffinePointLengthOff (off i j ne),show extra p=0 from ite_eq_right atCentre]
        simpa using s
      by_cases hit : ∃ i, eval p (a i)=0
      · obtain ⟨i,hi⟩ := hit
        have ne : i≠i+1 := by fin_cases i <;> decide
        have vanish (j : Fin 5) (ji : j≠i) : len p j=0 :=
          planeAffinePointLengthOff (fun e => off i j ji.symm ⟨hi,e.1⟩)
        have one : (∑ k, 2 • len p k)=2 • len p i :=
          sum_eq_single i (fun j _ ji => by rw [vanish j ji,nsmul_zero]) (by simp)
        exact ⟨i,i+1,ne,select _ _ ne (by rw [one,vanish _ ne.symm,nsmul_zero,add_zero])⟩
      · have vanish (i : Fin 5) : len p i=0 := planeAffinePointLengthOff (fun e => hit ⟨i,e.1⟩)
        exact ⟨0,1,by decide,select 0 1 (by decide) (by simp [vanish])⟩

end
end SquareFreeQuintic
