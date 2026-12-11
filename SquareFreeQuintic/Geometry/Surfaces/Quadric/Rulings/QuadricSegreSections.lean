/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineBoxLift
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreRuling
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! Homogeneous sections and the common affine Segre chart. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "W" => Fin 4 → ℂ
local notation "U" => Polynomial ℂ

/-- Dehomogenization on the actual Segre chart with fourth coordinate one. -/
def quadricSegreDehomogenize : P →ₐ[ℂ] A := aeval (quadricAffineSegrePoint (X : Fin 2 → A))

/-- Every polynomial of separate degrees at most `n` is the restriction of
a homogeneous section of degree `n` in the four Segre coordinates. -/
theorem quadricSegreHomogeneousLift (F : A) (n : ℕ) (cap : ∀ j, F.degreeOf j ≤ n) :
    ∃ H : P, H.IsHomogeneous n ∧ quadricSegreDehomogenize H = F := by
  let π : Fin 5 ⊕ Fin 5 → Fin 4 := Sum.elim (Fin.lastCases 0 id) (fun _ => 0)
  let φ := quadricSegreDehomogenize.comp (rename π)
  have basis (j : Fin 4) : quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))) := by
    apply Submodule.subset_span
    refine ⟨j.castSucc,?_⟩
    simp [φ,π,quadricSegreDehomogenize]
  have box := (quadricAffineBoxMem F n n).mpr ⟨cap 0,cap 1⟩
  obtain ⟨G,graded,value⟩ := Submodule.mem_map.mp (quadricAffineBoxLift φ basis n box)
  have split := (bidegree_iff_coneWeight G).mpr graded
  have hom : G.IsHomogeneous n := by
    intro m hm
    have d := split m (mem_support_iff.mpr hm)
    change Finsupp.weight (fun _ : Fin 5 ⊕ Fin 5 => (1:ℕ)) m = n
    rw [← Finsupp.degree_eq_weight_one]
    change m.sum (fun _ e => e) = n
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_sum_type,d.1,d.2]
    exact Nat.add_zero n
  exact ⟨rename π G,hom.rename_isHomogeneous,value⟩

private theorem segreDehomogenizeValue (G : P) (x : Fin 2 → ℂ) :
    aeval x (quadricSegreDehomogenize G) = aeval (quadricAffineSegrePoint x) G := by
  rw [quadricSegreDehomogenize,comp_aeval_apply]
  apply congrArg (fun v : W => aeval v G)
  funext j
  exact evaluateChartPoint 1 x j

/-- Pulling back the affine polynomial to a lifted point uses the same
power of the fourth homogeneous coordinate for every section of degree `n`. -/
theorem quadricSegreHomogeneousEval {G : P} {n : ℕ} (hom : G.IsHomogeneous n)
    (z : W) (det : z 0*z 3=z 1*z 2) (live : z 3≠0) :
    aeval z G = z 3^n * aeval (![z 1/z 3,z 2/z 3] : Fin 2 → ℂ) (quadricSegreDehomogenize G) := by
  let x : Fin 2 → ℂ := ![z 1/z 3,z 2/z 3]
  rw [segreDehomogenizeValue]
  have eq : z = z 3 • quadricAffineSegrePoint x := by
    funext j
    fin_cases j
    · change z 0=z 3*(z 1/z 3*(z 2/z 3))
      field_simp [live]
      linear_combination det
    · change z 1=z 3*(z 1/z 3)
      exact (mul_div_cancel₀ _ live).symm
    · change z 2=z 3*(z 2/z 3)
      exact (mul_div_cancel₀ _ live).symm
    · change z 3=z 3*1
      rw [mul_one]
  conv_lhs => rw [eq]
  rw [hom.aeval_smul_of_algebra,smul_eq_mul]

set_option maxHeartbeats 1100000 in
/-- A homogeneous identity on the affine Segre chart holds on the entire
rank-one cone, including both rulings on the chart boundary. -/
theorem quadricSegreHomogeneousZero {G : P} {n : ℕ} (hom : G.IsHomogeneous n)
    (zero : quadricSegreDehomogenize G=0) (z : W) (det : z 0*z 3=z 1*z 2) : aeval z G=0 := by
  obtain ⟨x,y,h⟩ : ∃ x y : Fin 2 → ℂ, z=quadricSegreVector x y := by
    by_cases live : z=0
    · exact ⟨0,0,by rw [live]; funext j; fin_cases j <;> simp [quadricSegreVector]⟩
    · obtain ⟨x,y,_,_,eq⟩ := segreOuterProduct z live det
      exact ⟨x,y,eq⟩
  let p : Fin 4 → U := quadricSegreVector
    ![Polynomial.C (x 0),Polynomial.C (x 1)+Polynomial.X]
    ![Polynomial.C (y 0),Polynomial.C (y 1)+Polynomial.X]
  let F := aeval p G
  let v (t : ℂ) := quadricSegreVector (![x 0,x 1+t] : Fin 2 → ℂ) ![y 0,y 1+t]
  have value (t : ℂ) : F.eval t = aeval (v t) G := by
    change (Polynomial.aeval t : U →ₐ[ℂ] ℂ) (aeval p G)=_
    rw [comp_aeval_apply]
    apply congrArg (fun w : W => aeval w G)
    funext j
    fin_cases j <;> simp [p,v,quadricSegreVector]
  have vanish : F=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_insert.mpr (Set.finite_singleton (-y 1)) : (insert (-x 1) {-y 1} : Set ℂ).Finite).infinite_compl.mono
    intro t ht
    have hx : x 1+t≠0 := fun eq => ht (Or.inl (eq_neg_of_add_eq_zero_right eq))
    have hy : y 1+t≠0 := fun eq => ht (Or.inr (eq_neg_of_add_eq_zero_right eq))
    have hv : v t 0*v t 3=v t 1*v t 2 := by simp [v,quadricSegreVector]; ring
    have vl : v t 3≠0 := mul_ne_zero hx hy
    change F.eval t=0
    rw [value,quadricSegreHomogeneousEval hom (v t) hv vl,zero,map_zero,mul_zero]
  have v0 : v 0=z := by
    rw [h]
    funext j
    fin_cases j <;> simp [v,quadricSegreVector]
  simpa only [v0,vanish,Polynomial.eval_zero] using (value 0).symm

end
end SquareFreeQuintic
