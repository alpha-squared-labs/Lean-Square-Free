/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicThreeSpaceEquation
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanProjectionField
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The omitted variable of the actual cubic equation. -/

@[expose] public section
namespace SquareFreeQuintic

open Module MvPolynomial
noncomputable section

local notation "P₃" => MvPolynomial (Fin 3) ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem cubicHomogeneousRatio (x : Fin 3 → K) (base : x 0 ≠ 0) (z : K) (live : z ≠ 0)
    (gen : IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => x i.succ / x 0)) = ⊤) :
    ∃ (A B : P₃) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧ B ≠ 0 ∧
      aeval x B * z = aeval x A * x 0 := by
  let y (i : Fin 2) := x i.succ / x 0
  have existsRatio : z / x 0 ∈ IntermediateField.adjoin ℂ (Set.range y) := by
    change IntermediateField.adjoin ℂ (Set.range y) = ⊤ at gen
    rw [gen]
    trivial
  obtain ⟨a,b,value⟩ := (IntermediateField.mem_adjoin_range_iff ℂ y (z/x 0)).mp existsRatio
  have den : aeval y b ≠ 0 := fun zero => div_ne_zero live base (by simpa only [zero,div_zero] using value)
  let m := max a.totalDegree b.totalDegree
  obtain ⟨A,homA,chartA⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0:Fin 3)
    (p := a) (N := m) (le_max_left ..)
  obtain ⟨B,homB,chartB⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0:Fin 3)
    (p := b) (N := m) (le_max_right ..)
  have nzB : B ≠ 0 := fun zero => den (by rw [←chartB,zero,map_zero,map_zero])
  have scale (G : P₃) (hom : G.IsHomogeneous m) :
      aeval y (TauCeti.dehomogenize 0 G) = ((x 0)⁻¹)^m*aeval x G := by
    change aeval (fun i : Fin 2 => x ((0:Fin 3).succAbove i)/x 0) (TauCeti.dehomogenize 0 G) = _
    rw [TauCeti.aeval_dehomogenize,Fin.insertNth_one_div_eq_inv_smul _ _ base,hom.aeval_smul_of_algebra,smul_eq_mul]
  have comp : (z/x 0)*aeval y b = aeval y a := (eq_div_iff den).mp value
  rw [←chartA,←chartB,scale _ homA,scale _ homB] at comp
  have left : (z/x 0)*aeval x B = aeval x A := by
    apply mul_left_cancel₀ (pow_ne_zero m (inv_ne_zero base))
    simpa only [mul_left_comm] using comp
  have eq := congrArg (fun v : K => v*x 0) left
  change ((z/x 0)*aeval x B)*x 0 = aeval x A*x 0 at eq
  rw [mul_right_comm,div_mul_cancel₀ _ base,mul_comm z] at eq
  exact ⟨A,B,m,homA,homB,nzB,eq⟩

set_option maxHeartbeats 280000 in
/-- If the retained triple has degree one, the cubic equation in the
retained coordinates and one omitted coordinate has degree at most one
in the omitted coordinate. -/
theorem cubicThreeSpaceUnitProjectionDegree (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (o : Fin 5) {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s)
    (unit : finrank (pairedField D I) K * s = 1) (F : P₄)
    (kernel : ∀ Q : P₄, fibreCentreRayMap (Fin.cases (D.a o) (D.a ∘ I)) Q = 0 ↔ F ∣ Q) :
    F.degreeOf 0 ≤ 1 := by
  classical
  let x := D.a ∘ I
  let a : Fin 4 → K := Fin.cases (D.a o) x
  have gen := (cubicSpanTripleField D full I cut unit).1
  obtain ⟨A,B,m,homA,homB,nzB,eq⟩ :=
    cubicHomogeneousRatio x (D.unitCoords (I 0)).1 (D.a o) (D.unitCoords o).1 gen
  let ρ : P₃ →ₐ[ℂ] P₄ := rename (Fin.succ : Fin 3 → Fin 4)
  let Q : P₄ := ρ B*X 0-ρ A*X (Fin.succ (0:Fin 3))
  have homQ : Q.IsHomogeneous (m+1) :=
    (homB.rename_isHomogeneous.mul (isHomogeneous_X ..)).sub
      (homA.rename_isHomogeneous.mul (isHomogeneous_X ..))
  have ev (G : P₃) : aeval a (ρ G) = aeval x G := aeval_rename ..
  have van : aeval a Q = 0 := by
    change aeval a (ρ B*X 0-ρ A*X (Fin.succ (0:Fin 3))) = 0
    rw [map_sub,map_mul,map_mul,aeval_X,aeval_X,ev,ev]
    change aeval x B*D.a o-aeval x A*x 0 = 0
    exact sub_eq_zero.mpr eq
  have degree (G : P₃) : (ρ G).degreeOf 0 = 0 := by
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro mem
    have incl := degrees_rename (Fin.succ : Fin 3 → Fin 4) G
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp (incl mem)
    exact Fin.succ_ne_zero i hi
  have first : (ρ B*(X 0:P₄)).degreeOf 0 = 1 := by
    have nzRen : ρ B ≠ 0 := (map_ne_zero_iff ρ (rename_injective _ (Fin.succ_injective _))).mpr nzB
    rw [degreeOf_mul_eq nzRen (X_ne_zero _),degree,degreeOf_X_self,zero_add]
  have second : (-(ρ A*(X (Fin.succ (0:Fin 3)):P₄))).degreeOf 0 = 0 := by
    rw [degreeOf_neg,degreeOf_mul_X_of_ne _ (Fin.succ_ne_zero _).symm,degree]
  have exactQ : Q.degreeOf 0 = 1 := by
    change (ρ B*X 0-ρ A*X (Fin.succ (0:Fin 3))).degreeOf 0 = 1
    rw [sub_eq_add_neg,degreeOf_add_eq_of_degreeOf_lt (by rw [second,first]; exact Nat.zero_lt_one),first]
  have nzQ : Q ≠ 0 := ne_zero_of_degreeOf_ne_zero (exactQ ▸ Nat.one_ne_zero)
  obtain ⟨R,hR⟩ := (kernel Q).mp (by rw [fibreCentreRayHomogeneous _ _ _ homQ,van,Polynomial.C_0,zero_mul])
  have nzF : F ≠ 0 := fun zero => nzQ (by rw [hR,zero,zero_mul])
  have nzR : R ≠ 0 := fun zero => nzQ (by rw [hR,zero,mul_zero])
  rw [hR,degreeOf_mul_eq nzF nzR] at exactQ
  omega

end
end SquareFreeQuintic
