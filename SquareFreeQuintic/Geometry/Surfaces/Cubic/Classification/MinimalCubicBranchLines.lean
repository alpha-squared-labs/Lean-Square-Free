/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicPentagon
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import Mathlib.Tactic

/-! Apply the five-cycle of an actual branch to coordinate lines on its cubic image. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Fin.NatCast
noncomputable section

private def lineOn {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i j : Fin 5) :=
  ∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t)

private theorem moveLine {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coeff : ∀ t,τ (algebraMap ℂ K t)=algebraMap ℂ K (σ t))
    (coord : ∀ j,τ (x j)=x (π j)/x (π 0)) (i j : Fin 5)
    (line : lineOn x i j) : lineOn x (π i) (π j) := by
  intro s t F d hom vanish
  let S := movePolynomial σ π
  let Q := S.symm F
  have hQ : Q.IsHomogeneous d := by
    change (map σ.symm.toRingHom (rename π.symm F)).IsHomogeneous d
    exact hom.rename_isHomogeneous.map _
  have zero : aeval x Q=0 := by
    apply τ.injective
    have evalF := moveEvaluation σ τ π x ((x (π 0))⁻¹ • x) coeff
      (fun k => by simpa [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using coord k) Q
    change aeval _ (S (S.symm F))=_ at evalF
    rw [S.apply_symm_apply,hom.aeval_smul_of_algebra,vanish,smul_zero] at evalF
    exact evalF.symm.trans (map_zero τ).symm
  let z : Fin 5 → ℂ := Pi.single i (σ.symm s)+Pi.single j (σ.symm t)
  let y : Fin 5 → ℂ := Pi.single (π i) s+Pi.single (π j) t
  have eqn := moveEvaluation σ σ π z y (by simp) (fun k => by
    simp [z,y,Pi.single_apply,apply_ite σ]) Q
  change aeval y (S (S.symm F))=_ at eqn
  rw [S.apply_symm_apply,line _ _ Q d hQ zero,map_zero] at eqn
  exact eqn

/-- A nondegenerate cubic image of either block of an actual
descended branch contains none of the ten coordinate lines. -/
theorem minimalCubicBranchNoCoordinateLine {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (side : x=D.a ∨ x=D.b)
    (ind : LinearIndependent ℂ x) (deg : projectedDegree x 2 3)
    (i j : Fin 5) (apart : i≠j) :
    ¬∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t) := by
  intro line
  obtain ⟨ρ,σ,τ,π,shift,coeff,_,act⟩ := branchFiveCycle D
  have one : x 0=1 := side.elim (fun h => h ▸ D.normalized.1) (fun h => h ▸ D.normalized.2)
  have coord (k) : τ (x k)=x (π k)/x (π 0) :=
    side.elim (fun h => h ▸ (act k).2.1) (fun h => h ▸ (act k).2.2)
  let a := ρ.symm i
  let d := ρ.symm j-a
  have target : a+d=ρ.symm j := by simp [d]
  have nz : d≠0 := fun z => apart (ρ.symm.injective (by simpa only [z,add_zero] using target))
  have bij : ∀ u b : Fin 5,b≠0 → Function.Bijective (fun k : Fin 5 => u+b*k) := by decide
  let order := (Equiv.ofBijective (fun k : Fin 5 => a+d*k) (bij a d nz)).trans ρ
  have orbit (n : ℕ) : lineOn x (ρ (a+(n:Fin 5))) (ρ (a+d+(n:Fin 5))) := by
    induction n with
    | zero => simpa [a,target] using (show lineOn x i j from line)
    | succ n ih =>
      have next := moveLine x σ.toRingEquiv τ π coeff coord _ _ ih
      simpa only [shift,Nat.cast_succ,add_assoc] using next
  apply minimalCubicNoCoordinatePentagon x one ind deg order
  intro k
  change lineOn x (ρ (a+d*k)) (ρ (a+d*(k+1)))
  rw [mul_add,mul_one,←add_assoc,add_right_comm a (d*k) d]
  simpa only [Fin.cast_val_eq_self] using orbit (d*k).val

end
end SquareFreeQuintic
