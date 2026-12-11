/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidenceRelabel
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! Recovering an arbitrary homogeneous surface cone from its actual affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- The generic point of the ordinary affine chart, with its missing
coordinate set equal to one, recovers the original homogeneous prime. -/
theorem fibreCentreSurfaceChartModel (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ F∈I, ∀ n, homogeneousComponent n F∈I) (i : Fin 5) (live : genericPoint I i≠0) :
    let J := fibreCentreCentredIdeal I 0 i
    letI : J.IsPrime := RingHom.ker_isPrime _
    fibreCentreSurfaceIdeal (i.insertNth 1 (genericPoint J))=I := by
  intro J
  let _ : J.IsPrime := RingHom.ker_isPrime _
  let x := genericPoint I
  let y : Fin 5 → FractionRing (MvPolynomial (Fin 4) ℂ ⧸ J) := i.insertNth 1 (genericPoint J)
  have comp (F : A₅) (n : ℕ) (hF : F.IsHomogeneous n) : aeval y F=0 ↔ F∈I := by
    change aeval (i.insertNth 1 (genericPoint J)) F=0 ↔ _
    rw [←TauCeti.aeval_dehomogenize,aeval_genericPoint_eq_zero_iff]
    change aeval (fun j => x (i.succAbove j)/x i - algebraMap ℂ _ ((0:ℂ)/(0:ℂ))) (TauCeti.dehomogenize i F)=0 ↔ _
    simp only [zero_div,map_zero,sub_zero,TauCeti.aeval_dehomogenize,Fin.insertNth_one_div_eq_inv_smul i x live,
      hF.aeval_smul_of_algebra,smul_eq_mul,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero (show x i≠0 from live)))]
    exact aeval_genericPoint_eq_zero_iff I F
  ext F
  rw [componentCriterion]
  constructor
  · intro all
    rw [←sum_homogeneousComponent F]
    exact I.sum_mem fun n _ => (comp _ n (homogeneousComponent_isHomogeneous n F)).mp (all n)
  · intro hF n
    exact (comp _ n (homogeneousComponent_isHomogeneous n F)).mpr (hom F hF n)

/-- The cone loci of a generic point in two coordinate orders correspond
even at points missed by the affine chart. -/
theorem fibreCentreSurfaceRelabelLocus {K : Type} [Field K] [Algebra ℂ K]
    (y : Fin 5 → K) (σ : Equiv.Perm (Fin 5)) (z : Fin 5 → ℂ) :
    z∈zeroLocus ℂ (fibreCentreSurfaceIdeal y) ↔ z ∘ σ∈zeroLocus ℂ (fibreCentreSurfaceIdeal (y ∘ σ)) := by
  have mem (P : A₅) : P∈fibreCentreSurfaceIdeal (y ∘ σ) ↔ rename σ P∈fibreCentreSurfaceIdeal y := by
    simp only [componentCriterion,←rename_homogeneousComponent,aeval_rename]
  constructor
  · intro on P hP
    rw [←aeval_rename]
    exact on _ ((mem P).mp hP)
  · intro on P hP
    have back : rename σ (rename σ.symm P)=P := by simp [rename_rename]
    have van := on _ ((mem (rename σ.symm P)).mpr (by rwa [back]))
    rw [aeval_rename] at van
    have restore : (z ∘ σ) ∘ σ.symm=z := funext fun j => congrArg z (σ.apply_symm_apply j)
    rwa [restore] at van

end
end SquareFreeQuintic
