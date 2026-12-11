/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicBranchLines
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import Mathlib.Tactic

/-! The five-cycle carries actual curve primes, preserving their filtered Hilbert polynomials. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Filter
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- Apply the coefficient automorphism and permute the five variables of a cone ideal. -/
def minimalCubicConjugateIdeal (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 5)) (I : Ideal A₅) :=
  I.map ((mapEquiv (Fin 5) σ).trans (renameEquiv ℂ π).toRingEquiv).toRingHom

/-- A semilinear permutation of the original coordinates preserves the entire
filtered Hilbert polynomial, hence the dimension and degree of each curve. -/
theorem minimalCubicConjugateHilbert (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 5)) (I : Ideal A₅) :
    coordinateHilbert (minimalCubicConjugateIdeal σ π I)=coordinateHilbert I := by
  let S := movePolynomial σ π
  let J := minimalCubicConjugateIdeal σ π I
  let q := Ideal.Quotient.mkₐ ℂ I
  let r := Ideal.Quotient.mkₐ ℂ J
  let E := Ideal.quotientEquiv I J S rfl
  have smul (c : ℂ) (v : A₅ ⧸ I) : E (c • v)=σ c • E v := by
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective v
    change E (c • q F)=σ c • r (S F)
    rw [←map_smul q,←map_smul r,smul_eq_C_mul,smul_eq_C_mul]
    change Ideal.Quotient.mk J (S (C c*F))=Ideal.Quotient.mk J (C (σ c)*S F)
    simp [S,movePolynomial]
  let _ := RingHomInvPair.of_ringEquiv σ
  let _ := RingHomInvPair.of_ringEquiv_symm σ
  let e : (A₅ ⧸ I) ≃ₛₗ[(↑σ : ℂ →+* ℂ)] (A₅ ⧸ J) :=
    { toAddEquiv := E.toAddEquiv
      map_smul' := smul }
  have deg (F : A₅) : (S F).totalDegree=F.totalDegree := by
    change (renameEquiv ℂ π (map σ.toRingHom F)).totalDegree=_
    rw [totalDegree_renameEquiv,totalDegree_map_ringEquiv]
  have same (n : ℕ) : fibreCentreHilbert J n=fibreCentreHilbert I n := by
    let U := (totalSpace n).map q.toLinearMap
    let W := (totalSpace n).map r.toLinearMap
    have img : U.map e.toLinearMap=W := by
      apply le_antisymm
      · rintro _ ⟨_,⟨F,hF,rfl⟩,rfl⟩
        exact ⟨S F,mem_totalSpace.mpr ((deg F).trans_le (mem_totalSpace.mp hF)),rfl⟩
      · rintro _ ⟨F,hF,rfl⟩
        obtain ⟨G,rfl⟩ := S.surjective F
        exact ⟨q G,⟨G,mem_totalSpace.mpr ((deg G).symm.trans_le (mem_totalSpace.mp hF)),rfl⟩,rfl⟩
    exact (congrArg (fun Z : Submodule ℂ (A₅ ⧸ J) => Module.finrank ℂ Z) img.symm).trans
      (U.equivMapOfInjective e.toLinearMap e.injective).finrank_eqₛₗ.symm
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually J,coordinateHilbert_eventually I] with n hj hi
  exact hj.symm.trans ((congrArg (fun k : ℕ => (k:ℚ)) (same n)).trans hi)

private theorem surfaceStable {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coeff : ∀ t,τ (algebraMap ℂ K t)=algebraMap ℂ K (σ t))
    (nz : x (π 0)≠0) (coord : ∀ i,τ (x i)=x (π i)/x (π 0)) :
    minimalCubicConjugateIdeal σ π (fibreCentreSurfaceIdeal x)=fibreCentreSurfaceIdeal x := by
  let S := movePolynomial σ π
  have comp (F : A₅) (n : ℕ) : homogeneousComponent n (S F)=S (homogeneousComponent n F) := by
    change homogeneousComponent n (rename π (map σ.toRingHom F))=rename π (map σ.toRingHom _)
    rw [map_homogeneousComponent,rename_homogeneousComponent]
  have eqn (F : A₅) (n : ℕ) (h : F.IsHomogeneous n) : aeval x (S F)=0 ↔ aeval x F=0 := by
    have hS : (S F).IsHomogeneous n := (h.map σ.toRingHom).rename_isHomogeneous
    have val := moveEvaluation σ τ π x ((x (π 0))⁻¹ • x) coeff (fun k => by
      simpa [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using coord k) F
    change aeval _ (S F)=τ (aeval x F) at val
    rw [hS.aeval_smul_of_algebra,smul_eq_mul] at val
    exact (show aeval x (S F)=0 ↔ (x (π 0))⁻¹^n*aeval x (S F)=0 by
      rw [mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero nz))]).trans (by rw [val,map_eq_zero_iff _ τ.injective])
  ext F
  obtain ⟨F,rfl⟩ := S.surjective F
  change S F∈Ideal.map S.toRingHom _ ↔ _
  rw [Ideal.mem_map_iff_of_surjective S.toRingHom S.surjective]
  have mem : (∃ a∈fibreCentreSurfaceIdeal x,S a=S F) ↔ F∈fibreCentreSurfaceIdeal x := by simp
  refine mem.trans ?_
  rw [componentCriterion,componentCriterion]
  apply forall_congr'; intro n
  rw [comp]
  exact (eqn _ n (homogeneousComponent_isHomogeneous n F)).symm

/-- Rotate a curve prime on the actual cubic image. The same two coordinates
vanish after applying the permutation and its dimension and degree are preserved. -/
theorem minimalCubicMoveCurve {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coeff : ∀ t,τ (algebraMap ℂ K t)=algebraMap ℂ K (σ t))
    (nz : x (π 0)≠0) (coord : ∀ i,τ (x i)=x (π i)/x (π 0))
    (P : Ideal A₅) [P.IsPrime] (sub : fibreCentreSurfaceIdeal x≤P) :
    let Q := minimalCubicConjugateIdeal σ π P
    Q.IsPrime ∧ fibreCentreSurfaceIdeal x≤Q ∧ affineDimension Q=affineDimension P ∧
      affineDegree Q=affineDegree P ∧ ∀ i,X i∈P → X (π i)∈Q := by
  intro Q
  let S := movePolynomial σ π
  have prime : Q.IsPrime := Ideal.map_isPrime_of_equiv S
  have within := Ideal.map_mono (f := S.toRingHom) sub
  change minimalCubicConjugateIdeal σ π (fibreCentreSurfaceIdeal x)≤Q at within
  rw [surfaceStable x σ τ π coeff nz coord] at within
  have hp : coordinateHilbert Q=coordinateHilbert P := minimalCubicConjugateHilbert ..
  refine ⟨prime,within,congrArg Polynomial.natDegree hp,by simp only [affineDegree,affineDimension,hp],?_⟩
  intro i hi
  have h := Ideal.mem_map_of_mem S.toRingHom hi
  exact (show S (X i)=X (π i) by simp [S,movePolynomial]) ▸ h

end
end SquareFreeQuintic
