/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicInnerDegree
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCentres
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! Recover a quadric in the original projective coordinates from the inner projection. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V₄" => homogeneousSubmodule (Fin 4) ℂ
local notation "V₁" => homogeneousSubmodule (Fin 5) ℂ 1
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem throughClosed (I : Ideal A₅) [I.IsPrime] (o : Fin 5 → ℂ) (i : Fin 5)
    (point : o∈zeroLocus ℂ I) (oi : o i≠0) (live : genericPoint I i≠0) :
    fibreCentreCentredIdeal I o i≤fibreCentreOrigin 4 ℂ := by
  let x := genericPoint I
  let K := FractionRing (A₅ ⧸ I)
  let c (j : Fin 4) := o (i.succAbove j)/o i
  let r (j : Fin 4) := x (i.succAbove j)/x i
  let y (j : Fin 4) := r j-algebraMap ℂ K (c j)
  have ker : fibreCentreOrigin 4 ℂ=RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom :=
    (fibreCentreOriginMaximal ..).eq_of_le (RingHom.ker_ne_top _) (Ideal.span_le.mpr
      (Set.range_subset_iff.mpr (fun j => show aeval (0 : Fin 4 → ℂ) (X j : A₄)=0 by simp)))
  intro P hp
  change aeval y P=0 at hp
  obtain ⟨F,dF,atChart⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (p := taylor (-c) P) le_rfl
  have vf : aeval r (TauCeti.dehomogenize i F)=0 := by
    rw [atChart,taylor_apply,comp_aeval_apply]
    change aeval (fun j => aeval r (X j+C ((-c) j))) P=0
    simp only [map_add,aeval_X,aeval_C,Pi.neg_apply,map_neg]
    simpa only [y,sub_eq_add_neg] using hp
  rw [TauCeti.aeval_dehomogenize,show i.insertNth 1 r=(x i)⁻¹ • x from Fin.insertNth_one_div_eq_inv_smul i x live,
    dF.aeval_smul_of_algebra,smul_eq_mul,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero live))] at vf
  have h := point F ((aeval_genericPoint_eq_zero_iff I F).mp vf)
  rw [aeval_eq_eval] at h
  have atO := TauCeti.eval_dehomogenize_div i dF o oi
  rw [h,mul_zero,atChart] at atO
  change eval c (taylor (-c) P)=0 at atO
  rw [←aeval_eq_eval,taylor_apply,comp_aeval_apply] at atO
  rw [ker]
  change aeval (0 : Fin 4 → ℂ) P=0
  change aeval (fun _ : Fin 4 => (0:ℂ)) P=0
  simpa only [map_add,aeval_X,aeval_C,Algebra.algebraMap_self_apply,Pi.neg_apply,add_neg_cancel] using atO

private theorem liftInner (I : Ideal A₅) [I.IsPrime] (o : Fin 5 → ℂ) (i : Fin 5)
    (oi : o i≠0) (live : genericPoint I i≠0) (F : A₄) (n : ℕ)
    (hom : F.IsHomogeneous n) (nz : F≠0) (mem : F∈fibreCentreCentredIdeal I o i) :
    ∃ Q : A₅,Q≠0 ∧ Q.IsHomogeneous n ∧ Q∈I ∧ (n=2 → ∀ j,aeval o (pderiv j Q)=0) := by
  let c (j : Fin 4) := o (i.succAbove j)/o i
  let l (j : Fin 4) : A₅ := X (i.succAbove j)-C (c j)*X i
  let Q := aeval (R := ℂ) l F
  have degree : Q.IsHomogeneous n := by
    simpa only [one_mul] using hom.aeval l (fun j => (isHomogeneous_X ..).sub ((isHomogeneous_X ..).C_mul (c j)))
  have nzQ : Q≠0 := by
    intro z
    have back := congrArg (aeval (R := ℂ) (i.insertNth (0 : A₄) X)) z
    simp only [Q,comp_aeval_apply,l,map_sub,aeval_X,Fin.insertNth_apply_succAbove,map_mul,aeval_C,Fin.insertNth_apply_same,
      mul_zero,sub_zero,aeval_X_left_apply,map_zero] at back
    exact nz back
  let x := genericPoint I
  let K := FractionRing (A₅ ⧸ I)
  let y (j : Fin 4) := x (i.succAbove j)/x i-algebraMap ℂ K (c j)
  change aeval y F=0 at mem
  have coords (j) : aeval x (l j)=(x i)*y j := by
    simp only [l,y,map_sub,aeval_X,map_mul,aeval_C,mul_sub]
    field_simp [show x i≠0 from live]
    ring
  have hit : Q∈I := by
    apply (aeval_genericPoint_eq_zero_iff I Q).mp
    change aeval x (aeval l F)=0
    rw [comp_aeval_apply]
    simp_rw [coords]
    change aeval (x i • y) F=0
    rw [hom.aeval_smul_of_algebra,mem,smul_zero]
  refine ⟨Q,nzQ,degree,hit,?_⟩
  rintro rfl j
  have van (h : Fin 4) : aeval o (l h)=0 := by
    simp [l,c,div_mul_cancel₀ _ oi]
  have small (h : Fin 4) : aeval o (aeval l (pderiv h F))=0 := by
    rw [comp_aeval_apply]
    simp_rw [van]
    rw [aeval_eq_eval,show (fun _ : Fin 4 => (0:ℂ))=0 from rfl,eval_zero]
    exact hom.pderiv.constantCoeff_eq_zero (by decide)
  change aeval o (pderiv j (aeval l F))=0
  rw [pderiv_aeval,map_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [map_mul,small,zero_mul]

/-- At a nonvertex with a live zeroth coordinate, a homogeneous equation of
the inner projection lifts to an equation in the original coordinates. -/
theorem surfaceInnerHomogeneousEquation {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) {e : ℕ} (ep : 0<e) (hd : projectedDegree x 2 e)
    (o : Fin 5 → ℂ) (point : o∈zeroLocus ℂ (fibreCentreSurfaceIdeal x)) (oi : o 0≠0)
    (nonvertex : ∃ w∈zeroLocus ℂ (fibreCentreSurfaceIdeal x),o+w∉zeroLocus ℂ (fibreCentreSurfaceIdeal x)) :
    ∃ (Q : A₅) (n : ℕ),Q≠0 ∧ Q.IsHomogeneous n ∧ aeval x Q=0 ∧ 0<n ∧ n<e ∧
      (n=2 → ∀ j,aeval o (pderiv j Q)=0) := by
  let I := fibreCentreSurfaceIdeal x
  let J := fibreCentreCentredIdeal I o 0
  let _ : J.IsPrime := RingHom.ker_isPrime _
  have live : genericPoint I 0≠0 := by
    intro z
    have belongs := (aeval_genericPoint_eq_zero_iff I (X 0)).mp (by simpa using z)
    have v := (fibreCentreSurfaceEquation x _ (isHomogeneous_X ..)).mp belongs
    simp [one] at v
  obtain ⟨dim,deg⟩ := fibreCentreProjectedConeDegree x one e ep hd
  obtain ⟨dj,ej⟩ := fibreCentreCentredDegree I dim (fibreCentreSurfaceHomogeneous x) o 0 live
  have strict : (J.homogeneousCore V₄).toIdeal<J := by
    apply lt_of_le_of_ne (Ideal.toIdeal_homogeneousCore_le ..)
    intro eqn
    have hj : ∀ P∈J,∀ n,homogeneousComponent n P∈J := (graded J).mpr (eqn ▸ (J.homogeneousCore V₄).isHomogeneous)
    obtain ⟨w,hw,no⟩ := nonvertex
    apply no
    have trans := fibreCentreCentredProjectiveCone I (fibreCentreSurfaceHomogeneous x) o 0 oi live hj w hw 1
    simpa [Pi.add_def] using trans
  obtain ⟨F,hF,nz,hom,pos,bound⟩ := surfaceInnerEquation J (throughClosed I o 0 point oi live) dj ep (ej.trans deg) strict
  obtain ⟨Q,qn,hQ,hI,sing⟩ := liftInner I o 0 oi live F _ hom nz hF
  exact ⟨Q,F.totalDegree,qn,hQ,(fibreCentreSurfaceEquation x Q hQ).mp hI,pos,bound,sing⟩

/-- Every live closed centre of a nondegenerate cubic that fails the
projective vertex condition supplies an original quadric singular at that centre. -/
theorem minimalCubicInnerQuadric {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) (ind : LinearIndependent ℂ x) (hd : projectedDegree x 2 3)
    (o : Fin 5 → ℂ) (point : o∈zeroLocus ℂ (fibreCentreSurfaceIdeal x)) (oi : o 0≠0)
    (nonvertex : ∃ w∈zeroLocus ℂ (fibreCentreSurfaceIdeal x),o+w∉zeroLocus ℂ (fibreCentreSurfaceIdeal x)) :
    ∃ Q : A₅,Q≠0 ∧ Q.IsHomogeneous 2 ∧ aeval x Q=0 ∧ ∀ j,aeval o (pderiv j Q)=0 := by
  obtain ⟨Q,n,qn,hQ,v,pos,bound,sing⟩ := surfaceInnerHomogeneousEquation x one (by decide) hd o point oi nonvertex
  have degree : n=2 := by
    by_contra notTwo
    have d : n=1 := by omega
    let L : V₁ := ⟨Q,d ▸ hQ⟩
    have zero : L=0 := (minimalCubicLinearForms x ind).1 (show aeval x Q=aeval (R := ℂ) x 0 by simpa using v)
    exact qn (congrArg Subtype.val zero)
  exact ⟨Q,qn,degree ▸ hQ,v,sing degree⟩

end
end SquareFreeQuintic
