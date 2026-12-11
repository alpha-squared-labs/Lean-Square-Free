/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentrePlaneCycle
public import Mathlib.RingTheory.Norm.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Algebra.MvPolynomial.Funext
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.RingTheory.OreLocalization.Ring
import all SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowerSum
import Mathlib.Tactic

/-! Determinant of a third cutting equation on a proper finite affine
section, with every point counted by its actual scheme length. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset IsLocalRing
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ

private theorem localDimension (A : Type) [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    [Module.Finite ℂ A] : (Module.finrank ℂ A : ℕ∞) = Module.length A A := by
  let F := ResidueField A
  have alg : Function.Bijective (algebraMap ℂ F) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  have sur : Function.Surjective (algebraMap (ResidueField ℂ) F) := by
    intro y
    obtain ⟨c,rfl⟩ := alg.surjective y
    exact ⟨algebraMap ℂ (ResidueField ℂ) c,by rw [← IsScalarTower.algebraMap_apply]⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId (ResidueField ℂ) F) ⟨(algebraMap (ResidueField ℂ) F).injective,sur⟩
  have residue : Module.length (ResidueField ℂ) F = 1 := e.toLinearEquiv.length_eq.symm.trans (Module.length_eq_one _ _)
  rw [←Module.length_eq_finrank,IsLocalRing.length_restrictScalars ℂ A A,residue,mul_one]

/-- On a finite local factor the norm of a function is its residue value
raised to the local dimension, even in the presence of nilpotents. -/
theorem fibreCentreLocalNorm {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A] [Module.Finite ℂ A]
    (f : A) (c : ℂ) (res : algebraMap ℂ A c-f∈maximalIdeal A) :
    Algebra.norm ℂ f = c ^ Module.finrank ℂ A := by
  let : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  have nil := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr res
  let g := Algebra.lmul ℂ A
  have eval := LinearMap.eval_charpoly (g (algebraMap ℂ A c-f)) c
  rw [(nil.map g).charpoly_eq_X_pow_finrank,Polynomial.eval_pow,Polynomial.eval_X] at eval
  have eqn : algebraMap ℂ (Module.End ℂ A) c - g (algebraMap ℂ A c-f) = g f := by
    rw [map_sub,AlgHom.commutes]; abel
  rw [eqn] at eval
  exact eval.symm

private theorem productNorm {ι : Type} [Fintype ι] (B : ι → Type) [∀ i, CommRing (B i)]
    [∀ i, Algebra ℂ (B i)] [∀ i, Module.Finite ℂ (B i)] (x : ∀ i, B i) :
    Algebra.norm ℂ x = ∏ i, Algebra.norm ℂ (x i) := by
  classical
  let b (i : ι) := Module.Free.chooseBasis ℂ (B i)
  let block (i : ι) := LinearMap.toMatrix (b i) (b i) (Algebra.lmul ℂ (B i) (x i))
  have matrix : LinearMap.toMatrix (Pi.basis b) (Pi.basis b) (Algebra.lmul ℂ (∀ i,B i) x) =
      Matrix.blockDiagonal' block := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [block,LinearMap.toMatrix_apply',Pi.basis_apply,Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h; simp
    · simp [h]
  simp only [Algebra.norm_apply]
  rw [←LinearMap.det_toMatrix (Pi.basis b),matrix,Matrix.det_blockDiagonal']
  exact prod_congr rfl (fun i _ => LinearMap.det_toMatrix (b i) _)

/-- On the finite plane section, evaluation of the norm is the product
of all point values to their local lengths, for every polynomial f. -/
theorem fibreCentreAffineNorm {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) [Module.Finite ℂ ((MvPolynomial (Fin r) ℂ) ⧸ I)]
    (w : (Fin r → ℂ) →₀ ℕ) (weights : ∀ z, (w z:ℕ∞) = planePointIdealLength z I) (f : (MvPolynomial (Fin r) ℂ)) :
    Algebra.norm ℂ (Ideal.Quotient.mk I f) = ∏ z∈w.support,(eval z f)^(w z) := by
  classical
  let A := (MvPolynomial (Fin r) ℂ) ⧸ I
  let q := Ideal.Quotient.mk I
  let : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  let := Fintype.ofFinite (PrimeSpectrum A)
  let B (p : PrimeSpectrum A) := Localization.AtPrime p.asIdeal
  let finite (p : PrimeSpectrum A) : Module.Finite ℂ (B p) :=
    Module.Finite.of_surjective (Algebra.linearMap A (B p) |>.restrictScalars ℂ)
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (B p))
  have coords (p : PrimeSpectrum A) : ∃ z : Fin r → ℂ, p.asIdeal.comap q = vanishingIdeal ℂ {z} :=
    eq_vanishingIdeal_singleton_of_isMaximal ℂ (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
  choose z ident using coords
  have inj : Function.Injective z := by
    intro p u eqn
    apply PrimeSpectrum.ext
    apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
    rw [ident,eqn,←ident]
  have exponent (p : PrimeSpectrum A) : w (z p) = Module.finrank ℂ (B p) := by
    apply (Nat.cast_injective (R := ℕ∞))
    let := finite p
    rw [weights,localDimension (B p)]
    let P : PrimeSpectrum (MvPolynomial (Fin r) ℂ) := ⟨vanishingIdeal ℂ {z p},inferInstance⟩
    have eqn : P=PrimeSpectrum.comap q p := PrimeSpectrum.ext (ident p).symm
    change coneLocalQuotientLength I P = _
    rw [eqn]
    exact planeLocalizedIdealLength I p
  have atPoint (p : PrimeSpectrum A) : Algebra.norm ℂ (algebraMap A (B p) (q f)) = (eval (z p) f)^(w (z p)) := by
    rw [exponent]
    let := finite p
    refine fibreCentreLocalNorm (A := B p) _ _ ?_
    let v := eval (z p) f
    have zero : C v-f ∈ p.asIdeal.comap q := by
      rw [ident]; exact (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp [v])
    have image := Ideal.mem_map_of_mem (algebraMap A (B p)) zero
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal] at image
    change algebraMap A (B p) (q (C v-f))∈_ at image
    rw [map_sub,map_sub] at image
    exact image
  let S := univ.image z
  have cover : w.support ⊆ S := by
    intro x hx
    have live : I ≤ vanishingIdeal ℂ {x} := by
      by_contra hn
      have zero := (weights x).trans (offSupport x hn)
      exact (Finsupp.mem_support_iff.mp hx) (by exact_mod_cast zero)
    let P : PrimeSpectrum (MvPolynomial (Fin r) ℂ) := ⟨vanishingIdeal ℂ {x},inferInstance⟩
    let e := I.primeSpectrumQuotientOrderIsoZeroLocus
    let p := e.symm ⟨P,live⟩
    have back : PrimeSpectrum.comap q p=P := congrArg Subtype.val (e.apply_symm_apply ⟨P,live⟩)
    have same : (vanishingIdeal ℂ {z p} : Ideal (MvPolynomial (Fin r) ℂ))=vanishingIdeal ℂ {x} :=
      (ident p).symm.trans (congrArg PrimeSpectrum.asIdeal back)
    have point : z p=x := by
      funext j
      have mem : X j - C (z p j) ∈ (vanishingIdeal ℂ {z p} : Ideal (MvPolynomial (Fin r) ℂ)) :=
        (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp)
      rw [same,mem_vanishingIdeal_singleton_iff] at mem
      exact (sub_eq_zero.mp (by simpa using mem : x j-z p j=0)).symm
    exact mem_image.mpr ⟨p,mem_univ _,point⟩
  let e : A ≃ₐ[ℂ] ((p : PrimeSpectrum A) → B p) := AlgEquiv.ofCommutes
    (PrimeSpectrum.toPiLocalizationEquiv A).toRingEquiv (fun c => by
      funext p; exact (IsScalarTower.algebraMap_apply ℂ A (B p) c).symm)
  calc
    _ = Algebra.norm ℂ (e (q f)) := by
      have same := Algebra.norm_eq_of_algEquiv (R := ℂ) (S := A) (T := (p : PrimeSpectrum A) → B p) e (q f)
      exact same.symm
    _ = ∏ p, Algebra.norm ℂ (algebraMap A (B p) (q f)) := productNorm B _
    _ = ∏ p, (eval (z p) f)^(w (z p)) := prod_congr rfl (fun p _ => atPoint p)
    _ = ∏ x∈S, (eval x f)^(w x) := (prod_image (s := univ) (f := fun x : Fin r → ℂ => (eval x f)^(w x)) inj.injOn).symm
    _ = _ := (prod_subset cover (fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx,pow_zero])).symm

/-- The affine linear form in the two free plane coordinates for a dual
line with homogeneous coefficients (u₀,u₁,u₂), in the point-form convention. -/
def fibreCentreDualEquation (u : Fin 3 → ℂ) : A₂ :=
  C (u 0) - ∑ j : Fin 2, C (u j.succ)*X j

private theorem pointFormEval (z : Fin 2 → ℂ) (u : Fin 3 → ℂ) :
    eval u (fibreCentrePointForm z) = eval z (fibreCentreDualEquation u) := by
  conv_lhs => rw [←Fin.cons_self_tail u,eval_eq_eval_mv_eval',fibreCentrePointForm,AlgEquiv.apply_symm_apply]
  simp [fibreCentreDualEquation,Fin.tail,mul_comm]

/-- The point-factor form of an affine zero-cycle evaluates on every
dual line to the determinant of multiplication by the line equation
on the finite section algebra. -/
theorem fibreCentreCycleFormNorm (I : Ideal A₂) [Module.Finite ℂ (A₂ ⧸ I)]
    (w : (Fin 2 → ℂ) →₀ ℕ) (weights : ∀ z, (w z:ℕ∞)=planePointIdealLength z I) (u : Fin 3 → ℂ) :
    eval u (fibreCentreCycleForm w) = Algebra.norm ℂ (Ideal.Quotient.mk I (fibreCentreDualEquation u)) := by
  rw [fibreCentreAffineNorm I w weights,fibreCentreCycleForm,map_prod]
  apply prod_congr rfl
  intro z _
  rw [map_pow,pointFormEval]

/-- If the surface form restricted to the chosen plane realizes the
determinant of the third line equation on the actual finite section
up to one fixed scalar, its polynomial has the required point factor. -/
theorem fibreCentrePivotNormFactor {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i : Fin 5)
    (k : Fin 4) (m : ℕ) (weight : fibreBoundaryPivotWeight x i {a | a ≠ k} 1 m)
    (h : Fin 3) (B : MvPolynomial (Fin 3) ℂ) (D : A₂) (through : D∈fibreCentreOrigin 2 ℂ)
    (P : MvPolynomial (Fin 3) ℂ) (c : ℂ) :
    let I := (RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom).map (fibreCentrePlaneChart k h B D).toRingHom
    Module.Finite ℂ (A₂ ⧸ I) →
    (∀ u, eval u P = c * Algebra.norm ℂ (Ideal.Quotient.mk I (fibreCentreDualEquation u))) →
    fibreCentrePointForm 0 ^ m ∣ P := by
  intro I finite det
  obtain ⟨w,len,_,divides⟩ := fibreCentrePivotCycleFactor x i k m weight h B D through finite
  have eqn : P=C c*fibreCentreCycleForm w := by
    apply MvPolynomial.funext
    intro u
    rw [det,map_mul,eval_C,fibreCentreCycleFormNorm I w len]
  rw [eqn]
  exact dvd_mul_of_dvd_right divides _

end
end SquareFreeQuintic
