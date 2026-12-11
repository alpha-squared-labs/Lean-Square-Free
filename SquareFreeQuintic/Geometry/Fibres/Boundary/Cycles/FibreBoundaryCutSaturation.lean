/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutDegree
import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionDegree
import Mathlib.RingTheory.Noetherian.Basic

/-! Removing torsion along the second section and computing its stable local contribution. -/

@[expose] public section
namespace SquareFreeQuintic
open Submodule IsLocalRing MvPolynomial Filter
noncomputable section

/-- Annihilator of the n-th power of the section cutting the curve. -/
abbrev fibreBoundarySectionAnnihilator {A : Type} [CommRing A] (y : A) (n : ℕ) : Ideal A :=
  (LinearMap.mulLeft A (y^n)).ker

private theorem principalLayerIso {A : Type} [CommRing A] (y : A) (n : ℕ) :
    let J := (LinearMap.mulLeft A (y^n)).ker
    let I := Ideal.span {y}
    Nonempty ((A ⧸ (J ⊔ I)) ≃ₗ[A] I.GradedPiece n) := by
  intro J I
  let mult := LinearMap.mulLeft A (y^n)
  let v := mult.codRestrict (I ^ n) fun a => by
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr ⟨a,rfl⟩
  let N := Submodule.comap (I ^ n).subtype (I ^ (n+1))
  let f := N.mkQ.comp v
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨⟨a,ha⟩,rfl⟩ := N.mkQ_surjective z
    rw [Ideal.span_singleton_pow] at ha
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨r,rfl⟩
  have ker : f.ker = J ⊔ I := by
    ext a
    change ((Submodule.Quotient.mk (v a) : I.GradedPiece n) = 0) ↔ _
    rw [Ideal.gradedPiece_mk_eq_zero_iff,Ideal.span_singleton_pow]
    change y^n*a ∈ Ideal.span {y^(n+1)} ↔ _
    constructor
    · intro h
      obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp h
      have mem : a-y*t ∈ J := by
        change y^n*(a-y*t) = 0
        rw [mul_sub,ht,pow_succ,mul_assoc,sub_self]
      exact Submodule.mem_sup.mpr ⟨_,mem,_,Ideal.mem_span_singleton.mpr ⟨t,rfl⟩,sub_add_cancel ..⟩
    · intro h
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hc
      change y^n*b = 0 at hb
      exact Ideal.mem_span_singleton.mpr ⟨r,by rw [mul_add,hb,zero_add,pow_succ,mul_assoc]⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ ker.symm).trans (f.quotKerEquivOfSurjective onto)⟩

/-- On any Noetherian hyperplane section the annihilator of a high power
of the second parameter stabilizes. Its quotient makes the parameter
regular. The subsequent parameter quotient is its actual high graded layer. -/
theorem fibreBoundaryStableSection {A : Type} [CommRing A] [IsNoetherianRing A] (y : A) :
    ∃ N : ℕ, ∀ n ≥ N,
      let J := (LinearMap.mulLeft A (y^n)).ker
      let B := A ⧸ J
      let q := Ideal.Quotient.mk J
      Function.Injective (q y * ·) ∧
        Nonempty ((B ⧸ Ideal.span {q y}) ≃ₗ[A] (Ideal.span {y}).GradedPiece n) := by
  let f := LinearMap.mulLeft A y
  obtain ⟨N,stable⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f.iterateKer
  refine ⟨N,fun n hn => ?_⟩
  intro J B q
  have equal : (LinearMap.mulLeft A (y^(n+1))).ker = J := by
    have eqn := (stable (n+1) (by omega)).symm.trans (stable n hn)
    change (f^(n+1)).ker = (f^n).ker at eqn
    simpa only [f,LinearMap.pow_mulLeft,J] using eqn
  constructor
  · intro a b eqn
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective b
    apply sub_eq_zero.mp
    change q r - q s = 0
    rw [←map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [←equal]
    have zero : y*(r-s) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change q (y*(r-s)) = 0
      rw [map_mul,map_sub,mul_sub,sub_eq_zero]
      exact eqn)
    change y^n*(y*(r-s)) = 0 at zero
    change y^(n+1)*(r-s) = 0
    rwa [pow_succ,mul_assoc]
  · have map : (Ideal.span {y}).map q = Ideal.span {q y} := by rw [Ideal.map_span,Set.image_singleton]
    rw [←map]
    obtain ⟨e⟩ := principalLayerIso y n
    exact ⟨(DoubleQuot.quotQuotEquivQuotSupₐ A J (Ideal.span {y})).toLinearEquiv.trans e⟩

/-- The stable principal layer on the hyperplane of an actual projected
surface is represented by a finite intersection algebra of dimension at most
h e, with h=2 for the quadric through the vertices. -/
theorem fibreBoundarySurfaceSectionAlgebra {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let A := MvPolynomial (Fin 5) ℂ ⧸ I
    let V := Submodule.span ℂ (Set.range fun i : Fin 5 => Ideal.Quotient.mk I (X i))
    ∀ (x y : A) (h : ℕ), 0 < h → x ∈ V → y ∈ V^h → x ≠ 0 →
      let F := Ideal.span {x}
      let H := A ⧸ F
      let w : H := Ideal.Quotient.mk F y
      ∀ᶠ n : ℕ in atTop,
        let J := fibreBoundarySectionAnnihilator w n ⊔ Ideal.span {w}
        Module.Finite ℂ (H ⧸ J) ∧ Module.finrank ℂ (H ⧸ J) ≤ h*e := by
  intro scale ev I A V x y h hd hx hy nx F H w
  obtain ⟨N,stable⟩ := fibreBoundaryStableSection w
  filter_upwards [eventually_ge_atTop N] with n hn
  intro J
  let L : Ideal H := fibreBoundarySectionAnnihilator w n
  let B := H ⧸ L
  let q := (Ideal.Quotient.mkₐ ℂ L).comp (Ideal.Quotient.mkₐ ℂ F)
  let p : B →ₐ[ℂ] (H ⧸ J) := Ideal.Quotient.factorₐ ℂ (show L ≤ J from le_sup_left)
  have onto : Function.Surjective (p.comp q) := by
    change Function.Surjective (fun a : A => Ideal.Quotient.mk J (Ideal.Quotient.mk F a))
    exact Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have zero : q x = 0 := (congrArg (Ideal.Quotient.mk L)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x)) : Ideal.Quotient.mk F x = 0)).trans (map_zero _)
  exact fibreBoundarySurfaceCutDegree v e surface c nonzero q p onto x y h hd hx hy nx (stable n hn).1 zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton w))))

private theorem finiteSectionLengthBudget {A : Type} [CommRing A] [Algebra ℂ A] (J : Ideal A)
    [Module.Finite ℂ (A ⧸ J)] (points : Finset (PrimeSpectrum A)) :
    (∑ p ∈ points, let S := Localization.AtPrime p.asIdeal
      Module.length S (S ⧸ J.map (algebraMap A S))) ≤ (Module.finrank ℂ (A ⧸ J) : ℕ∞) := by
  classical
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk J)
  let len (p : PrimeSpectrum A) := let S := Localization.AtPrime p.asIdeal
    Module.length S (S ⧸ J.map (algebraMap A S))
  have inj : Function.Injective f := PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨pts,all,degree⟩ := planeIntersectionDegreeSum ℂ (A ⧸ J)
  let live := pts.image f
  have outside (p : PrimeSpectrum A) (missing : p ∉ live) : len p = 0 := by
    have off : ¬ J ≤ p.asIdeal := by
      intro le
      let E := J.primeSpectrumQuotientOrderIsoZeroLocus
      let p' : PrimeSpectrum.zeroLocus (R := A) J := ⟨p,le⟩
      exact missing (Finset.mem_image.mpr ⟨E.symm p',all _,congrArg Subtype.val (E.apply_symm_apply p')⟩)
    let S := Localization.AtPrime p.asIdeal
    change Module.length S (S ⧸ J.map (algebraMap A S)) = 0
    rw [IsLocalization.AtPrime.map_eq_top_of_not_le S off,Module.length_eq_zero]
  calc
    _ = ∑ p ∈ points ∩ live, len p := (Finset.sum_subset Finset.inter_subset_left (fun p hp no => outside p
      (fun yes => no (Finset.mem_inter.mpr ⟨hp,yes⟩)))).symm
    _ ≤ ∑ p ∈ live, len p := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; exact bot_le)
    _ = _ := by
      rw [show live = pts.image f from rfl,Finset.sum_image (fun _ _ _ _ eqn => inj eqn),degree]
      exact Finset.sum_congr rfl (fun p _ => planeLocalizedIdealLength J p)

/-- Any finite list of distinct points in the hyperplane section shares
the global degree budget for its local principal layers, including points
outside the support of the intersection. -/
theorem fibreBoundaryLocalLayerBudget {A : Type} [CommRing A] [Algebra ℂ A] (y : A) (n : ℕ)
    (pts : Finset (PrimeSpectrum A)) :
    let J : Ideal A := fibreBoundarySectionAnnihilator y n ⊔ Ideal.span {y}
    Module.Finite ℂ (A ⧸ J) →
      (∑ p ∈ pts, let S := Localization.AtPrime p.asIdeal
        let w := algebraMap A S y
        Module.length S ((Ideal.span {w}).GradedPiece n)) ≤ (Module.finrank ℂ (A ⧸ J) : ℕ∞) := by
  intro J finite
  apply le_trans _ (finiteSectionLengthBudget J pts)
  apply Finset.sum_le_sum
  intro p _
  let S := Localization.AtPrime p.asIdeal
  let f := algebraMap A S
  let w := f y
  let N := (LinearMap.mulLeft S (w^n)).ker
  have le : J.map f ≤ N ⊔ Ideal.span {w} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply sup_le
    · intro a ha
      change y^n*a = 0 at ha
      apply Ideal.mem_sup_left
      change (f y)^n*f a = 0
      rw [←map_pow,←map_mul,ha,map_zero]
    · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton w))
  obtain ⟨E⟩ := principalLayerIso w n
  exact E.length_eq.symm.le.trans (Module.length_le_of_surjective (Submodule.factor le) (Submodule.factor_surjective le))

end
end SquareFreeQuintic
