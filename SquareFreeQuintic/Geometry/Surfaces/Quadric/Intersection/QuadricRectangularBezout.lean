/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineBox
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowerSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! An affine intersection bound with the two ruling degrees kept separate. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial Submodule
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "box" => quadricAffineBox

private theorem boxMono {a b c d : ℕ} (h : a≤c) (h' : b≤d) : box a b≤box c d := by
  intro P hP
  obtain ⟨p,q⟩ := (quadricAffineBoxMem _ _ _).mp hP
  exact (quadricAffineBoxMem _ _ _).mpr ⟨p.trans h,q.trans h'⟩

private theorem mulBoxMem (f : A) {x : A} {u v : ℕ} (hx : x∈box u v) :
    f*x∈box (u+f.degreeOf 0) (v+f.degreeOf 1) := by
  obtain ⟨a,b⟩ := (quadricAffineBoxMem _ _ _).mp hx
  apply (quadricAffineBoxMem _ _ _).mpr
  exact ⟨(degreeOf_mul_le ..).trans (by omega),(degreeOf_mul_le ..).trans (by omega)⟩

private theorem boxFactor (f : A) (fn : f≠0) {x : A} {u v : ℕ}
    (hx : f*x∈box (u+f.degreeOf 0) (v+f.degreeOf 1)) : x∈box u v := by
  by_cases zero : x=0
  · exact zero ▸ zero_mem _
  obtain ⟨a,b⟩ := (quadricAffineBoxMem _ _ _).mp hx
  rw [degreeOf_mul_eq fn zero] at a b
  exact (quadricAffineBoxMem _ _ _).mpr ⟨by omega,by omega⟩

private theorem rectanglePairRank (f g : A) (fn : f≠0) (gn : g≠0) (proper : IsRelPrime f g) (n : ℕ) :
    let a := f.degreeOf 0
    let b := f.degreeOf 1
    let c := g.degreeOf 0
    let d := g.degreeOf 1
    let H := box (n+a+c) (n+b+d)
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span ({f,g} : Set A))
    finrank ℂ (H.map q.toLinearMap)≤a*d+b*c := by
  intro a b c d H q
  let mulBy (w : A) := LinearMap.mulLeft ℂ w
  let U := (box (n+c) (n+d)).map (mulBy f)
  let V := (box (n+a) (n+b)).map (mulBy g)
  have uDim : finrank ℂ U=(n+c+1)*(n+d+1) := by
    rw [←quadricAffineBoxRank]
    exact (equivMapOfInjective (mulBy f) (mul_right_injective₀ fn) _).finrank_eq.symm
  have vDim : finrank ℂ V=(n+a+1)*(n+b+1) := by
    rw [←quadricAffineBoxRank]
    exact (equivMapOfInjective (mulBy g) (mul_right_injective₀ gn) _).finrank_eq.symm
  have small : U⊓V≤(box n n).map (mulBy (f*g)) := by
    rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
    change g*y=f*x at eq
    obtain ⟨t,et⟩ := proper.dvd_of_dvd_mul_left (show f ∣ g*y from ⟨x,eq⟩)
    rw [et] at hy
    have ht : t∈box n n := boxFactor f fn hy
    exact ⟨t,ht,by change f*g*t=f*x; rw [mul_comm f g,mul_assoc,←et,eq]⟩
  have loss := (finrank_mono small).trans (finrank_map_le (mulBy (f*g)) (box n n))
  rw [quadricAffineBoxRank] at loss
  have uH : U≤H := by
    rintro _ ⟨x,hx,rfl⟩
    have h : f*x∈box (n+c+a) (n+d+b) := mulBoxMem f hx
    change f*x∈box (n+a+c) (n+b+d)
    rwa [add_right_comm n c a,add_right_comm n d b] at h
  have vH : V≤H := by
    rintro _ ⟨x,hx,rfl⟩
    exact mulBoxMem g hx
  have killU : U≤q.toLinearMap.ker := by
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Ideal.span ({f,g} : Set A)).mul_mem_right x (Ideal.subset_span (by simp))))
  have killV : V≤q.toLinearMap.ker := by
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Ideal.span ({f,g} : Set A)).mul_mem_right x (Ideal.subset_span (by simp))))
  let f₀ := q.toLinearMap.domRestrict H
  let D := H.subtype
  have K : U⊔V≤f₀.ker.map D := by
    intro x hx
    exact ⟨⟨x,(sup_le uH vH) hx⟩,(sup_le killU killV) hx,rfl⟩
  have rankK := finrank_mono K
  rw [←(equivMapOfInjective D H.injective_subtype f₀.ker).finrank_eq] at rankK
  have exactQ := f₀.finrank_range_add_finrank_ker
  have hDim : finrank ℂ H=(n+a+c+1)*(n+b+d+1) := quadricAffineBoxRank ..
  rw [LinearMap.range_domRestrict,hDim] at exactQ
  have exactPair := finrank_sup_add_finrank_inf_eq U V
  rw [uDim,vDim] at exactPair
  change finrank ℂ (H.map q.toLinearMap)≤_
  nlinarith only [exactQ,exactPair,loss,rankK]

/-- The total of the affine intersection lengths is at most the product
in the two ruling degrees, with both mixed terms retained. This bound
allows intersections outside the affine chart. -/
theorem quadricRectangularBezoutBound {f g : A} (fn : f≠0) (gn : g≠0) (proper : IsRelPrime f g) :
    let I := Ideal.span ({f,g} : Set A)
    Module.Finite ℂ (A ⧸ I) ∧
      finrank ℂ (A ⧸ I) ≤ f.degreeOf 0*g.degreeOf 1+f.degreeOf 1*g.degreeOf 0 := by
  intro I
  let q := Ideal.Quotient.mkₐ ℂ I
  let U (n : ℕ) := (box (n+f.degreeOf 0+g.degreeOf 0) (n+f.degreeOf 1+g.degreeOf 1)).map q.toLinearMap
  let rank (n : ℕ) := finrank ℂ (U n)
  have bound (n : ℕ) : rank n≤f.degreeOf 0*g.degreeOf 1+f.degreeOf 1*g.degreeOf 0 :=
    rectanglePairRank f g fn gn proper n
  have cap : BddAbove (Set.range rank) := ⟨_,by rintro _ ⟨n,rfl⟩; exact bound n⟩
  obtain ⟨n,hn⟩ := Nat.sSup_mem (Set.range_nonempty rank) cap
  have finite (n : ℕ) : Module.Finite ℂ (U n) := Module.Finite.map _ _
  have stable (m : ℕ) : U n=U (n+m) := by
    let _ := finite (n+m)
    apply eq_of_le_of_finrank_le
    · exact map_mono (boxMono (by omega) (by omega))
    · change rank (n+m)≤rank n
      rw [hn]
      exact le_csSup cap ⟨_,rfl⟩
  have full : U n=⊤ := by
    apply top_unique
    intro y _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [stable (max (p.degreeOf 0) (p.degreeOf 1))]
    refine ⟨p,(quadricAffineBoxMem _ _ _).mpr ⟨?_,?_⟩,rfl⟩ <;> omega
  have onto : Function.Surjective (U n).subtype := fun y => ⟨⟨y,by rw [full]; trivial⟩,rfl⟩
  let _ := finite n
  let _ := Module.Finite.of_surjective (U n).subtype onto
  have h := bound n
  change finrank ℂ (U n)≤_ at h
  rw [full,finrank_top] at h
  exact ⟨inferInstance,h⟩

/-- Closed-point form of the rectangular Bézout bound. -/
theorem quadricRectangularBezoutPoints {f g : A} (fn : f≠0) (gn : g≠0) (proper : IsRelPrime f g) :
    ∃ T : Finset (Fin 2 → ℂ), (∀ p,p∈T ↔ eval p f=0 ∧ eval p g=0) ∧
      ∑ p ∈ T,planeAffinePointLength p f g ≤
        ((f.degreeOf 0*g.degreeOf 1+f.degreeOf 1*g.degreeOf 0:ℕ):ℕ∞) := by
  classical
  let I := Ideal.span ({f,g} : Set A)
  obtain ⟨finite,degree⟩ := quadricRectangularBezoutBound fn gn proper
  let _ : Module.Finite ℂ (A ⧸ I) := finite
  obtain ⟨T,support,sum⟩ := planeAffineIdealPoints I
  refine ⟨T,fun p => ?_,?_⟩
  · rw [support]
    simp [I,Ideal.span_le,Set.insert_subset_iff]
  · have term (p : Fin 2 → ℂ) : planeAffinePointLength p f g=planePointIdealLength p I := by
      let S := Localization.AtPrime (vanishingIdeal ℂ {p} : Ideal A)
      have ideal : I.map (algebraMap A S)=Ideal.span {algebraMap A S f,algebraMap A S g} := by
        rw [show I=Ideal.span ({f,g} : Set A) from rfl,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
      exact congrArg (fun J : Ideal S => Module.length S (S ⧸ J)) ideal.symm
    rw [sum_congr rfl (fun p _ => term p),←sum]
    exact_mod_cast degree

end
end SquareFreeQuintic
