/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionNormProduct
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreSchemeChow
import Mathlib.Tactic

/-! Norm specialization on common sections for the actual fundamental cycle of the coefficient ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "B" => MvPolynomial (Fin 4) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Choose a common full-degree section of the moving schemes, the limit
and every component. For every affine test polynomial its moving norm
converges to the product of the component norms with their actual generic
multiplicities. The same pair works for all tests. -/
theorem fibreCentreMovingSectionProduct (I : ℕ → Ideal A) [∀ n,(I n).IsPrime]
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n)
    (dim : ∀ n,affineDimension (I n)=3) (e : ℕ) (deg : ∀ n,affineDegree (I n)=(e:ℚ))
    (i : Fin 5) (src : ∀ n,X i∉I n)
    (dimJ : affineDimension (fibreCentreCoefficientIdeal I)=3)
    (degJ : affineDegree (fibreCentreCoefficientIdeal I)=(e:ℚ))
    (live : ∀ p : PrimeSpectrum A,fibreCentreCoefficientIdeal I≤p.asIdeal → affineDimension p.asIdeal=3 → X i∉p.asIdeal) :
    let J := fibreCentreCoefficientIdeal I
    ∃ (T : Finset (PrimeSpectrum A)) (G : Pl) (Z : FibreCentreSurfaceCycle T G),
      (∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      (∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
        (Z.degree p:ℚ)=affineDegree p.val.asIdeal) ∧
      G.IsHomogeneous e ∧ fibreCentreBracketMap G≠0 ∧ G=∏ p,(Z.form p)^(Z.weight p) ∧
      ∀ (D : A),D≠0 → ∀ (E : (Fin 5 → ℂ) → A),(∀ z,eval z D≠0 → E z≠0) →
        ∃ z t,let x := fibreCentreLinearEquation z; let y := fibreCentreLinearEquation t
          let slice := fun U => fibreCentreAffineSectionIdeal U i x y
          eval z D≠0 ∧ eval t (E z)≠0 ∧
          (∀ n,fibreCentreSectionHasDegree (I n) i x y e ∧ fibreCentreCutsRegular (I n⊔Ideal.span {X i-1}) [x,y]) ∧
          fibreCentreSectionHasDegree J i x y e ∧
          (∀ p,fibreCentreSectionHasDegree (Z.ideal p) i x y (Z.degree p) ∧
            fibreCentreCutsRegular (Z.ideal p⊔Ideal.span {X i-1}) [x,y]) ∧
          ∀ f : B,Algebra.norm ℂ (Ideal.Quotient.mk (slice J) f)=
            ∏ p,(Algebra.norm ℂ (Ideal.Quotient.mk (slice (Z.ideal p)) f))^(Z.weight p) ∧
            Tendsto (fun n => Algebra.norm ℂ (Ideal.Quotient.mk (slice (I n)) f)) atTop
              (𝓝 (∏ p,(Algebra.norm ℂ (Ideal.Quotient.mk (slice (Z.ideal p)) f))^(Z.weight p))) := by
  classical
  intro J
  have hJ := fibreCentreCoefficientIdealHomogeneous I hom
  obtain ⟨T,d,G,Z,top,components,degree,_,hg,nzG,prodG⟩ := fibreCentreSchemeChowForm J hJ dimJ
  have de : d=e := by exact_mod_cast degree.trans degJ
  rw [de] at hg
  refine ⟨T,G,Z,top,fun p => ⟨(components p).1,(components p).2.1,(components p).2.2.2.1⟩,hg,nzG,prodG,?_⟩
  intro D nz E good
  let H : ℕ ⊕ Unit ⊕ T → Ideal A := Sum.elim I (Sum.elim (fun _ => J) Z.ideal)
  let d : ℕ ⊕ Unit ⊕ T → ℕ := Sum.elim (fun _ => e) (Sum.elim (fun _ => e) Z.degree)
  have homH (j) : ∀ f∈H j,∀ k,homogeneousComponent k f∈H j := by
    rcases j with n|(_|p); exact hom n; exact hJ; exact Z.homogeneous p
  have dimH (j) : affineDimension (H j)=3 := by
    rcases j with n|(_|p); exact dim n; exact dimJ; exact Z.dimension p
  have degH (j) : affineDegree (H j)=(d j:ℚ) := by
    rcases j with n|(_|p); exact deg n; exact degJ
    change affineDegree (Z.ideal p)=(Z.degree p:ℚ)
    rw [(components p).1]; exact (components p).2.2.2.1.symm
  have liveH (j) (p : PrimeSpectrum A) (incl : H j≤p.asIdeal) (dp : affineDimension p.asIdeal=3) : X i∉p.asIdeal := by
    rcases j with n|(_|k)
    · rw [←prime_same_dimension_eq (h := 2) (I n) p.asIdeal incl (dim n) dp]; exact src n
    · exact live p incl dp
    · apply live p _ dp
      exact ((top _).mp k.property).1.trans ((components k).1 ▸ incl : k.val.asIdeal≤p.asIdeal)
  obtain ⟨z,t,hz,ht,full,assoc⟩ := fibreCentreCommonSectionCycle H homH dimH d degH i liveH J hJ dimJ T top D nz E good
  let x := fibreCentreLinearEquation z
  let y := fibreCentreLinearEquation t
  let slice (U : Ideal A) := fibreCentreAffineSectionIdeal U i x y
  have moving (n) := full (.inl n)
  have special := (full (.inr (.inl ()))).1
  have part (p : T) := (full (.inr (.inr p))).1
  refine ⟨z,t,hz,ht,moving,special,fun p => full (.inr (.inr p)),?_⟩
  intro f
  have localSum (q : PrimeSpectrum B) : coneLocalQuotientLength (slice J) q=
      ∑ p : T,Z.weight p • coneLocalQuotientLength (slice (Z.ideal p)) q := by
    let δ := TauCeti.dehomogenize (R := ℂ) i
    let q' := PrimeSpectrum.comap δ.toRingHom q
    let cut (U : Ideal A) := fibreCentreCutIdeal U [X i-1,x,y]
    have cmp (U : Ideal A) : coneLocalQuotientLength (cut U) q'=coneLocalQuotientLength (slice U) q :=
      fibreCentreAffineSectionLocalLength U i x y q
    have h : coneLocalQuotientLength (cut J) q'=∑ p∈T,(coneLocalQuotientLength J p).toNat • coneLocalQuotientLength (cut p.asIdeal) q' := assoc q'
    rw [←Finset.sum_coe_sort] at h
    refine (cmp J).symm.trans (h.trans (sum_congr rfl (fun p _ => ?_)))
    rw [(components p).1,←(components p).2.1,ENat.toNat_natCast,cmp]
  have product := fibreCentreSectionNormProduct (slice J) (fun p => slice (Z.ideal p)) Z.weight
    special.2.2.2.1 (fun p => (part p).2.2.2.1) localSum f
  refine ⟨product,?_⟩
  rw [←product]
  have chars := fibreCentreCommonSectionCharpoly I hom e i x y (fibreCentreLinearEquationHom z)
    (fibreCentreLinearEquationHom t) (fun n => (moving n).1) special f 0
  have ranks (n) : Module.finrank ℂ (B ⧸ slice (I n))=e := (moving n).1.2.2.2.2
  have rank : Module.finrank ℂ (B ⧸ slice J)=e := special.2.2.2.2
  let _ : ∀ n,Module.Finite ℂ (B ⧸ slice (I n)) := fun n => (moving n).1.2.2.2.1
  let _ : Module.Finite ℂ (B ⧸ slice J) := special.2.2.2.1
  change Tendsto (fun n => Algebra.norm ℂ (Ideal.Quotient.mk (slice (I n)) f)) atTop (𝓝 (Algebra.norm ℂ (Ideal.Quotient.mk (slice J) f)))
  simpa only [Algebra.norm_apply,LinearMap.det_eq_sign_charpoly_coeff,ranks,rank] using
    (tendsto_const_nhds (x := (-1 : ℂ)^e)).mul chars

end
end SquareFreeQuintic
