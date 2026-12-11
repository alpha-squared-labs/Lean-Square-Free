/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionAssociativity
public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSliceBasis
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The actual affine plane with two independent intercepts in a pivot chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₂" => MvPolynomial (Fin 2) ℂ

/-- Dehomogenize and impose both parallel affine equations in the original
pivot coordinates. At first intercept zero this is the marked section. -/
def fibreCentreTranslatedChart (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) (a c : ℂ) : A₅ →ₐ[ℂ] A₂ :=
  (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (C a+fibreCentreLinearNormal d)).comp (TauCeti.dehomogenize i)

private theorem comapPrincipal {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (onto : Function.Surjective φ) (x : R) :
    (Ideal.span {φ x}).comap φ=RingHom.ker φ ⊔ Ideal.span {x} := by
  rw [←Set.image_singleton,←Ideal.map_span,Ideal.comap_map_of_surjective φ onto]
  exact sup_comm .. 

/-- The chart quotient by the single equation identifying the pivot with one. -/
theorem fibreCentreDehomogenizeKernel {r : ℕ} (i : Fin (r+1)) :
    let δ := TauCeti.dehomogenize (R := ℂ) i
    Function.Surjective δ ∧ RingHom.ker δ.toRingHom=Ideal.span {X i-1} := by
  intro δ
  have same : δ=fibreCentrePivotSection i 1 := by
    apply algHom_ext
    intro j
    cases j using Fin.succAboveCases i with
    | x => simp [δ,section_free]
    | p j => simp [δ,section_normal]
  rw [same]
  exact ⟨(fibreCentrePivotSectionKernel i 1).1,by rw [(fibreCentrePivotSectionKernel i 1).2,map_one]⟩

/-- Two fixed homogeneous linear forms give the kernel of every translated
chart together with the dehomogenizing equation. The map is surjective
for every pair of intercepts. -/
theorem fibreCentreTranslatedChartKernel (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) :
    ∃ u v : A₅,u.IsHomogeneous 1 ∧ v.IsHomogeneous 1 ∧ ∀ a c,
      let ψ := fibreCentreTranslatedChart i k h b d a c
      Function.Surjective ψ ∧ RingHom.ker ψ.toRingHom=fibreCentreCutIdeal ⊥ [X i-1,u-C a,v-C c] := by
  let g : A₃ := X h-∑ j,C (d j)*X (h.succAbove j)
  let f : A₄ := X k-∑ j,C (b j)*X (k.succAbove j)
  let G := rename k.succAbove g
  let u := rename i.succAbove G
  let v := rename i.succAbove f
  have lin {n : ℕ} (j : Fin (n+1)) (s : Fin n → ℂ) :
      (X j-∑ t,C (s t)*X (j.succAbove t)).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).sub (IsHomogeneous.sum _ _ _ fun t _ => (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _))
  refine ⟨u,v,(lin h d).rename_isHomogeneous.rename_isHomogeneous,(lin k b).rename_isHomogeneous,?_⟩
  intro a c ψ
  let δ := TauCeti.dehomogenize (R := ℂ) i
  let η := fibreCentrePivotSection k (fibreCentreAffineCut c b)
  let ξ := fibreCentrePivotSection h (C a+fibreCentreLinearNormal d)
  obtain ⟨sδ,kδ⟩ := fibreCentreDehomogenizeKernel i
  obtain ⟨sη,kη⟩ := fibreCentrePivotSectionKernel k (fibreCentreAffineCut c b)
  obtain ⟨sξ,kξ⟩ := fibreCentrePivotSectionKernel h (C a+fibreCentreLinearNormal d)
  let θ := η.comp δ
  have δu : θ (u-C a)=g-C a := by
    rw [map_sub,show θ (C a)=C a from θ.commutes a]
    change η (δ (rename i.succAbove G))-C a=_
    rw [show δ (rename i.succAbove G)=G from TauCeti.dehomogenize_rename_succAbove i G]
    rw [show η G=g from section_rename k _ g]
  have δv : δ (v-C c)=f-C c := by
    simp [v,δ,algHom_C,MvPolynomial.algebraMap_eq]
  have kη' : RingHom.ker η.toRingHom=Ideal.span {f-C c} := by
    rw [kη]; congr 1; congr 1
    simp only [f,fibreCentreAffineCut,map_add,map_sum,map_mul,rename_C,rename_X]
    abel
  have kξ' : RingHom.ker ξ.toRingHom=Ideal.span {g-C a} := by
    rw [kξ]; congr 1; congr 1
    simp only [g,fibreCentreLinearNormal,map_add,map_sum,map_mul,rename_C,rename_X]
    abel
  refine ⟨sξ.comp (sη.comp sδ),?_⟩
  change RingHom.ker (ξ.toRingHom.comp θ.toRingHom)=_
  rw [←RingHom.comap_ker,kξ',←δu,show θ (u-C a)=θ.toRingHom (u-C a) from rfl,
    comapPrincipal θ.toRingHom (show Function.Surjective θ from sη.comp sδ)]
  rw [show θ.toRingHom=η.toRingHom.comp δ.toRingHom from rfl,←RingHom.comap_ker,kη',←δv,
    show δ (v-C c)=δ.toRingHom (v-C c) from rfl,comapPrincipal δ.toRingHom sδ,kδ]
  simp only [fibreCentreCutIdeal,List.foldl_cons,List.foldl_nil,bot_sup_eq]
  ac_rfl

end
end SquareFreeQuintic
