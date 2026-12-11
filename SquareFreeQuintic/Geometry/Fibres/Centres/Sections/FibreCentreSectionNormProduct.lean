/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreCommonSectionLimit
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowNorm
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreRegularCutColon
import Mathlib.Tactic

/-! Component norm powers on a full-degree common plane in its ambient affine coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "B" => MvPolynomial (Fin 4) ℂ

/-- Local length in the ambient affine ring after imposing both plane equations. -/
theorem fibreCentreAffineSectionLocalLength (I : Ideal A) (i : Fin 5) (x y : A) (q : PrimeSpectrum B) :
    let δ := TauCeti.dehomogenize (R := ℂ) i
    coneLocalQuotientLength (fibreCentreCutIdeal I [X i-1,x,y]) (PrimeSpectrum.comap δ.toRingHom q)=
      coneLocalQuotientLength (fibreCentreAffineSectionIdeal I i x y) q := by
  intro δ
  obtain ⟨onto,ker⟩ := fibreCentreDehomogenizeKernel i
  have eqn := fibreBoundaryQuotientLocalLength δ.toRingHom onto q (fibreCentreCutIdeal I [x,y])
  rw [cutCons I (X i-1) [x,y],fibreCentreCutIdealSup]
  rwa [show RingHom.ker δ.toRingHom=Ideal.span {X i-1} from ker,sup_comm] at eqn

/-- On a finite affine section, additivity of point lengths gives a product of
norms, with no reducedness or separation assumption on the component sections. -/
theorem fibreCentreSectionNormProduct {r : ℕ} {κ : Type} [Fintype κ]
    (J : Ideal (MvPolynomial (Fin r) ℂ)) (U : κ → Ideal (MvPolynomial (Fin r) ℂ)) (w : κ → ℕ)
    (fin : Module.Finite ℂ (_ ⧸ J)) (finite : ∀ j,Module.Finite ℂ (_ ⧸ U j))
    (loc : ∀ q,coneLocalQuotientLength J q=∑ j,w j • coneLocalQuotientLength (U j) q)
    (f : MvPolynomial (Fin r) ℂ) :
    Algebra.norm ℂ (Ideal.Quotient.mk J f)=∏ j,(Algebra.norm ℂ (Ideal.Quotient.mk (U j) f))^(w j) := by
  classical
  obtain ⟨v,atJ,_⟩ := @fibreCentreAffineCycle r J fin
  choose b atU _ using fun j => @fibreCentreAffineCycle r (U j) (finite j)
  let S := v.support ∪ univ.biUnion (fun j => (b j).support)
  have restrict (a : (Fin r → ℂ) →₀ ℕ) (ha : a.support⊆S) :
      ∏ z∈a.support,(eval z f)^(a z)=∏ z∈S,(eval z f)^(a z) :=
    prod_subset ha (fun z _ hz => by rw [Finsupp.notMem_support_iff.mp hz,pow_zero])
  have atPoint (z : Fin r → ℂ) : v z=∑ j,w j*b j z := by
    have eqn := loc (⟨vanishingIdeal ℂ {z},inferInstance⟩ : PrimeSpectrum (MvPolynomial (Fin r) ℂ))
    change planePointIdealLength z J=∑ j,w j • planePointIdealLength z (U j) at eqn
    simp only [←atJ,←atU,nsmul_eq_mul] at eqn
    exact_mod_cast eqn
  have normJ := (@fibreCentreAffineNorm r J fin v atJ f).trans (restrict v subset_union_left)
  have normU (j) := (@fibreCentreAffineNorm r (U j) (finite j) (b j) (atU j) f).trans
    (restrict (b j) (fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ j,hz⟩)))
  simp_rw [normJ,normU,←Finset.prod_pow]
  calc
    _ = ∏ z∈S,∏ j,((eval z f)^(b j z))^(w j) := by
      apply prod_congr rfl
      intro z _
      rw [atPoint,←Finset.prod_pow_eq_pow_sum]
      exact prod_congr rfl (fun j _ => by rw [←pow_mul,Nat.mul_comm])
    _ = _ := Finset.prod_comm

end
end SquareFreeQuintic
