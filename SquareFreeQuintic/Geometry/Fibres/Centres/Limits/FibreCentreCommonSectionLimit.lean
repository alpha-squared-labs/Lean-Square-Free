/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreCommonSectionCycle
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreSectionEquationLimit
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreSliceCharpolyLimit
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreZeroConeCut
import Mathlib.Tactic

/-! Characteristic polynomials on a general full-degree plane in the ambient affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "B" => MvPolynomial (Fin 4) ℂ

/-- Affine coordinate ideal of the complete section in the chosen chart. -/
def fibreCentreAffineSectionIdeal (I : Ideal A) (i : Fin 5) (x y : A) : Ideal B :=
  (fibreCentreCutIdeal I [x,y]).map (TauCeti.dehomogenize i).toRingHom

/-- Adding fixed cutting equations preserves bounded coefficient approximation,
including when the scheme limit has nilpotents. -/
theorem fibreCentreCutCoefficientIdeal (I : ℕ → Ideal A) (x y : A) :
    fibreCentreCutIdeal (fibreCentreCoefficientIdeal I) [x,y]≤
      fibreCentreCoefficientIdeal (fun n => fibreCentreCutIdeal (I n) [x,y]) := by
  let S (n : ℕ) := fibreCentreCutIdeal (I n) [x,y]
  have inc (n) : I n≤S n := le_sup_left.trans le_sup_left
  have fixed (f : A) (mem : ∀ n,f∈S n) : f∈fibreCentreCoefficientIdeal S :=
    ⟨f.totalDegree,fun _ => f,fun n => ⟨mem n,le_rfl⟩,fun _ => tendsto_const_nhds⟩
  apply sup_le
  · apply sup_le
    · rintro p ⟨b,F,h,lim⟩
      exact ⟨b,F,fun n => ⟨inc n (h n).1,(h n).2⟩,lim⟩
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (fixed x (fun _ =>
        Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (fixed y (fun _ => Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))

/-- If the same pair realizes all degrees, every coefficient of the multiplication
characteristic polynomial on the actual affine section converges to that of
the possibly nonreduced scheme section. No distinguished origin of the plane is needed. -/
theorem fibreCentreCommonSectionCharpoly (I : ℕ → Ideal A)
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n) (e : ℕ) (i : Fin 5)
    (x y : A) (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1)
    (source : ∀ n,fibreCentreSectionHasDegree (I n) i x y e)
    (target : fibreCentreSectionHasDegree (fibreCentreCoefficientIdeal I) i x y e) :
    let J := fibreCentreAffineSectionIdeal (fibreCentreCoefficientIdeal I) i x y
    let U := fun n => fibreCentreAffineSectionIdeal (I n) i x y
    letI : Module.Finite ℂ (B ⧸ J) := target.2.2.2.1
    letI : ∀ n,Module.Finite ℂ (B ⧸ U n) := fun n => (source n).2.2.2.1
    ∀ f : B,∀ k,Tendsto (fun n => (Algebra.lmul ℂ (B ⧸ U n) (Ideal.Quotient.mk (U n) f)).charpoly.coeff k)
      atTop (𝓝 ((Algebra.lmul ℂ (B ⧸ J) (Ideal.Quotient.mk J f)).charpoly.coeff k)) := by
  intro J U
  let finiteJ : Module.Finite ℂ (B ⧸ J) := target.2.2.2.1
  let finiteU : ∀ n,Module.Finite ℂ (B ⧸ U n) := fun n => (source n).2.2.2.1
  let H := fibreCentreCutIdeal (fibreCentreCoefficientIdeal I) [x,y]
  let S (n) := fibreCentreCutIdeal (I n) [x,y]
  let δ := TauCeti.dehomogenize (R := ℂ) i
  apply @fibreCentreSliceCharpolyLimit 4 U J finiteU finiteJ (fun n => (source n).2.2.2.2.trans target.2.2.2.2.symm)
  have cuts := fibreCentreSectionPostulation H (doubleHom _ (fibreCentreCoefficientIdealHomogeneous I hom) x y hx hy) i target.2.2.1
  filter_upwards [cuts] with d lift p hp small
  obtain ⟨g,mem,bd,img⟩ := lift p hp small
  have hit := fibreCentreCutCoefficientIdeal I x y mem
  obtain ⟨v,hv,conv⟩ := (fibreCentreCoefficientIdealCutoff S (fun n => doubleHom (I n) (hom n) x y hx hy) bd).mp hit
  refine ⟨fun n => δ (v n),fun n => ⟨Ideal.mem_map_of_mem _ (hv n).1,(TauCeti.totalDegree_dehomogenize_le i _).trans (hv n).2⟩,fun a => ?_⟩
  rw [←img]
  exact fibreCentreCoefficientFunctional ((lcoeff ℂ a).comp δ.toLinearMap) v g (fun n => (hv n).2) bd conv

end
end SquareFreeQuintic
