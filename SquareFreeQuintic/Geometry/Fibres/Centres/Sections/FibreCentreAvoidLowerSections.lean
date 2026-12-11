/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionRegularTranslates
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/-! Generic intercepts remove every lower-dimensional homogeneous prime from the affine section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ

private theorem polynomialGeneric (p : A₂) (nz : p≠0) :
    ∀ᶠ a : ℂ in cofinite,∀ᶠ b : ℂ in cofinite,eval ![a,b] p≠0 := by
  obtain ⟨z,live⟩ : ∃ z : Fin 2 → ℂ,eval z p≠0 := by
    by_contra! all
    exact nz (MvPolynomial.funext fun z => (all z).trans (map_zero _).symm)
  have first (a : ℂ) : (aeval ![Polynomial.X,Polynomial.C (z 1)] p).eval a=eval ![a,z 1] p := by
    have comp : (Polynomial.aeval a).comp (aeval (R := ℂ) ![Polynomial.X,Polynomial.C (z 1)])=aeval ![a,z 1] := by
      apply algHom_ext; intro j; fin_cases j <;> simp
    exact DFunLike.congr_fun comp p
  have hn : aeval ![Polynomial.X,Polynomial.C (z 1)] p≠0 := by
    intro eqn; apply live
    rw [←show ![z 0,z 1]=z from by funext j; fin_cases j <;> rfl,←first,eqn,Polynomial.eval_zero]
  filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite hn] with a ha
  have second (b : ℂ) : (aeval ![Polynomial.C a,Polynomial.X] p).eval b=eval ![a,b] p := by
    have comp : (Polynomial.aeval b).comp (aeval (R := ℂ) ![Polynomial.C a,Polynomial.X])=aeval ![a,b] := by
      apply algHom_ext; intro j; fin_cases j <;> simp
    exact DFunLike.congr_fun comp p
  have hn' : aeval ![Polynomial.C a,Polynomial.X] p≠0 := by
    intro eqn; apply ha
    rw [first,←second,eqn,Polynomial.eval_zero]
  exact (Polynomial.eventually_eval_ne_zero_cofinite hn').mono fun b hb => second b ▸ hb

/-- A cone of dimension less than three contributes no affine intersection
to general parallel plane sections: its image under the three homogeneous
linear coordinates satisfies a nonzero homogeneous relation. -/
theorem fibreCentreAvoidLowerSections (p : PrimeSpectrum A) (hom : ∀ f∈p.asIdeal,∀ n,homogeneousComponent n f∈p.asIdeal)
    (dim : affineDimension p.asIdeal<3) (i : Fin r) (u v : A) (hu : u.IsHomogeneous 1) (hv : v.IsHomogeneous 1) :
    ∀ᶠ a : ℂ in cofinite,∀ᶠ b : ℂ in cofinite,fibreCentreCutIdeal p.asIdeal [X i-1,u-C a,v-C b]=⊤ := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ p.asIdeal
  let x : Fin 3 → A := ![X i,u,v]
  let y (j : Fin 3) := q (x j)
  have linear (j : Fin 3) : (x j).IsHomogeneous 1 := by fin_cases j <;> first | exact isHomogeneous_X .. | exact hu | exact hv
  have dependent : ¬AlgebraicIndependent ℂ y := by
    intro ind
    have bound := ind.lift_cardinalMk_le_trdeg
    have eqn : (affineDimension p.asIdeal:Cardinal)=Algebra.trdeg ℂ (A ⧸ p.asIdeal) :=
      hilbert_natDegree_eq_trdeg p.asIdeal _ (coordinateHilbert_eventually _)
    rw [←eqn,Cardinal.mk_fintype,Fintype.card_fin] at bound
    have bd : (3 : Cardinal.{0})≤(affineDimension p.asIdeal : Cardinal.{0}) := by simpa using bound
    exact (Nat.not_le_of_gt dim) (by exact_mod_cast bd)
  rw [algebraicIndependent_iff] at dependent
  push Not at dependent
  obtain ⟨P,van,nz⟩ := dependent
  obtain ⟨j,hj⟩ : ∃ j,homogeneousComponent j P≠0 := by
    by_contra! all
    exact nz (by rw [←sum_homogeneousComponent P]; simp [all])
  let F := homogeneousComponent j P
  have pP : aeval x P∈p.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((comp_aeval_apply x q P).trans van)
  have pF : aeval x F∈p.asIdeal := by
    exact (weightedHomogeneousComponent_aeval (w := 1) (v := 1) linear P j) ▸ hom _ pP j
  let R := TauCeti.dehomogenize (R := ℂ) (0 : Fin 3) F
  have nr : R≠0 := TauCeti.dehomogenize_ne_zero_of_isHomogeneous 0 (homogeneousComponent_isHomogeneous j P) hj
  filter_upwards [polynomialGeneric R nr] with a good
  filter_upwards [good] with b hab
  let K := fibreCentreCutIdeal p.asIdeal [X i-1,u-C a,v-C b]
  let π := Ideal.Quotient.mkₐ ℂ K
  have le : p.asIdeal≤K := (le_sup_left.trans le_sup_left).trans le_sup_left
  have kill : π (aeval x F)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (le pF)
  have coord (t : Fin 3) : π (x t)=algebraMap ℂ (A ⧸ K) (![1,a,b] t) := by
    have zero {f : A} {s : ℂ} (hs : f-C s∈K) : π f=algebraMap ℂ (A ⧸ K) s := by
      apply sub_eq_zero.mp
      rw [←show π (C s)=_ from π.commutes s,←map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
    fin_cases t
    · apply zero; change X i-C (1:ℂ)∈K; rw [map_one]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · apply zero; exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · apply zero; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have restriction : π.comp (aeval (R := ℂ) x)=(Algebra.ofId ℂ (A ⧸ K)).comp (aeval ![1,a,b]) := by
    apply algHom_ext
    intro t; simpa only [AlgHom.comp_apply,aeval_X,Algebra.ofId_apply] using coord t
  have scalar : π (C (eval ![1,a,b] F))=0 := by
    rw [←kill]
    exact (DFunLike.congr_fun restriction F).symm
  have nz' : eval ![1,a,b] F≠0 := by
    rw [TauCeti.eval_dehomogenize] at hab
    simpa only [show Fin.insertNth (α := fun _ => ℂ) (0 : Fin 3) 1 ![a,b]=![1,a,b] by funext t; fin_cases t <;> rfl] using hab
  exact K.eq_top_of_isUnit_mem (Ideal.Quotient.eq_zero_iff_mem.mp scalar) ((isUnit_iff_ne_zero.mpr nz').map C)

end
end SquareFreeQuintic
