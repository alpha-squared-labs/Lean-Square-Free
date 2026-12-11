/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertLimit
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidencePrime
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreBracketChart
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Tactic

/-! The universal point-direction equation specializes into the actual homogeneous limit ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- A fixed linear combination of bounded Plücker coefficients with polynomial
values specializes into the bounded coefficient-limit ideal of its moving values. -/
theorem fibreCentreLinearEquationLimit (I : ℕ → Ideal A) {e : ℕ}
    (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (conv : ∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (L : restrictTotalDegree FibreCentrePluckerIndex ℂ e →ₗ[ℂ] A) (mem : ∀ n,L (R n)∈I n) :
    L Q∈fibreCentreCoefficientIdeal I := by
  classical
  let B := basisRestrictTotalDegree FibreCentrePluckerIndex ℂ e
  let d := univ.sup fun i => (L (B i)).totalDegree
  have bound (P : restrictTotalDegree FibreCentrePluckerIndex ℂ e) : L P∈totalSpace d := by
    rw [←B.sum_repr P,map_sum]
    exact Submodule.sum_mem _ (fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (mem_totalSpace.mpr (le_sup (f := fun i => (L (B i)).totalDegree) (mem_univ i))))
  refine ⟨d,fun n => L (R n),fun n => ⟨mem n,mem_totalSpace.mp (bound _)⟩,?_⟩
  have coord : Tendsto (fun n => B.equivFun (R n)) atTop (𝓝 (B.equivFun Q)) := by
    apply tendsto_pi_nhds.mpr
    intro s
    simpa only [B,Module.Basis.equivFun_apply,basisRestrictTotalDegree_repr_apply] using conv s.val
  intro s
  let φ := (lcoeff ℂ s).comp (L.comp B.equivFun.symm.toLinearMap)
  simpa only [Function.comp_def,φ,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,lcoeff_apply] using
    (φ.continuous_of_finiteDimensional.tendsto _).comp coord

private def directionCoeff (s : Fin 5 →₀ ℕ) : Pl →ₗ[ℂ] A where
  toFun P := (fibreCentrePointDirection P).coeff s
  map_add' F G := by simp
  map_smul' c F := by
    change (fibreCentrePointDirection (c • F)).coeff s=c • (fibreCentrePointDirection F).coeff s
    rw [smul_eq_C_mul,map_mul,show fibreCentrePointDirection (C c)=C (C c) from eval₂Hom_C ..,coeff_C_mul,smul_eq_C_mul]

private theorem incidenceCoefficients (I : Ideal A) (P : Pl) :
    P∈fibreCentreIncidenceIdeal I ↔ ∀ s,directionCoeff s P∈I := by
  change map (Ideal.Quotient.mk I) (fibreCentrePointDirection P)=0 ↔ _
  simp only [MvPolynomial.ext_iff,coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- Membership in the point-direction incidence kernel passes to coefficient
limits, before taking the radical of the limiting surface ideal. -/
theorem fibreCentreIncidenceKernelLimit (I : ℕ → Ideal A) {e : ℕ}
    (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (conv : ∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (inc : ∀ n,(R n).val∈fibreCentreIncidenceIdeal (I n)) :
    Q.val∈fibreCentreIncidenceIdeal (fibreCentreCoefficientIdeal I) := by
  apply (incidenceCoefficients ..).mpr
  intro s
  exact fibreCentreLinearEquationLimit I R Q conv ((directionCoeff s).comp (restrictTotalDegree _ ℂ e).subtype)
    (fun n => (incidenceCoefficients ..).mp (inc n) s)

/-- On an integral cone, a positive-degree line-incidence form belongs to the
universal incidence kernel, also on frames with dependent columns. -/
theorem fibreCentreFormInIncidenceIdeal (I : Ideal A) [I.IsPrime] (P : Pl) {e : ℕ}
    (hom : P.IsHomogeneous e) (pos : 0<e) (inc : fibreCentreLineIncidence I P) :
    P∈fibreCentreIncidenceIdeal I := by
  apply (fibreCentreIncidenceIdealIff I P).mpr
  intro y hy u
  by_cases nz : fibreCentreMinors y u=0
  · rw [nz]
    have hz := hom.eval_smul 0 (0 : FibreCentrePluckerIndex → ℂ)
    simpa [zero_pow pos.ne'] using hz
  · obtain ⟨s,hs⟩ : ∃ s,fibreCentreMinors y u s≠0 := by
      by_contra! eqn
      exact nz (funext eqn)
    exact (inc y u (fibreCentreMinorIndependent y u s.val.1 s.val.2 hs)).mpr
      ⟨1,0,Or.inl one_ne_zero,by simpa only [one_smul,zero_smul,add_zero] using (mem_zeroLocus_iff.mp hy)⟩

/-- At any integral component of the limiting scheme its primitive incidence
equation divides the limiting relation in the Grassmann coordinate ring. -/
theorem fibreCentreLimitComponentDivisor {I P : Ideal A} (le : I≤P)
    (Q F : Pl) (mem : Q∈fibreCentreIncidenceIdeal I)
    (principal : ∀ H,H∈fibreCentreIncidenceIdeal P ↔
      ∃ B,fibreCentreBracketMap H=fibreCentreBracketMap (F*B)) :
    ∃ B,fibreCentreBracketMap Q=fibreCentreBracketMap (F*B) :=
  (principal Q).mp ((incidenceCoefficients P Q).mpr (fun s => le ((incidenceCoefficients I Q).mp mem s)))

end
end SquareFreeQuintic
