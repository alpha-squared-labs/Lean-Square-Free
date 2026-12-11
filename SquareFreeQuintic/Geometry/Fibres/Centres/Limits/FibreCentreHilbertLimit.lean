/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreCoefficientIdeal
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreSubspaceLimit
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! A single homogeneous limit ideal realizes the eventual Hilbert functions in every cutoff. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
private abbrev H (b : ℕ) := ↥(totalSpace (σ := Fin 5) (K := ℂ) b)
private abbrev Index (b : ℕ) := {s : Fin 5 →₀ ℕ // s.degree≤b}
private abbrev E (b : ℕ) := EuclideanSpace ℂ (Index b)

private theorem outsideZero {b : ℕ} (p : H b) {s : Fin 5 →₀ ℕ} (out : ¬s.degree≤b) :
    p.val.coeff s=0 := by
  by_contra nz
  exact out ((le_totalDegree (mem_support_iff.mpr nz)).trans (mem_totalSpace.mp p.property))

private def coords (b : ℕ) : H b ≃ₗ[ℂ] E b :=
  let B := basisRestrictTotalDegree (Fin 5) ℂ b
  let id := LinearEquiv.ofEq _ _ (restrictTotalDegree_eq_restrictSupport (Fin 5) ℂ b).symm
  (id.trans B.equivFun).trans (WithLp.linearEquiv 2 ℂ _).symm

private theorem coordApply (b : ℕ) (x : H b) (s : Index b) : coords b x s = x.val.coeff s.val := by
  dsimp only [coords,LinearEquiv.trans_apply]
  exact basisRestrictTotalDegree_repr_apply b _ s

private theorem coordLimit {b : ℕ} (F : ℕ → H b) (p : H b) :
    Tendsto (fun n => coords b (F n)) atTop (𝓝 (coords b p)) ↔
      ∀ s,Tendsto (fun n => (F n).val.coeff s) atTop (𝓝 (p.val.coeff s)) := by
  constructor
  · intro lim s
    by_cases hs : s.degree≤b
    · have h := ((PiLp.continuous_apply 2 _ (⟨s,hs⟩ : Index b)).tendsto _).comp lim
      simpa only [Function.comp_def,coordApply] using h
    · simp only [outsideZero _ hs]; exact tendsto_const_nhds
  · intro conv
    apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro s
    change Tendsto (fun n => coords b (F n) s) _ (𝓝 (coords b p s))
    simpa only [coordApply] using conv s.val

private def equations (I : Ideal A) (b : ℕ) : Submodule ℂ (E b) :=
  LinearMap.ker (((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (totalSpace b).subtype).comp (coords b).symm.toLinearMap)

private theorem memEquations (I : Ideal A) (b : ℕ) (x : E b) :
    x∈equations I b ↔ ((coords b).symm x).val∈I := Ideal.Quotient.eq_zero_iff_mem

private theorem quotientRank (I : Ideal A) (b : ℕ) :
    fibreCentreHilbert I b+Module.finrank ℂ (equations I b)=Module.finrank ℂ (E b) := by
  let f := ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (totalSpace b).subtype).comp (coords b).symm.toLinearMap
  have ran : LinearMap.range f=(totalSpace b).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,((coords b).symm x).property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨coords b ⟨p,hp⟩,?_⟩
      change Ideal.Quotient.mk I ((coords b).symm (coords b ⟨p,hp⟩)).val=_
      rw [LinearEquiv.symm_apply_apply]; rfl
  have dims := LinearMap.finrank_range_add_finrank_ker f
  rw [ran] at dims
  exact dims

private theorem limitSpace (I : ℕ → Ideal A) (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n)
    (b : ℕ) (V : Submodule ℂ (E b)) (charV : ∀ x : E b,x∈V ↔
      ∃ u : ℕ → E b,(∀ n,u n∈equations (I n) b) ∧ Tendsto u atTop (𝓝 x)) :
    V=equations (fibreCentreCoefficientIdeal I) b := by
  ext x
  let p := (coords b).symm x
  rw [charV,memEquations,fibreCentreCoefficientIdealCutoff I hom (mem_totalSpace.mp p.property)]
  constructor
  · rintro ⟨u,mem,lim⟩
    let F (n : ℕ) := (coords b).symm (u n)
    refine ⟨fun n => (F n).val,fun n => ⟨(memEquations _ _ _).mp (mem n),mem_totalSpace.mp (F n).property⟩,?_⟩
    apply (coordLimit F p).mp
    simpa only [F,p,LinearEquiv.apply_symm_apply] using lim
  · rintro ⟨F,mem,conv⟩
    let f (n : ℕ) : H b := ⟨F n,mem_totalSpace.mpr (mem n).2⟩
    refine ⟨fun n => coords b (f n),fun n => (memEquations ..).mpr ?_,?_⟩
    · simpa only [LinearEquiv.symm_apply_apply] using (mem n).1
    · simpa only [p,LinearEquiv.apply_symm_apply] using (coordLimit f p).mpr conv

/-- For every sequence of homogeneous ideals in the five original coordinates,
one subsequence has a homogeneous coefficient-limit ideal whose filtered
Hilbert function in each fixed degree eventually agrees with the sequence. -/
theorem fibreCentreHilbertLimit (I : ℕ → Ideal A)
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n) :
    ∃ k : ℕ → ℕ,StrictMono k ∧
      let J := fibreCentreCoefficientIdeal (I ∘ k)
      (∀ p∈J,∀ j,homogeneousComponent j p∈J) ∧
      ∀ b,∀ᶠ n in atTop,fibreCentreHilbert (I (k n)) b=fibreCentreHilbert J b := by
  obtain ⟨k,V,incr,spaces⟩ := fibreCentreSubspaceSubsequence E (fun n d => equations (I n) d)
  refine ⟨k,incr,fibreCentreCoefficientIdealHomogeneous _ (fun n => hom (k n)),fun b => ?_⟩
  let J := fibreCentreCoefficientIdeal (I ∘ k)
  have eqn : V b=equations J b := limitSpace _ (fun n => hom (k n)) b _ (spaces b).1
  filter_upwards [(spaces b).2] with n dim
  rw [eqn] at dim
  exact Nat.add_right_cancel ((congrArg (fibreCentreHilbert (I (k n)) b+·) dim.symm).trans
    ((quotientRank _ b).trans (quotientRank J b).symm))

end
end SquareFreeQuintic
