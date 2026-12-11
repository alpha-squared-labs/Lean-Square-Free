/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionPostulation
public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreCoefficientIdeal
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! Actual ambient equation limits supply same-degree relations on finite affine sections. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₂" => MvPolynomial (Fin 2) ℂ

/-- Every fixed linear functional on bounded-degree polynomials preserves
coefficientwise convergence, including evaluation after a fixed linear cut. -/
theorem fibreCentreCoefficientFunctional {σ : Type} [Fintype σ] [DecidableEq σ]
    (ψ : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) {d : ℕ} (F : ℕ → MvPolynomial σ ℂ) (p : MvPolynomial σ ℂ)
    (bounded : ∀ n,(F n).totalDegree≤d) (deg : p.totalDegree≤d)
    (lim : ∀ s,Tendsto (fun n => (F n).coeff s) atTop (𝓝 (p.coeff s))) :
    Tendsto (fun n => ψ (F n)) atTop (𝓝 (ψ p)) := by
  let V := restrictTotalDegree σ ℂ d
  let B := basisRestrictTotalDegree σ ℂ d
  let u (n : ℕ) : V := ⟨F n,(mem_restrictTotalDegree ..).mpr (bounded n)⟩
  let z : V := ⟨p,(mem_restrictTotalDegree ..).mpr deg⟩
  have conv : Tendsto (fun n => B.equivFun (u n)) atTop (𝓝 (B.equivFun z)) :=
    tendsto_pi_nhds.mpr (fun j => by simpa only [B,Module.Basis.equivFun_apply,basisRestrictTotalDegree_repr_apply] using lim j.val)
  let L := ψ.comp (V.subtype.comp B.equivFun.symm.toLinearMap)
  simpa only [L,Function.comp_def,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
    Submodule.subtype_apply,u,z] using (L.continuous_of_finiteDimensional.tendsto _).comp conv

/-- In a plane whose line at infinity misses the limiting surface, each affine
limit equation of sufficiently large chosen cutoff is approximated in that
same cutoff by equations of the actual moving sections. -/
theorem fibreCentreSectionEquationLimit (I : ℕ → Ideal A₅) (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n)
    (v : Fin 5 → A₃) (linear : ∀ i,(v i).IsHomogeneous 1) (onto : Function.Surjective (aeval (R := ℂ) v)) (i : Fin 3)
    (away : ∀ z∈zeroLocus ℂ ((fibreCentreCoefficientIdeal I).map (aeval v).toRingHom),z i=0 → z=0) :
    let φ := (TauCeti.dehomogenize (R := ℂ) i).comp (aeval v)
    ∀ᶠ d : ℕ in atTop,∀ p∈(fibreCentreCoefficientIdeal I).map φ.toRingHom,p.totalDegree≤d →
      ∃ u : ℕ → A₂,(∀ n,u n∈(I n).map φ.toRingHom ∧ (u n).totalDegree≤d) ∧
        ∀ a,Tendsto (fun n => (u n).coeff a) atTop (𝓝 (p.coeff a)) := by
  intro φ
  let J := fibreCentreCoefficientIdeal I
  let θ := aeval (R := ℂ) v
  let H := J.map θ.toRingHom
  have comm (f : A₅) (j : ℕ) : homogeneousComponent j (θ f)=θ (homogeneousComponent j f) :=
    weightedHomogeneousComponent_aeval (w := 1) (v := 1) linear f j
  have hJ := fibreCentreCoefficientIdealHomogeneous I hom
  have hH (g : A₃) (mem : g∈H) (j : ℕ) : homogeneousComponent j g∈H := by
    obtain ⟨f,hf,rfl⟩ := (Ideal.mem_map_iff_of_surjective θ.toRingHom onto).mp mem
    rw [show (θ.toRingHom f)=θ f from rfl,comm]
    exact Ideal.mem_map_of_mem _ (hJ f hf j)
  have cuts := fibreCentreSectionPostulation H hH i away
  have same : H.map (TauCeti.dehomogenize (R := ℂ) i).toRingHom=J.map φ.toRingHom := Ideal.map_map ..
  filter_upwards [cuts] with d cut p hp small
  obtain ⟨g,hg,dg,eqn⟩ := cut p (same ▸ hp) small
  obtain ⟨f,hf,img⟩ := (Ideal.mem_map_iff_of_surjective θ.toRingHom onto).mp hg
  let F := ∑ j∈range (g.totalDegree+1),homogeneousComponent j f
  have df : F.totalDegree≤d := totalDegree_finsetSum_le (fun j hj =>
    (homogeneousComponent_isHomogeneous j _).totalDegree_le.trans ((Nat.le_of_lt_succ (mem_range.mp hj)).trans dg))
  have proj : φ F=p := by
    change TauCeti.dehomogenize i (θ F)=p
    rw [←eqn]
    congr 1
    simp only [F,map_sum,←comm,show θ f=g from img,sum_homogeneousComponent]
  have inJ : F∈J := J.sum_mem (fun j _ => hJ f hf j)
  obtain ⟨u,mem,lim⟩ := (fibreCentreCoefficientIdealCutoff I hom df).mp inJ
  refine ⟨fun n => φ (u n),fun n => ⟨Ideal.mem_map_of_mem _ (mem n).1,?_⟩,fun a => ?_⟩
  · exact (TauCeti.totalDegree_dehomogenize_le i _).trans ((totalDegree_aeval_le (f := v) (u n)
      (fun j _ => (linear j).totalDegree_le)).trans ((mul_one _).trans_le (mem n).2))
  · rw [←proj]; exact fibreCentreCoefficientFunctional ((lcoeff ℂ a).comp φ.toLinearMap) u F (fun n => (mem n).2) df lim

end
end SquareFreeQuintic
