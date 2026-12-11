/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryBranchGenericFibre
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryIncidenceDimension
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryChartBaseChange
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The unique three-dimensional component over the torus and its generic multiplicity. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing OAI.QuarticPowerFree
noncomputable section

/-- The eight-coordinate evaluation at the generic point of the given
branch on the normalized zeroth chart, with the base block first. -/
def fibreBoundaryBranchAffineEvaluation {K : Type} [Field K] [Algebra ℂ K]
    (x z : Fin 5 → K) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) : MvPolynomial (Fin 8) ℂ →ₐ[ℂ] K :=
  aeval (Sum.elim (x ∘ Fin.succ) (z ∘ Fin.succ) ∘ idx.symm)

/-- With a two-dimensional base the original branch prime is obtained by
saturating the three incidence equations by all nonzero base functions.
Its local intersection algebra has length one. -/
theorem fibreBoundaryInteriorMultiplicity {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x z : Fin 5 → K) (d h : ℕ) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2))
    (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K) :
    let I := fibreBoundaryAffineIncidenceIdeal x D.θ 0 0 d idx
    let P := RingHom.ker (fibreBoundaryBranchAffineEvaluation x z idx).toRingHom
    letI : P.IsPrime := RingHom.ker_isPrime _
    let S := Localization.AtPrime P
    (∀ f, f∈P ↔ ∃ b : MvPolynomial (Fin 4) ℂ, fibreBoundaryBaseEvaluation x 0 b≠0 ∧
      rename (idx ∘ Sum.inl) b*f∈I) ∧ I≤P ∧
      I.map (algebraMap _ S)=maximalIdeal S ∧ Module.length S (S ⧸ I.map (algebraMap _ S))=1 := by
  intro I P S
  have : P.IsPrime := RingHom.ker_isPrime _
  let F := blockField x
  let g := fibreBoundaryGenericChartMap x idx
  let e := fibreBoundaryBranchAffineEvaluation x z idx
  let ev := aeval (R := F) (z ∘ Fin.succ)
  have unit : x 0=1 := by rcases side with ⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩; exact D.normalized.1; exact D.normalized.2
  have eqn : I.map g.toRingHom=RingHom.ker ev.toRingHom :=
    (fibreBoundaryGenericChartImage x unit D.θ d idx).trans (fibreBoundaryBranchGenericFibre D x z d h side dim)
  obtain ⟨left,right⟩ := genericBlocks x unit idx
  have comp : (ev.restrictScalars ℂ).comp g=e := by
    apply algHom_ext
    intro k
    obtain ⟨i|i,rfl⟩ := idx.surjective k
    · have val := congrFun left i.succ
      simp only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_zero',Fin.cons_succ] at val
      change ev (g (X (idx (.inl i))))=_
      rw [val,aeval_C]
      simp [e,fibreBoundaryBranchAffineEvaluation]
    · have val := congrFun right i.succ
      simp only [Function.comp_apply,fibreBoundaryAffineBlock,Fin.insertNth_zero',Fin.cons_succ] at val
      change ev (g (X (idx (.inr i))))=_
      rw [val,aeval_X]
      simp [e,fibreBoundaryBranchAffineEvaluation]
  have point (f) : f∈P ↔ g f∈I.map g.toRingHom := by
    rw [eqn]
    change e f=0 ↔ ev (g f)=0
    exact iff_of_eq (congrArg (·=0) (DFunLike.congr_fun comp f).symm)
  have sat (f) := (point f).trans (fibreBoundaryChartClearDenominators x unit D.θ d idx f)
  have inside : I≤P := fun f hf => (point f).mpr (Ideal.mem_map_of_mem _ hf)
  have base (b : MvPolynomial (Fin 4) ℂ) : e (rename (idx ∘ Sum.inl) b)=fibreBoundaryBaseEvaluation x 0 b := by
    have coeff : e.comp (rename (idx ∘ Sum.inl))=(blockField x).val.comp (fibreBoundaryBaseEvaluation x 0) := by
      apply algHom_ext
      intro i
      simp [e,fibreBoundaryBranchAffineEvaluation,fibreBoundaryBaseEvaluation,unit]
    exact DFunLike.congr_fun coeff b
  have localized : I.map (algebraMap _ S)=maximalIdeal S := by
    rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P S]
    apply le_antisymm (Ideal.map_mono inside) (Ideal.map_le_iff_le_comap.mpr ?_)
    intro f hf
    obtain ⟨b,nb,mem⟩ := (sat f).mp hf
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S I f).mpr
    refine ⟨rename (idx ∘ Sum.inl) b,?_,mem⟩
    change e (rename (idx ∘ Sum.inl) b)≠0
    rw [base]
    exact fun h => nb (Subtype.ext h)
  refine ⟨sat,inside,localized,?_⟩
  rw [localized]
  exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal S).out)

/-- A prime of dimension at least three on the base torus of the double zeroth
incidence chart equals the evaluation kernel of the given branch. -/
theorem fibreBoundaryInteriorComponent {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x z : Fin 5 → K) (d h : ℕ) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (e : ℕ)
    (side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K)
    (Q : Ideal (MvPolynomial (Fin 8) ℂ)) [Q.IsPrime]
    (liesOn : fibreBoundaryAffineIncidenceIdeal x D.θ 0 0 d idx≤Q)
    (high : 3≤affineDimension Q) (torus : ∀ i,fibreBoundaryAffineBlock 0 (idx ∘ Sum.inl) i∉Q) :
    Q=RingHom.ker (fibreBoundaryBranchAffineEvaluation x z idx).toRingHom := by
  let P := RingHom.ker (fibreBoundaryBranchAffineEvaluation x z idx).toRingHom
  let I := fibreBoundaryAffineIncidenceIdeal x D.θ 0 0 d idx
  let Y := fibreBoundaryAffineBlock 0 (idx ∘ Sum.inl)
  let v := aeval (R := ℂ) (genericPoint Q)
  let y := v ∘ Y
  have orient : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1) := side.imp (fun h => ⟨h.1,h.2.2.1⟩) (fun h => ⟨h.1,h.2.2.1⟩)
  have ⟨sat,inside,_,_⟩ := fibreBoundaryInteriorMultiplicity D x z d h idx side dim
  have ⟨upper,base⟩ := fibreBoundaryAffineIncidenceDimension D x d orient e surface 0 0 idx Q liesOn
  have exactBase := base torus high
  have incl : P≤Q := by
    intro f hf
    obtain ⟨b,nb,mem⟩ := (sat f).mp hf
    apply (Ideal.IsPrime.mem_or_mem (I := Q) inferInstance (liesOn mem)).resolve_left
    intro kills
    have zero := (aeval_genericPoint_eq_zero_iff Q _).mpr kills
    rw [aeval_rename] at zero
    have eqv : y ∘ (0:Fin 5).succAbove=genericPoint Q ∘ (idx ∘ Sum.inl) := by
      funext i
      simp [y,v,Y,fibreBoundaryAffineBlock]
    have memB : b∈RingHom.ker (aeval (R := ℂ) (y ∘ (0:Fin 5).succAbove)).toRingHom := by
      change aeval _ b=0
      rwa [eqv]
    rw [←exactBase] at memB
    exact nb memB
  have : P.IsPrime := RingHom.ker_isPrime _
  have bound := (fibreBoundaryAffineIncidenceDimension D x d orient e surface 0 0 idx P inside).1
  have low := affineDimension_antitone P Q incl
  exact (prime_same_dimension_eq (h := 2) P Q incl (by omega) (by omega)).symm

end
end SquareFreeQuintic
