/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryAffinePrimes
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryBranchGenericFibre
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryClearDenominators
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Base change of the normalized incidence chart to the projected function field. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section

/-- Separate the eight affine coordinates into the four coefficient
variables of the base and the four polynomial variables of the fibre. -/
def fibreBoundarySeparateChart (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    MvPolynomial (Fin 8) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  (renameEquiv ℂ (idx.symm.trans (Equiv.sumComm _ _))).trans (sumAlgEquiv ℂ _ _)

private theorem separateBase (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    (fibreBoundarySeparateChart idx).toRingHom.comp (rename (R := ℂ) (idx ∘ Sum.inl)).toRingHom=C := by
  apply ringHom_ext
  · intro c; simp [fibreBoundarySeparateChart]
  · intro i; simp [fibreBoundarySeparateChart]

/-- Evaluate only the base coefficients in their own function field. -/
def fibreBoundaryGenericChartMap {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    MvPolynomial (Fin 8) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) (blockField x) :=
  (MvPolynomial.mapAlgHom (fibreBoundaryBaseEvaluation x 0)).comp (fibreBoundarySeparateChart idx).toAlgHom

private theorem genericBlocks {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (unit : x 0=1) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    let g := fibreBoundaryGenericChartMap x idx
    let y (i : Fin 5) : blockField x := ⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
    g ∘ fibreBoundaryAffineBlock 0 (idx ∘ Sum.inl) = C ∘ y ∧
    g ∘ fibreBoundaryAffineBlock 0 (idx ∘ Sum.inr) = Fin.cons 1 X := by
  intro g y
  have y0 : y 0=1 := Subtype.ext unit
  have bas (i : Fin 4) : fibreBoundaryBaseEvaluation x 0 (X i)=y i.succ := by
    simp only [fibreBoundaryBaseEvaluation,aeval_X,Fin.zero_succAbove]
    change y i.succ/y 0=_
    rw [y0,div_one]
  constructor <;> funext i <;> cases i using Fin.cases with
  | zero => simp [fibreBoundaryAffineBlock,y0]
  | succ i => simp [g,fibreBoundaryGenericChartMap,fibreBoundarySeparateChart,fibreBoundaryAffineBlock,
      Fin.insertNth_zero',bas]

/-- Over the generic base the base equations vanish, and the remaining
ideal is exactly the three original equations evaluated on that fibre. -/
theorem fibreBoundaryGenericChartImage {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (unit : x 0=1) (θ : Fin 5 → ℂ) (d : ℕ) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    let y (i : Fin 5) : blockField x := ⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
    (fibreBoundaryAffineIncidenceIdeal x θ 0 0 d idx).map (fibreBoundaryGenericChartMap x idx).toRingHom =
      fibreBoundaryIncidenceAt θ (C ∘ y) (Fin.cons (1:MvPolynomial (Fin 4) (blockField x)) X) d := by
  intro y
  let g := fibreBoundaryGenericChartMap x idx
  have bas : g.toRingHom.comp (rename (R := ℂ) (idx ∘ Sum.inl)).toRingHom=
      C.comp (fibreBoundaryBaseEvaluation x 0).toRingHom := by
    change (MvPolynomial.map (fibreBoundaryBaseEvaluation x 0).toRingHom).comp
      ((fibreBoundarySeparateChart idx).toRingHom.comp _) = _
    rw [separateBase]
    exact RingHom.ext fun a => map_C ..
  have kill : (RingHom.ker (fibreBoundaryBaseEvaluation x 0).toRingHom).map
      (g.toRingHom.comp (rename (R := ℂ) (idx ∘ Sum.inl)).toRingHom)=⊥ := by
    rw [bas]
    apply eq_bot_iff.mpr (Ideal.map_le_iff_le_comap.mpr ?_)
    intro f hf
    change C (fibreBoundaryBaseEvaluation x 0 f)=0
    rw [show fibreBoundaryBaseEvaluation x 0 f=0 from hf,map_zero]
  have ⟨left,right⟩ := genericBlocks x unit idx
  unfold fibreBoundaryAffineIncidenceIdeal
  rw [Ideal.map_sup,Ideal.map_map,kill,sup_eq_right.mpr bot_le,fibreBoundaryIncidenceAtMap,left,right]

/-- Every element of the generic fibre ideal on the eight-variable chart can
be cleared by a base polynomial nonzero at the projected generic point. -/
theorem fibreBoundaryChartClearDenominators {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (unit : x 0=1) (θ : Fin 5 → ℂ) (d : ℕ) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (p : MvPolynomial (Fin 8) ℂ) :
    let g := fibreBoundaryGenericChartMap x idx
    let I := fibreBoundaryAffineIncidenceIdeal x θ 0 0 d idx
    g p∈I.map g.toRingHom ↔ ∃ b : MvPolynomial (Fin 4) ℂ,
      fibreBoundaryBaseEvaluation x 0 b≠0 ∧ rename (idx ∘ Sum.inl) b*p∈I := by
  intro g I
  let F := IntermediateField.adjoin ℂ (Set.range x)
  let A := Algebra.adjoin ℂ (Set.range x)
  let y (i : Fin 5) : A := ⟨_,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let c := aeval (R := ℂ) (y ∘ Fin.succ)
  let e := fibreBoundarySeparateChart idx
  have y0 : y 0=1 := Subtype.ext unit
  have onto : Function.Surjective c := by
    rintro ⟨a,ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      cases i using Fin.cases with
      | zero => exact ⟨1,(map_one c).trans y0.symm⟩
      | succ i => exact ⟨X i,aeval_X _ _⟩
    | algebraMap v => exact ⟨C v,c.commutes v⟩
    | add a b _ _ ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p+q,(map_add c p q).trans (congrArg₂ (·+·) hp hq)⟩
    | mul a b _ _ ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p*q,(map_mul c p q).trans (congrArg₂ (·*·) hp hq)⟩
  have ba : (algebraMap A F).comp c.toRingHom=(fibreBoundaryBaseEvaluation x 0).toRingHom := by
    apply ringHom_ext
    · intro b
      let v (i : Fin 5) : F := ⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
      change algebraMap A F (aeval (R := ℂ) (y ∘ Fin.succ) (C b)) =
        aeval (R := ℂ) (fun k => v ((0:Fin 5).succAbove k)/v 0) (C b)
      rw [aeval_C,aeval_C]
      exact (IsScalarTower.algebraMap_apply ℂ A F b).symm
    · intro i
      let v (i : Fin 5) : F := ⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
      have v0 : v 0=1 := Subtype.ext unit
      change algebraMap A F (aeval (R := ℂ) (y ∘ Fin.succ) (X i)) =
        aeval (R := ℂ) (fun k => v ((0:Fin 5).succAbove k)/v 0) (X i)
      rw [aeval_X,aeval_X,v0,div_one]
      rfl
  have vanish (b) : c b=0 ↔ fibreBoundaryBaseEvaluation x 0 b=0 := by
    have eqn : algebraMap A F (c b)=fibreBoundaryBaseEvaluation x 0 b := DFunLike.congr_fun ba b
    rw [←eqn]
    exact (map_eq_zero_iff _ (IsFractionRing.injective A F)).symm
  have base : (RingHom.ker c.toRingHom).map C ≤ I.map e.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have mem : rename (idx ∘ Sum.inl) b∈I := by
      apply (show (RingHom.ker (fibreBoundaryBaseEvaluation x 0).toRingHom).map (rename (R := ℂ) (idx ∘ Sum.inl)).toRingHom≤I from le_sup_left)
      exact Ideal.mem_map_of_mem _ ((vanish b).mp hb)
    have comp := DFunLike.congr_fun (separateBase idx) b
    change C b ∈ I.map e.toRingHom
    exact comp ▸ Ideal.mem_map_of_mem e.toRingHom mem
  have ch := fibreBoundaryClearBaseDenominators (F := F) c.toRingHom onto (I.map e.toRingHom) base (e p)
  dsimp only at ch
  rw [ba,Ideal.map_map] at ch
  change g p∈I.map g.toRingHom ↔ _ at ch ⊢
  refine ch.trans (exists_congr fun b => and_congr (not_congr (vanish b)) ?_)
  have eqn : e (rename (idx ∘ Sum.inl) b*p)=C b*e p := by
    rw [map_mul]; exact congrArg (·*e p) (DFunLike.congr_fun (separateBase idx) b)
  rw [←eqn]
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ⟨f,hf,eq⟩ => e.injective eq ▸ hf, fun hf => ⟨_,hf,rfl⟩⟩

end
end SquareFreeQuintic
