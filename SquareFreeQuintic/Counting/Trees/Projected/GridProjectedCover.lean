/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.GridBlockPatch

/-! The bounded ordered cover of a single projected block. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

abbrev GridProjectedPiece := Ideal (MvPolynomial (Fin 4) ℂ) × IntegerPatch 4

/-- The retained four coordinates in the original affine chart. -/
def gridChartProjection {ι : Type*} {d : ℕ} (T : GridChartTree ι d) (s : Bool) : Fin 4 ↪ Fin 8 where
  toFun := T.vars.symm ∘ (if s then Sum.inr else Sum.inl)
  inj' := T.vars.symm.injective.comp (by
    cases s
    · exact Sum.inl_injective
    · exact Sum.inr_injective)

/-- A projected point lies on the piece and has a nonzero patch minor. -/
def onGridBlockPatch (C : GridProjectedPiece) (y : Fin 4 → ℂ) : Prop :=
  (∀ f ∈ C.1, eval y f = 0) ∧ eval y (MvPolynomial.map (Int.castRingHom ℂ) C.2.minor) ≠ 0

private theorem projectedPatchStep (axis : Fin 5) (e : ℕ)
    (I : Ideal (MvPolynomial (Fin 4) ℂ)) [I.IsPrime] (deg : affineDegree I ≤ e)
    (S : Finset PrimitiveGridBlock)
    (onI : ∀ u ∈ S, ∀ f ∈ I, eval (gridBlockAffineRatios axis u) f = 0)
    (axes : ∀ u ∈ S, u.val axis ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (height : ∀ u ∈ S, ∀ j, |(u.val j : ℝ)| ≤ H) :
    ∃ f : MvPolynomial (Fin 4) ℂ, f ∉ I ∧ f.totalDegree ≤ 5*e ∧
      ∃ L : List (IntegerPatch 4), L.length ≤ 1 ∧ (∀ P ∈ L, P.On I ∧ P.Bounded e H) ∧
      ∀ u ∈ S, eval (gridBlockAffineRatios axis u) f = 0 ∨
        ∃ P ∈ L, onGridBlockPatch (I,P) (gridBlockAffineRatios axis u) := by
  rcases gridBlockCutOrPatch axis (fun u : S => u.val) (fun u => axes _ u.property) H hH
    (fun u => height _ u.property) I e deg (fun f hf u => onI _ u.property f hf) with
    ⟨f,degree,out,van⟩ | ⟨P,hP,bounded⟩
  · exact ⟨f,out,degree.trans (Nat.le_mul_of_pos_left e (by decide)),
      [],by simp,by simp,fun u hu => Or.inl (van ⟨u,hu⟩)⟩
  · refine ⟨MvPolynomial.map (Int.castRingHom ℂ) P.minor,hP.2.2,?_,[P],by simp,?_,?_⟩
    · rw [totalDegree_int_map]
      exact (P.minor_degree_le bounded).trans (Nat.mul_le_mul_right e (by decide))
    · simpa using And.intro hP bounded
    · intro u hu
      by_cases hz : eval (gridBlockAffineRatios axis u) (MvPolynomial.map (Int.castRingHom ℂ) P.minor) = 0
      · exact Or.inl hz
      · exact Or.inr ⟨P,by simp,onI _ hu,hz⟩

/-- Repeated proper cuts and minor zero loci give a bounded list of smooth
charts covering every retained projected point, including points of lower strata. -/
theorem boundedGridBlockPatchCover (axis : Fin 5) (h e : ℕ)
    (I : Ideal (MvPolynomial (Fin 4) ℂ)) [I.IsPrime]
    (dim : affineDimension I ≤ h) (deg : affineDegree I ≤ e)
    (S : Finset PrimitiveGridBlock)
    (onI : ∀ u ∈ S, ∀ f ∈ I, eval (gridBlockAffineRatios axis u) f = 0)
    (axes : ∀ u ∈ S, u.val axis ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (height : ∀ u ∈ S, ∀ j, |(u.val j : ℝ)| ≤ H) :
    ∃ L : List GridProjectedPiece, L.length ≤ patchCountBudget 4 0 h e ∧
      (∀ C ∈ L, C.1.IsPrime ∧ I ≤ C.1 ∧ affineDimension C.1 ≤ affineDimension I ∧
        affineDegree C.1 ≤ patchDegreeBudget 4 0 h e ∧ C.2.On C.1 ∧ C.2.Bounded (patchDegreeBudget 4 0 h e) H) ∧
      ∀ u ∈ S, ∃ C ∈ L, onGridBlockPatch C (gridBlockAffineRatios axis u) := by
  induction h generalizing e I S
  all_goals
    obtain ⟨f,out,df,L,len,spec,cases⟩ := projectedPatchStep axis e I deg S onI axes H hH height
    have original (v : ℕ) : e ≤ patchDegreeBudget 4 0 v e := (Nat.le_max_left ..).trans (le_patchDegreeBudget ..)
    let top := L.map fun P => (I,P)
    have top_spec (v : ℕ) (C : GridProjectedPiece) (hc : C ∈ top) :
        C.1.IsPrime ∧ I ≤ C.1 ∧ affineDimension C.1 ≤ affineDimension I ∧
          affineDegree C.1 ≤ patchDegreeBudget 4 0 v e ∧ C.2.On C.1 ∧ C.2.Bounded (patchDegreeBudget 4 0 v e) H := by
      obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hc
      exact ⟨inferInstance,le_rfl,le_rfl,deg.trans (by exact_mod_cast original v),
        (spec P hp).1,(spec P hp).2.mono (original v)⟩
    have top_hits (u) (hu : u ∈ S) : eval (gridBlockAffineRatios axis u) f = 0 ∨
        ∃ C ∈ top, onGridBlockPatch C (gridBlockAffineRatios axis u) :=
      (cases u hu).imp_right fun ⟨P,hp,hit⟩ => ⟨(I,P),List.mem_map.mpr ⟨P,hp,rfl⟩,hit⟩
    by_cases zero : affineDimension I = 0
    · refine ⟨top,?_,top_spec _,?_⟩
      · exact (show top.length ≤ 1 by simpa [top] using len).trans (one_le_patchCountBudget ..)
      intro u hu
      apply (top_hits u hu).resolve_left
      intro vanish
      apply out
      rwa [zeroDim_eq_point I zero _ (onI u hu)]
  · omega
  · rename_i h ih hprime
    let q := affineDimension I-1
    have dimq : affineDimension I = q+1 := by dsimp [q]; omega
    obtain ⟨Q,num,good,cover⟩ := bounded_cut_components I deg f out df dimq
    let E := 5*e*e
    let points (j : Q) := S.filter fun u => ∀ g ∈ j.val, eval (gridBlockAffineRatios axis u) g = 0
    have recurse (j : Q) :=
      let facts := good j.val j.property
      letI := facts.1
      ih E j.val (facts.2.2.1.le.trans (by omega)) (by simpa only [E,Nat.cast_mul] using facts.2.2.2) (points j)
        (fun _ hj => (mem_filter.mp hj).2) (fun u hu => axes u (mem_filter.mp hu).1)
        (fun u hu => height u (mem_filter.mp hu).1)
    choose children length_child valid_child covered_child using recurse
    let rest := Q.attach.toList.flatMap children
    have length : rest.length ≤ E*patchCountBudget 4 0 h E := calc
      _ ≤ Q.attach.toList.length * patchCountBudget 4 0 h E :=
        list_flatMap_length_le _ _ _ (fun j _ => length_child j)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (patchCountBudget 4 0 h E) num
    have next : patchNextDegree 4 0 e = E := by simp [patchNextDegree,E]
    have bound : patchDegreeBudget 4 0 h E ≤ patchDegreeBudget 4 0 (h+1) e := by
      rw [patchDegreeBudget,next]; exact Nat.le_max_right ..
    refine ⟨top ++ rest,?_,?_,?_⟩
    · rw [List.length_append,patchCountBudget,next]
      exact Nat.add_le_add (by simpa [top] using len) length
    · intro C hc
      rcases List.mem_append.mp hc with topmem | inrest
      · exact top_spec _ C topmem
      obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp inrest
      obtain ⟨pr,sub,dimC,degC,hP,hB⟩ := valid_child j C hc
      have fj := good j.val j.property
      refine ⟨pr,fj.2.1.trans sub,dimC.trans ?_,degC.trans (by exact_mod_cast bound),hP,hB.mono bound⟩
      rw [fj.2.2.1,dimq]; omega
    · intro u hu
      rcases top_hits u hu with vanish | ⟨C,hC,covered⟩
      · obtain ⟨J,hJ,hit⟩ := cover _ (onI u hu) vanish
        let j : Q := ⟨J,hJ⟩
        obtain ⟨C,hC,hcu⟩ := covered_child j u (mem_filter.mpr ⟨hu,hit⟩)
        exact ⟨C,List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,by simp,hC⟩),hcu⟩
      · exact ⟨C,List.mem_append_left _ hC,covered⟩

/-- A point uses the first smooth projected chart of the fixed ordered list. -/
def gridChartSelectedProjection {ι : Type*} {d : ℕ} (T : GridChartTree ι d)
    (s : Bool) (u : ι) (L : List GridProjectedPiece) : Option GridProjectedPiece :=
  L.find? fun C => decide (onGridBlockPatch C
    (gridAffineRatios T.vars T.a T.b (T.dir u) ∘ gridChartProjection T s))

def gridChartProjectedCoverSpec {ι : Type*} {d : ℕ} (T : GridChartTree ι d)
    (I : Ideal (MvPolynomial (Fin 8) ℂ)) (s : Bool) (h e : ℕ) (L : List GridProjectedPiece) : Prop :=
  let v := gridChartProjection T s
  let J := chartProjectionIdeal I v
  L.length ≤ patchCountBudget 4 0 h e ∧
    (∀ C ∈ L, C.1.IsPrime ∧ J ≤ C.1 ∧ affineDimension C.1 ≤ affineDimension J ∧
      affineDegree C.1 ≤ patchDegreeBudget 4 0 h e ∧ C.2.On C.1 ∧ C.2.Bounded (patchDegreeBudget 4 0 h e) T.H) ∧
    ∀ u : T.box, (∀ f ∈ I, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0) →
      ∃ C, gridChartSelectedProjection T s u L = some C ∧
        onGridBlockPatch C (gridAffineRatios T.vars T.a T.b (T.dir u) ∘ v)

/-- From all on-parent rows of the original box, fix one ordered projected
cover. Selection by its first containing chart is independent of the primes. -/
theorem gridChartProjectedCover {ι : Type*} {d : ℕ} (T : GridChartTree ι d)
    (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime] (s : Bool) (h e : ℕ) :
    let v := gridChartProjection T s
    let J := chartProjectionIdeal I v
    affineDimension J ≤ h → affineDegree J ≤ e →
    ∃ L, gridChartProjectedCoverSpec T I s h e L := by
  classical
  intro v J dim deg
  let axis := if s then T.b else T.a
  let point (u : ι) := if s then (T.dir u).2 else (T.dir u).1
  let onParent (u : ι) := ∀ f ∈ I, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0
  let S := (T.box.filter onParent).image point
  have ratio (u : ι) : gridBlockAffineRatios axis (point u) =
      (gridAffineRatios T.vars T.a T.b (T.dir u) ∘ v : Fin 4 → ℂ) := by
    funext j
    cases s <;> simp [gridBlockAffineRatios,gridAffineRatios,axis,point,v,gridChartProjection,Function.comp_def]
  obtain ⟨L,len,valid,cover⟩ := boundedGridBlockPatchCover axis h e J dim deg S
    (by
      intro x hx f hf
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      rw [ratio,← eval_rename]
      exact (mem_filter.mp hu).2 (rename v f) hf)
    (by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      have axes := T.axes u (mem_filter.mp hu).1
      cases s
      · exact axes.1
      · exact axes.2)
    T.H T.one_le
    (by
      intro x hx j
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      have height := T.height u (mem_filter.mp hu).1 j
      cases s
      · exact height.1
      · exact height.2)
  refine ⟨L,len,valid,?_⟩
  intro u hu
  let y := gridAffineRatios (F := ℂ) T.vars T.a T.b (T.dir u) ∘ v
  obtain ⟨C,hC,hit⟩ := cover (point u) (mem_image_of_mem point (mem_filter.mpr ⟨u.property,hu⟩))
  rw [ratio] at hit
  let pred (Q : GridProjectedPiece) := decide (onGridBlockPatch Q y)
  change ∃ C, L.find? pred = some C ∧ onGridBlockPatch C y
  cases eqn : L.find? pred with
  | none => exact False.elim ((List.find?_eq_none.mp eqn C hC) (by simpa [pred] using hit))
  | some Q => exact ⟨Q,rfl,of_decide_eq_true (show pred Q from List.find?_some eqn)⟩

end
end SquareFreeQuintic
