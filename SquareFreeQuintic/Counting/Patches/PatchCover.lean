/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.PatchEquations
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PatchBounds

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {F : Type} [Field F] [CharZero F]
private abbrev Piece (F : Type) [Field F] := Ideal (MvPolynomial (Fin 8) F) × IntegerPatch 8

/-- Membership on the component and nonvanishing of the patch minor are
both tested in the rational axis chart of the primitive pair. -/
def onGridPatch (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (I : Ideal (MvPolynomial (Fin 8) F))
    (P : IntegerPatch 8) (u : PrimitiveGridBlock × PrimitiveGridBlock) : Prop :=
  (∀ f ∈ I, eval (gridAffineRatios vars a b u) f = 0) ∧
  eval (gridAffineRatios vars a b u) (MvPolynomial.map (Int.castRingHom F) P.minor) ≠ 0

private theorem patch_step (S : Finset (PrimitiveGridBlock × PrimitiveGridBlock))
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (axes : ∀ u ∈ S, u.1.val a ≠ 0 ∧ u.2.val b ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (coord : ∀ u ∈ S, ∀ j, |(u.1.val j : ℝ)| ≤ H ∧ |(u.2.val j : ℝ)| ≤ H)
    (e : ℕ) (I : Ideal (MvPolynomial (Fin 8) F)) [I.IsPrime] (he : affineDegree I ≤ e)
    (onI : ∀ u ∈ S, ∀ f ∈ I, eval (gridAffineRatios vars a b u) f = 0) :
    ∃ f : MvPolynomial (Fin 8) F, f ∉ I ∧ f.totalDegree ≤ 9*e ∧ ∃ L : List (IntegerPatch 8),
      L.length ≤ 1 ∧ (∀ P ∈ L, P.On I ∧ P.Bounded e (H^2)) ∧
      ∀ u ∈ S, eval (gridAffineRatios vars a b u) f = 0 ∨ ∃ P ∈ L, onGridPatch vars a b I P u := by
  obtain ⟨j,_,indep⟩ := affineDimension_independent_coordinates I Ideal.IsPrime.ne_top'
  have choice := gridPatchCutOrMinor (fun u : S => u.val) vars a b (fun u => axes _ u.property) H hH
    (fun u => coord _ u.property) (affineDimension I) e I (coordinateHilbert I) le_rfl
    (coordinateHilbert_eventually I) he j indep (fun f hf u => onI _ u.property f hf)
  have mapped (g : MvPolynomial (Fin 8) ℤ) : (MvPolynomial.map (Int.castRingHom F) g).totalDegree = g.totalDegree := by
    simp only [totalDegree,support_map_of_injective g (f := Int.castRingHom F) (Int.cast_injective (α := F))]
  rcases choice with ⟨g,⟨deg,_⟩,out,van⟩ | ⟨J,hJ,g,geq,det⟩
  · refine ⟨MvPolynomial.map (Int.castRingHom F) g,out,((mapped g).le.trans deg).trans (by omega),
      [],by simp,by simp,fun u hu => Or.inl (van ⟨u,hu⟩)⟩
  · let P : IntegerPatch 8 := ⟨J,g⟩
    have hP : P.On I := ⟨hJ,fun i => (geq i).2,by rwa [map_integer_minor]⟩
    have bounded : P.Bounded e (H^2) := ⟨e,le_rfl,fun i => (geq i).1.1,fun i => (geq i).1.2⟩
    refine ⟨MvPolynomial.map (Int.castRingHom F) P.minor,hP.2.2,
      (mapped P.minor).le.trans ((IntegerPatch.minor_degree_le bounded).trans (by omega)),[P],by simp,?_,?_⟩
    · simpa using And.intro hP bounded
    · intro u hu
      by_cases zero : eval (gridAffineRatios vars a b u) (MvPolynomial.map (Int.castRingHom F) P.minor) = 0
      · exact Or.inl zero
      · exact Or.inr ⟨P,by simp,onI _ hu,zero⟩

/-- Uniform finite ordered cover on a pair of axes. The bounds depend only on
the dimension and degree budget. Every returned piece stays in its parent,
has bounded equations and contains the covered point on its smooth chart. -/
theorem boundedGridPatchCover (h e : ℕ) (I : Ideal (MvPolynomial (Fin 8) F)) [I.IsPrime]
    (dim : affineDimension I ≤ h) (deg : affineDegree I ≤ e)
    (S : Finset (PrimitiveGridBlock × PrimitiveGridBlock)) (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (onI : ∀ u ∈ S, ∀ f ∈ I, eval (gridAffineRatios vars a b u) f = 0)
    (axes : ∀ u ∈ S, u.1.val a ≠ 0 ∧ u.2.val b ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (coord : ∀ u ∈ S, ∀ j, |(u.1.val j : ℝ)| ≤ H ∧ |(u.2.val j : ℝ)| ≤ H) :
    ∃ L : List (Ideal (MvPolynomial (Fin 8) F) × IntegerPatch 8), L.length ≤ patchCountBudget 8 0 h e ∧
      (∀ C ∈ L, C.1.IsPrime ∧ I ≤ C.1 ∧ affineDimension C.1 ≤ affineDimension I ∧
        affineDegree C.1 ≤ patchDegreeBudget 8 0 h e ∧ C.2.On C.1 ∧ C.2.Bounded (patchDegreeBudget 8 0 h e) (H^2)) ∧
      ∀ u ∈ S, ∃ C ∈ L, onGridPatch vars a b C.1 C.2 u := by
  induction h generalizing e I S
  all_goals
    obtain ⟨f,out,df,L,len,spec,cases⟩ := patch_step S vars a b axes H hH coord e I deg onI
    have original (v : ℕ) : e ≤ patchDegreeBudget 8 0 v e := (Nat.le_max_left ..).trans (le_patchDegreeBudget ..)
    let top := L.map fun P => (I,P)
    have top_spec (v : ℕ) (C : Piece F) (hc : C ∈ top) :
        C.1.IsPrime ∧ I ≤ C.1 ∧ affineDimension C.1 ≤ affineDimension I ∧
          affineDegree C.1 ≤ patchDegreeBudget 8 0 v e ∧ C.2.On C.1 ∧ C.2.Bounded (patchDegreeBudget 8 0 v e) (H^2) := by
      obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hc
      exact ⟨inferInstance,le_rfl,le_rfl,deg.trans (by exact_mod_cast original v),
        (spec P hp).1,(spec P hp).2.mono (original v)⟩
    have top_hits (u) (hu : u ∈ S) : eval (gridAffineRatios vars a b u) f = 0 ∨
        ∃ C ∈ top, onGridPatch vars a b C.1 C.2 u := (cases u hu).imp_right fun ⟨P,hp,hit⟩ =>
          ⟨(I,P),List.mem_map.mpr ⟨P,hp,rfl⟩,hit⟩
    by_cases zero : affineDimension I = 0
    · refine ⟨top,?_,top_spec _,?_⟩
      · exact (show top.length ≤ 1 by simpa [top] using len).trans (one_le_patchCountBudget ..)
      intro u hu
      apply (top_hits u hu).resolve_left
      intro z
      apply out
      rwa [zeroDim_eq_point I zero _ (onI u hu)]
  · omega
  · rename_i h ih hprime
    let q := affineDimension I-1
    have dimq : affineDimension I = q+1 := by dsimp [q]; omega
    obtain ⟨Q,num,good,cover⟩ := bounded_cut_components I deg f out df dimq
    let E := 9*e*e
    let points (j : Q) := S.filter fun u => ∀ g ∈ j.val, eval (gridAffineRatios vars a b u) g = 0
    have recurse (j : Q) :=
      let facts := good j.val j.property
      letI := facts.1
      ih E j.val (facts.2.2.1.le.trans (by omega)) (by simpa only [E,Nat.cast_mul] using facts.2.2.2) (points j)
        (fun _ hj => (mem_filter.mp hj).2) (fun u hu => axes u (mem_filter.mp hu).1)
        (fun u hu => coord u (mem_filter.mp hu).1)
    choose children length_child valid_child covered_child using recurse
    let rest := Q.attach.toList.flatMap children
    have length : rest.length ≤ E*patchCountBudget 8 0 h E := calc
      _ ≤ Q.attach.toList.length * patchCountBudget 8 0 h E := list_flatMap_length_le _ _ _ (fun j _ => length_child j)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (patchCountBudget 8 0 h E) num
    have next : patchNextDegree 8 0 e = E := by simp [patchNextDegree,E]
    have bound : patchDegreeBudget 8 0 h E ≤ patchDegreeBudget 8 0 (h+1) e := by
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

/-- After imposing a whole bounded-degree evaluation kernel, all children
still admit a uniformly bounded ordered chart cover. If one kernel equation
cuts the parent properly, every resulting piece has smaller dimension. -/
theorem boundedGridKernelCover (h e d : ℕ) (I : Ideal (MvPolynomial (Fin 8) F)) [I.IsPrime]
    (dim : affineDimension I ≤ h) (deg : affineDegree I ≤ e)
    (cut : Set (MvPolynomial (Fin 8) F)) (degree : ∀ f ∈ cut, f.totalDegree ≤ d)
    (S : Finset (PrimitiveGridBlock × PrimitiveGridBlock)) (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (axes : ∀ u ∈ S, u.1.val a ≠ 0 ∧ u.2.val b ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (coord : ∀ u ∈ S, ∀ j, |(u.1.val j : ℝ)| ≤ H ∧ |(u.2.val j : ℝ)| ≤ H) :
    let E := kernelDegreeBudget d h e
    let bound := patchDegreeBudget 8 0 h E
    ∃ L : List (Ideal (MvPolynomial (Fin 8) F) × IntegerPatch 8),
      L.length ≤ kernelCountBudget d h e * patchCountBudget 8 0 h E ∧
      (∀ C ∈ L, C.1.IsPrime ∧ I ≤ C.1 ∧ cut ⊆ C.1 ∧ affineDimension C.1 ≤ affineDimension I ∧
        (¬ cut ⊆ I → affineDimension C.1 < affineDimension I) ∧
        affineDegree C.1 ≤ bound ∧ C.2.On C.1 ∧ C.2.Bounded bound (H^2)) ∧
      ∀ u ∈ S, (∀ f ∈ I, eval (gridAffineRatios vars a b u) f = 0) →
        (∀ f ∈ cut, eval (gridAffineRatios vars a b u) f = 0) → ∃ C ∈ L, onGridPatch vars a b C.1 C.2 u := by
  intro E bound
  obtain ⟨Q,len,valid,hits⟩ := bounded_kernel_components cut degree h e I dim deg
  let points (q : {q // q ∈ Q}) := S.filter fun u => ∀ f ∈ q.val, eval (gridAffineRatios vars a b u) f = 0
  have make (q : {q // q ∈ Q}) :=
    let facts := valid _ q.property
    letI := facts.1
    boundedGridPatchCover h E q.val (facts.2.2.1.trans dim) facts.2.2.2.1 (points q) vars a b
      (fun _ hu => (mem_filter.mp hu).2) (fun _ hu => axes _ (mem_filter.mp hu).1) H hH
      (fun _ hu => coord _ (mem_filter.mp hu).1)
  choose pieces count good covers using make
  refine ⟨Q.attach.flatMap pieces,?_,?_,?_⟩
  · apply (list_flatMap_length_le _ _ _ (fun q _ => count q)).trans
    simpa using Nat.mul_le_mul_right (patchCountBudget 8 0 h E) len
  · intro C hc
    obtain ⟨q,_,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨_,sub,dimq,_,inside,drop⟩ := valid _ q.property
    obtain ⟨prime,qsub,dimC,degC,onC,bd⟩ := good q C h
    exact ⟨prime,sub.trans qsub,inside.trans qsub,dimC.trans dimq,fun ne => dimC.trans_lt (drop ne),degC,onC,bd⟩
  · intro u hu onI van
    obtain ⟨q,hq,onq⟩ := hits _ onI van
    let j : {q // q ∈ Q} := ⟨q,hq⟩
    obtain ⟨C,hC,hit⟩ := covers j u (mem_filter.mpr ⟨hu,onq⟩)
    exact ⟨C,List.mem_flatMap.mpr ⟨j,List.mem_attach Q j,hC⟩,hit⟩

end
end SquareFreeQuintic
