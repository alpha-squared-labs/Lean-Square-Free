/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.PatchHeight
public import SquareFreeQuintic.Counting.Trees.PatchPrimeBlocks

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

abbrev GridChartPiece := Ideal (MvPolynomial (Fin 8) ℂ) × IntegerPatch 8

/-- An entire box on fixed axes, with a bounded-degree affine column family
at each stage. The same chart, points and columns are kept on deletion. -/
structure GridChartTree (ι : Type*) (d : ℕ) where
  box : Finset ι
  dir : ι → PrimitiveGridBlock × PrimitiveGridBlock
  vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)
  a : Fin 5
  b : Fin 5
  H : ℝ
  one_le : 1 ≤ H
  axes : ∀ u ∈ box, (dir u).1.val a ≠ 0 ∧ (dir u).2.val b ≠ 0
  height : ∀ u ∈ box, ∀ j, |((dir u).1.val j : ℝ)| ≤ H ∧ |((dir u).2.val j : ℝ)| ≤ H
  dimension : ℕ
  initialDegree : ℕ
  degree : ℕ → ℕ
  columns : ℕ → GridChartPiece → Fin d → MvPolynomial (Fin 8) ℂ
  column_degree : ∀ i C j, (columns i C j).totalDegree ≤ degree i

variable {ι : Type*} {d : ℕ}

def gridChartLift (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (D : ℕ)
    (f : MvPolynomial (Fin 8) ℂ) : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ :=
  let t := X (.inl a)*X (.inr b)
  let y (j : Fin 8) := Sum.elim (fun l => X (.inl (Equiv.swap 0 a l.succ))*X (.inr b))
    (fun l => X (.inr (Equiv.swap 0 b l.succ))*X (.inl a)) (vars j)
  ∑ m ∈ f.support, C (f.coeff m)*t^(D-monomialOrder m)*m.prod (fun j e => y j^e)

private theorem eval_chartLift (T : GridChartTree ι d) (u : ι) (hu : u ∈ T.box)
    (D : ℕ) (f : MvPolynomial (Fin 8) ℂ) (df : f.totalDegree ≤ D) :
    let x := T.dir u
    let z := gridAffineRatios (F := ℂ) T.vars T.a T.b x
    eval (Sum.elim (fun j => (x.1.val j : ℂ)) (fun j => (x.2.val j : ℂ))) (gridChartLift T.vars T.a T.b D f) =
      ((x.1.val T.a : ℂ)*(x.2.val T.b : ℂ))^D * eval z f := by
  intro x z
  let φ : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →+* ℂ := eval (Sum.elim (fun j => (x.1.val j : ℂ)) (fun j => (x.2.val j : ℂ)))
  let t := (x.1.val T.a : ℂ)*(x.2.val T.b : ℂ)
  let y (j : Fin 8) : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ :=
    Sum.elim (fun l => X (.inl (Equiv.swap 0 T.a l.succ))*X (.inr T.b))
      (fun l => X (.inr (Equiv.swap 0 T.b l.succ))*X (.inl T.a)) (T.vars j)
  have side (j : Fin 8) : φ (y j) = t*z j := by
    have ha : (x.1.val T.a : ℂ) ≠ 0 := by exact_mod_cast (T.axes u hu).1
    have hb : (x.2.val T.b : ℂ) ≠ 0 := by exact_mod_cast (T.axes u hu).2
    cases h : T.vars j <;> simp [φ,y,h,z,gridAffineRatios,t] <;> field_simp
  change φ (gridChartLift T.vars T.a T.b D f) = t^D*eval z f
  unfold gridChartLift
  rw [map_sum,eval_eq z f,mul_sum]
  apply sum_congr rfl
  intro m hm
  have deg : monomialOrder m ≤ D := (le_totalDegree hm).trans df
  have aux : φ (m.prod (fun j e => y j^e)) = t^(monomialOrder m)*m.prod (fun j e => z j^e) := by
    simp only [Finsupp.prod,map_prod,map_pow,side,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,monomialOrder,Finsupp.sum]
  simp only [map_mul,map_pow, φ,eval_C,eval_X,Sum.elim_inl,Sum.elim_inr]
  change f.coeff m*t^(D-monomialOrder m)*φ (m.prod (fun j e => y j^e)) = t^D*(f.coeff m * m.prod (fun j e => z j^e))
  rw [aux]
  rw [← mul_assoc, mul_assoc (f.coeff m),← pow_add,Nat.sub_add_cancel deg]
  ring

def gridChartCuts (T : GridChartTree ι d) (i : ℕ) (s : GridChartPiece) (W : Submodule ℂ (Fin d → ℂ)) :
    Set (MvPolynomial (Fin 8) ℂ) :=
  {g | ∃ v ∈ W, g = ∑ j, v j • T.columns i s j}

private theorem cuts_degree (T : GridChartTree ι d) (i : ℕ) (s : GridChartPiece)
    (W : Submodule ℂ (Fin d → ℂ)) : ∀ g ∈ gridChartCuts T i s W, g.totalDegree ≤ T.degree i := by
  rintro _ ⟨v,_,rfl⟩
  exact mem_totalSpace.mp ((totalSpace (T.degree i)).sum_mem fun j _ =>
    (totalSpace (T.degree i)).smul_mem _ (mem_totalSpace.mpr (T.column_degree i s j)))

def gridTreeDegree (T : GridChartTree ι d) := pathDegreeBudget 8 T.degree 0 T.dimension T.initialDegree

def gridChildSpec (T : GridChartTree ι d) (i : ℕ) (s : GridChartPiece) (W : Submodule ℂ (Fin d → ℂ))
    (full : Finset ι) (L : List GridChartPiece) : Prop :=
  L.length ≤ kernelCountBudget (T.degree i) T.dimension (gridTreeDegree T i) *
      patchCountBudget 8 0 T.dimension (kernelDegreeBudget (T.degree i) T.dimension (gridTreeDegree T i)) ∧
    (∀ C ∈ L, C.1.IsPrime ∧ s.1 ≤ C.1 ∧ gridChartCuts T i s W ⊆ C.1 ∧ affineDimension C.1 ≤ affineDimension s.1 ∧
      (¬ gridChartCuts T i s W ⊆ s.1 → affineDimension C.1 < affineDimension s.1) ∧
      affineDegree C.1 ≤ gridTreeDegree T (i+1) ∧ C.2.On C.1 ∧ C.2.Bounded (gridTreeDegree T (i+1)) (T.H^2)) ∧
    ∀ u ∈ full, ∃ C ∈ L, onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u)

def gridChartChildren (T : GridChartTree ι d) (i : ℕ) (s : GridChartPiece) (W : Submodule ℂ (Fin d → ℂ))
    (full : Finset ι) : List GridChartPiece :=
  if h : ∃ L, gridChildSpec T i s W full L then h.choose else []

/-- A concrete plan on the original integral directions. The chosen child
list depends on the whole input set in the kernel zero locus. -/
def chartTreePlan (T : GridChartTree ι d) : GridPatchPlan ℂ ι GridChartPiece d where
  box := T.box
  direction := T.dir
  onPatch s u := onGridPatch T.vars T.a T.b s.1 s.2 (T.dir u)
  onComponent s u := ∀ f ∈ s.1, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0
  sections i s j := gridChartLift T.vars T.a T.b (T.degree i) (T.columns i s j)
  cover := gridChartChildren T

/-- A single nonzero row factor relates the homogeneous evaluation map to
all affine column combinations, including after choosing a smaller family. -/
theorem gridChartEvaluation (T : GridChartTree ι d) (i : ℕ) (C : GridChartPiece)
    (u : ι) (hu : u ∈ T.box) (v : Fin d → ℂ) :
    patchEvaluation (chartTreePlan T) i C u v =
      (((T.dir u).1.val T.a : ℂ)*((T.dir u).2.val T.b : ℂ))^T.degree i *
        eval (gridAffineRatios T.vars T.a T.b (T.dir u)) (Fintype.linearCombination ℂ (T.columns i C) v) := by
  let x := T.dir u
  let z := gridAffineRatios (F := ℂ) T.vars T.a T.b x
  let t := (x.1.val T.a : ℂ)*(x.2.val T.b : ℂ)
  symm
  rw [Fintype.linearCombination_apply]
  change _ = ∑ j, eval (Sum.elim (fun j => (x.1.val j : ℂ)) (fun j => (x.2.val j : ℂ)))
    (gridChartLift T.vars T.a T.b (T.degree i) (T.columns i C j))*v j
  simp only [map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_chartLift T u hu _ _ (T.column_degree i C j),MvPolynomial.smul_eq_C_mul,map_mul,eval_C]
  change t ^ T.degree i * (v j * eval z _) = t ^ T.degree i * eval z _ * v j
  ring

private theorem affineCuts_vanish (T : GridChartTree ι d) (i : ℕ) (C : GridChartPiece)
    (W : Submodule ℂ (Fin d → ℂ)) (u : ι) (hu : u ∈ T.box)
    (zero : ∀ v ∈ W, patchEvaluation (chartTreePlan T) i C u v = 0) :
    ∀ f ∈ gridChartCuts T i C W, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0 := by
  rintro _ ⟨v,hv,rfl⟩
  have ha : ((T.dir u).1.val T.a : ℂ) ≠ 0 := by exact_mod_cast (T.axes u hu).1
  have hb : ((T.dir u).2.val T.b : ℂ) ≠ 0 := by exact_mod_cast (T.axes u hu).2
  exact (mul_eq_zero.mp ((gridChartEvaluation T i C u hu v).symm.trans (zero v hv))).resolve_left
    (pow_ne_zero _ (mul_ne_zero ha hb))

/-- Geometric induction invariant for the component actually chosen for a point. -/
def gridChartStateAt (T : GridChartTree ι d) (i : ℕ) (u : ι) (s : GridPatchState ℂ GridChartPiece d) : Prop :=
  ∃ C, s.1 = some C ∧ C.1.IsPrime ∧ affineDimension C.1 ≤ T.dimension ∧ affineDegree C.1 ≤ gridTreeDegree T i ∧
    C.2.On C.1 ∧ C.2.Bounded (gridTreeDegree T i) (T.H^2) ∧ onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u)

/-- The first covering child exists on the full evaluation kernel of the
actual cumulative residue class. Any proper cut strictly lowers dimension. -/
theorem gridChartNext (T : GridChartTree ι d) (u : T.box) (i : ℕ) (C : GridChartPiece)
    (V : Submodule ℂ (Fin d → ℂ)) {r : ℕ} (A : Fin r → Finset ℕ)
    (prime : C.1.IsPrime) (dim : affineDimension C.1 ≤ T.dimension) (deg : affineDegree C.1 ≤ gridTreeDegree T i)
    (hit : onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u)) :
    let D := chartTreePlan T
    let s := (some C,V)
    let W := patchBlockKernel D u i s A
    let next := patchResidueNext D u i s W
    ∃ Q, next.1 = some Q ∧ gridChartStateAt T (i+1) u next ∧ C.1 ≤ Q.1 ∧ gridChartCuts T i C W ⊆ Q.1 ∧
      affineDimension Q.1 ≤ affineDimension C.1 ∧ (¬ gridChartCuts T i C W ⊆ C.1 → affineDimension Q.1 < affineDimension C.1) := by
  intro D s W next
  let full := T.box.filter fun v => D.onComponent C v ∧ ∀ f ∈ W, patchEvaluation D i C v f = 0
  have hfull : u.val ∈ full := by
    refine mem_filter.mpr ⟨u.property,hit.1,?_⟩
    intro f hf
    change f ∈ cellKernel _ _ at hf
    simp only [cellKernel,Submodule.mem_iInf,LinearMap.mem_ker] at hf
    exact hf u.val ⟨u.property,hit,fun _ _ _ => rfl⟩
  have existsL : ∃ L, gridChildSpec T i C W full L := by
    obtain ⟨L,len,good,cov⟩ := boundedGridKernelCover T.dimension (gridTreeDegree T i) (T.degree i) C.1 dim deg
      (gridChartCuts T i C W) (cuts_degree T i C W) (full.image T.dir) T.vars T.a T.b
      (by rintro _ h; obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact T.axes v (mem_filter.mp hv).1) T.H
      T.one_le (by rintro _ h; obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact T.height v (mem_filter.mp hv).1)
    refine ⟨L,len,good,?_⟩
    intro v hv
    obtain ⟨hb,on,van⟩ := mem_filter.mp hv
    exact cov _ (mem_image_of_mem _ hv) on (affineCuts_vanish T i C W v hb van)
  let L := gridChartChildren T i C W full
  have spec : gridChildSpec T i C W full L := by
    simpa only [L,gridChartChildren,dite_eq_left existsL] using existsL.choose_spec
  let pred (Q : GridChartPiece) := decide (D.onPatch Q u.val)
  have memnext : next.1 = L.find? pred := rfl
  obtain ⟨Q,hQ,huQ⟩ := spec.2.2 u.val hfull
  cases eqn : L.find? pred with
  | none => exact False.elim ((List.find?_eq_none.mp eqn Q hQ) (show pred Q from decide_eq_true (show D.onPatch Q u.val from huQ)))
  | some q =>
    have hq := List.mem_of_find?_eq_some eqn
    have huq : D.onPatch q u.val := of_decide_eq_true (show pred q from List.find?_some eqn)
    obtain ⟨pr,sub,inside,dimq,drop,degree,onP,bounded⟩ := spec.2.1 q hq
    exact ⟨q,memnext.trans eqn,⟨q,memnext.trans eqn,pr,dimq.trans dim,degree,onP,bounded,huq⟩,
      sub,inside,dimq,drop⟩

/-- Every stage along every choice of blocks has its actual component and a
smooth patch with uniform degree and equation bounds. -/
theorem gridChartPath (T : GridChartTree ι d) (start : T.box → GridPatchState ℂ GridChartPiece d)
    (root : ∀ u : T.box, gridChartStateAt T 0 u (start u)) {r : ℕ} (A : Fin r → Finset ℕ) (u : T.box)
    (q : GridPatchState ℂ GridChartPiece d) (hq : q ∈ patchBlockPath (chartTreePlan T) start A u) :
    ∃ i ≤ r, gridChartStateAt T i u q := by
  let D := chartTreePlan T
  have path (n i : ℕ) (s : GridPatchState ℂ GridChartPiece d) (hs : gridChartStateAt T i u s)
      (h : q ∈ adaptiveStates (patchBlockKernel D u) (patchResidueNext D u.val) n i s A) :
      ∃ j ≤ i+n, gridChartStateAt T j u q := by
    induction n generalizing s i with
    | zero =>
      have eqn : q = s := by simpa [adaptiveStates] using h
      exact ⟨i,by omega,eqn ▸ hs⟩
    | succ n ih =>
      rw [adaptiveStates,List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨i,by omega,hs⟩
      · obtain ⟨C,eqn,prime,dim,deg,_,_,hit⟩ := hs
        rcases s with ⟨o,V⟩
        change o = some C at eqn
        subst o
        obtain ⟨_,_,good,_⟩ := gridChartNext T u i C V A prime dim deg hit
        obtain ⟨j,hj,hvalid⟩ := ih (i+1) _ good h
        exact ⟨j,by omega,hvalid⟩
  obtain ⟨j,hj,h⟩ := path r 0 (start u) (root u) hq
  exact ⟨j,by omega,h⟩

end
end SquareFreeQuintic
