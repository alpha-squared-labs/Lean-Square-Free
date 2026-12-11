/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartIncidence
public import SquareFreeQuintic.Counting.Trees.Charts.ChartBlocks
import all SquareFreeQuintic.Counting.Trees.Charts.ChartIncidence

/-! The five-dimensional starting components on the original two-axis chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset IntermediateField OAI.QuarticPowerFree
open scoped NumberField Classical
noncomputable section

private theorem pencilTrdeg {F : Type} [Field F] [Algebra ℂ F] (x y : Fin 5 → F)
    (root : Fin 5 → ℂ) (h n : F) (unit : ∀ i,x i≠0 ∧ y i≠0)
    (inc : ∀ i,x i^2*y i=h*(n-algebraMap ℂ F (root i)))
    (gen : adjoin ℂ (Set.range (fun i => x i/x 0) ∪ Set.range (fun i => y i/y 0))=⊤) :
    Algebra.trdeg ℂ F ≤ 5 := by
  let z : Fin 5 → F := Fin.cases n (fun i => x i.succ/x 0)
  let E := adjoin ℂ (Set.range z)
  have inside (k) : z k∈E := subset_adjoin ℂ _ (Set.mem_range_self k)
  have nx (i) : x i/x 0∈E := by
    cases i using Fin.cases with
    | zero => simp [(unit 0).1]
    | succ j => exact inside j.succ
  have nmem : n∈E := inside 0
  let t := fun i => n-algebraMap ℂ F (root i)
  have nt : t 0≠0 := by
    intro v
    exact (mul_ne_zero (pow_ne_zero _ (unit 0).1) (unit 0).2) ((inc 0).trans (by change h*t 0=0; rw [v,mul_zero]))
  have tmem (j) : t j∈E := E.sub_mem nmem (E.algebraMap_mem _)
  have row (j) : x j^2*y j=h*t j := inc j
  have ny (i) : y i/y 0∈E := by
    have val : y i/y 0=t i/(t 0*(x i/x 0)^2) := by
      field_simp [nt,(unit 0).1,(unit 0).2,(unit i).1]
      linear_combination t 0*(row i) - t i*(row 0)
    rw [val]
    exact E.div_mem (tmem _) (E.mul_mem (tmem _) (pow_mem (nx i) 2))
  have eqn : E=⊤ := by
    apply top_unique
    rw [←gen]
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact nx i
    · exact ny i
  have : Algebra.IsAlgebraic E F :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a,show a∈E from eqn.symm ▸ (show a∈(⊤ : IntermediateField ℂ F) from trivial)⟩ : E)⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) F := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range z)).trans
    (by simpa using Cardinal.mk_range_le (f := z))

/-- A prime containing the incidence cubics through one actual torus point
has dimension at most five on the eight-dimensional affine chart. -/
theorem gridIncidenceComponentDimension (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (U V : Matrix (Fin 5) (Fin 5) ℂ)
    (hu : IsUnit U.det) (hv : IsUnit V.det) (root : Fin 5 → ℂ) (distinct : root 0≠root 1)
    (z : Fin 8 → ℂ) (onI : ∀ g∈I,eval z g=0) :
    let A := gridChartForms a (vars.symm ∘ Sum.inl) U
    let B := gridChartForms b (vars.symm ∘ Sum.inr) V
    let P := fun i => A i^2*B i
    (∀ i,incidencePencilRelation P (fun j => C (root j)) i∈I) →
    ((∀ i,eval z (A i)≠0 ∧ eval z (B i)≠0) ∧ ∃ h n : ℂ,h≠0 ∧ ∀ i,eval z (P i)=h*(n-root i)) →
    affineDimension I≤5 := by
  intro A B P all actual
  let F := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)
  let q : MvPolynomial (Fin 8) ℂ →+* F := (aeval (genericPoint I)).toRingHom
  obtain ⟨unit,h,n,nh,eqn⟩ := gridGenericIncidence I A B root distinct z onI all actual
  have raw (i) : q (P i)=h*(n-algebraMap ℂ F (root i)) := eqn i
  have gen := gridChartConjugatesGenerate (genericPoint I) (gridParentGeneric I).2.1 vars a b U V hu hv (unit 0).1 (unit 0).2
  have small := pencilTrdeg (q ∘ A) (q ∘ B) root h n unit
    (fun i => by simpa only [Function.comp_apply,P,map_pow,map_mul] using raw i) gen
  rw [gridParentDimension I] at small
  exact_mod_cast small

/-- The original integral rows are covered by boundedly many prime
components of dimension at most five. The two bounds precede the field,
its integral chart, the axes and the entire sample. -/
theorem gridIncidenceRootComponents :
    ∃ count degree : ℕ, ∀ {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
      (f : IntPoly) (θ : 𝓞 K) (_ : RootModel f θ) (μ : ℕ),0<μ →
    ∀ (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b l r : Fin 5) {ι : Type} (pts : ι → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ z,(pts z).1.val a≠0 ∧ (pts z).2.val b≠0) →
      (∀ z,∃ (n : ℕ) (α β : 𝓞 K) (s t : ℤ), α≠0 ∧ β≠0 ∧ α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ) ∧
        (∀ k,s*(pts z).1.val k=T.coord α (Equiv.swap 0 l k)) ∧ ∀ k,t*(pts z).2.val k=T.coord β (Equiv.swap 0 r k)) →
      ∃ L : List (Ideal (MvPolynomial (Fin 8) ℂ)), L.length≤count ∧
        (∀ I∈L,I.IsPrime ∧ affineDimension I≤5 ∧ affineDegree I≤degree) ∧
        ∀ z,∃ I∈L,∀ g∈I,eval (gridAffineRatios vars a b (pts z)) g=0 := by
  classical
  let ambient : Ideal (MvPolynomial (Fin 8) ℂ) := ⊥
  let dim := affineDimension ambient
  let e := ⌈affineDegree ambient⌉₊
  refine ⟨kernelCountBudget 3 dim e,kernelDegreeBudget 3 dim e,?_⟩
  intro K _ _ T f θ model μ pos vars a b l r ι pts axes rows
  let U := integralGridMatrix T l
  let V := integralGridMatrix T r
  let A := gridChartForms a (vars.symm ∘ Sum.inl) U
  let B := gridChartForms b (vars.symm ∘ Sum.inr) V
  let root := fun i => T.σ i (θ:K)
  let P := fun i => A i^2*B i
  let rel := fun i => incidencePencilRelation P (fun k => C (root k)) i
  let z := fun t => gridAffineRatios (F := ℂ) vars a b (pts t)
  have actual t : (∀ i,eval (z t) (A i)≠0 ∧ eval (z t) (B i)≠0) ∧
      ∃ h n : ℂ,h≠0 ∧ ∀ i,eval (z t) (P i)=h*(n-root i) := by
    obtain ⟨n,α,β,s,t',na,nb,inc,ra,rb⟩ := rows t
    obtain ⟨unit,h,nh,eqn⟩ := integralGridChartIncidence T θ μ n pos α β na nb inc vars a b l r (pts t)
      (axes t).1 (axes t).2 s t' ra rb
    exact ⟨unit,h,n,nh,fun i => by simpa only [P,map_mul,map_pow] using eqn i⟩
  have cubics : ∀ g∈Set.range rel,g.totalDegree≤3 := by
    rintro _ ⟨i,rfl⟩
    exact pencilDegree A B root (fun j => gridChartFormDegree _ _ _ j) (fun j => gridChartFormDegree _ _ _ j) i
  have pr : ambient.IsPrime := Ideal.isPrime_bot
  obtain ⟨L,len,valid,covers⟩ := bounded_kernel_components (Set.range rel) cubics dim e ambient le_rfl (Nat.le_ceil _)
  refine ⟨L.filter (fun I => decide (affineDimension I≤5)),(List.length_filter_le ..).trans len,?_,?_⟩
  · intro I hI
    obtain ⟨inL,small⟩ := List.mem_filter.mp hI
    exact ⟨(valid I inL).1,of_decide_eq_true small,(valid I inL).2.2.2.1⟩
  intro t
  obtain ⟨I,hI,onI⟩ := covers (z t) (fun g hg => by obtain rfl : g=0 := hg; exact map_zero _) (by
    rintro _ ⟨i,rfl⟩
    obtain ⟨_,h,n,_,eqn⟩ := actual t
    have eqP : eval (z t) ∘ P=fun j => h*(n-root j) := funext eqn
    change eval (z t) (incidencePencilRelation P _ i)=0
    rw [mapPencil,eqP]
    simpa only [Function.comp_def,eval_C] using incidencePencilRelationZero root h n i)
  have prime := (valid I hI).1
  have inj : Function.Injective root := gridConjugateRootsInjective T θ model
    (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  have small := gridIncidenceComponentDimension I vars a b U V (integralGridMatrixUnit T l) (integralGridMatrixUnit T r)
    root (inj.ne (by decide)) (z t) onI (fun k => (valid I hI).2.2.2.2.1 (Set.mem_range_self k)) (actual t)
  exact ⟨I,List.mem_filter.mpr ⟨hI,decide_eq_true small⟩,onI⟩

/-- An ordered, uniformly bounded initial patch list for the
actual box with the five-dimensional starting budget. -/
theorem gridIncidenceTreeStart :
    ∃ count degree : ℕ, ∀ {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
      (f : IntPoly) (θ : 𝓞 K) (_ : RootModel f θ) (μ : ℕ),0<μ →
    ∀ {ι : Type} {d : ℕ} (G : GridChartTree ι d),5≤G.dimension → degree≤G.initialDegree →
    ∀ l r : Fin 5,(∀ z∈G.box,∃ (n : ℕ) (α β : 𝓞 K) (s t : ℤ),α≠0 ∧ β≠0 ∧ α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ) ∧
      (∀ k,s*(G.dir z).1.val k=T.coord α (Equiv.swap 0 l k)) ∧ ∀ k,t*(G.dir z).2.val k=T.coord β (Equiv.swap 0 r k)) →
    ∃ L : List GridChartPiece,L.length≤count ∧ ∀ u : G.box,
      gridChartStateAt G 0 u (L.find? (fun C => decide (onGridPatch G.vars G.a G.b C.1 C.2 (G.dir u))),⊥) := by
  classical
  obtain ⟨c,e,cover⟩ := gridIncidenceRootComponents
  refine ⟨c*patchCountBudget 8 0 5 e,patchDegreeBudget 8 0 5 e,?_⟩
  intro K _ _ T f θ model μ pos ι d G dim room l r rows
  obtain ⟨Q,count,valid,hit⟩ := cover T f θ model μ pos G.vars G.a G.b l r (fun z : G.box => G.dir z)
    (fun z => G.axes z z.property) (fun z => rows z z.property)
  let points (I : Ideal (MvPolynomial (Fin 8) ℂ)) := (G.box.image G.dir).filter (fun p =>
    ∀ g∈I,eval (gridAffineRatios G.vars G.a G.b p) g=0)
  have patch (I : {I // I∈Q}) :=
    let facts := valid I.val I.property
    let _ := facts.1
    boundedGridPatchCover 5 e I.val facts.2.1 facts.2.2 (points I.val) G.vars G.a G.b
      (fun _ h => (mem_filter.mp h).2)
      (fun _ h => by obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp h).1; exact G.axes z hz)
      G.H G.one_le (fun _ h => by obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp h).1; exact G.height z hz)
  choose parts size spec covers using patch
  let L := Q.attach.flatMap parts
  refine ⟨L,(list_flatMap_length_le _ _ _ (fun I _ => size I)).trans (by simpa using Nat.mul_le_mul_right _ count),?_⟩
  intro u
  obtain ⟨J,hJ,onJ⟩ := hit u
  let j : {I // I∈Q} := ⟨J,hJ⟩
  obtain ⟨C,atC,inC⟩ := covers j (G.dir u) (mem_filter.mpr ⟨mem_image_of_mem _ u.property,onJ⟩)
  have inL : C∈L := List.mem_flatMap.mpr ⟨j,by simp,atC⟩
  let pred (q : GridChartPiece) := decide (onGridPatch G.vars G.a G.b q.1 q.2 (G.dir u))
  cases pick : L.find? pred with
  | none => exact False.elim ((List.find?_eq_none.mp pick C inL) (by simpa [pred] using inC))
  | some q =>
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (show q∈L from List.mem_of_find?_eq_some pick)
    obtain ⟨prime,_,sd,dd,patchOn,bounded⟩ := spec i q hi
    exact ⟨q,rfl,prime,sd.trans ((valid i.val i.property).2.1.trans dim),dd.trans (by exact_mod_cast room),
      patchOn,bounded.mono room,of_decide_eq_true (show pred q from List.find?_some pick)⟩

end
end SquareFreeQuintic
