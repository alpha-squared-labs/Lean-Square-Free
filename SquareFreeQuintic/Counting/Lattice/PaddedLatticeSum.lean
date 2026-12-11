/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! The planar Brunn–Minkowski estimate for a finite union of lattice cells. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Set MeasureTheory
open scoped Pointwise
noncomputable section

private def strip (i : ℤ) : Set ℝ := Ico (i : ℝ) (i+1)

private theorem floor_of_mem_strip {i : ℤ} {x : ℝ} (hx : x ∈ strip i) : ⌊x⌋ = i :=
  Int.floor_eq_iff.mpr hx

private def strips (A : Finset ℤ) : Set ℝ := ⋃ i ∈ A, strip i

private theorem strips_measurable (A : Finset ℤ) : MeasurableSet (strips A) :=
  MeasurableSet.biUnion A.countable_toSet fun _ _ => measurableSet_Ico

private theorem strips_volume (A : Finset ℤ) : volume (strips A) = A.card := by
  rw [strips,measure_biUnion_finset]
  · have unit (i : ℤ) : volume (strip i) = 1 := by simp [strip,Real.volume_Ico]
    simp [unit]
  · intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne ((floor_of_mem_strip hi).symm.trans (floor_of_mem_strip hj))
  · exact fun _ _ => measurableSet_Ico

private def cells (C : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := ⋃ p ∈ C, strip p.1 ×ˢ strip p.2

private theorem cells_volume (C : Finset (ℤ × ℤ)) : volume (cells C) = C.card := by
  rw [cells,measure_biUnion_finset]
  · have unit (i : ℤ) : volume (strip i) = 1 := by simp [strip,Real.volume_Ico]
    simp only [Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,unit,mul_one,sum_const,nsmul_one]
  · intro p _ q _ ne
    apply Set.disjoint_left.mpr
    intro z hp hq
    exact ne (Prod.ext ((floor_of_mem_strip hp.1).symm.trans (floor_of_mem_strip hq.1))
      ((floor_of_mem_strip hp.2).symm.trans (floor_of_mem_strip hq.2)))
  · exact fun _ _ => measurableSet_Ico.prod measurableSet_Ico

private theorem paddedLineSum (A B : Finset ℤ) (a : A.Nonempty) (b : B.Nonempty) :
    A.card+B.card ≤ (A+B+{0,1}).card := by
  let p := A.max' a
  let q := B.min' b
  let U := A.image (· + q)
  let V := B.image (fun j => p+j+1)
  have apart : Disjoint U V := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i,hi,eq⟩ := mem_image.mp hz
    obtain ⟨j,hj,eq'⟩ := mem_image.mp hz'
    have := A.le_max' i hi
    have := B.min'_le j hj
    omega
  have sub : U ∪ V ⊆ A+B+{0,1} := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_add.mpr ⟨i+q,mem_add.mpr ⟨i,hi,q,B.min'_mem b,rfl⟩,0,by simp,by simp⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_add.mpr ⟨p+j,mem_add.mpr ⟨p,A.max'_mem a,j,hj,rfl⟩,1,by simp,rfl⟩
  have h := Finset.card_le_card sub
  rw [card_union_of_disjoint apart] at h
  simpa only [U,V,Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
    Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel (add_right_cancel h))] using h

private def column (A : Finset (ℤ × ℤ)) (i : ℤ) : Finset ℤ :=
  (A.filter (fun p => p.1 = i)).image Prod.snd

private theorem mem_column {A : Finset (ℤ × ℤ)} {i j : ℤ} : j ∈ column A i ↔ (i,j) ∈ A := by
  simp only [column,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨x,y⟩,⟨h,rfl⟩,rfl⟩; exact h
  · intro h; exact ⟨(i,j),⟨h,rfl⟩,rfl⟩

private theorem column_card (A : Finset (ℤ × ℤ)) (i : ℤ) :
    (column A i).card = (A.filter (fun p => p.1 = i)).card := by
  apply card_image_of_injOn
  intro p hp q hq eq
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq

private theorem column_nonempty {A : Finset (ℤ × ℤ)} {i : ℤ} (hi : i ∈ A.image Prod.fst) :
    (column A i).Nonempty := by
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp hi
  exact ⟨y,mem_column.mpr mem⟩

private def massStart (A : Finset (ℤ × ℤ)) (i : ℤ) : ℝ :=
  ((A.filter (fun p => p.1 < i)).card : ℝ) / A.card

private def massEnd (A : Finset (ℤ × ℤ)) (i : ℤ) : ℝ :=
  massStart A i + ((column A i).card : ℝ) / A.card

private theorem massEnd_eq (A : Finset (ℤ × ℤ)) (i : ℤ) :
    massEnd A i = ((A.filter (fun p => p.1 ≤ i)).card : ℝ) / A.card := by
  have parts : (A.filter (fun p => p.1 < i)) ∪ (A.filter (fun p => p.1 = i)) =
      A.filter (fun p => p.1 ≤ i) := by
    ext p
    simp only [Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hp,lt⟩ | ⟨hp,eq⟩)
      · exact ⟨hp,lt.le⟩
      · exact ⟨hp,eq.le⟩
    · rintro ⟨hp,le⟩
      exact le.lt_or_eq.imp (fun lt => ⟨hp,lt⟩) (fun eq => ⟨hp,eq⟩)
  have disj : Disjoint (A.filter (fun p => p.1 < i)) (A.filter (fun p => p.1 = i)) := by
    exact Finset.disjoint_left.mpr fun p hp hq => (mem_filter.mp hp).2.ne (mem_filter.mp hq).2
  rw [massEnd,massStart,column_card,← add_div,← Nat.cast_add,← card_union_of_disjoint disj,parts]

private theorem mass_order (A : Finset (ℤ × ℤ)) {i j : ℤ} (lt : i < j) :
    massEnd A i ≤ massStart A j := by
  rw [massEnd_eq,massStart]
  gcongr

private def massInterval (A : Finset (ℤ × ℤ)) (i : ℤ) : Set ℝ := Ico (massStart A i) (massEnd A i)

private theorem mass_disjoint (A : Finset (ℤ × ℤ)) : Pairwise (fun i j => Disjoint (massInterval A i) (massInterval A j)) := by
  intro i j hij
  rcases hij.lt_or_gt with lt | lt
  · exact Set.disjoint_left.mpr fun _ hi hj => (hi.2.trans_le ((mass_order A lt).trans hj.1)).false
  · exact Set.disjoint_left.mpr fun _ hi hj => (hj.2.trans_le ((mass_order A lt).trans hi.1)).false

private def massCover (A : Finset (ℤ × ℤ)) : Set ℝ := ⋃ i ∈ A.image Prod.fst, massInterval A i

private theorem massCover_subset (A : Finset (ℤ × ℤ)) (a : A.Nonempty) : massCover A ⊆ Ico 0 1 := by
  intro t ht
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp ht
  refine ⟨le_trans (by unfold massStart; positivity) hi.1,hi.2.trans_le ?_⟩
  rw [massEnd_eq,div_le_one (Nat.cast_pos.mpr a.card_pos)]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

private theorem massCover_volume (A : Finset (ℤ × ℤ)) (a : A.Nonempty) : volume (massCover A) = 1 := by
  rw [massCover,measure_biUnion_finset (f := massInterval A) ((mass_disjoint A).set_pairwise _) (fun _ _ => measurableSet_Ico)]
  have len (i : ℤ) : volume (massInterval A i) = ENNReal.ofReal (((column A i).card : ℝ)/A.card) := by
    rw [massInterval,Real.volume_Ico,massEnd,add_sub_cancel_left]
  simp only [len]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← sum_div,← Nat.cast_sum]
  simp only [column_card,← A.card_eq_sum_card_image Prod.fst]
  rw [div_self (Nat.cast_ne_zero.mpr a.card_ne_zero),ENNReal.ofReal_one]

private def overlapStart (A B : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℝ := max (massStart A p.1) (massStart B p.2)

private def overlapEnd (A B : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℝ := min (massEnd A p.1) (massEnd B p.2)

private def overlapLength (A B : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℝ := max (overlapEnd A B p-overlapStart A B p) 0

private theorem overlap_total (A B : Finset (ℤ × ℤ)) (a : A.Nonempty) (b : B.Nonempty) :
    ∑ p ∈ (A.image Prod.fst) ×ˢ (B.image Prod.fst), overlapLength A B p = 1 := by
  let M := massCover A
  let N := massCover B
  let T := (A.image Prod.fst) ×ˢ (B.image Prod.fst)
  have volM : volume M = 1 := massCover_volume A a
  have volN : volume N = 1 := massCover_volume B b
  have measurableN : MeasurableSet N := MeasurableSet.biUnion (B.image Prod.fst).countable_toSet
    (fun _ _ => measurableSet_Ico)
  have above : volume (M ∪ N) ≤ 1 := (measure_mono (union_subset (massCover_subset A a)
    (massCover_subset B b))).trans_eq (by simp [Real.volume_Ico])
  have union := measureReal_union_add_inter (μ := volume) (s := M) (t := N) measurableN
    (by rw [volM]; simp) (by rw [volN]; simp)
  have above' : volume.real (M ∪ N) ≤ 1 := by simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top above
  have both : volume.real (M ∩ N) = 1 := by
    have below : volume.real (M ∩ N) ≤ volume.real M :=
      measureReal_mono inter_subset_left (by rw [volM]; simp)
    simp only [measureReal_def,volM,volN,ENNReal.toReal_one] at below union
    simp only [measureReal_def] at above' ⊢
    linarith only [below,union,above']
  have eq : M ∩ N = ⋃ p ∈ T, Ico (overlapStart A B p) (overlapEnd A B p) := by
    ext x
    simp only [M,N,T,massCover,massInterval,overlapStart,overlapEnd,mem_inter_iff,mem_iUnion₂,Finset.mem_product,Set.mem_Ico,
      max_le_iff,lt_min_iff]
    constructor
    · rintro ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩; exact ⟨(i,j),⟨hi,hj⟩,⟨hi'.1,hj'.1⟩,⟨hi'.2,hj'.2⟩⟩
    · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩; exact ⟨⟨i,hi,h₁,h₃⟩,⟨j,hj,h₂,h₄⟩⟩
  have disj : (↑T : Set (ℤ × ℤ)).PairwiseDisjoint (fun p => Ico (overlapStart A B p) (overlapEnd A B p)) := by
    intro p _ q _ ne
    apply Set.disjoint_left.mpr
    intro x hp hq
    have bothA (z : ℤ × ℤ) (h : x ∈ Ico (overlapStart A B z) (overlapEnd A B z)) : x ∈ massInterval A z.1 :=
      ⟨(le_max_left _ _).trans h.1,h.2.trans_le (min_le_left _ _)⟩
    have bothB (z : ℤ × ℤ) (h : x ∈ Ico (overlapStart A B z) (overlapEnd A B z)) : x ∈ massInterval B z.2 :=
      ⟨(le_max_right _ _).trans h.1,h.2.trans_le (min_le_right _ _)⟩
    apply ne
    apply Prod.ext
    · by_contra h
      exact Set.disjoint_left.mp (mass_disjoint A h) (bothA p hp) (bothA q hq)
    · by_contra h
      exact Set.disjoint_left.mp (mass_disjoint B h) (bothB p hp) (bothB q hq)
  rw [eq,measureReal_biUnion_finset disj (fun _ _ => measurableSet_Ico)
    (fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)] at both
  simpa only [Real.volume_real_Ico,overlapLength,T] using both

private def placeInColumn (A : Finset (ℤ × ℤ)) (i : ℤ) (t : ℝ) : ℝ :=
  (i : ℝ) + ((A.card : ℝ) / (column A i).card) * (t-massStart A i)

private theorem placeInColumn_mono (A : Finset (ℤ × ℤ)) (i : ℤ) : Monotone (placeInColumn A i) := by
  intro x y le
  unfold placeInColumn
  gcongr

private theorem placeInColumn_bounds (A : Finset (ℤ × ℤ)) {i : ℤ} (hi : i ∈ A.image Prod.fst)
    {t : ℝ} (lo : massStart A i ≤ t) (up : t ≤ massEnd A i) :
    (i : ℝ) ≤ placeInColumn A i t ∧ placeInColumn A i t ≤ (i : ℝ)+1 := by
  have col : ((column A i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (column_nonempty hi).card_ne_zero
  have card : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    obtain ⟨p,hp,_⟩ := mem_image.mp hi
    exact (show A.Nonempty from ⟨p,hp⟩).card_ne_zero)
  refine ⟨?_,?_⟩
  · simpa [placeInColumn] using placeInColumn_mono A i lo
  · have endValue : placeInColumn A i (massEnd A i) = (i : ℝ)+1 := by
      unfold placeInColumn massEnd
      rw [add_sub_cancel_left]
      field_simp
    exact (placeInColumn_mono A i up).trans_eq endValue

private def horizontal (A B : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Set ℝ :=
  let move := fun t => placeInColumn A p.1 t + placeInColumn B p.2 t
  Ico (move (overlapStart A B p)) (move (overlapEnd A B p))

private theorem horizontal_disjoint (A B : Finset (ℤ × ℤ)) :
    (↑((A.image Prod.fst) ×ˢ (B.image Prod.fst)) : Set (ℤ × ℤ)).PairwiseDisjoint (horizontal A B) := by
  intro p hp q hq ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  wlog time : overlapStart A B p ≤ overlapStart A B q generalizing p q
  · exact this (p := q) (q := p) hq hp ne.symm hy hx (le_of_not_ge time)
  have nonempty {z : ℤ × ℤ} (hz : x ∈ horizontal A B z) : overlapStart A B z < overlapEnd A B z := by
    by_contra! h
    exact (hz.2.trans_le (add_le_add (placeInColumn_mono A _ h) (placeInColumn_mono B _ h))).not_ge hz.1
  have sep {z w : ℤ × ℤ} (h : z.1 < w.1 ∨ z.2 < w.2) : overlapEnd A B z ≤ overlapStart A B w := by
    rcases h with h | h
    · exact (min_le_left _ _).trans ((mass_order A h).trans (le_max_left _ _))
    · exact (min_le_right _ _).trans ((mass_order B h).trans (le_max_right _ _))
  have ordered (h : q.1 < p.1 ∨ q.2 < p.2) : False :=
    (nonempty hy).not_ge ((sep h).trans time)
  have left : p.1 ≤ q.1 := le_of_not_gt fun h => ordered (Or.inl h)
  have right : p.2 ≤ q.2 := le_of_not_gt fun h => ordered (Or.inr h)
  have param : overlapEnd A B p ≤ overlapStart A B q := sep (by
    rcases left.eq_or_lt with eq | lt
    · exact Or.inr (lt_of_le_of_ne right (fun eq' => ne (Prod.ext eq eq')))
    · exact Or.inl lt)
  simp only [Finset.mem_coe,Finset.mem_product] at hp hq
  have compare (D : Finset (ℤ × ℤ)) {i j : ℤ} (iMem : i ∈ D.image Prod.fst)
      (jMem : j ∈ D.image Prod.fst) (ord : i ≤ j) (start : massStart D i ≤ overlapEnd A B p)
      (endP : overlapEnd A B p ≤ massEnd D i) (startQ : massStart D j ≤ overlapStart A B q)
      (endQ : overlapStart A B q ≤ massEnd D j) :
      placeInColumn D i (overlapEnd A B p) ≤ placeInColumn D j (overlapStart A B q) := by
    rcases ord.eq_or_lt with rfl | lt
    · exact placeInColumn_mono D i param
    have gap : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show i+1≤j by omega)
    exact (placeInColumn_bounds D iMem start endP).2.trans (gap.trans (placeInColumn_bounds D jMem startQ endQ).1)
  have loP := (nonempty hx).le
  have loQ := (nonempty hy).le
  exact (hx.2.trans_le (add_le_add
    (compare A hp.1 hq.1 left ((le_max_left _ _).trans loP) (min_le_left _ _) (le_max_left _ _) (loQ.trans (min_le_left _ _)))
    (compare B hp.2 hq.2 right ((le_max_right _ _).trans loP) (min_le_right _ _) (le_max_right _ _) (loQ.trans (min_le_right _ _))))).not_ge hy.1

private theorem horizontal_size (A B : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    volume.real (horizontal A B p) =
      ((A.card : ℝ)/(column A p.1).card+(B.card : ℝ)/(column B p.2).card)*overlapLength A B p := by
  rw [horizontal,Real.volume_real_Ico,overlapLength,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  congr 1
  unfold placeInColumn
  ring

/-- The sum of two lattice sets with all four unit translations has at least
the planar Brunn–Minkowski lower bound. The proof matches the horizontal
columns by normalized mass and fits the resulting rectangles in the sum. -/
theorem paddedLatticeSum (A B C : Finset (ℤ × ℤ)) (a : A.Nonempty) (b : B.Nonempty)
    (inside : ∀ x ∈ A, ∀ y ∈ B, ∀ e f : ℤ, (e=0 ∨ e=1) → (f=0 ∨ f=1) →
      (x.1+y.1+e,x.2+y.2+f) ∈ C) :
    Real.sqrt (A.card : ℝ)+Real.sqrt (B.card : ℝ) ≤ Real.sqrt (C.card : ℝ) := by
  let T := (A.image Prod.fst) ×ˢ (B.image Prod.fst)
  let S (p : ℤ × ℤ) := column A p.1 + column B p.2 + ({0,1} : Finset ℤ)
  let rect (p : ℤ × ℤ) := horizontal A B p ×ˢ strips (S p)
  let U := ⋃ p ∈ T, rect p
  have covered : U ⊆ cells C := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    simp only [T,Finset.mem_product] at hp
    have t : overlapStart A B p < overlapEnd A B p := by
      by_contra! hi
      exact (hz.1.2.trans_le (add_le_add (placeInColumn_mono A _ hi) (placeInColumn_mono B _ hi))).not_ge hz.1.1
    have lo := add_le_add
      (placeInColumn_bounds A hp.1 (le_max_left _ _) (t.le.trans (min_le_left _ _))).1
      (placeInColumn_bounds B hp.2 (le_max_right _ _) (t.le.trans (min_le_right _ _))).1
    have hi := add_le_add
      (placeInColumn_bounds A hp.1 ((le_max_left _ _).trans t.le) (min_le_left _ _)).2
      (placeInColumn_bounds B hp.2 ((le_max_right _ _).trans t.le) (min_le_right _ _)).2
    have lower : (p.1 : ℝ)+(p.2 : ℝ) ≤ z.1 := lo.trans hz.1.1
    have upper : z.1 < (p.1 : ℝ)+(p.2 : ℝ)+2 := hz.1.2.trans_le (by linarith only [hi])
    obtain ⟨e,he,hex⟩ : ∃ e : ℤ, (e=0 ∨ e=1) ∧ z.1 ∈ strip (p.1+p.2+e) := by
      by_cases h : z.1 < (p.1 : ℝ)+(p.2 : ℝ)+1
      · exact ⟨0,Or.inl rfl,by simpa [strip,Int.cast_add] using And.intro lower h⟩
      · refine ⟨1,Or.inr rfl,?_⟩
        change ((p.1+p.2+1 : ℤ) : ℝ) ≤ z.1 ∧ z.1 < _
        push_cast
        exact ⟨le_of_not_gt h,by linarith only [upper]⟩
    obtain ⟨j,hj,hjz⟩ := mem_iUnion₂.mp hz.2
    obtain ⟨k,hk,f,hf,rfl⟩ := mem_add.mp hj
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hk
    have entry := inside (p.1,u) (mem_column.mp hu) (p.2,v) (mem_column.mp hv) e f he (by simpa using hf)
    exact mem_iUnion₂.mpr ⟨_,entry,hex,hjz⟩
  have vol : volume.real U = ∑ p ∈ T, volume.real (horizontal A B p)*(S p).card := by
    change volume.real (⋃ p ∈ T, rect p) = _
    rw [measureReal_biUnion_finset (μ := volume) (s := T) (f := rect)
      (fun p hp q hq ne => Set.disjoint_left.mpr fun _ h h' =>
        Set.disjoint_left.mp (horizontal_disjoint A B hp hq ne) h.1 h'.1)
      (fun p _ => measurableSet_Ico.prod (strips_measurable (S p)))
      (fun p _ => by
        simp [rect,horizontal,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,strips_volume,ENNReal.mul_ne_top])]
    apply sum_congr rfl
    intro p _
    simp [rect,Measure.volume_eq_prod,measureReal_def,strips_volume]
  have cap : volume.real U ≤ (C.card : ℝ) := by
    have bound := measureReal_mono (μ := volume) covered (by rw [cells_volume]; simp)
    simpa [measureReal_def,cells_volume] using bound
  have lane (p : ℤ × ℤ) (hp : p ∈ T) :
      (Real.sqrt (A.card : ℝ)+Real.sqrt (B.card : ℝ))^2*overlapLength A B p ≤
        volume.real (horizontal A B p)*(S p).card := by
    simp only [T,Finset.mem_product] at hp
    have an := column_nonempty hp.1
    have bn := column_nonempty hp.2
    let x : ℝ := (column A p.1).card
    let y : ℝ := (column B p.2).card
    have xp : 0 < x := Nat.cast_pos.mpr an.card_pos
    have yp : 0 < y := Nat.cast_pos.mpr bn.card_pos
    have line : x+y ≤ (S p).card := by
      dsimp only [x,y,S]
      exact_mod_cast paddedLineSum _ _ an bn
    have amgm : (Real.sqrt (A.card : ℝ)+Real.sqrt (B.card : ℝ))^2 ≤ ((A.card : ℝ)/x+(B.card : ℝ)/y)*(x+y) := by
      have eq : ((A.card : ℝ)/x+(B.card : ℝ)/y)*(x+y) -
          (Real.sqrt (A.card : ℝ)+Real.sqrt (B.card : ℝ))^2 =
            (Real.sqrt (A.card : ℝ)*y-Real.sqrt (B.card : ℝ)*x)^2/(x*y) := by
        field_simp
        linear_combination -(x*y+y^2)*Real.sq_sqrt (Nat.cast_nonneg A.card) -
          (x*y+x^2)*Real.sq_sqrt (Nat.cast_nonneg B.card)
      exact sub_nonneg.mp (eq ▸ show 0 ≤ _ from by positivity)
    rw [horizontal_size]
    change _ ≤ (((A.card : ℝ)/x+(B.card : ℝ)/y)*overlapLength A B p)*(S p).card
    calc
      _ ≤ (((A.card : ℝ)/x+(B.card : ℝ)/y)*(x+y))*overlapLength A B p :=
        mul_le_mul_of_nonneg_right amgm (le_max_right _ _)
      _ = (((A.card : ℝ)/x+(B.card : ℝ)/y)*overlapLength A B p)*(x+y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left line (mul_nonneg (by positivity) (le_max_right _ _))
  have total := (Finset.sum_le_sum lane).trans (vol ▸ cap)
  rw [← mul_sum,show ∑ p ∈ T, overlapLength A B p = 1 from overlap_total A B a b,mul_one] at total
  exact le_of_sq_le_sq (total.trans_eq (Real.sq_sqrt (Nat.cast_nonneg C.card)).symm) (Real.sqrt_nonneg _)

end
end SquareFreeQuintic
