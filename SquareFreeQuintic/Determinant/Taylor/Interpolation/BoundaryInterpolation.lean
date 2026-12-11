/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetMatrix
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import all Mathlib.Data.List.Sort
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
open scoped BigOperators
noncomputable section

def Interpolates (j l s d : ℕ) : Prop :=
  ∀ f : (Fin j → ℤ) → ℚ, ∃ P : MvPolynomial (Fin j) ℚ, P.totalDegree ≤ d ∧
    ∀ e ∈ laurentSupport j l s, MvPolynomial.eval (fun i => (e i : ℚ)) P = f e


/-- Newton interpolation on a simplex of indices. In each coordinate the nodes
may be listed in any injective order. -/
theorem interpolateNewtonSimplex {j : ℕ} (values : Fin j → ℕ → ℚ)
    (hinj : ∀ i, Function.Injective (values i)) (d : ℕ) (f : (Fin j → ℕ) → ℚ) :
    ∃ P : MvPolynomial (Fin j) ℚ, P.totalDegree ≤ d ∧ ∀ x : Fin j → ℕ,
      (∑ i, x i) ≤ d → eval (fun i => values i (x i)) P = f x := by
  classical
  let node (x : Fin j → ℕ) (i : Fin j) := values i (x i)
  let N (a : Fin j → ℕ) : MvPolynomial (Fin j) ℚ :=
    ∏ i, ∏ k ∈ range (a i), (X i - C (values i k))
  have degN (a : Fin j → ℕ) : (N a).totalDegree ≤ ∑ i, a i := by
    apply (totalDegree_finsetProd _ _).trans
    apply sum_le_sum
    intro i _
    apply (totalDegree_finsetProd _ _).trans
    simpa using (sum_le_sum (s := range (a i)) (g := fun _ => 1) fun k _ =>
      (totalDegree_sub_C_le (X i : MvPolynomial _ ℚ) (values i k)).trans_eq (totalDegree_X _))
  have diag (a : Fin j → ℕ) : eval (node a) (N a) ≠ 0 := by
    simp only [N,map_prod,map_sub,eval_X,eval_C]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact prod_ne_zero_iff.mpr fun k hk =>
      sub_ne_zero.mpr ((hinj i).ne (mem_range.mp hk).ne')
  have off (a x : Fin j → ℕ) (ha : ∑ i, x i ≤ ∑ i, a i) (hne : a ≠ x) :
      eval (node x) (N a) = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, x i < a i := by
      by_contra! hall
      have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hall i)).mp
        (le_antisymm (sum_le_sum (fun i _ => hall i)) ha)
      exact hne (funext (fun i => he i (mem_univ _)))
    simp only [N,map_prod,map_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_range.mpr hi) (sub_self _))
  induction d with
  | zero =>
    refine ⟨C (f 0), by simp, ?_⟩
    intro x hx
    have h : x = 0 := funext fun i => by
      have hle := single_le_sum (f := x) (fun k _ => Nat.zero_le _) (mem_univ i)
      exact Nat.eq_zero_of_le_zero (hle.trans hx)
    simp [h]
  | succ d ih =>
    obtain ⟨P,hP,hinterp⟩ := ih
    let shell := univ.piAntidiag (d+1) (ι := Fin j)
    have inShell (a : Fin j → ℕ) : a ∈ shell ↔ ∑ i, a i = d+1 := by
      simp [shell]
    let adjust (a : Fin j → ℕ) := (f a - eval (node a) P)/eval (node a) (N a)
    let Q := ∑ a ∈ shell, C (adjust a) * N a
    have hQ : Q.totalDegree ≤ d+1 := by
      apply totalDegree_finsetSum_le
      intro a ha
      apply (totalDegree_mul _ _).trans
      simpa only [totalDegree_C,zero_add] using (degN a).trans_eq ((inShell a).mp ha)
    refine ⟨P+Q,(totalDegree_add ..).trans (max_le (by omega) hQ),?_⟩
    intro x hx
    change eval (node x) (P+Q) = _
    rw [map_add]
    simp only [Q,map_sum,map_mul,eval_C]
    by_cases hxs : x ∈ shell
    · rw [sum_eq_single x]
      · rw [show adjust x * eval (node x) (N x) = _ from div_mul_cancel₀ _ (diag x)]
        ring
      · intro a ha hne
        rw [off a x (hx.trans_eq ((inShell a).mp ha).symm) hne,mul_zero]
      · exact fun h => (h hxs).elim
    · have hx' : ∑ i, x i ≤ d := by
        have := (inShell x).not.mp hxs
        omega
      rw [sum_eq_zero,add_zero,hinterp x hx']
      intro a ha
      exact mul_eq_zero_of_right _ (off a x (hx.trans_eq ((inShell a).mp ha).symm) (fun e => hxs (e ▸ ha)))

/-- Enumerate the possible values of one exponent, and bound its index by
the two budgets consumed in that coordinate. -/
theorem interpolateFromCoordinateBudget (j l s u v : ℕ) (z : ℕ → ℤ)
    (hz : Function.Injective z) (idx : ℕ → ℕ → ℕ)
    (h : ∀ a ≤ l, ∀ b ≤ s, z (idx a b) = (a : ℤ)-2*b ∧ idx a b ≤ u*a+v*b) :
    Interpolates j l s (u*l+v*s) := by
  intro f
  obtain ⟨P,hP,he⟩ := interpolateNewtonSimplex (j := j) (fun _ k => (z k : ℚ))
    (fun _ => Int.cast_injective.comp hz) (u*l+v*s) (fun x => f (fun i => z (x i)))
  refine ⟨P,hP,?_⟩
  rintro e ⟨I,J,hI,hJ,hcoord⟩
  have localb (i : Fin j) := h (I i)
    ((single_le_sum (f := I) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hI)
    (J i) ((single_le_sum (f := J) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hJ)
  let x (i : Fin j) := idx (I i) (J i)
  have hx : (∑ i, x i) ≤ u*l+v*s := calc
    _ ≤ ∑ i, (u*I i+v*J i) := sum_le_sum fun i _ => (localb i).2
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ _ := add_le_add (Nat.mul_le_mul_left _ hI) (Nat.mul_le_mul_left _ hJ)
  have heq : (fun i => z (x i)) = e := funext fun i => (localb i).1.trans (hcoord i).symm
  have hxe := he x hx
  rw [← heq]
  exact hxe

theorem pureBoundaryUpper (j l s : ℕ) :
    Interpolates j l 0 l ∧ Interpolates j 0 s s := by
  constructor
  · simpa using interpolateFromCoordinateBudget j l 0 1 0 Nat.cast Nat.cast_injective
      (fun a _ => a) (by intro a _ b hb; simp [show b = 0 by omega])
  · have hinj : Function.Injective (fun t : ℕ => -2*(t:ℤ)) := by
      intro p q h
      dsimp at h; omega
    simpa using interpolateFromCoordinateBudget j 0 s 0 1 _ hinj
      (fun _ b => b) (by intro a ha b _; simp [show a = 0 by omega])

theorem singleBoundaryUpper (j l s : ℕ) :
    Interpolates j 1 s (2*s+1) ∧ Interpolates j l 1 (2*l+1) := by
  constructor
  · let z (k : ℕ) : ℤ := if k%2 = 0 then -(k:ℤ) else 2-k
    have hi : Function.Injective z := by
      intro a b hab
      dsimp [z] at hab
      split_ifs at hab <;> omega
    simpa [add_comm] using interpolateFromCoordinateBudget j 1 s 1 2 z hi (fun a b => 2*b+a)
      (by intro a ha b _; dsimp [z]; split_ifs <;> omega)
  · let z (k : ℕ) : ℤ := if k = 0 then 0 else if k = 1 then -2 else if k = 2 then 1
                          else if k = 3 then -1 else (k:ℤ)-2
    let code (a b : ℕ) :=
      let e : ℤ := (a : ℤ)-2*b
      if e = 0 then 0 else if e = -2 then 1 else if e = 1 then 2
      else if e = -1 then 3 else e.toNat+2
    have hi : Function.Injective z := by
      intro a b hab
      dsimp [z] at hab
      split_ifs at hab <;> omega
    simpa using interpolateFromCoordinateBudget j l 1 2 1 z hi code (by
      intro a _ b hb
      dsimp [z,code]
      split_ifs <;> constructor <;> first | contradiction | omega)

theorem generalBoundaryUpper (j l s : ℕ) : Interpolates j l s (3*(l+s)) := by
  let z (k : ℕ) : ℤ := if k=0 then 0 else if k%3=1 then (k/3:ℕ)+1
    else if k%3=2 then -2*((k/3:ℕ)+1:ℤ) else 1-2*(k/3:ℕ)
  let code (a b : ℕ) :=
    let e : ℤ := (a:ℤ)-2*b
    if e=0 then 0 else if 0<e then 3*e.toNat-2
    else if e%2=0 then 3*((-e).toNat/2)-1 else 3*((1-e).toNat/2)
  have hi : Function.Injective z := by
    intro a b hab
    dsimp [z] at hab
    split_ifs at hab <;> omega
  simpa [Nat.mul_add] using interpolateFromCoordinateBudget j l s 3 3 z hi code (by
    intro a _ b _
    dsimp [z,code]
    split_ifs <;> constructor <;> first | contradiction | omega)

private theorem interpolateDegreeOnAxis {j l s d n : ℕ} (k : Fin j) (step : ℤ) (hu : step ≠ 0)
    (hline : ∀ u ≤ n, (Pi.single k (step*u) : Fin j → ℤ) ∈ laurentSupport j l s)
    (H : Interpolates j l s d) : n ≤ d := by
  classical
  let point (u : ℕ) : Fin j → ℤ := Pi.single k (step * (u:ℤ))
  let dir (i : Fin j) : Polynomial ℚ := if i = k then Polynomial.X else 0
  obtain ⟨P,hdeg,hP⟩ := H (fun x => if x = point n then 1 else 0)
  let Q := aeval dir P
  have deg : Q.natDegree ≤ d := by
    have := MvPolynomial.aeval_natDegree_le P hdeg dir (n := 1) (fun i => by
      by_cases h : i = k <;> simp [dir,h])
    simpa using this
  let coord (u : ℕ) := ((step*u : ℤ) : ℚ)
  have inj : Function.Injective coord := by
    intro a b hab
    have hs := mul_left_cancel₀ hu (Int.cast_injective (α := ℚ) hab)
    exact_mod_cast hs
  have pinj : Function.Injective point := by
    intro a b hab
    have hs := congrFun hab k
    simp only [point,Pi.single_eq_same] at hs
    exact Nat.cast_injective (R := ℤ) (mul_left_cancel₀ hu hs)
  have evalAxis (u : ℕ) (hu : u ≤ n) : Q.eval (coord u) = if point u = point n then 1 else 0 := by
    let ev : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (coord u)
    have equiv : (fun i => ev (dir i)) = fun i => ((point u i : ℤ) : ℚ) := by
      funext i
      by_cases hi : i = k <;> simp [dir,point,coord,ev,hi,Pi.single_eq_of_ne]
    have hv := MvPolynomial.comp_aeval_apply dir ev P
    change ev (aeval dir P) = _
    rw [hv,equiv,aeval_eq_eval]
    exact hP (point u) (hline u hu)
  have topValue : Q.eval (coord n) = 1 := by simp [evalAxis n le_rfl]
  have nonzero : Q ≠ 0 := by
    intro hz
    simp [hz] at topValue
  let Z := (range n).image coord
  have roots : Z.val ⊆ Q.roots := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (show x ∈ (range n).image coord from hx)
    exact (Polynomial.mem_roots nonzero).mpr (by
      simp only [Polynomial.IsRoot,evalAxis u (mem_range.mp hu).le,ite_eq_right_iff,
        pinj.ne (mem_range.mp hu).ne, false_implies])
  have card : Z.card = n := by simp [Z,card_image_of_injective _ inj]
  exact card ▸ (Polynomial.card_le_degree_of_subset_roots roots).trans deg

theorem pureBoundaryLower (j : ℕ) (k : Fin j) (l s d : ℕ) :
    (Interpolates j l 0 d → l ≤ d) ∧ (Interpolates j 0 s d → s ≤ d) := by
  constructor
  · apply interpolateDegreeOnAxis k 1 one_ne_zero
    intro u hu
    refine ⟨Pi.single k u,0,by simpa using hu,by simp,?_⟩
    intro i; by_cases hi : i=k <;> simp [hi,Pi.single_eq_of_ne]
  · apply interpolateDegreeOnAxis k (-2) (by decide)
    intro u hu
    refine ⟨0,Pi.single k u,by simp,by simpa using hu,?_⟩
    intro i; by_cases hi : i=k <;> simp [hi,Pi.single_eq_of_ne]

/-- Newton interpolation with distinct first coordinates and different
supports on the remaining variables in each slice. -/
theorem interpolateSlices {j : ℕ} (rows : List ℤ) (T : ℤ → Set (Fin j → ℤ)) (D : ℕ)
    (hrows : rows.Nodup)
    (hslices : ∀ i : Fin rows.length, ∀ f : (Fin j → ℤ) → ℚ,
      ∃ P : MvPolynomial (Fin j) ℚ, P.totalDegree+i.val ≤ D ∧
        ∀ y ∈ T rows[i], eval (fun k => (y k : ℚ)) P = f y)
    (f : (Fin (j+1) → ℤ) → ℚ) :
    ∃ P : MvPolynomial (Fin (j+1)) ℚ, P.totalDegree ≤ D ∧
      ∀ m ∈ rows, ∀ y ∈ T m,
        eval (Fin.cons (α := fun _ => ℚ) m (fun k => (y k : ℚ))) P =
          f (Fin.cons (α := fun _ => ℤ) m y) := by
  classical
  induction rows generalizing D f with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons m tail ih =>
    obtain ⟨P,hP,hvalues⟩ := hslices ⟨0,by simp⟩ (fun y => f (Fin.cons m y))
    let Q := rename Fin.succ P
    have hQ : Q.totalDegree ≤ D := (totalDegree_rename_le _ _).trans (by simpa using hP)
    have head (y : Fin j → ℤ) (hy : y ∈ T m) :
        eval (Fin.cons (α := fun _ => ℚ) m (fun k => (y k : ℚ))) Q =
          f (Fin.cons (α := fun _ => ℤ) m y) := by
      rw [show Q = _ from rfl,eval_rename]
      simpa [Function.comp_def] using hvalues y hy
    by_cases hempty : tail = []
    · subst tail
      exact ⟨Q,hQ,by simpa using head⟩
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hrows
    have hpos : 0 < D := by
      have hlen : 0 < tail.length := List.length_pos_iff.mpr hempty
      obtain ⟨_,h,_⟩ := hslices ⟨1,by simp; omega⟩ 0
      dsimp only at h
      omega
    let yQ (x : Fin (j+1) → ℤ) := eval (fun k => (x k : ℚ)) Q
    let g (x : Fin (j+1) → ℤ) := (f x - yQ x) / ((x 0 : ℚ)-m)
    have next (i : Fin tail.length) (func : (Fin j → ℤ) → ℚ) :
        ∃ R : MvPolynomial (Fin j) ℚ, R.totalDegree+i.val ≤ D-1 ∧
          ∀ y ∈ T tail[i], eval (fun k => (y k : ℚ)) R = func y := by
      obtain ⟨R,hR,hv⟩ := hslices ⟨i.val+1,by simp⟩ func
      exact ⟨R,by dsimp only at hR; omega,hv⟩
    obtain ⟨R,hR,hg⟩ := ih (D-1) ht next g
    let W : MvPolynomial (Fin (j+1)) ℚ := X 0-C (m:ℚ)
    have hW : W.totalDegree ≤ 1 :=
      (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    refine ⟨Q+W*R,(totalDegree_add ..).trans (max_le hQ ((totalDegree_mul ..).trans (by omega))),?_⟩
    intro a ha y hy
    simp only [map_add,map_mul,W,map_sub,eval_X,eval_C,Fin.cons_zero]
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa only [sub_self,zero_mul,add_zero] using head y hy
    · rw [hg a ha y hy]
      have ham : (a:ℚ)-m ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne (fun eqn => hn (eqn ▸ ha)))
      have ev : eval (Fin.cons (α := fun _ => ℚ) a (fun k => (y k : ℚ))) Q =
          yQ (Fin.cons (α := fun _ => ℤ) a y) := by
        apply congrArg (fun x => eval x Q)
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      simp only [g,Fin.cons_zero,ev]
      field_simp
      ring
/-- Distinct layers in the first coordinate with sufficient remaining budgets. -/
def boundaryLayers (l s : ℕ) : List ℤ :=
  (((List.range (l+2*s+1)).map (fun k : ℕ => (k:ℤ)-2*s))).filter
    (fun m => decide (laurentCostA m ≤ l ∧ laurentCostB m ≤ s))

theorem boundaryLayers_spec (l s : ℕ) :
    (boundaryLayers l s).Nodup ∧ ∀ m : ℤ,
      m ∈ boundaryLayers l s ↔ laurentCostA m ≤ l ∧ laurentCostB m ≤ s := by
  constructor
  · apply List.Nodup.filter
    apply List.Nodup.map (l := List.range (l+2*s+1)) (f := fun k : ℕ => (k:ℤ)-2*s) _ List.nodup_range
    intro a b h
    dsimp only at h
    omega
  · intro m
    simp only [boundaryLayers,List.mem_filter,List.mem_map,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    have he := laurentCanonical m
    refine ⟨(m+2*s).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega


private theorem interpolateLaurentLayers {j l s d : ℕ} {rows : List ℤ} (b : ℤ → ℕ)
    (perm : rows.Perm (boundaryLayers l s))
    (bounds : ∀ m ∈ rows, Interpolates j (l-laurentCostA m) (s-laurentCostB m) (b m))
    (cost : ∀ i : Fin rows.length, b rows[i] + i.val ≤ d) : Interpolates (j+1) l s d := by
    let T (m : ℤ) := laurentSupport j (l-laurentCostA m) (s-laurentCostB m)
    intro f
    obtain ⟨P,hP,hvals⟩ := interpolateSlices rows T d
      (perm.nodup_iff.mpr (boundaryLayers_spec l s).1) (fun i g => by
        obtain ⟨Q,hQ,hv⟩ := bounds rows[i] (List.getElem_mem ..) g
        exact ⟨Q,(Nat.add_le_add_right hQ _).trans (cost i),hv⟩) f
    refine ⟨P,hP,?_⟩
    intro e he
    obtain ⟨hA,hB⟩ := (laurentSupport_iff e).mp he
    rw [Fin.sum_univ_succ] at hA hB
    have hm := perm.mem_iff.mpr (((boundaryLayers_spec l s).2 (e 0)).mpr ⟨by omega,by omega⟩)
    have hy : (fun i => e i.succ) ∈ T (e 0) := (laurentSupport_iff _).mpr ⟨by omega,by omega⟩
    have hval := hvals (e 0) hm _ hy
    have arg {α : Type} (x : Fin (j+1) → α) : Fin.cons (α := fun _ => α) (x 0) (fun i => x i.succ) = x :=
      funext (fun k => Fin.cases rfl (fun _ => rfl) k)
    rwa [arg e,arg (fun i => (e i : ℚ))] at hval
/-- A layer of cost c has at most the number of admissible layers of cost
at most c, minus one, preceding it. Ties may be ordered arbitrarily. -/
theorem interpolateByCost {j l s d : ℕ} (b cost : ℤ → ℕ)
    (h : ∀ m ∈ boundaryLayers l s,
      Interpolates j (l-laurentCostA m) (s-laurentCostB m) (b m) ∧
      b m + (((boundaryLayers l s).toFinset.filter (fun t => cost t ≤ cost m)).card - 1) ≤ d) :
    Interpolates (j+1) l s d := by
  classical
  let r (a b : ℤ) := cost a ≤ cost b
  let rows := (boundaryLayers l s).insertionSort r
  have perm : rows.Perm (boundaryLayers l s) := List.perm_insertionSort ..
  have nodup := perm.nodup_iff.mpr (boundaryLayers_spec l s).1
  apply interpolateLaurentLayers b perm (fun m hm => (h m (perm.mem_iff.mp hm)).1)
  intro i
  let S := (boundaryLayers l s).toFinset.filter (fun m => cost m ≤ cost rows[i])
  let embed (k : Fin (i.val+1)) : Fin rows.length := ⟨k,by omega⟩
  have sorted : rows.Pairwise r := by
    let : IsTrans ℤ r := ⟨fun _ _ _ => le_trans⟩
    let : Std.Total r := ⟨fun _ _ => le_total ..⟩
    exact List.pairwise_insertionSort ..
  have vmem (k : Fin (i.val+1)) : rows[(embed k).val] ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (perm.mem_iff.mp (List.getElem_mem ..)),?_⟩
    by_cases hki : embed k = i
    · simp [hki]
    · apply sorted.rel_get_of_lt (b := i) (a := embed k)
      have := k.isLt
      apply lt_of_le_of_ne _ hki
      exact Nat.le_of_lt_succ this
  let F (k : Fin (i.val+1)) : S := ⟨_,vmem k⟩
  have hi : Function.Injective F := by
    intro a b hab
    have he := List.nodup_iff_injective_get.mp nodup (a₁ := embed a) (a₂ := embed b) (congrArg Subtype.val hab)
    exact Fin.ext (congrArg (fun k : Fin rows.length => k.val) he)
  have size := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fin,Fintype.card_coe] at size
  have := (h rows[i] (perm.mem_iff.mp (List.getElem_mem ..))).2
  change b rows[i] + (S.card - 1) ≤ d at this
  omega

private theorem layer_interval_count (l s : ℕ) (c : ℕ) :
    (((boundaryLayers l s).toFinset.filter (fun m => laurentCostA m + 2*laurentCostB m ≤ c)).card) ≤
      1 + min l c + min (2*s) c := by
  have sub : (boundaryLayers l s).toFinset.filter (fun m => laurentCostA m + 2*laurentCostB m ≤ c)
      ⊆ Icc (-(min (2*s) c : ℕ) : ℤ) (min l c : ℕ) := by
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    have h := (boundaryLayers_spec l s).2 m |>.mp (List.mem_toFinset.mp hm)
    have he := laurentCanonical m
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hle := card_le_card sub
  rw [Int.card_Icc] at hle
  omega

private theorem layer_budget_count (l s c : ℕ) :
    (((boundaryLayers l s).toFinset.filter (fun m => laurentCostA m + laurentCostB m ≤ c)).card) ≤
      1 + 2*c + (min l s - 1) := by
  let positives := (range (min l c + 1)).image (fun k : ℕ => (k:ℤ))
  let evens := (Icc 1 (min s c)).image (fun k : ℕ => -2*(k:ℤ))
  let odds := (Icc 1 (min s (c-1))).image (fun k : ℕ => 1-2*(k:ℤ))
  have sub : (boundaryLayers l s).toFinset.filter (fun m => laurentCostA m + laurentCostB m ≤ c)
      ⊆ (positives ∪ evens) ∪ odds := by
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    have h := ((boundaryLayers_spec l s).2 m).mp (List.mem_toFinset.mp hm)
    have he := laurentCanonical m
    simp only [mem_union,positives,evens,odds,mem_image,mem_range,mem_Icc]
    by_cases pos : 0 ≤ m
    · exact Or.inl (Or.inl ⟨m.toNat,by omega,by omega⟩)
    · by_cases even : m%2 = 0
      · apply Or.inl ∘ Or.inr
        refine ⟨laurentCostB m,?_,?_⟩ <;> unfold laurentCostB <;> omega
      · apply Or.inr
        refine ⟨laurentCostB m,?_,?_⟩ <;> unfold laurentCostB <;> unfold laurentCostA laurentCostB at hc <;> omega
  have hp : positives.card ≤ min l c+1 := (card_image_le).trans_eq (card_range _)
  have he : evens.card ≤ min s c := card_image_le.trans (by simp)
  have ho : odds.card ≤ min s (c-1) := card_image_le.trans (by simp)
  have htotal := (card_le_card sub).trans (card_union_le ..)
  have hboth := card_union_le positives evens
  omega

private theorem zeroVariables (l s : ℕ) : Interpolates 0 l s 0 := by
  intro f
  exact ⟨C (f 0),by simp,by intro x hx; rw [Subsingleton.elim x 0,eval_C]⟩

private theorem oneVariable (l s : ℕ) : Interpolates 1 l s (l+2*s) := by
  let cost (m : ℤ) := laurentCostA m + 2*laurentCostB m
  apply interpolateByCost (fun _ => 0) cost
  intro m hm
  refine ⟨zeroVariables _ _,?_⟩
  have hc := layer_interval_count l s (cost m)
  unfold cost at *
  omega

private theorem twoVariables (l s : ℕ) : Interpolates 2 l s (2*(l+s)) := by
  let cost (m : ℤ) := laurentCostA m + 2*laurentCostB m
  apply interpolateByCost (fun m => (l-laurentCostA m) + 2*(s-laurentCostB m)) cost
  intro m hm
  refine ⟨oneVariable _ _,?_⟩
  obtain ⟨ha,hb⟩ := ((boundaryLayers_spec l s).2 m).mp hm
  have hc := layer_interval_count l s (cost m)
  unfold cost at *
  omega

private theorem addBoundaryVariable (j k : ℕ)
    (ih : ∀ l s, Interpolates j l s (2*(l+s) + k*(min l s - 1))) (l s : ℕ) :
    Interpolates (j+1) l s (2*(l+s)+(k+1)*(min l s - 1)) := by
  let cost (m : ℤ) := laurentCostA m + laurentCostB m
  apply interpolateByCost (fun m =>
    2*((l-laurentCostA m)+(s-laurentCostB m)) + k*(min (l-laurentCostA m) (s-laurentCostB m)-1)) cost
  intro m hm
  refine ⟨ih _ _,?_⟩
  obtain ⟨ha,hb⟩ := ((boundaryLayers_spec l s).2 m).mp hm
  have hc := layer_budget_count l s (cost m)
  have hmin := Nat.mul_le_mul_left k (show min (l-laurentCostA m) (s-laurentCostB m)-1 ≤ min l s -1 by omega)
  unfold cost at *
  rw [Nat.add_mul k 1 (min l s-1),one_mul]
  omega

theorem twoToFourInterpolation (l s : ℕ) :
    Interpolates 2 l s (2*(l+s)) ∧ Interpolates 3 l s (2*(l+s) + (min l s - 1)) ∧
    Interpolates 4 l s (2*(l+s) + 2*(min l s - 1)) := by
  have three := addBoundaryVariable 2 0 (fun a b => by simpa using twoVariables a b)
  refine ⟨twoVariables l s,by simpa using three l s,?_⟩
  exact addBoundaryVariable 3 1 (fun a b => by simpa using three a b) l s

/- The five rows are indexed by dimension 0 through 4. Within a row
the entry at 5λ+s supplies the bound for the remaining slice. -/
private def interpolationDegrees : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 1, 3, 5, 7, 9, 2, 4, 6, 8, 10, 3, 5, 7, 9, 11, 4, 6, 8, 10, 12],
  #[0, 1, 2, 3, 4, 1, 3, 5, 7, 9, 2, 5, 7, 9, 11, 3, 6, 9, 11, 13, 4, 8, 10, 13, 15],
  #[0, 1, 2, 3, 4, 1, 3, 5, 7, 9, 2, 5, 7, 9, 11, 3, 6, 9, 11, 14, 4, 8, 10, 13, 16],
  #[0, 1, 2, 3, 4, 1, 3, 5, 7, 9, 2, 5, 7, 9, 11, 3, 6, 9, 11, 14, 4, 8, 10, 13, 16]]

private def tabDegree (j l s : ℕ) : ℕ := ((interpolationDegrees[j]?.getD #[])[5*l+s]?).getD 0

private def sliceCheck (j l s : ℕ) : Bool :=
  let b (m : ℤ) := tabDegree j (l-laurentCostA m) (s-laurentCostB m)
  let rows := (boundaryLayers l s).insertionSort (fun m n => b n ≤ b m)
  rows.zipIdx.all fun mi => decide (b mi.1 + mi.2 ≤ tabDegree (j+1) l s)

set_option maxRecDepth 10000 in
private theorem checkedSlices : ∀ j : Fin 4, ∀ l s : Fin 5, sliceCheck j l s = true := by
  decide +kernel

private theorem table_fit (j : ℕ) (hj : j ≤ 4) (l s : ℕ) (hl : l ≤ 4) (hs : s ≤ 4) :
    Interpolates j l s (tabDegree j l s) := by
  induction j generalizing l s with
  | zero =>
    intro f
    exact (zeroVariables l s f).imp fun P h => ⟨h.1.trans (Nat.zero_le _),h.2⟩
  | succ j ih =>
    let b (m : ℤ) := tabDegree j (l-laurentCostA m) (s-laurentCostB m)
    let rows := (boundaryLayers l s).insertionSort (fun m n => b n ≤ b m)
    apply interpolateLaurentLayers (rows := rows) b (List.perm_insertionSort ..)
      (fun m _ => ih (by omega) _ _ (by omega) (by omega))
    intro i
    have check := checkedSlices ⟨j,by omega⟩ ⟨l,by omega⟩ ⟨s,by omega⟩
    change rows.zipIdx.all (fun mi => decide (b mi.1 + mi.2 ≤ tabDegree (j+1) l s)) = true at check
    have hmem : (rows[i],i.val) ∈ rows.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    exact of_decide_eq_true (List.all_eq_true.mp check (rows[i],i.val) hmem)

/-- Bidegree (3,1) has interpolation order six
with up to four homogeneous coordinates. -/
theorem cubicLinearInterpolation (j : ℕ) (hj : j ≤ 4) : Interpolates j 3 1 6 := by
  intro f
  obtain ⟨P,hP,values⟩ := table_fit j hj 3 1 (by decide) (by decide) f
  exact ⟨P,hP.trans (by interval_cases j <;> decide),values⟩

theorem interpolationTable : ∀ row ∈ ([(2,1,5), (3,1,6), (4,1,8), (2,2,7), (2,3,9), (3,2,9),
       (2,4,11), (3,3,11), (4,2,10)] : List (ℕ × ℕ × ℕ)),
       Interpolates 4 row.1 row.2.1 row.2.2 := by
  intro row hr f
  have check : ([(2,1,5), (3,1,6), (4,1,8), (2,2,7), (2,3,9), (3,2,9),
       (2,4,11), (3,3,11), (4,2,10)] : List (ℕ × ℕ × ℕ)).all
        (fun t => decide (t.1 ≤ 4 ∧ t.2.1 ≤ 4 ∧ tabDegree 4 t.1 t.2.1 ≤ t.2.2)) = true := by decide
  obtain ⟨hl,hs,hb⟩ := of_decide_eq_true (List.all_eq_true.mp check row hr)
  obtain ⟨P,hP,hv⟩ := table_fit 4 le_rfl row.1 row.2.1 hl hs f
  exact ⟨P,hP.trans hb,hv⟩

end
end SquareFreeQuintic
