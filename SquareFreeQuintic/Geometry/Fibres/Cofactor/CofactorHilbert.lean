/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic

/-! The leading mixed coefficient for the positive-dimensional cofactor fibre.
Count the squarefree left-coordinate words over the filtered cofactor algebra. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial Filter
open scoped Topology Pointwise
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private abbrev coordSpan (v : Fin 5 → K) := Submodule.span ℂ (Set.range v)

private theorem coord_mem (v : Fin 5 → K) (i : Fin 5) : v i ∈ coordSpan v :=
  Submodule.subset_span ⟨i,rfl⟩

private theorem coord_one (v : Fin 5 → K) (h : v 0 = 1) : 1 ≤ coordSpan v :=
  Submodule.one_le.mpr (h ▸ coord_mem v 0)

private theorem coord_fg (v : Fin 5 → K) : (coordSpan v).FG :=
  Submodule.fg_span (Set.finite_range _)

/-- Products of coordinate sections add their degrees in powers of a fixed subspace. -/
theorem coordinateProductMemPower {ι : Type*} (V : Submodule ℂ K) (s : Finset ι)
    (f : ι → K) (k : ι → ℕ) (mem : ∀ i ∈ s, f i ∈ V^(k i)) :
    ∏ i ∈ s, f i ∈ V^(∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp (le_refl (1 : Submodule ℂ K))]
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,pow_add]
    exact Submodule.mul_mem_mul (mem i (mem_insert_self ..))
      (ih (fun j hj => mem j (mem_insert_of_mem hj)))

private def wordMap {ι : Type*} [Fintype ι] (w : ι → K) (V : Submodule ℂ K) :
    (ι → V) →ₗ[ℂ] K :=
  ∑ i, (LinearMap.mulLeft ℂ (w i)).comp (V.subtype.comp (LinearMap.proj i))

private theorem wordMap_apply {ι : Type*} [Fintype ι] (w : ι → K) (V : Submodule ℂ K)
    (v : ι → V) : wordMap w V v = ∑ i, w i*(v i : K) := by
  simp [wordMap]

private theorem baseHilbert (b : Fin 5 → K) (s : ℕ) :
    biHilbert b (fun _ => 1) s 0 = Module.finrank ℂ (coordSpan b ^ s : Submodule ℂ K) := by
  rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]

omit [Algebra ℂ K] in
private theorem powers_independent {F : Type*} [Field F] [Algebra F K] {z : K}
    (tr : Transcendental F z) (m : ℕ) : LinearIndependent F (fun j : Fin m => z^j.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let p := ∑ i : Fin m, C (c i)*X^i.val
  have ev : aeval z p = aeval z (0 : F[X]) := by simpa [p,Algebra.smul_def] using hc
  have zero : p = 0 := transcendental_iff_injective.mp tr ev
  have coeff := congrArg (fun q : F[X] => q.coeff j.val) zero
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,← Fin.ext_iff] using coeff

/-- At left degree 2k the sixteen parity words, their even coordinate powers,
and a full right-coordinate piece give independent copies of the base piece. -/
theorem cofactorHilbertLower (a b : Fin 5 → K) (one : a 0 = 1)
    (F : IntermediateField ℂ K) (base : ∀ i, b i ∈ F)
    (tr : Transcendental F (a 1^2))
    (li : LinearIndependent (IntermediateField.adjoin F {a 1^2})
      (fun s : Finset (Fin 4) => ∏ i ∈ s, a i.succ)) (k m : ℕ) :
    16*(k-2)*biHilbert b (fun _ => 1) m 0 ≤ biHilbert a b (2*k) m := by
  classical
  let U := coordSpan a
  let V := coordSpan b ^ m
  let z := a 1^2
  let E := IntermediateField.adjoin F {z}
  let t : E := ⟨z,IntermediateField.mem_adjoin_simple_self F z⟩
  let word (s : Finset (Fin 4)) := ∏ i ∈ s, a i.succ
  let w (p : Finset (Fin 4) × Fin (k-2)) := word p.1 * z^p.2.val
  have sub : coordSpan b ≤ F.toSubalgebra.toSubmodule :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr base)
  have vbase : ∀ v : V, (v:K) ∈ F := by
    intro v
    have le (d : ℕ) : coordSpan b ^ d ≤ F.toSubalgebra.toSubmodule := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ]
        exact Submodule.mul_le.mpr (fun _ hm _ hn => F.mul_mem (ih hm) (sub hn))
    exact le m v.property
  have wm (p : Finset (Fin 4) × Fin (k-2)) : w p ∈ U^(2*k) := by
    have ws : word p.1 ∈ U^p.1.card := by
      simpa [word] using coordinateProductMemPower U p.1 (fun i => a i.succ) (fun _ => 1)
        (fun i _ => by simpa using coord_mem a i.succ)
    have powm := (U^(2:ℕ)).pow_mem_pow (U.pow_mem_pow (coord_mem a 1) 2) p.2.val
    rw [← pow_mul] at powm
    have bound := p.1.card_le_univ
    have hj := p.2.isLt
    apply pow_right_monotone (coord_one a one) (show p.1.card+2*p.2.val ≤ 2*k by
      simp only [Fintype.card_fin] at bound; omega)
    change w p ∈ U ^ (p.1.card + 2*p.2.val)
    rw [pow_add]
    exact Submodule.mul_mem_mul ws powm
  have range : LinearMap.range (wordMap w V) ≤ U^(2*k)*V := by
    rintro _ ⟨v,rfl⟩
    rw [wordMap_apply]
    exact Submodule.sum_mem _ (fun p _ => Submodule.mul_mem_mul (wm p) (v p).property)
  have inj : Function.Injective (wordMap w V) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    let c (s : Finset (Fin 4)) (j : Fin (k-2)) : F := ⟨(v (s,j) : K),vbase _⟩
    let coeff (s : Finset (Fin 4)) : E := ∑ j, algebraMap F E (c s j)*t^j.val
    have zero : ∑ s, coeff s • word s = 0 := by
      rw [wordMap_apply,Fintype.sum_prod_type] at hv
      simpa [coeff,Algebra.smul_def,sum_mul,t,c,w,mul_comm,mul_left_comm,mul_assoc] using hv
    funext p
    apply Subtype.ext
    obtain ⟨s,j⟩ := p
    have eqn := congrArg (fun u : E => (u:K)) (Fintype.linearIndependent_iff.mp li coeff zero s)
    have rel : ∑ j : Fin (k-2), c s j • z^j.val = 0 := by
      simpa [coeff,Algebra.smul_def,t] using eqn
    exact congrArg (fun v : F => (v:K)) (Fintype.linearIndependent_iff.mp (powers_independent tr _) (c s) rel j)
  have : Module.Finite ℂ V := Module.Finite.of_fg ((coord_fg b).pow m)
  have : Module.Finite ℂ (U^(2*k)*V : Submodule ℂ K) :=
    Module.Finite.of_fg (((coord_fg a).pow _).mul ((coord_fg b).pow _))
  have le := Submodule.finrank_mono range
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi_fintype] at le
  rw [baseHilbert,biHilbert,biMonomialSpanPowers]
  simpa [U,V,coordSpan] using le

private theorem pencil_powers (t : K) (k : ℕ) :
    (Submodule.span ℂ ({1,t} : Set K))^k ≤ Submodule.span ℂ (Set.range (fun j : Fin (k+1) => t^j.val)) := by
  rw [Submodule.span_pow,Submodule.span_le]
  intro v hv
  obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp hv
  classical
  let S := univ.filter (fun j => f j = t)
  have product : ∏ i, f i = t^S.card := by
    rw [← prod_subset (s₁ := S) (s₂ := univ) (f := f) (by simp [S]) (by
      intro i _ hi
      have choices : f i = 1 ∨ f i = t := hf i
      exact choices.resolve_right (by simpa [S] using hi))]
    exact (prod_congr rfl (fun i hi => (mem_filter.mp hi).2)).trans (by simp [S])
  exact Submodule.subset_span ⟨⟨S.card,by have := S.card_le_univ; simp at this; omega⟩,product.symm⟩

private theorem span_words_range {ι : Type*} [Fintype ι] (w : ι → K) (V : Submodule ℂ K) :
    Submodule.span ℂ (Set.range w)*V ≤ LinearMap.range (wordMap w V) := by
  classical
  conv_lhs => rhs; rw [← V.span_eq]
  rw [Submodule.span_mul_span,Submodule.span_le]
  rintro _ ⟨_,⟨i,rfl⟩,v,hv,rfl⟩
  refine ⟨Pi.single i (⟨v,hv⟩ : V),?_⟩
  rw [wordMap_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

omit [Algebra ℂ K] in
private theorem splitParityWord (a : Fin 5 → K) (one : a 0 = 1) (I : Fin 5 → ℕ) {k : ℕ}
    (deg : ∑ i, I i = 2*k) :
    let q (i : Fin 4) := I i.succ / 2
    let s := univ.filter (fun i : Fin 4 => I i.succ % 2 = 1)
    (∏ i, a i^I i) = (∏ i ∈ s, a i.succ) * ∏ i, (a i.succ^2)^q i ∧ ∑ i, q i ≤ k := by
  classical
  intro q s
  have parity : ∏ i : Fin 4, a i.succ^(I i.succ % 2) = ∏ i ∈ s, a i.succ := by
    dsimp only [s]
    rw [prod_filter]
    apply prod_congr rfl
    intro i _
    rcases Nat.mod_two_eq_zero_or_one (I i.succ) with h|h <;> simp [h]
  constructor
  · rw [Fin.prod_univ_succ,one,one_pow,one_mul,← parity,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  · rw [Fin.sum_univ_succ] at deg
    have h : 2 * ∑ i, q i ≤ ∑ i : Fin 4, I i.succ := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => by dsimp [q]; omega)
    omega

/-- Hilbert functions for coordinatewise squaring with the right block retained.
The sixteen parity words give the upper bound in the same degree, and independent
copies of the squared system after padding by four left factors. -/
theorem cofactorSquaredHilbertBounds (a b : Fin 5 → K) (one : a 0 = 1)
    (E : IntermediateField ℂ K) (sq : ∀ i, a i^2 ∈ E) (base : ∀ i, b i ∈ E)
    (li : LinearIndependent E (fun s : Finset (Fin 4) => ∏ i ∈ s, a i.succ)) (k m : ℕ) :
    let Q j := biHilbert (fun i => a i^2) b j m
    biHilbert a b (2*k) m ≤ 16*Q k ∧ 16*Q k ≤ biHilbert a b (2*(k+2)) m := by
  classical
  intro Q
  let U := coordSpan a
  let V := coordSpan (fun i => a i^2)
  let W := coordSpan b ^ m
  let T := V^k * W
  let word (s : Finset (Fin 4)) := ∏ i ∈ s, a i.succ
  have mono := pow_right_monotone (coord_one a one)
  have sqmono := pow_right_monotone (coord_one (fun i => a i^2) (by simp [one]))
  have : Module.Finite ℂ T := Module.Finite.of_fg (((coord_fg _).pow _).mul ((coord_fg _).pow _))
  have finrankT : Module.finrank ℂ T = Q k := by
    change _ = biHilbert _ b k m
    rw [biHilbert,biMonomialSpanPowers]
  let L := wordMap word T
  have dimL : Module.finrank ℂ (LinearMap.range L) ≤ 16*Q k := by
    simpa [Module.finrank_pi_fintype,finrankT] using L.finrank_range_le
  constructor
  · apply le_trans _ dimL
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨I,J,hI,hJ,rfl⟩
    let q (i : Fin 4) := I i.succ / 2
    let s := univ.filter (fun i : Fin 4 => I i.succ % 2 = 1)
    obtain ⟨split,count⟩ := splitParityWord a one I hI
    change (∏ i, a i^I i) = word s * ∏ i, (a i.succ^2)^q i at split
    have left : ∏ i, (a i.succ^2)^q i ∈ V^k := sqmono count
      (coordinateProductMemPower V univ _ q (fun i _ => V.pow_mem_pow (coord_mem _ i.succ) _))
    have right : ∏ i, b i^J i ∈ W := by
      dsimp only [W]
      rw [← hJ]
      exact coordinateProductMemPower _ univ _ J (fun i _ => (coordSpan b).pow_mem_pow (coord_mem b i) _)
    apply span_words_range word T
    rw [prod_mul_distrib,split,mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨s,rfl⟩) (Submodule.mul_mem_mul left right)
  · have block (x : Fin 5 → K) (hx : ∀ i, x i ∈ E) (j : ℕ) :
        coordSpan x ^ j ≤ E.toSubalgebra.toSubmodule := by
      have inc : coordSpan x ≤ E.toSubalgebra.toSubmodule := Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ]; exact Submodule.mul_le.mpr (fun _ hx _ hy => E.mul_mem (ih hx) (inc hy))
    have tbase : T ≤ E.toSubalgebra.toSubmodule := Submodule.mul_le.mpr
      (fun _ hx _ hy => E.mul_mem (block _ sq k hx) (block _ base m hy))
    have inj : Function.Injective L := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      let c (s) : E := ⟨(v s:K),tbase (v s).property⟩
      have zero : ∑ s, c s • word s = 0 := by
        change ∑ s, (v s : K) * word s = 0
        simpa only [L,wordMap_apply,mul_comm] using hv
      funext s
      exact Subtype.ext (congrArg (fun x : E => (x : K)) (Fintype.linearIndependent_iff.mp li c zero s))
    have sub : V ≤ U^2 := Submodule.span_le.mpr (Set.range_subset_iff.mpr
      (fun i => U.pow_mem_pow (coord_mem a i) 2))
    have word4 (s : Finset (Fin 4)) : word s ∈ U^4 := by
      have bound : s.card ≤ 4 := by simpa using s.card_le_univ
      apply mono bound
      simpa [word] using coordinateProductMemPower U s (fun i => a i.succ) (fun _ => 1)
        (fun i _ => by simpa using coord_mem a i.succ)
    have target : LinearMap.range L ≤ U^(2*(k+2))*W := by
      rintro _ ⟨v,rfl⟩
      rw [show 2*(k+2) = 4+2*k by omega,pow_add,mul_assoc,wordMap_apply]
      apply Submodule.sum_mem
      intro s _
      apply Submodule.mul_mem_mul (word4 s)
      apply mul_le_mul_left (show V^k ≤ U^(2*k) by rw [pow_mul]; exact pow_le_pow_left' sub k) W
      exact (v s).property
    have : Module.Finite ℂ (U^(2*(k+2))*W : Submodule ℂ K) :=
      Module.Finite.of_fg (((coord_fg _).pow _).mul ((coord_fg _).pow _))
    have le := Submodule.finrank_mono target
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi_fintype,finrankT] at le
    rw [biHilbert,biMonomialSpanPowers]
    simpa [U,W] using le

/-- Clearing one common denominator per pair of left factors increases the
right degree by at most 4k. The pencil contributes at most k+1 powers. -/
theorem cofactorHilbertUpper (a b : Fin 5 → K) (one : a 0 = 1 ∧ b 0 = 1)
    (unit : ∀ i, b i ≠ 0) (t : K) (c : Fin 4 → ℂ)
    (square : ∀ i : Fin 4, a i.succ^2*b i.succ = 1 + c i • t) (k m : ℕ) :
    biHilbert a b (2*k) m ≤ 16*(k+1)*biHilbert b (fun _ => 1) (m+4*k) 0 := by
  classical
  let V := coordSpan b
  let L := Submodule.span ℂ ({1,t} : Set K)
  let g := ∏ i : Fin 4, b i.succ
  let word (s : Finset (Fin 4)) := ∏ i ∈ s, a i.succ
  let w (p : Finset (Fin 4) × Fin (k+1)) := word p.1 * t^p.2.val
  let W := Submodule.span ℂ (Set.range word)
  let B := V^(m+4*k)
  let scale := LinearMap.mulLeft ℂ (g^k)
  have gn : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => unit i.succ)
  have lin : (1:K) ∈ L := Submodule.subset_span (by simp)
  have mono := pow_right_monotone (coord_one b one.2)
  have block (s : Finset (Fin 4)) : (∏ i ∈ s, b i.succ) ∈ V^(4:ℕ) := by
    have mem := coordinateProductMemPower V s (fun i => b i.succ) (fun _ => 1)
      (fun i _ => by simpa using coord_mem b i.succ)
    have bound : s.card ≤ 4 := by simpa using s.card_le_univ
    exact mono bound (by simpa using mem)
  have gm : g ∈ L*V^(4:ℕ) := by simpa using Submodule.mul_mem_mul lin (block univ)
  have pair (i : Fin 4) : g*a i.succ^2 ∈ L*V^(4:ℕ) := by
    have left : 1+c i • t ∈ L := L.add_mem lin (L.smul_mem _ (Submodule.subset_span (by simp)))
    have eqn : g*a i.succ^2 = (a i.succ^2*b i.succ)*(∏ j ∈ univ.erase i, b j.succ) := by
      dsimp only [g]
      rw [← mul_prod_erase univ (fun j : Fin 4 => b j.succ) (mem_univ i)]
      ac_rfl
    rw [eqn,square]
    exact Submodule.mul_mem_mul left (block _)
  have combined : W*L^k ≤ Submodule.span ℂ (Set.range w) := by
    apply (mul_le_mul_right (pencil_powers t k) W).trans
    rw [show W = Submodule.span ℂ (Set.range word) from rfl,Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨s,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨(s,j),rfl⟩
  have contains : (Submodule.span ℂ (biMonomialValues a b (2*k) m)).map scale ≤
      LinearMap.range (wordMap w B) := by
    rw [Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨I,J,hI,hJ,rfl⟩,rfl⟩
    let q (i : Fin 4) := I i.succ / 2
    let S := univ.filter (fun i : Fin 4 => I i.succ % 2 = 1)
    obtain ⟨left,count⟩ := splitParityWord a one.1 I hI
    change (∏ i, a i^I i) = word S * ∏ i, (a i.succ^2)^q i at left
    let M := L*V^4
    have cleared : g^k * (∏ i, (a i.succ^2)^q i) ∈ M^k := by
      have each := coordinateProductMemPower M univ (fun i => (g*a i.succ^2)^q i) q
        (fun i _ => M.pow_mem_pow (pair i) _)
      simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum] at each
      have pad := Submodule.mul_mem_mul (M.pow_mem_pow gm (k-∑ i, q i)) each
      rw [← pow_add,Nat.sub_add_cancel count] at pad
      rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel count] at pad
    have right : (∏ i, b i^J i) ∈ V^m := by
      rw [← hJ]
      exact coordinateProductMemPower V univ _ J (fun i _ => V.pow_mem_pow (coord_mem b i) _)
    have total := Submodule.mul_mem_mul (Submodule.mul_mem_mul
      (show word S ∈ W from Submodule.subset_span ⟨S,rfl⟩) cleared) right
    dsimp only [M] at total
    rw [mul_pow,← pow_mul,← mul_assoc W,mul_assoc (W*L^k),← pow_add,Nat.add_comm (4*k) m] at total
    apply span_words_range w B
    apply mul_le_mul_left combined B
    change g^k * (∏ i, a i^I i * b i^J i) ∈ (W*L^k)*B
    rw [prod_mul_distrib,left]
    convert total using 1; ring
  have : Module.Finite ℂ B := Module.Finite.of_fg ((coord_fg b).pow _)
  have si : Function.Injective scale := mul_right_injective₀ (pow_ne_zero k gn)
  have eqdim := (Submodule.equivMapOfInjective scale si
    (Submodule.span ℂ (biMonomialValues a b (2*k) m))).finrank_eq
  have le := (Submodule.finrank_mono contains).trans (wordMap w B).finrank_range_le
  rw [← eqdim,Module.finrank_pi_fintype] at le
  rw [baseHilbert]
  simpa [B,V,biHilbert,coordSpan] using le

/-- For a fixed left direction, the cofactor pencil has one transcendental
coordinate. Independent powers give the lower bound. Multiplying by the four
nonreference left coordinates squared clears all denominators simultaneously. -/
theorem directionPencilHilbertBounds (a b : Fin 5 → K) (one : a 0 = 1 ∧ b 0 = 1)
    (unit : ∀ i, a i ≠ 0) (F : IntermediateField ℂ K) (base : ∀ i, a i ∈ F)
    (tr : Transcendental F (b 1)) (t : K) (c : Fin 4 → ℂ)
    (pencil : ∀ i : Fin 4, a i.succ^2*b i.succ = 1 + c i • t) (k m : ℕ) :
    (k+1)*biHilbert a (fun _ => 1) m 0 ≤ biHilbert a b m k ∧
      biHilbert a b m k ≤ (k+1)*biHilbert a (fun _ => 1) (m+8*k) 0 := by
  classical
  let U := coordSpan a
  let V := coordSpan b
  let B := U^m
  have sub : U ≤ F.toSubalgebra.toSubmodule := Submodule.span_le.mpr (Set.range_subset_iff.mpr base)
  have basePow (j : ℕ) : U^j ≤ F.toSubalgebra.toSubmodule := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; exact Submodule.mul_le.mpr (fun _ hx _ hy => F.mul_mem (ih hx) (sub hy))
  have : Module.Finite ℂ B := Module.Finite.of_fg ((coord_fg a).pow m)
  have : Module.Finite ℂ (B*V^k : Submodule ℂ K) :=
    Module.Finite.of_fg (((coord_fg a).pow _).mul ((coord_fg b).pow _))
  constructor
  · let w (j : Fin (k+1)) := b 1^j.val
    let L := wordMap w B
    have inj : Function.Injective L := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      let p (j : Fin (k+1)) : F := ⟨v j,basePow m (v j).property⟩
      have rel : ∑ j, p j • (b 1)^j.val = 0 := by
        change ∑ j, (v j : K) * (b 1)^j.val = 0
        simpa only [L,wordMap_apply,w,mul_comm] using hv
      funext j
      exact Subtype.ext (congrArg (fun v : F => (v : K))
        (Fintype.linearIndependent_iff.mp (powers_independent tr _) p rel j))
    have inc : L.range ≤ B*V^k := by
      rintro _ ⟨v,rfl⟩
      rw [show L v = _ from wordMap_apply w B v]
      apply Submodule.sum_mem
      intro j _
      rw [mul_comm (w j)]
      apply Submodule.mul_mem_mul (v j).property
      exact pow_right_monotone (coord_one b one.2) (by omega : j.val ≤ k)
        (V.pow_mem_pow (coord_mem b 1) j.val)
    have le := Submodule.finrank_mono inc
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi_fintype] at le
    rw [baseHilbert,biHilbert,biMonomialSpanPowers]
    simpa [B,U,V,coordSpan] using le
  · let g := ∏ i : Fin 4, a i.succ^2
    let T := Submodule.span ℂ ({1,t} : Set K)
    let Z := U^(m+8*k)
    let M := T*U^8
    have gn : g ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (unit i.succ))
    have lin : (1:K) ∈ T := Submodule.subset_span (by simp)
    have factors (s : Finset (Fin 4)) : (∏ i ∈ s, a i.succ^2) ∈ U^(8:ℕ) := by
      have h := coordinateProductMemPower U s (fun i => a i.succ^2) (fun _ => 2)
        (fun i _ => U.pow_mem_pow (coord_mem a i.succ) 2)
      have card : s.card ≤ 4 := by simpa using s.card_le_univ
      apply pow_right_monotone (coord_one a one.1) _ h
      simp
      omega
    have cleared (i : Fin 5) : g*b i ∈ M := by
      cases i using Fin.cases with
      | zero => rw [one.2,mul_one]; simpa using Submodule.mul_mem_mul lin (factors univ)
      | succ i =>
        have eqn : g*b i.succ = (a i.succ^2*b i.succ)*(∏ j ∈ univ.erase i, a j.succ^2) := by
          dsimp only [g]
          rw [← mul_prod_erase univ (fun j : Fin 4 => a j.succ^2) (mem_univ i)]
          ac_rfl
        rw [eqn,pencil]
        exact Submodule.mul_mem_mul (T.add_mem lin (T.smul_mem _ (Submodule.subset_span (by simp)))) (factors _)
    let scale := LinearMap.mulLeft ℂ (g^k)
    let w (i : Fin (k+1)) := t^i.val
    have inc : (Submodule.span ℂ (biMonomialValues a b m k)).map scale ≤ (wordMap w Z).range := by
      rw [Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨I,J,hI,hJ,rfl⟩,rfl⟩
      have left := coordinateProductMemPower U univ (fun i => a i^I i) I (fun i _ => U.pow_mem_pow (coord_mem a i) _)
      have right := coordinateProductMemPower M univ (fun i => (g*b i)^J i) J (fun i _ => M.pow_mem_pow (cleared i) _)
      simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,hJ] at right
      rw [hI] at left
      have both := Submodule.mul_mem_mul right left
      dsimp only [M] at both
      rw [mul_pow,← pow_mul,mul_assoc,← pow_add,Nat.add_comm (8*k) m] at both
      apply span_words_range w Z
      apply mul_le_mul_left (pencil_powers t k) Z
      change g^k * (∏ i, a i^I i * b i^J i) ∈ T^k * Z
      rw [prod_mul_distrib]
      convert both using 1
      ring
    have : Module.Finite ℂ Z := Module.Finite.of_fg ((coord_fg a).pow _)
    have si : Function.Injective scale := mul_right_injective₀ (pow_ne_zero k gn)
    have dim := (Submodule.equivMapOfInjective scale si (Submodule.span ℂ (biMonomialValues a b m k))).finrank_eq
    have le := (Submodule.finrank_mono inc).trans (wordMap w Z).finrank_range_le
    rw [← dim,Module.finrank_pi_fintype] at le
    rw [baseHilbert]
    simpa [Z,U,biHilbert,coordSpan] using le

/-- Sampling a pencil over a base of dimension s on a positive integral
ray. The shift records the number of base factors needed to clear one
denominator, and rank counts the independent generic words. -/
theorem pencilHilbertRayBounds (H : ℕ → ℕ → ℕ) (h : ℕ → ℕ) (s e B rank shift : ℕ) (hB : 0 < B) (V : ℝ)
    (base : Tendsto (fun k : ℕ => (s.factorial:ℝ)*h k/(k:ℝ)^s) atTop (𝓝 (e:ℝ)))
    (ray : Tendsto (fun k : ℕ => ((s+1).factorial:ℝ)*H k (B*k)/(k:ℝ)^(s+1)) atTop (𝓝 V))
    (lower : ∀ k m, rank*(k-2)*h m ≤ H k m)
    (upper : ∀ k m, H k m ≤ rank*(k+1)*h (m+shift*k)) :
    rank*((s:ℝ)+1)*e*(B:ℝ)^s ≤ V ∧ V ≤ rank*((s:ℝ)+1)*e*((B:ℝ)+shift)^s := by
  have invLim : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have sample (A : ℕ) (ha : 0 < A) :
      Tendsto (fun k : ℕ => (s.factorial:ℝ)*h (A*k)/(k:ℝ)^s) atTop (𝓝 ((e:ℝ)*(A:ℝ)^s)) := by
    have ht : Tendsto (fun k : ℕ => A*k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k ha) tendsto_id
    apply ((base.comp ht).mul_const ((A:ℝ)^s)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    dsimp
    push_cast
    field_simp [mul_pow]
    ring
  have loLim : Tendsto (fun k : ℕ => (1-2*(k:ℝ)⁻¹) *
      ((s.factorial:ℝ)*h (B*k)/(k:ℝ)^s) * (rank*((s:ℝ)+1))) atTop
      (𝓝 (rank*((s:ℝ)+1)*e*(B:ℝ)^s)) := by
    convert (((tendsto_const_nhds.sub (invLim.const_mul 2)).mul (sample B hB)).mul_const
      (rank*((s:ℝ)+1))) using 2; ring
  have hiLim : Tendsto (fun k : ℕ => (1+(k:ℝ)⁻¹) *
      ((s.factorial:ℝ)*h ((B+shift)*k)/(k:ℝ)^s) * (rank*((s:ℝ)+1))) atTop
      (𝓝 (rank*((s:ℝ)+1)*e*((B:ℝ)+shift)^s)) := by
    convert (((tendsto_const_nhds.add invLim).mul (sample (B+shift) (by omega))).mul_const
      (rank*((s:ℝ)+1))) using 2; push_cast; ring
  constructor
  · apply le_of_tendsto_of_tendsto loLim ray
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    have pos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hle : rank*((k:ℝ)-2)*h (B*k) ≤ H k (B*k) := by
      simpa only [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (lower k (B*k))
    calc
      _ = ((s+1).factorial:ℝ)*(rank*((k:ℝ)-2)*h (B*k))/(k:ℝ)^(s+1) := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
        field_simp
      _ ≤ _ := by gcongr
  · apply le_of_tendsto_of_tendsto ray hiLim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have pos : 0 < (k:ℝ) := by positivity
    have hle : (H k (B*k):ℝ) ≤ rank*((k:ℝ)+1)*h ((B+shift)*k) := by
      exact_mod_cast (by simpa only [Nat.add_mul] using upper k (B*k))
    calc
      _ ≤ ((s+1).factorial:ℝ)*(rank*((k:ℝ)+1)*h ((B+shift)*k))/(k:ℝ)^(s+1) := by gcongr
      _ = _ := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
        field_simp

/-- On each ray (2,B), first take k to infinity with B fixed. The entire
cost of the common denominator is the shift from B to B+4 in the upper bound. -/
theorem cofactorHilbertRayBounds (H : ℕ → ℕ → ℕ) (h : ℕ → ℕ) (s e B : ℕ) (hB : 0 < B) (V : ℝ)
    (base : Tendsto (fun k : ℕ => (s.factorial:ℝ)*h k/(k:ℝ)^s) atTop (𝓝 (e:ℝ)))
    (ray : Tendsto (fun k : ℕ => ((s+1).factorial:ℝ)*H (2*k) (B*k)/(k:ℝ)^(s+1)) atTop (𝓝 V))
    (lower : ∀ k m, 16*(k-2)*h m ≤ H (2*k) m)
    (upper : ∀ k m, H (2*k) m ≤ 16*(k+1)*h (m+4*k)) :
    16*((s:ℝ)+1)*e*(B:ℝ)^s ≤ V ∧ V ≤ 16*((s:ℝ)+1)*e*((B:ℝ)+4)^s :=
  pencilHilbertRayBounds (fun k m => H (2*k) m) h s e B 16 4 hB V base ray lower upper

/-- As the positive integral slope B grows, the lower and upper
polynomials have identical coefficients of B^s. -/
theorem cofactorMixedCoefficients (s e : ℕ) (d : ℕ → ℕ)
    (bounds : ∀ B : ℕ, 0 < B →
      let V := ∑ i ∈ range (s+1+1), ((s+1).choose i:ℝ)*d i*2^(s+1-i)*(B:ℝ)^i
      16*((s:ℝ)+1)*e*(B:ℝ)^s ≤ V ∧ V ≤ 16*((s:ℝ)+1)*e*((B:ℝ)+4)^s) :
    d (s+1) = 0 ∧ d s = 8*e := by
  let c : ℚ := 16*((s:ℚ)+1)*e
  let a (i : ℕ) : ℚ := ((s+1).choose i:ℚ)*d i*2^(s+1-i)
  let L : ℚ[X] := C c * X^s
  let U : ℚ[X] := C c * (X+C 4)^s
  let P : ℚ[X] := ∑ i ∈ range (s+1+1), C (a i)*X^i
  have shift : ((X+C (4:ℚ))^s).coeff s = 1 := by
    have mon := (monic_X_add_C (4:ℚ)).pow s
    have degree : ((X+C (4:ℚ))^s).natDegree = s := by simp
    have h := ((X+C (4:ℚ))^s).coeff_natDegree.trans mon
    rwa [degree] at h
  have lo : L.coeff s = c := by simp [L]
  have hi : U.coeff s = c := by simp [U,coeff_C_mul,shift]
  obtain ⟨pd,eqn⟩ := hilbertPolynomialSqueeze L P U s (by dsimp [L]; compute_degree)
    (by dsimp [U]; compute_degree) (lo.trans hi.symm) (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
      obtain ⟨hl,hu⟩ := bounds B hB
      simp only [P,L,U,eval_finsetSum,eval_C,eval_mul,eval_pow,eval_X,eval_add,a,c]
      exact ⟨by positivity,by exact_mod_cast hl,by exact_mod_cast hu⟩)
  have pc (i : ℕ) (hi : i < s+1+1) : P.coeff i = a i := by simp [P,hi]
  have top := coeff_eq_zero_of_natDegree_lt (pd.trans_lt (Nat.lt_succ_self s))
  rw [pc _ (by omega)] at top
  have zero : d (s+1) = 0 := by simpa [a] using top
  refine ⟨zero,?_⟩
  rw [pc _ (by omega),lo] at eqn
  have fact : (s+1).choose s = s+1 := Nat.choose_succ_self_right s
  simp only [a,c,fact,Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_one,pow_one] at eqn
  have z : (d s:ℚ) = 8*e := by
    apply (mul_left_cancel₀ (show (2*((s:ℚ)+1)) ≠ 0 by positivity))
    linarith
  exact_mod_cast z

end
end SquareFreeQuintic
