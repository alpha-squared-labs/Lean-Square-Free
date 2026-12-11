/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fivefolds.AmbientWindowBudget
public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection
public import SquareFreeQuintic.Counting.Windows.Sections.WindowSectionCut

/-! The five-dimensional cut on the original integral sample. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- A five-dimensional cut with the bidegrees and scale fixed before
the parent function field and the rows are chosen. -/
def ambientWindowDegreeCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (a b m : ℕ) (hi lo w ρ H J balance X : ℝ) (left right : Fin 5) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i, D.θ i = T.σ i (θ:K)) →
    Algebra.trdeg ℂ F = 5 → pairedClassSampleSection T θ D 5 a b m hi lo w ρ H J balance X left right

/-- A strict ambient threshold applies to every cumulative good class.
The same original minors receive the filtered analytic bound and the
prime-power divisibility. -/
theorem ambientWindowCutAt {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w ρ H J balance : ℝ) (nonneg : 0 ≤ ξ) (small : ξ < 1) (wp : 0 < w)
    (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) (left right : Fin 5)
    (strict : let t := (b:ℝ)/a
      ambientThreshold t ((hi+t*(5-2*lo))/5) ξ w < ρ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ambientWindowDegreeCut.{u} T θ a b m hi lo w ρ H J balance X left right := by
  classical
  let t := (b:ℝ)/a
  let h := (hi+t*(5-2*lo))/5
  let rootSize := ∑ i, ‖T.σ i (θ:K)‖
  have rootBound (σ : gridCoefficientField K →+* ℂ) : ‖σ (gridFieldEmbeddings T 0 (θ:K))‖ ≤ rootSize := by
    obtain ⟨π,emb⟩ := gridFieldPermutation T σ
    rw [emb]
    exact single_le_sum (f := fun i => ‖T.σ i (θ:K)‖) (fun i _ => norm_nonneg _) (mem_univ (π 0))
  filter_upwards [ambientWindowFiniteBudget a b ha hb h ξ w ρ small wp strict] with m budget
  let A := m*a
  let B := m*b
  let L := ambientWindowHilbertCount A B
  let order := ∑ k ∈ Icc 1 (min (A/2) B), ambientWindowHilbertCount (A-2*k) (B-k)
  let saving := ambientWindowSaving L order ξ w
  let δ := ρ*monomialWeight 5 L-((L:ℝ)*A*h-saving)
  have margin : (L:ℝ)*A*h-saving < ρ*monomialWeight 5 L := budget.2
  have dp : 0 < δ := sub_pos.mpr margin
  have height : ((A:ℕ):ℝ)*(hi/5)+(B:ℝ)*((5-2*lo)/5) = A*h := by
    dsimp only [A,B,h,t]
    have ap : (a:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  obtain ⟨C,cp,analytic⟩ := conjugateAmbientGridBound (a := A) (b := B) (ℓ := L) T θ model
    left right balance ξ w bp nonneg small wp
  filter_upwards [quinticWindowMinorVanishes (h := 5) (A := A) (B := B) (n := 0) (ℓ := L) (d := 3)
    (r := 5) T θ model (by decide) H J C δ hp jp cp dp,eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2*rootSize)] with
    X vanish hX large F _ _ D roots dim S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax₀ bx₀
    n α β inputs axes cells _ heights c g repA repB
  let I := Function.Embedding.refl (Fin 5)
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  have dr (i : Fin 5) : D.θ i = ref (gridFieldEmbeddings T i (θ:K)) := roots i
  obtain ⟨E,sub,ind,_,card,_,_,orders⟩ := branchFilteredSectionBasis D I 0 1 (by decide) A B
  have count (a b : ℕ) : biHilbert (D.a ∘ I) (D.b ∘ I) a b = ambientWindowHilbertCount a b :=
    (ambientWindowHilbertCount_branch D dim a b).symm
  let idx : Fin L ≃ E := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe,card,count,L])).symm
  let e (i : Fin L) := (idx i).val
  have menu (i : Fin L) : e i ∈ filteredSectionMenu 5 A B := sub (idx i).property
  have eo : (∑ i,(e i).1.val : ℕ) = order := by
    rw [(Fintype.sum_equiv idx _ _ (fun _ => rfl)).trans (E.sum_coe_sort (fun v => v.1.val)),
      orders]
    simp only [count,order]
  let τ := RingHom.equivRatAlgHom K ℂ (T.σ 0)
  have nz (a : 𝓞 K) (pos : 0 < ‖τ (a:K)‖) : a ≠ 0 := by rintro rfl; simp at pos
  have lin := ind.comp idx idx.injective
  let emptyColumn : Fin L → Fin 0 → Fin 5 := fun _ => Fin.elim0
  have result := integralWindowSectionCut T θ model ref D dr budget.1 left right I 0 1 (by decide)
    e menu emptyColumn emptyColumn pts c g α β (fun i => nz _ (heights i τ).1) (fun i => nz _ (heights i τ).2.1)
    repA repB (by simpa only [Fintype.prod_empty,one_mul,mul_one,Function.comp_def,e] using lin) (by
      intro pick
      have cutMargin : (L:ℝ)*(((A+0:ℕ):ℝ)*(hi/5)+((B+0:ℕ):ℝ)*((5-2*lo)/5))-saving+δ ≤
          ρ*monomialWeight 5 L := by
        rw [Nat.add_zero,Nat.add_zero,height]
        dsimp only [δ]
        linarith
      have regularPick (p : ℕ) (pS : p ∈ S) : letI : Fact p.Prime := ⟨prime p pS⟩
          goodGridResidue (r := 5) (k := 3) p base (pts ∘ pick) := by
        let : Fact p.Prime := ⟨prime p pS⟩
        obtain ⟨vars,ax,bx,G,na,nb,z,jac,rows⟩ := regular p pS
        exact ⟨vars,ax,bx,G,na,nb,z,jac,fun i => rows (pick i)⟩
      refine vanish S prime lo hi saving ρ prod cutMargin base (pts ∘ pick) (fun i => same (pick i)) regularPick
        left right I 0 1 (by decide) e menu emptyColumn emptyColumn (c ∘ pick) (g ∘ pick) (α ∘ pick) (β ∘ pick)
        (fun i => repA (pick i)) (fun i => repB (pick i)) (fun i => heights (pick i)) ?_
      intro σ
      have big : 2*‖σ (gridFieldEmbeddings T 0 (θ:K))‖ < X := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (rootBound σ) (by norm_num)) large
      have estimate := analytic X M hX mesh μ n₀ α₀ β₀ (n ∘ pick) (α ∘ pick) (β ∘ pick)
        hx₀ bal₀ ax₀ bx₀ (fun i => inputs (pick i)) (fun i => axes (pick i)) (fun i => cells (pick i)) e menu σ big
      rwa [eo] at estimate)
  simpa only [Nat.add_zero,A,B] using result

end
end SquareFreeQuintic
