/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.FilteredWindowCut

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial
noncomputable section
universe u

private theorem finitePositiveGap {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, 0 < g i → δ ≤ g i := by
  classical
  let S := univ.filter (fun i => 0 < g i)
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,least⟩ := S.exists_min_image g h
    exact ⟨g i,(mem_filter.mp hi).2,fun j hp => least _ (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩
  · exact ⟨1,one_pos,fun i hp => False.elim (h ⟨i,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)⟩

/-- With the slopes, window and source degree cap fixed, the strict
field-degree threshold produces a single positive gap at each sufficiently
large bidegree, before the choice of branch. Its independent columns are
indexed exactly as the finite minors in the real and local estimates. -/
theorem uniformWindowFieldBasis (r bound a b k : ℕ) (hk : 0 < k) (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    let t := (b:ℝ)/a
    let co := 5-2*lo
    let height := (hi+t*co)/5
    let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
    ∀ᶠ m : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F) (I : Fin (r+1) ↪ Fin 5),
      Algebra.trdeg ℂ F = r → Algebra.trdeg ℂ (blockField Z.a) = r →
      k ≤ Module.finrank (pairedField Z I) F → ∀ (d : ℕ → ℕ), MixedDegrees Z r d → mixedVolume r d 1 1 ≤ bound →
      ∀ (l s : ℕ), 0 < l+s → ∀ (P : BiPoly (r+1)), sectionEquation Z I P l s → ∀ (j : Fin (r+1)), 0 ≠ j →
      let V := pairedVolume r l s
      let A := m*a
      let B := m*b
      let ℓ := k*biHilbert (Z.a ∘ I) (Z.b ∘ I) A B
      let L := pairedBoundarySection (Z.θ ∘ I) 0 j
      jointThreshold r (V 1 t) height ξ (filtrationMean V t) w Dξ/(k:ℝ)^(1/(r:ℝ)) < ρ →
      ∃ (e : Fin ℓ → FilteredSectionIndex (r+1) A B) (label : Fin ℓ → Fin k) (u v : Fin k → Fin (k-1) → Fin 5),
        (∀ i, e i ∈ filteredSectionMenu (r+1) A B) ∧
        LinearIndependent ℂ (fun i => aeval (Sum.elim (Z.a ∘ I) (Z.b ∘ I)) (L^(e i).1.val*filteredSectionMonomial (e i))*
          ((∏ z, Z.a (u (label i) z))*(∏ z, Z.b (v (label i) z)))) ∧
        (ℓ:ℝ)*(((A+(k-1):ℕ):ℝ)*(hi/5)+((B+(k-1):ℕ):ℝ)*(co/5)) -
          pairedWindowSaving k ℓ (∑ i, (e i).1.val) ξ Dξ weights + δ ≤ ρ*monomialWeight r ℓ := by
  classical
  intro t co height weights
  let n := k-1
  let extra := (n:ℝ)*((hi+co)/5)
  filter_upwards [uniformPairedFieldSectionMargin.{u} r bound a b k hk extra hr ha hb height ξ w Dξ ρ hξ hw hD,
    eventually_gt_atTop (0:ℕ)] with m margin hm
  let A := m*a
  let B := m*b
  let raw := (((A+n:ℕ):ℝ)*(hi/5)+((B+n:ℕ):ℝ)*(co/5))
  let diff (T : Finset (FilteredSectionIndex (r+1) A B)) :=
    ρ*monomialWeight r (k*T.card)-(((k*T.card:ℕ):ℝ)*raw -
      pairedWindowSaving k (k*T.card) (k*∑ i ∈ T, i.1.val) ξ Dξ weights)
  obtain ⟨δ,dp,gap⟩ := finitePositiveGap diff
  refine ⟨δ,dp,?_⟩
  intro F _ _ Z I dim left extdeg d mixed cap l s pos P eqn j hj V _ _ ℓ L strict
  obtain ⟨T,sub,_,card,⟨u,v,ind⟩,budget⟩ := margin F Z I dim left extdeg d mixed cap l s pos P eqn 0 j hj strict
  have ratio : (B:ℝ)/A = t := by
    dsimp [A,B,t]
    push_cast
    field_simp [(Nat.cast_pos.mpr hm : 0 < (m:ℝ)).ne']
  have hraw : raw = (A:ℝ)*height+extra := by
    rw [show raw = _ from windowBidegreeHeight A B n (Nat.mul_pos hm ha) hi co,ratio]
  have good : 0 < diff T := by
    dsimp only [diff]
    rw [sub_pos,Nat.cast_mul,hraw,pairedWindowSavingBlocks k T.card _ hk ξ Dξ w hw hξ hD,Nat.cast_sum]
    linarith only [show (k:ℝ)*((T.card:ℝ)*A*height-ξ*(∑ i ∈ T, (i.1.val:ℝ))+(T.card:ℝ)*extra-
      (((Dξ/((r.factorial:ℝ)*w^r*(1-ξ)))⁻¹)^(1/(r:ℝ))*(T.card:ℝ)^(1/(r:ℝ)+1)/(1/(r:ℝ)+1)-
        (T.card:ℝ)*((r:ℝ)*w+(1-ξ)+2))) < _ from budget]
  have eqL : ℓ = k*T.card := congrArg (k*·) card.symm
  have size : Fintype.card (↥T × Fin k) = ℓ := by simp [eqL,Nat.mul_comm]
  let index := (Fintype.equivFinOfCardEq size).symm
  let e (i : Fin ℓ) := (index i).1.val
  have orders : ∑ i, (e i).1.val = k*∑ i ∈ T, i.1.val := by
    rw [show (∑ i, (e i).1.val) = ∑ p : ↥T × Fin k, p.1.val.1.val from Fintype.sum_equiv index _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    congr 1
    exact T.sum_coe_sort (fun x => x.1.val)
  have ge := gap T good
  refine ⟨e,fun i => (index i).2,u,v,fun i => sub (index i).1.property,ind.comp index index.injective,?_⟩
  rw [orders]
  rw [eqL]
  change ((k*T.card:ℕ):ℝ)*raw-_+δ ≤ _
  exact (le_sub_iff_add_le'.mp ge)

end
end SquareFreeQuintic
