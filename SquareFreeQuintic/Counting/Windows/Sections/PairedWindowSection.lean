/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.WindowFieldBasis
public import SquareFreeQuintic.Counting.Windows.Sections.WindowSectionCut

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- Taking any tuple of rows retains the same specialized equation, cell,
time scaling and coefficient-field embedding. Repeated rows are allowed. -/
theorem windowRelationSampleReindex {K : Type} [Field K] [NumberField K] {T : IntegralEmbeddingChart K 5}
    {σ : gridCoefficientField K →+* ℂ} {θ : 𝓞 K} {r N ℓ : ℕ} {I : Fin (r+1) ↪ Fin 5}
    {w : Option (Fin r) → ℝ} {D : ℝ} (G : WindowRelationChart T σ θ I w D)
    {l b : Fin 5} {X ξ : ℝ} {α β : Fin N → 𝓞 K} (sample : windowRelationSample G l b X ξ α β)
    (pick : Fin ℓ → Fin N) : windowRelationSample G l b X ξ (α ∘ pick) (β ∘ pick) := by
  obtain ⟨p,hp,scale,nz,pts,v,left,right,time,box,zeros⟩ := sample
  exact ⟨p,hp,scale,nz,pts ∘ pick,v ∘ pick,fun i => left (pick i),fun i => right (pick i),
    fun i => time (pick i),fun i => box (pick i),fun i => zeros (pick i)⟩

/-- Paired-image form. At all sufficiently large common degrees, and then
all sufficiently large scales, the strict threshold cuts the original
branch through the entire finite sample. The compact relation families
carry the window's contact hypothesis at each embedding. The Segre
degree bound and the chart families are fixed before the moving branch. -/
theorem pairedWindowSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b k : ℕ) (hk : 0 < k)
    (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b) (hi lo ξ w D ρ H J : ℝ) (hξ : ξ < 1)
    (hw : 0 < w) (hD : 0 < D) (hH : 0 < H) (hJ : 0 < J) (left right : Fin 5)
    (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) (j : Fin (r+1)) (diff : 0 ≠ j)
    (σ₀ : gridCoefficientField K →+* ℂ) :
    let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
    ∀ (charts : ∀ σ : gridCoefficientField K →+* ℂ, WindowRelationChart T σ θ I weights D),
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = σ₀ (gridFieldEmbeddings T i (θ:K))) →
      Algebra.trdeg ℂ F = r → Algebra.trdeg ℂ (blockField Z.a) = r → k ≤ Module.finrank (pairedField Z I) F →
      ∀ (d : ℕ → ℕ), MixedDegrees Z r d → mixedVolume r d 1 1 ≤ bound →
      ∀ (l s : ℕ), 0 < l+s → ∀ (P : BiPoly (r+1)), sectionEquation Z I P l s →
      let V := pairedVolume r l s
      let t := (b:ℝ)/a
      jointThreshold r (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w D/(k:ℝ)^(1/(r:ℝ)) < ρ →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime), X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := 8-r) p base pts) →
      ∀ (c g : Fin N → ℤ) (α β : Fin N → 𝓞 K),
      (∀ i z, c i*(pts i).1.val z = T.coord (α i) (Equiv.swap 0 left z)) →
      (∀ i z, g i*(pts i).2.val z = T.coord (β i) (Equiv.swap 0 right z)) →
      (∀ i, ∀ τ : K →ₐ[ℚ] ℂ, 0 < ‖τ (α i:K)‖ ∧ 0 < ‖τ (β i:K)‖ ∧
        ‖τ (α i:K)‖ ≤ H*X^(hi/5) ∧ ‖τ (β i:K)‖ ≤ J*X^((5-2*lo)/5)) →
      (∀ σ, windowRelationSample (charts σ) left right X ξ α β) →
      ∃ Q : BiPoly 5, bidegree Q (m*a+(k-1)) (m*b+(k-1)) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (gridConjugateRatio T σ₀ (α i)) (gridConjugateRatio T σ₀ (β i))) Q = 0 := by
  classical
  intro weights charts
  have wp (i) : 0 < weights i := by cases i <;> simp [weights,hw,sub_pos.mpr hξ]
  have rp : 0 < r := by omega
  filter_upwards [uniformWindowFieldBasis.{u} r bound a b k hk hr ha hb hi lo ξ w D ρ hξ hw hD] with m basis
  obtain ⟨δ,dp,all⟩ := basis
  let A := m*a
  let B := m*b
  let cap := (filteredSectionMenu (r+1) A B).card
  have cut (i : Fin (cap+1)) := pairedWindowRelationCut (A := A) (B := B) (ℓ := k*i.val) (d := 8-r) rp T θ model
    left right I axis j diff D hD weights wp k hk charts H J δ hH hJ dp
  filter_upwards [eventually_all.mpr cut] with X atX F _ _ Z roots dim leftDim degree d mixed size l s pos P rel V t strict
    S prime prod N base pts same regular c g α β repA repB heights samples
  let L := biHilbert (Z.a ∘ I) (Z.b ∘ I) A B
  obtain ⟨e,label,u,v,menu,ind,margin⟩ := all F Z I dim leftDim degree d mixed size l s pos P rel j diff strict
  obtain ⟨menuSet,sub,_,_,card,_⟩ := branchFilteredSectionBasis Z I 0 j diff A B
  have bounded : L ≤ cap := (show L = menuSet.card from card.symm).le.trans (card_le_card sub)
  have baseHilbert : biHilbert (Z.a ∘ I) (Z.b ∘ I) 0 0 = 1 := by
    rw [biHilbert,biMonomialSpanPowers,pow_zero,pow_zero,one_mul,Submodule.one_eq_span,finrank_span_singleton one_ne_zero]
  have nonempty : 0 < L := (show 0 < biHilbert (Z.a ∘ I) (Z.b ∘ I) 0 0 by rw [baseHilbert]; decide).trans_le
    (biHilbertMonoOfAxis (Z.a ∘ I) (Z.b ∘ I) 0 (Z.unitCoords (I 0)).1 (Z.unitCoords (I 0)).2
      (Nat.zero_le A) (Nat.zero_le B))
  let τ := RingHom.equivRatAlgHom K ℂ (T.σ 0)
  have ne (a' : 𝓞 K) (pos : 0 < ‖τ (a':K)‖) : a' ≠ 0 := by rintro rfl; simp at pos
  apply integralWindowSectionCut T θ model σ₀ Z roots (Nat.mul_pos hk nonempty) left right I 0 j diff e menu
    (u ∘ label) (v ∘ label) pts c g α β (fun i => ne _ (heights i τ).1) (fun i => ne _ (heights i τ).2.1) repA repB ind
  intro pick
  apply atX ⟨L,Nat.lt_succ_of_le bounded⟩ S prime lo hi ξ ρ prod e menu margin base (pts ∘ pick)
    (fun i => same (pick i)) ?_ u v label (c ∘ pick) (g ∘ pick) (α ∘ pick) (β ∘ pick)
    (fun i => repA (pick i)) (fun i => repB (pick i)) (fun i => heights (pick i))
    (fun σ => windowRelationSampleReindex (charts σ) (samples σ) pick)
  intro p hp
  let : Fact p.Prime := ⟨prime p hp⟩
  obtain ⟨vars,ax,bx,G,na,nb,z,jac,rows⟩ := regular p hp
  exact ⟨vars,ax,bx,G,na,nb,z,jac,fun i => rows (pick i)⟩

end
end SquareFreeQuintic
