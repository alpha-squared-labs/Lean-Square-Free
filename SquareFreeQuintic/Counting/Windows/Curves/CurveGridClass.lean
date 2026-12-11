/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveShortCell
public import SquareFreeQuintic.Counting.Grids.ReducedIntegralGrid

/-! Good classes in the actual labelled grid layers. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Ordered pairs in an actual grid label and a single biprojective class,
using the pivot-first integer representatives before the short basis changes. -/
def curveGridClassPairs {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L)
    (μ m : ℕ) (A C X P : ℝ) (mesh : ℕ) (l r : Fin 5) (c d : Fin 4 → ℤ)
    (S : Finset ℕ) (base : PrimitiveGridBlock × PrimitiveGridBlock) : Set (ℕ×ℕ) :=
  curvePairsInCell D σ θ μ m A C X P fun n α β =>
    integralGridLabel T mesh (n,α,β)=((l,r),c,d) ∧
    ∃ pt : PrimitiveGridBlock × PrimitiveGridBlock,pairedResidueClass S base pt ∧
      (∃ g : ℤ,g≠0 ∧ ∀ k,integralGridVector T α k=g*pt.1.val k) ∧
      (∃ h : ℤ,h≠0 ∧ ∀ k,integralGridVector T β k=h*pt.2.val k)

/-- The box heights are supplied by the original embeddings and the actual
two grid cells. The single forbidden integer precedes the mesh, the layer,
the residue class and the prime set throughout the whole branch. -/
theorem curveGridClassBound {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f : IntPoly) (degree : 3≤f.natDegree) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x) (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (A C ε δ : ℝ) (hA : 0≤A) (hC : 0<C) (pos : 0<ε) (slack : 0<δ) :
    ∃ (B : ℝ) (N : ℕ),0 < B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (deg : ℕ → ℕ),
      D.f=f → MixedDegrees D 1 deg → deg 0=1 → 0<deg 1 → deg 1≤M →
      ∃ bad : ℤ,bad≠0 ∧ |(bad:ℝ)|≤X^N ∧
      ∀ (mesh : ℕ) (l r : Fin 5) (c d : Fin 4 → ℤ) (ω τ a t : ℝ),0 < mesh → 0≤ω → 0<τ →
      P^(1/5:ℝ)≤X^(a/5) → X*P^(-2/5:ℝ)≤X^(t/5) →
      let j := (gridLayerIndex mesh X ω τ c d:ℝ)*τ
      let U := (a-ω)/5+j+τ
      let V := (t-ω)/5+j+τ
      0≤U → U≤1 → 0≤V → ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) → let q := ∏ p∈S,p
      IsCoprime (q:ℤ) bad → X^(min U (V/(deg 1))+δ)≤(q:ℝ) →
      ∀ base,((curveGridClassPairs T D σ θ μ m A C X P mesh l r c d S base).ncard:ℝ)≤B*X^ε := by
  obtain ⟨basis,H,hH,box⟩ := reducedIntegralPairedHeights T C hC
  obtain ⟨B,N,pB,all⟩ := curveShortCellBound T f degree θ model σ ord μ m M hμ hm A C H ε δ hA hC.le hH.le pos slack
  refine ⟨B,N,pB,?_⟩
  filter_upwards [all,eventually_gt_atTop (1:ℝ)] with X all one P lo hi K _ _ D deg df mixed lin hb cap
  obtain ⟨bad,nz,bound,small⟩ := all P lo hi D deg df mixed lin hb cap
  refine ⟨bad,nz,bound,?_⟩
  intro mesh l r c d ω τ a t pm pw pτ pA pB j U V hu upper hv S prime q good product base
  let G := curveGridClassPairs T D σ θ μ m A C X P mesh l r c d S base
  let W := curveShortCellPairs T D σ θ μ m A C X P S base (Equiv.swap 0 l) (Equiv.swap 0 r)
    (basis mesh c) (basis mesh d) (H*X^U) (H*X^V)
  have sub : G⊆W := by
    rintro w ⟨wl,wh,wp,pl,ph,α,β,inc,norm,ht,pt,label,rep,same,aorig,borig⟩
    have axes : (integralGridAxis T α,integralGridAxis T β)=(l,r) := congrArg Prod.fst label
    have ea : integralGridAxis T α=l := congrArg Prod.fst axes
    have eb : integralGridAxis T β=r := congrArg Prod.snd axes
    have shiftA : integralGridVector T α=T.coord α ∘ Equiv.swap 0 l := by funext i; simp only [integralGridVector,ea,Function.comp_apply]
    have shiftB : integralGridVector T β=T.coord β ∘ Equiv.swap 0 r := by funext i; simp only [integralGridVector,eb,Function.comp_apply]
    have xp := zero_lt_one.trans one
    have pp := xp.trans_le lo
    have alive (v : 𝓞 L) (h : 0<‖σ 0 (v:L)‖) : v≠0 := by
      intro zero
      simp [zero] at h
    have na : α≠0 := alive _ (lt_of_lt_of_le (by positivity) (ht 0).1.1)
    have nb : β≠0 := alive _ (lt_of_lt_of_le (by positivity) (ht 0).2.1)
    have heights := (box mesh X ω τ a t w.1 α β pm one pw pτ na nb
      (fun i => ord i α ▸ ((ht i).1.2.trans (mul_le_mul_of_nonneg_left pA hC.le)))
      (fun i => ord i β ▸ ((ht i).2.2.trans (mul_le_mul_of_nonneg_left pB hC.le)))).2.2
    rw [label] at heights
    rw [shiftA] at aorig heights
    rw [shiftB] at borig heights
    exact ⟨wl,wh,wp,pl,ph,α,β,inc,norm,ht,pt,rep,same,aorig,borig,fun k => (heights k).1,fun k => (heights k).2⟩
  have finite : W.Finite := (curvePairsFinite D σ θ μ m A C X P).subset (by
    rintro w ⟨wl,wh,wp,pl,ph,α,β,inc,norm,ht,pt,_⟩
    exact ⟨wl,wh,wp,pl,ph,α,β,inc,norm,ht,pt⟩)
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard sub finite)).trans (small S prime good U V hu upper hv product base _ _ _ _)

end
end SquareFreeQuintic
