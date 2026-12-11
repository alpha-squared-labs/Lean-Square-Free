/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic

/-! Simultaneous compactness and preservation of dimension for the bounded equation spaces. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Metric
open scoped Topology
noncomputable section

private theorem evalLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : ℕ → E →L[ℂ] E} {Q : E →L[ℂ] E} {u : ℕ → E} {x : E}
    (lim : Tendsto P atTop (𝓝 Q)) (vec : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => P n (u n)) atTop (𝓝 (Q x)) :=
  isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (lim.prodMk_nhds vec)

private theorem rankLeOfClose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (P Q : E →L[ℂ] E) (U V : Submodule ℂ E)
    (fixed : ∀ x∈U,P x=x) (into : ∀ x,Q x∈V) (near : ‖P-Q‖<1) :
    Module.finrank ℂ U≤Module.finrank ℂ V := by
  let f := (Q.toLinearMap.domRestrict U).codRestrict V (fun x => into x)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro x hx
  have zero : Q x=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  have bound := (P-Q).le_opNorm x.val
  rw [sub_apply,fixed _ x.property,zero,sub_zero] at bound
  by_contra missing
  have pos : 0<‖x.val‖ := norm_pos_iff.mpr (fun eqn => missing (show x=0 from Subtype.ext eqn))
  exact (not_lt_of_ge bound) (by nlinarith [mul_lt_mul_of_pos_right near pos])

/-- For a countable system of finite-dimensional complex Hilbert spaces there is
one subsequence for all the moving subspaces. A vector lies in its limiting
subspace precisely when it is the limit of vectors on this subsequence, and
the dimension stabilizes separately at every index. -/
theorem fibreCentreSubspaceSubsequence (E : ℕ → Type*) [∀ d,NormedAddCommGroup (E d)]
    [∀ d,InnerProductSpace ℂ (E d)] [∀ d,FiniteDimensional ℂ (E d)]
    (U : ℕ → (d : ℕ) → Submodule ℂ (E d)) :
    ∃ (k : ℕ → ℕ) (V : (d : ℕ) → Submodule ℂ (E d)),StrictMono k ∧ ∀ d,
      (∀ x : E d,x∈V d ↔ ∃ u : ℕ → E d,(∀ n,u n∈U (k n) d) ∧ Tendsto u atTop (𝓝 x)) ∧
      ∀ᶠ n in atTop,Module.finrank ℂ (U (k n) d)=Module.finrank ℂ (V d) := by
  let P (n d : ℕ) := (U n d).starProjection
  let _ (d : ℕ) : ProperSpace (E d →L[ℂ] E d) := FiniteDimensional.proper ℂ _
  have compact := isCompact_pi_infinite (fun d : ℕ => isCompact_closedBall (0 : E d →L[ℂ] E d) 1)
  obtain ⟨Q,_,k,incr,lim⟩ := compact.tendsto_subseq (x := P) (fun n d =>
    mem_closedBall_zero_iff.mpr (U n d).starProjection_norm_le)
  have limits (d : ℕ) : Tendsto (fun n => P (k n) d) atTop (𝓝 (Q d)) := (tendsto_pi_nhds.mp lim) d
  let V (d : ℕ) := LinearMap.range (Q d).toLinearMap
  have fixed (d : ℕ) (x : E d) (hx : x∈V d) : Q d x=x := by
    obtain ⟨y,rfl⟩ := hx
    have ly := evalLimit (limits d) (tendsto_const_nhds (x := y))
    have ll := evalLimit (limits d) ly
    apply tendsto_nhds_unique ll
    exact ly.congr (fun n => ((U (k n) d).starProjection_eq_self_iff.mpr ((U (k n) d).starProjection_apply_mem y)).symm)
  refine ⟨k,V,incr,fun d => ⟨?_,?_⟩⟩
  · intro x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨fun n => P (k n) d y,fun n => (U (k n) d).starProjection_apply_mem y,
        evalLimit (limits d) tendsto_const_nhds⟩
    · rintro ⟨u,mem,vec⟩
      have h := evalLimit (limits d) vec
      have eqn : Q d x=x := tendsto_nhds_unique h (vec.congr fun n =>
        ((U (k n) d).starProjection_eq_self_iff.mpr (mem n)).symm)
      exact ⟨x,eqn⟩
  · filter_upwards [(limits d).eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))] with n hn
    have near : ‖P (k n) d-Q d‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hn
    apply le_antisymm
    · exact rankLeOfClose _ _ _ _ (fun _ hx => (U (k n) d).starProjection_eq_self_iff.mpr hx)
        (fun x => ⟨x,rfl⟩) near
    · exact rankLeOfClose _ _ _ _ (fixed d) (U (k n) d).starProjection_apply_mem (by rwa [norm_sub_rev])

end
end SquareFreeQuintic
