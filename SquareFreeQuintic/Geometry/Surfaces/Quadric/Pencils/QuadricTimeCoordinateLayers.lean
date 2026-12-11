/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeGeneric
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceSectionLocalLayers
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import Mathlib.Tactic

/-! Local orders on a coordinate cut paid by the fixed part of the time pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem linearHilbertLeftBound {I : Ideal (BiPoly 5)} {a b : ℕ}
    (linear : coneLinearHilbert I a b) (k c : ℕ)
    (columns : ∀ n t : ℕ, (c:ℝ)*(n+1) ≤ conePieceDimension I (((n+k : ℕ):ℤ),t)) : c ≤ a := by
  obtain ⟨M,C,hilbert⟩ := linear
  by_contra! small
  have gap : 0 < (c:ℝ)-a := sub_pos.mpr (by exact_mod_cast small)
  let t := M.natAbs+1
  have atT : M < (t:ℤ) := by dsimp [t]; omega
  let E := (a:ℝ)*k+b*t+C-c
  obtain ⟨N,large⟩ := exists_nat_gt (E/((c:ℝ)-a))
  let n := t+N
  have atN : M < ((n+k:ℕ):ℤ) := by dsimp [n]; omega
  have compare := columns n t
  rw [hilbert ((n+k:ℕ):ℤ) (t:ℤ) atN atT] at compare
  push_cast at compare
  have spread : E < (n:ℝ)*((c:ℝ)-a) :=
    ((div_lt_iff₀ gap).mp large).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show N ≤ n by dsimp [n]; omega)) gap.le)
  dsimp [E] at spread
  linarith only [compare,spread]

set_option maxHeartbeats 1500000 in
/-- The fixed contribution in a single coordinate cut pays for the
independent local layers of the actual paired time section in that cut. -/
theorem quadricTimeCoordinateLayerBound {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) (i : Fin 5)
    {ι : Type} [Fintype ι] (R : ι → Type) [∀ p, CommRing (R p)] [∀ p, IsDomain (R p)]
    [∀ p, IsLocalRing (R p)] [∀ p, Algebra ℂ (R p)] (ev : ∀ p, BiPoly 5 →ₐ[ℂ] R p)
    (leftPivot rightPivot param : ι → Fin 5)
    (leftOne : ∀ p, ev p (X (.inl (leftPivot p))) = 1)
    (rightOne : ∀ p, ev p (X (.inr (rightPivot p))) = 1)
    (m s : ℕ) (S : ι → BiPoly 5) (hom : ∀ p, S p ∈ coneDegreeSpace 5 (s,0))
    (unit : ∀ p, IsUnit (ev p (S p))) :
    let x : BiPoly 5 := X (.inl i)
    let u (p : ι) := ev p x
    let M (p : ι) := Ideal.span {u p^m}
    (∀ p, u p ≠ 0) → (∀ p, u p ∈ maximalIdeal (R p)) →
    (∀ p, Transcendental ℂ (residue (R p) (ev p (X (.inl (param p)))))) →
    (∀ p, branchTimeSectionIdeal D z ≤ (M p).comap (ev p).toRingHom) →
    (∀ p q, p ≠ q → ev p (S q) ∈ M p) →
    Fintype.card ι*m ≤ branchTimeCoordinateLeft D z i := by
  classical
  intro x u M nonzero small trans kills apart
  let f := branchTimeSection D.θ z
  let J := branchTimeSectionIdeal D z
  have Jhom : J.IsHomogeneous (coneDegreeSpace 5) :=
    (coneScaleKernelHomogeneous D.a D.b).sup (Ideal.homogeneous_span _ _
      (by rintro _ ⟨rfl⟩; exact ⟨_,branchTimeSectionHomogeneous D.θ z⟩))
  have deg : x ∈ coneDegreeSpace 5 (1,0) := isWeightedHomogeneous_X ℂ coneBlockWeight (.inl i)
  have linear := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 f
    (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z)
  obtain ⟨N,stable⟩ := coneSectionLeftDegreeAlong Jhom linear x deg
  let n₀ := max N m
  let Q := J ⊔ Ideal.span {x^n₀}
  have Qhom : Q.IsHomogeneous (coneDegreeSpace 5) :=
    Jhom.sup (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,deg.pow n₀⟩))
  obtain ⟨k,b,upper⟩ := coneLinearHilbertBound linear
  have Qlinear := coneLinearHilbertOfBound Q Qhom k b
    (fun n hn => (dimensionAntitone (le_sup_left : J ≤ Q) (n,n)).trans (upper n hn))
  have left : (coneLinearDegrees Q).1 = branchTimeCoordinateLeft D z i := stable n₀ (le_max_left _ _)
  rw [← left]
  refine linearHilbertLeftBound Qlinear (s+m) (Fintype.card ι*m) (fun n b' => ?_)
  have vanish (p : ι) : Q ≤ (M p).comap (ev p).toRingHom := by
    apply sup_le (kills p)
    apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change ev p (x^n₀) ∈ Ideal.span {u p^m}
    rw [map_pow,Ideal.mem_span_singleton]
    exact pow_dvd_pow _ (le_max_right _ _)
  have layers := surfaceSectionLocalLayers Q R ev leftPivot rightPivot (fun _ => i) param
    leftOne rightOne m n s b' S hom unit nonzero small trans vanish apart
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,show s+(n+m)=n+(s+m) by omega] using layers

end
end SquareFreeQuintic
