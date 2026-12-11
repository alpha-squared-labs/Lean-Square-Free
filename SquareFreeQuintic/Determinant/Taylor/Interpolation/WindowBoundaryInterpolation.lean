/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.MovingBoundary

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter
open scoped Topology Classical
noncomputable section

/-- An order bound for all nonzero limits in one family of boundary
restrictions. Both the biform and its balanced center may move. -/
def windowFamilyBoundaryOrder {h l s : ℕ} (S : Set (BiPoly h)) (d : ℕ) : Prop :=
  ∀ (P : ℕ → BiPoly h), (∀ t, P t ∈ S) → ∀ (z : ℕ → Fin h → ℂ) (c : ℕ → ℂ) (A : ExponentBox h l s → ℂ),
    (∃ H : ℝ, 0 < H ∧ ∀ t i, 1/H ≤ ‖z t i‖ ∧ ‖z t i‖ ≤ H) →
    (∀ e, Tendsto (fun t => c t*boundaryCoefficient (P t) (z t) (exponent (l := l) (s := s) e)) atTop (𝓝 (A e))) →
    A ≠ 0 → HasJet (l := l) (s := s) A d

/-- Binomial moments detect every nonzero vector indexed by distinct
columns of an interpolating Laurent support. -/
theorem windowInterpolationMoment {ι : Type*} [Fintype ι] {h l s d : ℕ} (interp : Interpolates h l s d)
    (f : ι ↪ (Fin h → ℤ)) (v : ι → ℂ) (all : ∀ e, f e ∉ laurentSupport h l s → v e = 0)
    (nz : v ≠ 0) : ∃ u : Fin h → ℕ, (∑ i, u i) ≤ d ∧
      ∑ e, v e*(∏ i, ((Ring.choose (f e i) (u i) : ℤ) : ℂ)) ≠ 0 := by
  let x := Finsupp.equivFunOnFinite.symm v
  let y := x.embDomain f
  have supp : ↑y.support ⊆ laurentSupport h l s := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_map.mp (Finsupp.support_embDomain f x ▸ ha)
    by_contra off; exact (Finsupp.mem_support_iff.mp he) (all e off)
  have yn : y ≠ 0 := by
    intro zero; apply nz; funext e
    have eq := congrArg (fun g : (Fin h → ℤ) →₀ ℂ => g (f e)) zero
    simpa [y,x,Finsupp.embDomain_apply_self] using eq
  obtain ⟨u,hu,jet⟩ := jet_of_interpolates interp y yn supp
  refine ⟨u,hu,?_⟩
  change y.sum (fun e a => a*∏ i, ((Ring.choose (e i) (u i) : ℤ):ℂ)) ≠ 0 at jet
  rw [Finsupp.sum_embDomain,Finsupp.sum_fintype _ _ (by simp)] at jet
  exact jet

/-- An interpolation bound supplies a spatial jet for every nonzero
coefficient limit of actual biforms, with no birationality hypothesis. -/
theorem movingWindowInterpolation {h l s d : ℕ} (interp : Interpolates h l s d)
    (P : ℕ → BiPoly h) (degree : ∀ t, bidegree (P t) l s) (z : ℕ → Fin h → ℂ)
    (scale : ℕ → ℂ) (v : ExponentBox h l s → ℂ)
    (lim : ∀ e, Tendsto (fun t => scale t*boundaryCoefficient (P t) (z t) (exponent (l := l) (s := s) e)) atTop (𝓝 (v e)))
    (nz : v ≠ 0) : HasJet (l := l) (s := s) v d := by
  let f : ExponentBox h l s ↪ (Fin h → ℤ) := ⟨exponent (l := l) (s := s),by
    intro a b eq; funext i; apply Fin.ext
    have atI := congrFun eq i
    simp only [exponent,sub_left_inj,Int.ofNat_inj] at atI
    exact atI⟩
  have all := boundaryLimitSupported {e | f e ∈ laurentSupport h l s} P z scale v
    (fun t m hm e eq => ⟨_,_,(degree t m hm).1.le,(degree t m hm).2.le,fun i => (eq i).symm⟩) lim
  exact windowInterpolationMoment interp f v all nz

end
end SquareFreeQuintic
