/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.WeightedTaylor
import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
namespace SquareFreeQuintic
open Finset Finsupp
noncomputable section
open scoped Classical

/-- View a coefficient tuple with its pointwise complex topology as a
formal power series. -/
def jetSeries {σ : Type*} (v : (σ →₀ ℕ) → ℂ) : MvPowerSeries σ ℂ := v

/-- A bounded absolute coefficient mass on a common positive polyradius
implies compactness of the coefficientwise closure. Every limit has the
same mass bound on that very polyradius. -/
theorem compactTaylorClosure {σ : Type*} [Fintype σ] (S : Set ((σ →₀ ℕ) → ℂ))
    (R : σ → ℝ) (pos : ∀ i, 0 < R i) (H : ℝ)
    (bounded : ∀ v ∈ S, Summable (taylorMajorant (jetSeries v) R) ∧
      (∑' m, taylorMajorant (jetSeries v) R m) ≤ H) :
    IsCompact (closure S) ∧ ∀ v ∈ closure S, Summable (taylorMajorant (jetSeries v) R) ∧
      (∑' m, taylorMajorant (jetSeries v) R m) ≤ H := by
  let rad (m : σ →₀ ℕ) := ∏ i, R i^(m i)
  have rp m : 0 < rad m := prod_pos fun i _ => pow_pos (pos i) _
  have nn v m : 0 ≤ taylorMajorant (jetSeries v) R m := mul_nonneg (norm_nonneg _) (rp m).le
  have partialMass (v) (hv : v ∈ S) (T : Finset (σ →₀ ℕ)) : ∑ m ∈ T, taylorMajorant (jetSeries v) R m ≤ H :=
    ((bounded v hv).1.sum_le_tsum T (fun m _ => nn v m)).trans (bounded v hv).2
  have limits (v) (hv : v ∈ closure S) (T : Finset (σ →₀ ℕ)) : ∑ m ∈ T, taylorMajorant (jetSeries v) R m ≤ H := by
    have cont : Continuous (fun v : (σ →₀ ℕ) → ℂ => ∑ m ∈ T, ‖v m‖*rad m) := by fun_prop
    exact closure_minimal (fun u hu => partialMass u hu T) (isClosed_le cont continuous_const) hv
  have disks := isCompact_univ_pi (fun m : σ →₀ ℕ => isCompact_closedBall (0:ℂ) (H/rad m))
  refine ⟨disks.of_isClosed_subset isClosed_closure ?_,fun v hv =>
    ⟨summable_of_sum_le (nn v) (limits v hv),Real.tsum_le_of_sum_le (nn v) (limits v hv)⟩⟩
  intro v hv
  apply Set.mem_univ_pi.mpr
  intro m
  have h := limits v hv {m}
  simp only [sum_singleton] at h
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (rp m)]
  exact h

/-- A uniform lower bound on a finite group of low coefficients prevents
a zero limit. A minimizing monomial in the bounded jet attains the true
lowest weight of the whole limiting power series. -/
theorem jetFamilyLowest {σ : Type*} [Fintype σ] (S : Set ((σ →₀ ℕ) → ℂ)) (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (D c : ℝ) (hc : 0 < c) (T : Finset (σ →₀ ℕ)) (low : ∀ m ∈ T, weight w m ≤ D)
    (normalized : ∀ v ∈ S, c ≤ ∑ m ∈ T, ‖v m‖) :
    ∀ v ∈ closure S, ∃ a : σ →₀ ℕ, v a ≠ 0 ∧ weight w a ≤ D ∧ ∀ b, v b ≠ 0 → weight w a ≤ weight w b := by
  have cont : Continuous (fun v : (σ →₀ ℕ) → ℂ => ∑ m ∈ T, ‖v m‖) := by fun_prop
  intro v hv
  have closed : c ≤ ∑ m ∈ T, ‖v m‖ :=
    closure_minimal (fun u hu => normalized u hu) (isClosed_le continuous_const cont) hv
  obtain ⟨i,hi,nz⟩ := (sum_pos_iff_of_nonneg (f := fun m => ‖v m‖) (fun _ _ => norm_nonneg _)).mp (hc.trans_le closed)
  let V := (jetExponents w (D+1)).filter fun m => v m ≠ 0
  have inside : i ∈ V := mem_filter.mpr ⟨(memJetExponents hw _).mpr (by linarith [low i hi]),norm_pos_iff.mp nz⟩
  obtain ⟨a,ha,small⟩ := V.exists_min_image (weight w) ⟨i,inside⟩
  have top := (small i inside).trans (low i hi)
  refine ⟨a,(mem_filter.mp ha).2,top,?_⟩
  intro b nonzero
  by_cases smallb : weight w b < D+1
  · exact small b (mem_filter.mpr ⟨(memJetExponents hw _).mpr smallb,nonzero⟩)
  · linarith

/-- The hypothesis on every nonzero low jet in the closure
gives a single positive normalization bound for the
family. No common leading monomial is necessary. -/
theorem jetNormalizationOfLimits {σ : Type*} [Fintype σ] (S : Set ((σ →₀ ℕ) → ℂ)) (compact : IsCompact S)
    (w : σ → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ)
    (survives : ∀ v ∈ S, ∃ m, weight w m ≤ D ∧ v m ≠ 0) :
    ∃ (T : Finset (σ →₀ ℕ)) (c : ℝ), 0 < c ∧ (∀ m ∈ T, weight w m ≤ D) ∧ ∀ v ∈ S, c ≤ ∑ m ∈ T, ‖v m‖ := by
  let T := (jetExponents w (D+1)).filter fun m => weight w m ≤ D
  let f := fun v : (σ →₀ ℕ) → ℂ => ∑ m ∈ T, ‖v m‖
  have pos (v) (hv : v ∈ S) : 0 < f v := by
    obtain ⟨m,small,nz⟩ := survives v hv
    have inside : m ∈ T := mem_filter.mpr ⟨(memJetExponents hw _).mpr (by linarith),small⟩
    exact (norm_pos_iff.mpr nz).trans_le (single_le_sum (fun j _ => norm_nonneg (v j)) inside)
  have low (m) (hm : m ∈ T) : weight w m ≤ D := (mem_filter.mp hm).2
  rcases Set.eq_empty_or_nonempty S with empty|nonempty
  · exact ⟨T,1,one_pos,low,by simp [empty]⟩
  have cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨v,hv,minimal⟩ := compact.exists_isMinOn nonempty cont.continuousOn
  exact ⟨T,f v,pos v hv,low,fun u hu => minimal hu⟩

/-- A family specified by a common coefficient bound and finite
normalization has a finite cover of all actual and limiting relations.
The requested cutoffs may depend on the selected lowest monomial. -/
theorem compactTaylorMinors {σ : Type*} [Fintype σ] (S : Set ((σ →₀ ℕ) → ℂ)) (R : σ → ℝ) (pos : ∀ i, 0 < R i)
    (H : ℝ) (bounded : ∀ v ∈ S, Summable (taylorMajorant (jetSeries v) R) ∧
      (∑' m, taylorMajorant (jetSeries v) R m) ≤ H)
    (w : σ → ℝ) (hw : ∀ i, 0 < w i) (D c : ℝ) (hc : 0 < c) (T : Finset (σ →₀ ℕ))
    (low : ∀ m ∈ T, weight w m ≤ D) (normalized : ∀ v ∈ S, c ≤ ∑ m ∈ T, ‖v m‖)
    (n : (σ →₀ ℕ) → ℕ) (Z : (a : σ →₀ ℕ) → Fin (n a) → ℝ) :
    ∃ (a : ↥(closure S) → (σ →₀ ℕ)) (t : Finset (closure S))
      (pick : (u : closure S) → (k : Fin (n (a u))) →
        ↥(jetExponents w (Z (a u) k-weight w (a u))) ↪ ↥(jetExponents w (Z (a u) k))) (C : ℝ),
      0 < C ∧ (∀ u, u.val (a u) ≠ 0 ∧ weight w (a u) ≤ D ∧ ∀ b, u.val b ≠ 0 → weight w (a u) ≤ weight w b) ∧
      ∀ v ∈ closure S, ∃ u ∈ t, ∀ k : Fin (n (a u)),
        let M := (weightedJetMatrix w (weight w (a u)) (Z (a u) k) (jetSeries v)).submatrix id (pick u k)
        M.det ≠ 0 ∧ M*M⁻¹ = 1 ∧ ∀ i j, ‖M⁻¹ i j‖ ≤ C := by
  choose a nonzero bound lowest using fun v : closure S => jetFamilyLowest S w hw D c hc T low normalized v.val v.property
  obtain ⟨pick,t,C,cp,cover⟩ := weightedJetCompactCover (closure S) (compactTaylorClosure S R pos H bounded).1 w hw jetSeries
    (fun v => weight w (a v)) (fun v => n (a v)) (fun v => Z (a v)) (fun _ m => (continuous_apply m).continuousAt)
    (fun v b => lowest v b) (fun v => ⟨a v,nonzero v,rfl⟩)
  exact ⟨a,t,pick,C,cp,fun u => ⟨nonzero u,bound u,lowest u⟩,cover⟩

end
end SquareFreeQuintic
