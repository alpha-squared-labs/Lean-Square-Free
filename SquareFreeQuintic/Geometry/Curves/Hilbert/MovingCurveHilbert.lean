/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.SegreHilbertNormalization
public import SquareFreeQuintic.Determinant.Columns.MovingHilbert

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter TauCeti TauCeti.AlgebraicGeometry
open scoped Topology
noncomputable section
universe u

/-- On an actual one-dimensional branch the Segre–Veronese pole divisor
has degree p d₀ + q d₁. Thus every positive ray satisfies both
finite Hilbert bounds with only the two mixed degrees as input. -/
theorem branchCurveRayBounds {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K = 1) {d : ℕ → ℕ} (deg : MixedDegrees D 1 d)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    let e := d 0*p+d 1*q
    0 < e ∧ (∀ M : ℕ, biHilbert D.a D.b (p*M) (q*M) ≤ M*e+1) ∧
      ∀ M : ℕ, e ≤ M → e*(M-e+2) ≤ biHilbert D.a D.b (p*M) (q*M) := by
  classical
  intro e
  have fg : Algebra.EssFiniteType ℂ K := by
    apply IntermediateField.fg_top_iff.mp
    rw [← D.generated]
    exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range D.a).union (Set.finite_range D.b))
  have hF : IsFunctionField ℂ K := isFunctionField_iff_trdeg_eq_one.mpr rank
  let a (i : Fin 5) := Units.mk0 (D.a i) (D.unitCoords i).1
  let b (i : Fin 5) := Units.mk0 (D.b i) (D.unitCoords i).2
  let z := segreRayCoordinates a b p q
  let o : (Fin p → Fin 5) × (Fin q → Fin 5) := (fun _ => 0,fun _ => 0)
  have coe : (fun i => (z i:K)) = segreRayCoordinates D.a D.b p q := by
    funext i
    simp [z,segreRayCoordinates,a,b]
  have one : z o=1 := Units.ext (by
    change (fun i => (z i:K)) o = 1
    rw [coe]; simp [segreRayCoordinates,o,D.normalized.1,D.normalized.2])
  have gen : IntermediateField.adjoin ℂ (Set.range (fun i => (z i:K)))=⊤ := by
    rw [coe,segreRayGenerated _ _ 0 D.normalized p q hp hq,D.generated]
  obtain ⟨e',pos,eqn,high,low⟩ := curveCoordinateHilbertBounds hF z one gen
  have eqH (M : ℕ) : biHilbert D.a D.b (p*M) (q*M) =
      Module.finrank ℂ ((Submodule.span ℂ (Set.range (fun i => (z i:K))))^M : Submodule ℂ K) := by
    rw [coe,segreRayHilbert]
  have limit := curveCoordinateHilbertSlope hF z one gen
  change Tendsto _ atTop (𝓝 (Divisor.degree (coordinatePoleDivisor hF z) : ℝ)) at limit
  rw [eqn,Int.cast_natCast] at limit
  have other : Tendsto (fun m : ℕ => (biHilbert D.a D.b (p*m) (q*m) : ℝ)/m) atTop (𝓝 (e:ℝ)) := by
    simpa [mixedVolume,e,sum_range_succ,add_comm,mul_comm] using deg p q hp hq
  simp_rw [eqH] at other ⊢
  have same : e=e' := by exact_mod_cast tendsto_nhds_unique other limit
  rw [same]
  exact ⟨pos,high,low⟩

private def curveVolume (d₀ d₁ : ℕ) (x y : ℝ) := d₀*x+d₁*y

/-- A single threshold in the degree works for all full curve
branches of bounded Segre degree in the strict cases. It precedes
the choice of function field, branch and mixed-degree tuple. -/
theorem uniformCurveJetBudget (bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K)
      (_ : Algebra.trdeg ℂ K = 1) (d : ℕ → ℕ) (_ : MixedDegrees D 1 d) (_ : d 0+d 1 ≤ bound),
      let V := mixedVolume 1 d
      let t := (b:ℝ)/a
      jointThreshold 1 (V 1 t) h ξ (filtrationMean V t) w Dξ < ρ →
        hilbertJetBudget 1 h ξ w Dξ ρ (biHilbert D.a D.b) (m*a) (m*b) := by
  classical
  let S (i j : ℕ) : Set (ℕ → ℕ → ℕ) := {H | (∀ {a b a' b'}, a ≤ a' → b ≤ b' → H a b ≤ H a' b') ∧
    ∀ p q : ℕ, 0 < p → 0 < q → let e := i*p+j*q
      0 < e ∧ (∀ M : ℕ, H (p*M) (q*M) ≤ M*e+1) ∧ ∀ M : ℕ, e ≤ M → e*(M-e+2) ≤ H (p*M) (q*M)}
  let strict i j := jointThreshold 1 (curveVolume i j 1 ((b:ℝ)/a)) h ξ
    (filtrationMean (curveVolume i j) ((b:ℝ)/a)) w Dξ < ρ
  have each (i j : Fin (bound+1)) : ∀ᶠ m : ℕ in atTop, 0 < i.val+j.val → strict i j →
      ∀ H ∈ S i j, hilbertJetBudget 1 h ξ w Dξ ρ H (m*a) (m*b) := by
    by_cases active : 0 < i.val+j.val ∧ strict i j
    · obtain ⟨pos,margin⟩ := active
      have rays (H : ℕ → ℕ → ℕ → ℕ) (mem : ∀ m, H m ∈ S i j) : MovingHilbertRays 1 (curveVolume i j) H := by
        apply movingHilbertRaysOfBinomial
        intro p q hp hq
        let e := i.val*p+j.val*q
        have boundAt m := (mem m).2 p q hp hq
        refine ⟨e,(boundAt 0).1,by simp [e,curveVolume],?_⟩
        intro m M large
        have ⟨posM,high,low⟩ := boundAt m
        change 0 < e at posM
        have le := (high M).trans (show M*e+1 ≤ e*(M+1) by rw [Nat.mul_succ e M,Nat.mul_comm M e]; omega)
        simpa [e,Nat.mul_add,Nat.mul_comm,Nat.add_assoc] using And.intro (low M large) le
      have vp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < curveVolume i j x y := by
        rcases Nat.eq_zero_or_pos i.val with zero|plus
        · have jp : 0 < (j.val:ℝ) := by exact_mod_cast (show 0 < j.val by omega)
          simp [curveVolume,zero,mul_pos jp hy]
        · have ip : 0 < (i.val:ℝ) := Nat.cast_pos.mpr plus
          dsimp [curveVolume]; positivity
      have ok := uniformHilbertJetBudget (r := 1) one_pos (S i j) (curveVolume i j) rays
        (fun _ h => h.1) (by unfold curveVolume; fun_prop) (by intros; unfold curveVolume; ring) vp
        a b ha hb h ξ w Dξ ρ hξ hw hD margin
      exact ok.mono fun _ yes _ _ => yes
    · exact .of_forall fun _ d st => (active ⟨d,st⟩).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (each i)] with m good K _ _ D rank d deg size V t st
  have form : V = curveVolume (d 0) (d 1) := by
    funext x y
    simp [V,mixedVolume,curveVolume,sum_range_succ]
  rw [form] at st
  have total := (branchCurveRayBounds D rank deg 1 1 one_pos one_pos).1
  apply good ⟨d 0,by omega⟩ ⟨d 1,by omega⟩ (by simpa using total) st
  exact ⟨fun {_ _ _ _} hl hs => branchBiHilbertMono D hl hs,branchCurveRayBounds D rank deg⟩

end
end SquareFreeQuintic
