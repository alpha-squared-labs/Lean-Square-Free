/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.FibreRayHilbert
public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis
import all SquareFreeQuintic.Determinant.Columns.MovingHilbert

/-! The least section count at each bidegree for a fixed mixed degree profile. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Matrix MvPolynomial
open scoped Topology
noncomputable section
universe u

private structure BranchOfMixedDegrees (r : ℕ) (d : ℕ → ℕ) where
  F : Type u
  [field : Field F]
  [algebra : Algebra ℂ F]
  branch : Branch F
  dimension : Algebra.trdeg ℂ F = r
  mixed : MixedDegrees branch r d

/-- A realized mixed degree profile has a common lower Hilbert function
for all branches and all bidegrees. Its positive ray limits are
the actual mixed volume, so its own filtration mean has the limit. -/
theorem branchMixedHilbertEnvelope {F : Type u} [Field F] [Algebra ℂ F]
    (D : Branch F) {r : ℕ} (dim : Algebra.trdeg ℂ F = r) (d : ℕ → ℕ) (mixed : MixedDegrees D r d) :
    ∃ H : ℕ → ℕ → ℕ, (∀ {a b a' b'}, a ≤ a' → b ≤ b' → H a b ≤ H a' b') ∧
      MovingHilbertRays r (mixedVolume r d) (fun _ => H) ∧
      ∀ (K : Type u) [Field K] [Algebra ℂ K] (B : Branch K), Algebra.trdeg ℂ K = r → MixedDegrees B r d →
        ∀ a b, H a b ≤ biHilbert B.a B.b a b := by
  let witness : BranchOfMixedDegrees.{u} r d :=
    { F := F, field := inferInstance, algebra := inferInstance, branch := D, dimension := dim, mixed := mixed }
  let value (a b : ℕ) (Q : BranchOfMixedDegrees.{u} r d) : ℕ :=
    letI : Field Q.F := Q.field
    letI : Algebra ℂ Q.F := Q.algebra
    biHilbert Q.branch.a Q.branch.b a b
  let H (a b : ℕ) := sInf (Set.range (value a b))
  have attained (a b : ℕ) : ∃ Q, value a b Q = H a b :=
    Nat.sInf_mem (show (Set.range (value a b)).Nonempty from ⟨_,witness,rfl⟩)
  have upper (a b : ℕ) (Q : BranchOfMixedDegrees.{u} r d) : H a b ≤ value a b Q :=
    Nat.sInf_le (Set.mem_range_self Q)
  refine ⟨H,?_,?_,fun K _ _ B dimB mixedB a b => upper a b
    { F := K, field := inferInstance, algebra := inferInstance, branch := B, dimension := dimB, mixed := mixedB }⟩
  · intro a b a' b' ha hb
    obtain ⟨Q,eqn⟩ := attained a' b'
    let : Field Q.F := Q.field
    let : Algebra ℂ Q.F := Q.algebra
    rw [←eqn]
    exact (upper a b Q).trans (branchBiHilbertMono Q.branch ha hb)
  · intro a b ha hb k hk
    let N := Fintype.card ((Fin a → Fin 5) × (Fin b → Fin 5))
    let e := mixedIntegralVolume r d a b
    have low : Tendsto (fun n => (r.factorial:ℝ)*((e*(k n-N*e+r).choose r:ℕ):ℝ)/(k n:ℝ)^r)
        atTop (𝓝 (mixedVolume r d a b)) := by
      rw [← mixedIntegralVolume_cast]
      simpa only [Function.comp_apply,Nat.cast_mul,mul_one,mul_div_assoc,mul_left_comm,e] using
        ((normalizedChoose r (N*e)).comp hk).const_mul (e:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low ((mixed a b ha hb).comp hk)
    · filter_upwards [hk.eventually_ge_atTop (N*e)] with n room
      obtain ⟨Q,eqn⟩ := attained (a*k n) (b*k n)
      let : Field Q.F := Q.field
      let : Algebra ℂ Q.F := Q.algebra
      have h : e*(k n-N*e+r).choose r ≤ value (a*k n) (b*k n) Q :=
        branchRayHilbertLower Q.branch Q.dimension d Q.mixed a b ha hb (k n) room
      rw [eqn] at h
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) (by positivity)
    · exact Eventually.of_forall fun n =>
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (upper (a*k n) (b*k n) witness)) (Nat.cast_nonneg _)) (by positivity)

private theorem subfamilyWithOrders {ι : Type*} (S : Finset ι) (weight : ι → ℕ) (N : ℕ)
    (bounded : ∀ j ∈ S, weight j ≤ N) (count : ℕ → ℕ) (mono : Antitone count)
    (room : ∀ k ≤ N, count k ≤ (S.filter (fun j => k ≤ weight j)).card) :
    ∃ B ⊆ S, B.card = count 0 ∧ (∑ k ∈ Icc 1 N, count k) ≤ ∑ j ∈ B, weight j := by
  classical
  have build (n k : ℕ) (top : k+n=N) :
      ∃ B ⊆ S.filter (fun j => k ≤ weight j), B.card = count k ∧
        ∀ j ∈ Icc k N, count j ≤ (B.filter (fun i => j ≤ weight i)).card := by
    induction n generalizing k with
    | zero =>
      have eq : k = N := by omega
      subst k
      obtain ⟨B,sub,size⟩ := exists_subset_card_eq (room N le_rfl)
      refine ⟨B,sub,size,fun j hj => ?_⟩
      have h : j = N := le_antisymm (mem_Icc.mp hj).2 (mem_Icc.mp hj).1
      subst j
      rw [filter_true_of_mem (fun i hi => (mem_filter.mp (sub hi)).2),size]
    | succ n ih =>
      obtain ⟨B,sub,size,layers⟩ := ih (k+1) (by omega)
      have incl : B ⊆ S.filter (fun j => k ≤ weight j) :=
        fun i hi => mem_filter.mpr ⟨(mem_filter.mp (sub hi)).1,(Nat.le_succ k).trans (mem_filter.mp (sub hi)).2⟩
      obtain ⟨C,bc,cs,card⟩ := exists_subsuperset_card_eq incl
        (by rw [size]; exact mono (Nat.le_succ k))
        (room k (by omega))
      refine ⟨C,cs,card,fun j hj => ?_⟩
      by_cases same : j = k
      · subst j
        rw [filter_true_of_mem (fun i hi => (mem_filter.mp (cs hi)).2),card]
      · have jRange := mem_Icc.mp hj
        have subset : B.filter (fun i => j ≤ weight i) ⊆ C.filter (fun i => j ≤ weight i) :=
          fun i hi => mem_filter.mpr ⟨bc (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
        exact (layers j (mem_Icc.mpr ⟨by omega,jRange.2⟩)).trans (card_le_card subset)
  obtain ⟨B,sub,size,layers⟩ := build N 0 (by simp)
  have incl := sub.trans (filter_subset _ _)
  refine ⟨B,incl,size,(sum_le_sum fun j hj => layers j (mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hj).2⟩)).trans_eq ?_⟩
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have high := bounded j (incl hj)
  rw [← Finset.card_filter,show (Icc 1 N).filter (fun k => k ≤ weight j) = Icc 1 (weight j) by
    ext k; simp only [mem_filter,mem_Icc]; omega,Nat.card_Icc]
  omega

/-- Simultaneously select a fixed number of short-coordinate columns
and meet the common lower bound for their total boundary order. -/
theorem shortLatticeFilteredColumnsOfEnvelope {K : Type u} [Field K] [Algebra ℂ K] (D : Branch K)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (hu : IsUnit U.det) (hv : IsUnit V.det)
    (H : ℕ → ℕ → ℕ) (mono : ∀ {a b a' b'}, a ≤ a' → b ≤ b' → H a b ≤ H a' b')
    (lower : ∀ a b, H a b ≤ biHilbert D.a D.b a b) (A B : ℕ) :
    ∃ rows : Fin (H A B) → FilteredSectionIndex 5 A B, (∀ j, rows j ∈ filteredSectionMenu 5 A B) ∧
      LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (rows j))) ∧
      (∑ k ∈ Icc 1 (min (A/2) B), H (A-2*k) (B-k)) ≤ ∑ j, (rows j).1.val := by
  classical
  let N := min (A/2) B
  let count k := H (A-2*k) (B-k)
  obtain ⟨S,menu,ind,_,layers,_⟩ := shortLatticeFilteredColumnSet D U V hu hv A B
  obtain ⟨C,sub,size,orders⟩ := subfamilyWithOrders S (fun j => j.1.val) N
    (fun j _ => Nat.le_of_lt_succ j.1.isLt) count
    (fun k m h => mono (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 h) A) (Nat.sub_le_sub_left h B))
    (fun k hk => (lower _ _).trans_eq (layers k hk).symm)
  have card : Fintype.card ↥C = H A B := by simpa [count] using size
  let e := (Fintype.equivFinOfCardEq card).symm
  let rows := fun i => (e i).val
  refine ⟨rows,fun j => menu (sub (e j).property),?_,?_⟩
  · have independent : LinearIndependent ℂ (fun j : C =>
        aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V j.val)) := ind.mono sub
    exact independent.comp e e.injective
  · have sum := (Fintype.sum_equiv e (fun i => (rows i).1.val) (fun j => j.val.1.val) (fun _ => rfl)).trans
      (C.sum_coe_sort (fun t => t.1.val))
    exact orders.trans_eq sum.symm

/-- One positive ray gives a strict finite budget and one length for all
branches of the realized profile, with both short bases arbitrary. -/
theorem shortLatticeUniformColumns {F : Type u} [Field F] [Algebra ℂ F] (D : Branch F) {r : ℕ} (hr : 0 < r)
    (dim : Algebra.trdeg ℂ F = r) {d : ℕ → ℕ} (mixed : MixedDegrees D r d)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (U V ρ : ℝ) (positive : 0 < mixedVolume r d 1 ((b:ℝ)/a))
    (strict : shortLatticeThreshold r d U V ((b:ℝ)/a) < ρ) :
    ∀ᶠ m : ℕ in atTop, ∃ L orders : ℕ, 0 < L ∧
      shortLatticeColumnExponent L (m*a) (m*b) orders U V < ρ*monomialWeight r L ∧
      ∀ (K : Type u) [Field K] [Algebra ℂ K] (B : Branch K), Algebra.trdeg ℂ K = r → MixedDegrees B r d →
        ∀ (A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ), IsUnit A₀.det → IsUnit B₀.det →
          ∃ rows : Fin L → FilteredSectionIndex 5 (m*a) (m*b),
            (∀ j, rows j ∈ filteredSectionMenu 5 (m*a) (m*b)) ∧
            LinearIndependent ℂ (fun j => aeval (Sum.elim B.a B.b)
              (shortFilteredPolynomial 1 1 A₀ B₀ (rows j))) ∧
            orders ≤ ∑ j, (rows j).1.val := by
  obtain ⟨H,mono,rays,lower⟩ := branchMixedHilbertEnvelope D dim d mixed
  filter_upwards [shortLatticeMarginOfHilbert hr H rays mono a b ha hb U V ρ positive strict] with m budget
  refine ⟨H (m*a) (m*b),∑ k ∈ Icc 1 (min (m*a/2) (m*b)), H (m*a-2*k) (m*b-k),budget.1,?_,?_⟩
  · simpa only [Nat.cast_sum] using budget.2
  · intro K _ _ B dimB mixedB A₀ B₀ hA hB
    exact shortLatticeFilteredColumnsOfEnvelope B A₀ B₀ hA hB H mono (lower K B dimB mixedB) _ _

/-- The common finite column count for surface branches of fixed mixed degrees. -/
theorem shortLatticeUniformSurfaceColumns {F : Type u} [Field F] [Algebra ℂ F] (D : Branch F)
    (dim : Algebra.trdeg ℂ F = 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (U V ρ : ℝ) (positive : 0 < mixedVolume 2 d 1 ((b:ℝ)/a))
    (strict : shortLatticeThreshold 2 d U V ((b:ℝ)/a) < ρ) :
    ∀ᶠ m : ℕ in atTop, ∃ L orders : ℕ, 0 < L ∧
      shortLatticeColumnExponent L (m*a) (m*b) orders U V < ρ*monomialWeight 2 L ∧
      ∀ (K : Type u) [Field K] [Algebra ℂ K] (B : Branch K), Algebra.trdeg ℂ K = 2 → MixedDegrees B 2 d →
        ∀ (A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ), IsUnit A₀.det → IsUnit B₀.det →
          ∃ rows : Fin L → FilteredSectionIndex 5 (m*a) (m*b),
            (∀ j, rows j ∈ filteredSectionMenu 5 (m*a) (m*b)) ∧
            LinearIndependent ℂ (fun j => aeval (Sum.elim B.a B.b)
              (shortFilteredPolynomial 1 1 A₀ B₀ (rows j))) ∧
            orders ≤ ∑ j, (rows j).1.val :=
  shortLatticeUniformColumns D (by decide : 0 < 2) dim mixed a b ha hb U V ρ positive strict

end
end SquareFreeQuintic
