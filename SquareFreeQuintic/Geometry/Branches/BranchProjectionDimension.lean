/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.AmbientBranch
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryIncidenceDimension

/-! The dimensions of the two projected bases. -/

@[expose] public section
namespace SquareFreeQuintic

/-- On the all-nonzero chart, either projected block leaves at most one
transcendental parameter in the original branch. -/
theorem branchProjectionRankBounds {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) :
    (Algebra.trdeg ℂ (blockField D.a) ≤ Algebra.trdeg ℂ K ∧
      Algebra.trdeg ℂ K ≤ Algebra.trdeg ℂ (blockField D.a) + 1) ∧
    (Algebra.trdeg ℂ (blockField D.b) ≤ Algebra.trdeg ℂ K ∧
      Algebra.trdeg ℂ K ≤ Algebra.trdeg ℂ (blockField D.b) + 1) := by
  let c := algebraMap ℂ K
  let m := D.n - c (D.θ 0)
  have nz : m ≠ 0 := (branchCofactorFromTime D).1
  let A := D.n / m
  let B := -(1 / m)
  have row (i : Fin 5) : D.a i^2 * D.b i = A + c (D.θ i) * B := by
    have eq := D.incidence i
    change m * D.a i^2 * D.b i = D.n - c (D.θ i) at eq
    dsimp only [A, B]
    field_simp [nz]
    linear_combination eq
  refine ⟨⟨trdeg_le_of_injective (blockField D.a).val Subtype.val_injective, ?_⟩,
    ⟨trdeg_le_of_injective (blockField D.b).val Subtype.val_injective, ?_⟩⟩
  · exact fibreBoundaryOpenPencilRank D.a D.b (fun i => (D.unitCoords i).1) 0 D.normalized.2
      D.generated D.θ 2 1 Nat.one_pos A B (fun i => by simpa only [pow_one] using row i)
  · have generated : IntermediateField.adjoin ℂ (Set.range D.b ∪ Set.range D.a) = ⊤ := by
      rw [Set.union_comm, D.generated]
    apply fibreBoundaryOpenPencilRank D.b D.a (fun i => (D.unitCoords i).2) 0 D.normalized.1
      generated D.θ 1 2 (by decide) A B
    intro i
    rw [pow_one, mul_comm (D.b i)]
    exact row i

/-- For a branch of dimension `k + 1` with transcendental time, either both
projections are full or a projected field has transcendence degree `k`. -/
theorem branchProjectionRankCases {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (k : ℕ) (dim : Algebra.trdeg ℂ K = (k + 1 : ℕ)) (time : Transcendental ℂ D.n) :
    fullProjections D (k + 1) ∨ Algebra.trdeg ℂ (blockField D.a) = k ∨
      Algebra.trdeg ℂ (blockField D.b) = k := by
  have cases (d : Cardinal) (lo : d ≤ Algebra.trdeg ℂ K) (hi : Algebra.trdeg ℂ K ≤ d + 1) :
      d = k ∨ d = (k + 1 : ℕ) := by
    rw [dim] at lo hi
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (lo.trans_lt Cardinal.natCast_lt_aleph0)
    have step : ((k + 1 : ℕ) : Cardinal) ≤ ((n + 1 : ℕ) : Cardinal) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi
    have lower : k + 1 ≤ n + 1 := by exact_mod_cast step
    have upper : n ≤ k + 1 := by exact_mod_cast lo
    rcases (show n = k ∨ n = k + 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨⟨al, ah⟩, ⟨bl, bh⟩⟩ := branchProjectionRankBounds D
  rcases cases _ al ah with left | left
  · exact Or.inr (Or.inl left)
  rcases cases _ bl bh with right | right
  · exact Or.inr (Or.inr right)
  exact Or.inl ⟨dim, left, right, time⟩

end SquareFreeQuintic
