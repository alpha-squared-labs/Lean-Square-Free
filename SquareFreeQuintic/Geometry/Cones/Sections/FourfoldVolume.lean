/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeHilbert

/-! The Hilbert function and volume of a divisor of the full incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial Finset
open scoped Topology
noncomputable section

/-- The volume in dimension four after the fourth cut of bidegree (l,s). -/
def fourfoldVolume (l s : ℕ) (A B : ℝ) : ℝ :=
  l*(4*A^3*B+36*A^2*B^2+48*A*B^3+8*B^4) +
    s*(A^4+24*A^3*B+72*A^2*B^2+32*A*B^3)

private theorem prodCoeff4 (p q : ℝ[X]) : (p*q).coeff 4 =
    p.coeff 0*q.coeff 4+p.coeff 1*q.coeff 3+p.coeff 2*q.coeff 2+p.coeff 3*q.coeff 1+p.coeff 4*q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]

local macro "fourfold_coefficients" : tactic => `(tactic|
  (simp [coneCutDifference,shiftedConeBox,prod_range_succ,prodCoeff1,prodCoeff2,prodCoeff3,prodCoeff4,
    Polynomial.coeff_one,Polynomial.coeff_C,Polynomial.coeff_X,Nat.factorial,fourfoldVolume] <;> ring))

set_option maxHeartbeats 8000000 in
/-- The coefficient of the fourth difference of the free two-block
Hilbert function gives the volume on each fixed positive integral ray. -/
theorem fourfoldDifferenceLimit (l s A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun k : ℕ => (24:ℝ)*coneCutDifference (coneBoxCount 4 (k*A) (k*B))
      [(l,s),(2,1),(2,1),(2,1)] 0 0/(k:ℝ)^4) atTop (𝓝 (fourfoldVolume l s A B)) := by
  apply coneCutLeadingLimit 4 4 A B ha hb (by decide)
  · intro i hi
    change i < 4 at hi
    interval_cases i <;> fourfold_coefficients
  · fourfold_coefficients

/-- For the actual equation, the complete intersection counts the exact
column dimension at every bidegree. -/
theorem fourfoldHilbertFunction {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {P : BiPoly 5} {l s : ℕ} (eqn : sectionEquation D (Function.Embedding.refl _) P l s)
    (a b : ℕ) : (biHilbert D.a D.b a b:ℝ) =
      coneCutDifference (coneBoxCount 4 a b) [(l,s),(2,1),(2,1),(2,1)] 0 0 := by
  let ι := Function.Embedding.refl (Fin 5)
  have diff : D.θ (ι 1) ≠ D.θ (ι 0) :=
    D.distinct.ne (ι.injective.ne (by decide : (1:Fin 5) ≠ 0))
  change (biHilbert (D.a ∘ ι) (D.b ∘ ι) a b:ℝ) = _
  rw [← branchConePieceDimension D ι,eqn.2.2]
  exact incidenceSectionHilbert D.θ ι 0 1 diff eqn.1 eqn.2.1 a b

/-- The original fourfold agrees with the normalized volume of its
additional equation on each positive ray. -/
theorem fourfoldHilbert {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {P : BiPoly 5} {l s : ℕ} (eqn : sectionEquation D (Function.Embedding.refl _) P l s)
    (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun k : ℕ => (24:ℝ)*biHilbert D.a D.b (k*A) (k*B)/(k:ℝ)^4)
      atTop (𝓝 (fourfoldVolume l s A B)) := by
  simp_rw [fourfoldHilbertFunction D eqn]
  exact fourfoldDifferenceLimit l s A B ha hb

/-- The half-ray value and the Segre ray used to bound
the bidegrees of a moving parent's equation. -/
theorem fourfoldVolumeSpecial (l s : ℕ) :
    fourfoldVolume l s 1 (1/2)=(35/2)*((l:ℝ)+2*s) ∧
    fourfoldVolume l s 1 1=96*(l:ℝ)+129*(s:ℝ) := by
  constructor <;> unfold fourfoldVolume <;> ring

/-- A given bound on the Segre degree bounds the total bidegree of the
actual fourfold equation, including the equations in just one block. -/
theorem fourfoldSectionDegreeBound {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {P : BiPoly 5} {l s : ℕ} (eqn : sectionEquation D (Function.Embedding.refl _) P l s)
    {d : ℕ → ℕ} (mix : MixedDegrees D 4 d) {cap : ℕ} (bounded : mixedVolume 4 d 1 1 ≤ cap) :
    96*l+129*s ≤ cap := by
  have other := mix 1 1 one_pos one_pos
  have direct := fourfoldHilbert D eqn 1 1 one_pos one_pos
  simp only [Nat.cast_one,mul_one,one_mul,show Nat.factorial 4=24 from rfl,Nat.cast_ofNat] at other direct
  have equal := tendsto_nhds_unique direct other
  have bound := (le_of_eq equal).trans bounded
  rw [(fourfoldVolumeSpecial l s).2] at bound
  exact_mod_cast bound

end
end SquareFreeQuintic
