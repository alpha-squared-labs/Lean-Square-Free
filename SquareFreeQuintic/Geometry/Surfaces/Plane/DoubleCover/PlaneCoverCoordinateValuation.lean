/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

/-! The right specialization over a generic coordinate line. -/

@[expose] public section
namespace SquareFreeQuintic

variable {K : Type*} [Field K]

private theorem valuationMulNonunit (V : ValuationSubring K) {u v : K}
    (hu : u ∈ V) (hv : v ∈ V.nonunits) : u*v ∈ V.nonunits := by
  let u' : V := ⟨u,hu⟩
  let v' : V := ⟨v,V.nonunits_subset hv⟩
  have hv' : v' ∈ IsLocalRing.maximalIdeal V := V.coe_mem_nonunits_iff.mp hv
  show ((u'*v' : V) : K) ∈ V.nonunits
  exact V.coe_mem_nonunits_iff.mpr ((IsLocalRing.maximalIdeal V).mul_mem_left u' hv')

variable [Algebra ℂ K]

/-- A pole of the normalized root value at a valuation over a single
left coordinate line forces the right specialization to its coordinate vertex. -/
theorem planeCoverPoleRightRatios (D : Branch K) (V : ValuationSubring K)
    (p i : Fin 5) (constants : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (small : D.a i/D.a p ∈ V.nonunits)
    (units : ∀ j, j ≠ i → (D.a j/D.a p)⁻¹ ∈ V)
    (pole : (D.n-algebraMap ℂ K (D.θ i))/(D.a i/D.a p)^2 ∉ V) :
    ∀ j, j ≠ i → D.b j/D.b i ∈ V.nonunits := by
  let x (j : Fin 5) := D.a j/D.a p
  let q (j : Fin 5) := D.n-algebraMap ℂ K (D.θ j)
  let t := q i/(x i)^2
  change t ∉ V at pole
  have xt (j : Fin 5) : x j ≠ 0 := div_ne_zero (D.unitCoords j).1 (D.unitCoords p).1
  have tInv : t⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr pole)
  have tLive : t ≠ 0 := fun h => pole (h ▸ V.zero_mem)
  have val (j : Fin 5) : q j/(x j)^2 = (D.a p^2*q 0)*D.b j := by
    apply (div_eq_iff (pow_ne_zero _ (xt j))).mpr
    dsimp only [x,q]
    have inc := D.incidence j
    field_simp [(D.unitCoords p).1]
    linear_combination inc.symm
  intro j hj
  let c := algebraMap ℂ K (D.θ i-D.θ j)
  have ratio : D.b j/D.b i = ((x i)^2+c*t⁻¹)*((x j)⁻¹)^2 := by
    have num : q j = q i+c := by simp [q,c,map_sub]
    have ti : q i = t*(x i)^2 :=
      (div_eq_iff (pow_ne_zero _ (xt i))).mp (show q i/(x i)^2 = t from rfl)
    have identity : q j/(x j)^2 = (((x i)^2+c*t⁻¹)*((x j)⁻¹)^2)*t := by
      rw [num,ti]
      field_simp [xt j,tLive]
    apply (div_eq_iff (D.unitCoords i).2).mpr
    have eq := val i
    change t = _ at eq
    have live : D.a p^2*q 0 ≠ 0 := by
      intro zero
      exact tLive (by rw [eq,zero,zero_mul])
    have balance : (D.a p^2*q 0)*D.b j =
        ((x i)^2+c*t⁻¹)*((x j)⁻¹)^2*((D.a p^2*q 0)*D.b i) := by
      rw [←val j,←eq,identity]
    apply mul_left_cancel₀ live
    linear_combination balance
  rw [ratio,mul_comm]
  exact valuationMulNonunit V (V.pow_mem (units j hj) _) <|
    V.nonunits.add_mem (by simpa only [pow_two] using V.nonunits.mul_mem small small)
      (valuationMulNonunit V (constants _) tInv)

end SquareFreeQuintic
