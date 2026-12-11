/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutPoints
import Mathlib.Tactic

/-! Keeping the same finite base-point set while taking ordinary ideal powers. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k] [IsAlgClosed k]
private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

omit [IsAlgClosed k] in
private theorem offSupport {r : ℕ} {I : Ideal (MvPolynomial (Fin r) k)} (x : Fin r → k) (off : ¬I≤vanishingIdeal k {x}) :
    planePointIdealLength x I=0 := by
  obtain ⟨p,hp,hx⟩ := not_le_iff_exists_mem_notMem.mp off
  let P := (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin r) k))
  let S := Localization.AtPrime P
  let q := algebraMap (MvPolynomial (Fin r) k) S
  have unit := (IsLocalization.AtPrime.isUnit_to_map_iff S P p).mpr hx
  have top : I.map q=⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem q hp) unit
  change Module.length S (S ⧸ I.map q)=0
  rw [top,Module.length_eq_zero]

/-- Sum on any specified finite set containing the affine support.
Points outside the support contribute the length of the zero quotient. -/
theorem planeAffineIdealLengthOn (I : Ideal (MvPolynomial (Fin 2) k)) [Module.Finite k (MvPolynomial (Fin 2) k ⧸ I)]
    (base : Finset (Fin 2 → k)) (covers : ∀ x,I≤vanishingIdeal k {x} → x∈base) :
    (Module.finrank k (MvPolynomial (Fin 2) k ⧸ I) : ℕ∞)=∑ x ∈ base,planePointIdealLength x I := by
  obtain ⟨pts,cover,total⟩ := planeAffineIdealPoints I
  exact total.trans (sum_subset (fun x hx => covers x ((cover x).mp hx))
    (fun x _ outside => offSupport x (fun h => outside ((cover x).mpr h))))

/-- The affine colength of a positive power of the base ideal is the sum
of the local colengths, taken over the fixed union of base loci. -/
theorem planeAffineBasePowerSum (I : Ideal (MvPolynomial (Fin 2) k)) (s : ℕ)
    [Module.Finite k (MvPolynomial (Fin 2) k ⧸ I^s)] (base : Finset (Fin 2 → k)) (covers : ∀ x,I≤vanishingIdeal k {x} → x∈base)
    (lengths : ∀ x ∈ base,planePointIdealLength x (I^s)=(s+1).choose 2 • planePointIdealLength x I) :
    (Module.finrank k (MvPolynomial (Fin 2) k ⧸ I^s) : ℕ∞)=(s+1).choose 2 • ∑ x ∈ base,planePointIdealLength x I := by
  rw [planeAffineIdealLengthOn (I^s) base (fun x supported => covers x (fun t ht =>
    (show (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k)).IsPrime from inferInstance).mem_of_pow_mem s
      (supported (Ideal.pow_mem_pow ht s)))),Finset.smul_sum]
  exact sum_congr rfl lengths

/-- The fixed pair and the moving pair use the same affine sections.
Their total colength on the union of the two finite sets is the degree product. -/
theorem planeNetBaseAndMoving (I : Ideal (MvPolynomial (Fin 2) k)) (U V : MvPolynomial (Fin 2) k)
    (live : U≠0) (tops : IsRelPrime (homogeneousComponent U.totalDegree U) (homogeneousComponent V.totalDegree V))
    (base moving : Finset (Fin 2 → k)) (away : ∀ x,x∈moving ↔ x∉base ∧ eval x U=0 ∧ eval x V=0)
    (generate : ∀ x ∈ base,planePointIdealLength x I=planeAffinePointLength x U V) :
    (∑ x ∈ base,planePointIdealLength x I)+(∑ x ∈ moving,planeAffinePointLength x U V)=
      ((U.totalDegree*V.totalDegree : ℕ) : ℕ∞) := by
  classical
  obtain ⟨pts,cover,total⟩ := planeAffineBezoutPoints live tops
  have sub : pts⊆base ∪ moving := by
    intro x hx
    by_cases b : x∈base
    · exact mem_union_left _ b
    · exact mem_union_right _ ((away x).mpr ⟨b,(cover x).mp hx⟩)
  have dis : Disjoint base moving := disjoint_left.mpr fun x hx hm => ((away x).mp hm).1 hx
  calc
    _ = ∑ x ∈ base∪moving,planeAffinePointLength x U V := by rw [sum_union dis,sum_congr rfl generate]
    _ = ∑ x ∈ pts,planeAffinePointLength x U V := (sum_subset sub (fun x _ nz =>
      planeAffinePointLengthOff (fun e => nz ((cover x).mpr e)))).symm
    _ = _ := total.symm

end
end SquareFreeQuintic
