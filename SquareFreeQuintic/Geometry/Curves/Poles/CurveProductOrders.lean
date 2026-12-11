/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveBlockDegrees
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! Orders of the incidence products on the normalization. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset TauCeti TauCeti.AlgebraicGeometry
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The divisor of a single coordinate as a section of the whole block. -/
def curveSectionZeros (hF : IsFunctionField ℂ K) (v : Fin 5 → Kˣ) (i : Fin 5) : Divisor ℂ K :=
  Divisor.principal hF (v i)+coordinatePoleDivisor hF v

/-- Semilinear descent permutes the coordinate zero divisors with their multiplicities.
A projective change of the common scalar cancels out of every order. -/
theorem curveSectionOrderTransport (hF : IsFunctionField ℂ K) (v : Fin 5 → Kˣ)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (hc : ∀ c,τ (algebraMap ℂ K c)=algebraMap ℂ K (σ c))
    (π : Equiv.Perm (Fin 5)) (act : ∀ i,τ (v i:K)=(v (π i):K)/(v (π 0):K))
    (P : Place ℂ K) (i : Fin 5) :
    (curveSectionZeros hF v (π i)).coeff (Place.equivOfRingEquiv σ τ hc P)=(curveSectionZeros hF v i).coeff P := by
  let Q := Place.equivOfRingEquiv σ τ hc P
  let H := coordinatePoleDivisor hF v
  have orders (j) : P.ord (v j:K)=Q.ord (v (π j):K)-Q.ord (v (π 0):K) := by
    rw [←Q.ord_div (v _).ne_zero (v _).ne_zero,←act]
    simpa only [RingEquiv.symm_apply_apply] using (Place.ord_equivOfRingEquiv σ τ hc P (τ (v j:K))).symm
  have bound (R : Place ℂ K) (j) : -H.coeff R≤R.ord (v j:K) := by
    have le := WeilDivisor.coeff_nonneg (coordinateEffective hF v j) R
    rw [WeilDivisor.coeff_add,Divisor.coeff_principal] at le
    dsimp only [H]; omega
  obtain ⟨j,jh⟩ := coordinateMinimum hF v P
  obtain ⟨k,kh⟩ := coordinateMinimum hF v Q
  have lo := bound Q (π j)
  have hi := bound P (π.symm k)
  rw [orders,π.apply_symm_apply] at hi
  rw [orders] at jh
  change _ = -H.coeff P at jh
  change _ = -H.coeff Q at kh
  change (Divisor.principal hF (v (π i))+H).coeff Q=(Divisor.principal hF (v i)+H).coeff P
  simp only [WeilDivisor.coeff_add,Divisor.coeff_principal,orders i]
  omega

/-- A bound on the number of vanishing coordinates at each
place, including for projections of smaller function field. -/
theorem curveBlockZeroCount (D : Branch K) (rank : Algebra.trdeg ℂ K=1)
    (hF : IsFunctionField ℂ K) (x : Fin 5 → K) (side : x=D.a ∨ x=D.b)
    (nz : ∀ i,x i≠0) (n : ℕ)
    (deg : Divisor.degree (coordinatePoleDivisor hF (fun i => Units.mk0 (x i) (nz i)))=(n:ℤ))
    (P : Place ℂ K) :
    (univ.filter fun i => 0<(curveSectionZeros hF (fun j => Units.mk0 (x j) (nz j)) i).coeff P).card≤n := by
  let E := blockField x
  have le := (trdeg_le_of_injective E.val E.val.injective).trans_eq rank
  have dim : ∃ k : ℕ,Algebra.trdeg ℂ E=k := by
    by_cases z : Algebra.trdeg ℂ E=0
    · exact ⟨0,by simpa using z⟩
    exact ⟨1,by simpa using le_antisymm le (Cardinal.one_le_iff_ne_zero.mpr z)⟩
  obtain ⟨k,hk⟩ := dim
  have one : x 0=1 := side.elim (fun eqn => eqn ▸ D.normalized.1) (fun eqn => eqn ▸ D.normalized.2)
  exact curveCoordinateZeroCount hF _ (Units.ext one) n deg (branchCoordinates D x side k hk).2 P

/-- The five shifted time functions are nonzero on every incidence branch. -/
theorem curveTimeAvoidsRoots (D : Branch K) (i : Fin 5) : D.n-algebraMap ℂ K (D.θ i)≠0 := by
  have nz : D.n-algebraMap ℂ K (D.θ 0)≠0 := by
    intro z
    have inc := D.incidence 1
    rw [z,zero_mul,zero_mul,sub_eq_zero.mp z] at inc
    exact (by decide : (0:Fin 5)≠1) (D.distinct ((algebraMap ℂ K).injective (sub_eq_zero.mp inc.symm)))
  rw [←D.incidence i]
  exact mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ (D.unitCoords i).1)) (D.unitCoords i).2

/-- For two distinct indices the smaller of their product orders bounds every
product order at that place. This also applies before removing a common factor. -/
theorem curveIncidenceOrderMinimum (D : Branch K) (P : Place ℂ K) (i j k : Fin 5) (ne : i≠j) :
    let w l := 2*P.ord (D.a l)+P.ord (D.b l)
    min (w i) (w j)≤w k := by
  intro w
  let φ := algebraMap ℂ K
  let f l := D.n-φ (D.θ l)
  have nz₀ : f 0≠0 := curveTimeAvoidsRoots D 0
  have row (l) : P.ord (f l)=P.ord (f 0)+w l := by
    rw [show f l=f 0*D.a l^2*D.b l from (D.incidence l).symm,
      P.ord_mul (mul_ne_zero nz₀ (pow_ne_zero _ (D.unitCoords l).1)) (D.unitCoords l).2,
      P.ord_mul nz₀ (pow_ne_zero _ (D.unitCoords l).1),P.ord_pow]
    dsimp only [w]; push_cast; ring
  have diff : f i + -(f j)=φ (D.θ j-D.θ i) := by simp only [f,map_sub]; ring
  have live : φ (D.θ j-D.θ i)≠0 := (map_ne_zero φ).mpr (sub_ne_zero.mpr (D.distinct.ne ne.symm))
  have pair := P.min_ord_le_ord_add (diff ▸ live : f i + -(f j)≠0)
  rw [P.ord_neg,diff,P.ord_algebraMap] at pair
  have sum : f i+φ (D.θ i-D.θ k)=f k := by simp only [f,map_sub]; ring
  have lower := P.min_ord_le_ord_add (sum ▸ curveTimeAvoidsRoots D k : f i+φ (D.θ i-D.θ k)≠0)
  rw [sum,P.ord_algebraMap] at lower
  have hit := (le_min (min_le_left (P.ord (f i)) (P.ord (f j))) pair).trans lower
  rw [row i,row j,row k] at hit
  omega

end
end SquareFreeQuintic
