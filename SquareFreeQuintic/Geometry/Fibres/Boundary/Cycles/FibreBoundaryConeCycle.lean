/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConePairEuler
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryTwoRayBounds
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeEuler
import Mathlib.Tactic

/-! The signed cycle on the product cone for each projected surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The three cuts on the base-product cone have a signed local length at
each minimal component. Only the ordinary unshifted ray of that component is needed. -/
theorem fibreBoundaryConeCycle {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (nx : x 2≠0) (θ : Fin 5 → ℂ) (distinct : θ 1≠θ 0) (d h : ℕ)
    (side : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) (A B : ℕ) (ha : 0<A) (hb : 0<B)
    (v : PrimeSpectrum (BiPoly 5) → ℝ) :
    let I := fibreBoundaryProductCone x
    let f := fibreBoundaryConeRelation θ d h
    let J := I⊔Ideal.span {f 2}
    let N := I⊔fibreBoundaryIncidenceAt θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    (∀ p ∈ coneMinimalComponents N, Tendsto (fun n : ℕ =>
      conePieceDimension p.asIdeal ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^3) atTop (𝓝 (v p))) →
    Tendsto (fun n : ℕ => coneCutDifference (fibreBoundaryShiftedProduct x (n*A) (n*B))
      [(d,h),(d,h),(d,h)] 0 0/(n:ℝ)^3) atTop
      (𝓝 (∑ p ∈ coneMinimalComponents N,(conePairLocalEuler J (f 3) (f 4) p : ℝ)*v p)) := by
  intro I f J N piece
  let M := J⊔Ideal.span {f 3}
  have last : N=M⊔Ideal.span {f 4} := by
    dsimp [N,M,J,I,f]
    rw [fibreBoundaryConeRelationIdeal θ distinct d h side]
    simp [sup_assoc]
  have hj := (fibreBoundaryProductConePieces x).2.1.sup (Ideal.homogeneous_span _ _
    (show ∀ z∈({f 2} : Set (BiPoly 5)), ∃ k, z∈coneDegreeSpace 5 k by
      rintro _ ⟨rfl⟩; exact ⟨_,relationDegree θ d h 2⟩))
  rw [last] at piece ⊢
  have limit := conePairEulerCycle J hj (relationDegree θ d h 3) (relationDegree θ d h 4) A B ha hb 3 v piece
  apply limit.congr
  intro n
  apply congrArg (· / (n:ℝ)^3)
  have cuts := fibreBoundaryThreeCutEuler x nx θ distinct d h side (n*A) (n*B)
  dsimp only at cuts ⊢
  rw [cuts]
  change _ = conePieceDimension N _ - _ - _
  rw [last]
  simp only [Nat.cast_mul,Nat.cast_zero,Nat.cast_add,zero_mul,one_mul,sub_zero,Prod.mk_sub_mk,two_mul,sub_sub]
  rfl

/-- On the ray (1,j), comparing the signed finite sum with the branch mixed
degree gives the boundary contribution in the original block order. -/
theorem fibreBoundaryRayOfLocalCycle {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (degrees : ℕ → ℕ) (mixed : MixedDegrees D 3 degrees) (left : Bool) (μ lines j : ℕ) (hj : 0<j)
    (v : PrimeSpectrum (BiPoly 5) → ℝ) :
    let x := if left then D.a else D.b
    let d : ℕ := if left then 2 else 1
    let h : ℕ := if left then 1 else 2
    let A : ℕ := if left then 1 else j
    let B : ℕ := if left then j else 1
    let f := fibreBoundaryConeRelation D.θ d h
    let I := fibreBoundaryProductCone x
    let J := I⊔Ideal.span {f 2}
    let N := I⊔fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    (∀ p ∈ coneMinimalComponents N, Tendsto (fun n : ℕ =>
      conePieceDimension p.asIdeal ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^3) atTop (𝓝 (v p))) →
    6*(∑ p ∈ coneMinimalComponents N,(conePairLocalEuler J (f 3) (f 4) p : ℝ)*v p)-mixedVolume 3 degrees 1 j =
      (if left then 20*(μ:ℝ)*j^3+6*(lines:ℝ)*j^2 else 10*(μ:ℝ)+12*(lines:ℝ)*j) →
    fibreBoundaryRayContribution D left μ lines j := by
  intro x d h A B f I J N piece weights
  have branch : Tendsto (fun n : ℕ => 6*biHilbert D.a D.b n (n*j)/(n:ℝ)^3) atTop (𝓝 (mixedVolume 3 degrees 1 j)) := by
    simpa only [show (3:ℕ).factorial=6 from rfl,Nat.cast_ofNat,one_mul,Nat.cast_one,mul_comm j] using mixed 1 j (by decide) hj
  have nx : x 2≠0 := by cases left <;> simp [x,(D.unitCoords 2).1,(D.unitCoords 2).2]
  have side : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2) := by cases left <;> simp [d,h]
  have ha : 0<A := by cases left <;> simp [A,hj]
  have hb : 0<B := by cases left <;> simp [B,hj]
  have limit := fibreBoundaryConeCycle x nx D.θ (D.distinct.ne (by decide)) d h side A B ha hb v piece
  have diff := ((limit.const_mul 6).sub branch)
  rw [weights] at diff
  cases left <;> simpa [fibreBoundaryRayContribution,x,d,h,A,B,mul_sub,sub_div,mul_div_assoc] using diff

end
end SquareFreeQuintic
