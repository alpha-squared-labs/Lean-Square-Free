/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexLayers
import Mathlib.Tactic

/-! Independent section columns from disjoint generic local contributions. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Local normal powers times powers of a transcendental residue coordinate
contribute independent columns to the same bihomogeneous quotient. A fixed
separator for each place kills its contribution at the other places. -/
theorem surfaceSectionLocalLayers {h : ℕ} {ι : Type} [Fintype ι]
    (I : Ideal (BiPoly h)) (R : ι → Type) [∀ p, CommRing (R p)] [∀ p, IsDomain (R p)]
    [∀ p, IsLocalRing (R p)] [∀ p, Algebra ℂ (R p)]
    (ev : ∀ p, BiPoly h →ₐ[ℂ] R p) (leftPivot rightPivot normal param : ι → Fin h)
    (ap : ∀ p, ev p (X (.inl (leftPivot p))) = 1) (bp : ∀ p, ev p (X (.inr (rightPivot p))) = 1)
    (m n s b : ℕ) (S : ι → BiPoly h)
    (sd : ∀ p,S p ∈ coneDegreeSpace h (s,0)) (su : ∀ p,IsUnit (ev p (S p))) :
    let u (p : ι) := ev p (X (.inl (normal p)))
    let z (p : ι) := ev p (X (.inl (param p)))
    let M (p : ι) := Ideal.span {u p^m}
    (∀ p,u p ≠ 0) → (∀ p,u p ∈ maximalIdeal (R p)) →
    (∀ p,Transcendental ℂ (residue (R p) (z p))) → (∀ p,I ≤ (M p).comap (ev p).toRingHom) →
    (∀ p q,p ≠ q → ev p (S q) ∈ M p) →
    ((Fintype.card ι*m*(n+1) : ℕ):ℝ) ≤ conePieceDimension I ((s+(n+m) : ℕ),b) := by
  classical
  intro u z M nonzero small trans kills away
  let J := ι × Fin m × Fin (n+1)
  let pad (j : J) := n+m-j.2.1.val-j.2.2.val
  let col (j : J) : BiPoly h := S j.1*X (.inl (leftPivot j.1))^pad j *
    X (.inl (param j.1))^j.2.2.val * X (.inl (normal j.1))^j.2.1.val * X (.inr (rightPivot j.1))^b
  let d : ℤ × ℤ := (((s+(n+m) : ℕ) : ℤ),(b:ℤ))
  have grade (j : J) : col j ∈ coneDegreeSpace h d := by
    have x (i : Fin h) := isWeightedHomogeneous_X ℂ coneBlockWeight (Sum.inl i)
    have y (i : Fin h) := isWeightedHomogeneous_X ℂ coneBlockWeight (Sum.inr i)
    have hS : IsWeightedHomogeneous coneBlockWeight (S j.1) ((s:ℤ),0) := sd j.1
    have hCol := (((hS.mul ((x (leftPivot j.1)).pow (pad j))).mul
      ((x (param j.1)).pow j.2.2.val)).mul ((x (normal j.1)).pow j.2.1.val)).mul
      ((y (rightPivot j.1)).pow b)
    change IsWeightedHomogeneous coneBlockWeight (col j) d
    convert hCol using 1
    have h₁ := j.2.1.isLt
    have h₂ := j.2.2.isLt
    have hp : pad j+j.2.1.val+j.2.2.val = n+m := by dsimp [pad]; omega
    ext <;> simp [d,coneBlockWeight]; omega
  let q := Ideal.Quotient.mkₐ ℂ I
  let W := coneQuotientPiece I d
  let v (j : J) : W := ⟨q (col j),Submodule.mem_map_of_mem (grade j)⟩
  have independent : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel j
    have vanish : (∑ k : J,c k • col k) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (∑ k : J,c k • col k) = 0
      rw [map_sum]
      simp_rw [map_smul]
      simpa only [Submodule.coe_sum,Submodule.coe_smul,ZeroMemClass.coe_zero] using
        congrArg (fun x : W => (x : BiPoly h ⧸ I)) rel
    let p := j.1
    have all : (∑ k : J,c k • ev p (col k)) ∈ M p := by
      have test : ev p (∑ k : J,c k • col k) ∈ M p := kills p vanish
      simpa only [map_sum,map_smul] using test
    have other (k : J) (hkp : k.1 ≠ p) : ev p (col k) ∈ M p := by
      change ev p (S k.1 * _ * _ * _ * _) ∈ M p
      simp only [map_mul,map_pow]
      exact (M p).mul_mem_right _ ((M p).mul_mem_right _ ((M p).mul_mem_right _
        ((M p).mul_mem_right _ (away p k.1 hkp.symm))))
    have others : (∑ p' ∈ univ.erase p,∑ ij : Fin m × Fin (n+1),
        c (p',ij.1,ij.2) • ev p (col (p',ij.1,ij.2))) ∈ M p := by
      apply (M p).sum_mem
      intro p' hp'
      exact (M p).sum_mem (fun ij _ => by
        rw [Algebra.smul_def]
        exact (M p).mul_mem_left _ (other (p',ij.1,ij.2) (mem_erase.mp hp').1))
    rw [Fintype.sum_prod_type,←add_sum_erase _ _ (mem_univ p)] at all
    have own := (M p).sub_mem all others
    rw [add_sub_cancel_right] at own
    have value (i : Fin m) (k : Fin (n+1)) :
        ev p (col (p,i,k)) = ev p (S p)*u p^i.val*z p^k.val := by
      simp only [col,map_mul,map_pow,ap,bp,one_pow,mul_one,u,z]
      ring
    have factor : (∑ ij : Fin m × Fin (n+1), c (p,ij.1,ij.2) • ev p (col (p,ij.1,ij.2))) =
        ev p (S p)*(∑ i : Fin m,u p^i.val * ∑ k : Fin (n+1), c (p,i,k) • z p^k.val) := by
      rw [Fintype.sum_prod_type,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro k _
      rw [value,Algebra.smul_def,Algebra.smul_def]
      ring
    rw [factor] at own
    have divisible := Ideal.mem_span_singleton.mp (((M p).unit_mul_mem_iff_mem (su p)).mp own)
    exact regularPowerLayers (u p) (z p) (nonzero p) (small p) (trans p) m (n+1)
      (fun i k => c (p,i,k)) divisible j.2.1 j.2.2
  have finite := independent.fintype_card_le_finrank
  change Fintype.card (ι × Fin m × Fin (n+1)) ≤ Module.finrank ℂ W at finite
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,←Nat.mul_assoc] at finite
  change ((Fintype.card ι*m*(n+1) : ℕ):ℝ) ≤ (Module.finrank ℂ W:ℝ)
  exact_mod_cast finite

end
end SquareFreeQuintic
