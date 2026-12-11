/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.AmbientBranch
public import SquareFreeQuintic.Determinant.Grid.AmbientFilteredGrid
public import SquareFreeQuintic.Determinant.Columns.MovingHilbert

/-! A common finite size and filtration budget for all five-dimensional branches. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial
open scoped Topology
noncomputable section

/-- The branch-independent column count, including bidegrees near the
boundary where shifted dimensions vanish. -/
def ambientWindowHilbertCount (a b : ℕ) : ℕ :=
  ⌊coneCutDifference (coneBoxCount 4 a b) [(2,1),(2,1),(2,1)] 0 0⌋₊

private theorem ambientCountData :
    (∀ a b, (ambientWindowHilbertCount a b:ℝ) =
      coneCutDifference (coneBoxCount 4 a b) [(2,1),(2,1),(2,1)] 0 0) ∧
    ambientWindowHilbertCount 0 0 = 1 ∧
    ∀ {a b a' b'}, a ≤ a' → b ≤ b' → ambientWindowHilbertCount a b ≤ ambientWindowHilbertCount a' b' := by
  let θ (i : Fin 5) : ℂ := i.val
  let ι := Function.Embedding.refl (Fin 5)
  have distinct : θ (ι 1) ≠ θ (ι 0) := by norm_num [θ,ι]
  let I := ambientIdeal θ ι
  let _ : I.IsPrime := by
    rw [show I = _ from ambientIdeal_pivots θ ι 0 1 distinct]
    apply partialIncidencePrime <;> simp
  let R := BiPoly 5 ⧸ I
  let q := Ideal.Quotient.mkₐ ℂ I
  let F := FractionRing R
  let f := IsScalarTower.toAlgHom ℂ R F
  let x (i : Fin 5) := f (q (X (.inl i)))
  let y (i : Fin 5) := f (q (X (.inr i)))
  let ev := aeval (R := ℂ) (fun _ : Fin 5 ⊕ Fin 5 => (1:ℂ))
  have kills : I ≤ RingHom.ker ev.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨c,hc,_,rfl⟩
    change ev (∑ i, C (c i)*productCoordinate i) = 0
    simpa [ev,productCoordinate] using hc
  let v := Ideal.Quotient.liftₐ I ev kills
  have axis (i : Fin 5 ⊕ Fin 5) : f (q (X i)) ≠ 0 := by
    intro zero
    have hz : q (X i) = 0 := (IsFractionRing.injective R F) (zero.trans (map_zero f).symm)
    have same := congrArg v hz
    change ev (X i) = v 0 at same
    simp [ev] at same
  have eqn (a b : ℕ) : (biHilbert x y a b:ℝ) =
      coneCutDifference (coneBoxCount 4 a b) [(2,1),(2,1),(2,1)] 0 0 := by
    have move := biHilbertScaledImage f (IsFractionRing.injective R F)
      (fun i => q (X (.inl i))) (fun i => q (X (.inr i))) x y 1 1 one_ne_zero one_ne_zero
      (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm) a b
    have piece := coneQuotientHilbert I a b
    change conePieceDimension I (a,b) =
      (biHilbert (fun i => q (X (.inl i))) (fun i => q (X (.inr i))) a b:ℝ) at piece
    rw [← move,← piece]
    simpa using incidenceHilbertFunction (h := 4) θ ι 0 1 distinct a b 0 0
  have count (a b : ℕ) : ambientWindowHilbertCount a b = biHilbert x y a b := by
    rw [ambientWindowHilbertCount,← eqn,Nat.floor_natCast]
  refine ⟨fun a b => (congrArg Nat.cast (count a b)).trans (eqn a b),?_,?_⟩
  · rw [count,biHilbert,biMonomialSpanPowers,pow_zero,pow_zero,one_mul,Submodule.one_eq_span,finrank_span_singleton one_ne_zero]
  · intro a b a' b' al bl
    rw [count,count]
    exact biHilbertMonoOfAxis x y 0 (axis (.inl 0)) (axis (.inr 0)) al bl

/-- Every actual ambient branch realizes the same finite Hilbert counts. -/
theorem ambientWindowHilbertCount_branch {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 5) (a b : ℕ) : ambientWindowHilbertCount a b = biHilbert D.a D.b a b := by
  rw [ambientWindowHilbertCount,← ambientHilbertFunction D (ambientBranchImageIdeal D dim),Nat.floor_natCast]

/-- A strict ambient threshold gives a common sufficiently large cutoff
for the finite filtered minors, with the exact local weight s₅. -/
theorem ambientWindowFiniteBudget (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h ξ w ρ : ℝ)
    (small : ξ < 1) (wp : 0 < w) (strict : ambientThreshold ((b:ℝ)/a) h ξ w < ρ) :
    ∀ᶠ m : ℕ in atTop, let A := m*a; let B := m*b
      let L := ambientWindowHilbertCount A B
      let order := ∑ k ∈ Icc 1 (min (A/2) B), ambientWindowHilbertCount (A-2*k) (B-k)
      0 < L ∧ (L:ℝ)*A*h-ambientWindowSaving L order ξ w < ρ*(monomialWeight 5 L:ℝ) := by
  let H := ambientWindowHilbertCount
  have mono {a b a' b'} (al : a ≤ a') (bl : b ≤ b') : H a b ≤ H a' b' := ambientCountData.2.2 al bl
  have rays : MovingHilbertRays 5 ambientVolume (fun _ => H) := by
    intro i j hi hj k hk
    have lim := (ambientDifferenceLimit i j hi hj).comp hk
    simpa only [H,ambientCountData.1,Function.comp_def,Nat.mul_comm i,Nat.mul_comm j,show Nat.factorial 5=120 from rfl,
      Nat.cast_ofNat] using lim
  have cont : Continuous (fun p : ℝ × ℝ => ambientVolume p.1 p.2) := by unfold ambientVolume; fun_prop
  have hom (c x y : ℝ) : ambientVolume (c*x) (c*y) = c^5*ambientVolume x y := by unfold ambientVolume; ring
  have positive {x y : ℝ} (xp : 0 < x) (yp : 0 < y) : 0 < ambientVolume x y := by unfold ambientVolume; positivity
  have ratio : 0 ≤ (1-ξ)/w := div_nonneg (by linarith) wp.le
  have factor : w*((1-ξ)/w)^(1/(5:ℝ)) = (w^4*(1-ξ))^(1/(5:ℝ)) := by
    rw [show w^4*(1-ξ) = w^5*((1-ξ)/w) by field_simp,Real.mul_rpow (pow_nonneg wp.le _) ratio]
    congr 1
    rw [one_div]
    simpa only [Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast wp.le (show (5:ℕ) ≠ 0 by decide)).symm
  have fits : jointThreshold 5 (ambientVolume 1 ((b:ℝ)/a)) h ξ (filtrationMean ambientVolume ((b:ℝ)/a)) w w < ρ := by
    unfold jointThreshold
    norm_num only [Nat.cast_ofNat] at *
    rw [factor]
    simpa only [ambientThreshold,show (1:ℝ)+1/5=6/5 by norm_num] using strict
  filter_upwards [movingJetCuttingMargin 5 (by decide) ambientVolume rays (fun _ {_ _ _ _} => mono)
    cont hom positive a b ha hb h ξ w w ρ small wp wp fits] with m estimate
  let A := m*a
  let B := m*b
  let L := H A B
  have nonempty : 0 < L := calc
    0 < ambientWindowHilbertCount 0 0 := by rw [ambientCountData.2.1]; decide
    _ ≤ L := mono (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨nonempty,?_⟩
  have coeff : w/((120:ℝ)*w^5*(1-ξ)) = 1/(120*w^4*(1-ξ)) := by
    field_simp [wp.ne',(sub_pos.mpr small).ne']
  unfold hilbertJetBudget at estimate
  dsimp only at estimate
  simp only [show Nat.factorial 5=120 from rfl,Nat.cast_ofNat,coeff] at estimate
  dsimp only [ambientWindowSaving,A,B,L,H]
  rw [Nat.cast_sum]
  have error : (ambientWindowHilbertCount (m*a) (m*b):ℝ)*(4*w+(1-ξ)+2) ≤
      (ambientWindowHilbertCount (m*a) (m*b):ℝ)*(5*w+(1-ξ)+2) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith only [estimate,error]

end
end SquareFreeQuintic
