/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveGridClass
public import SquareFreeQuintic.Counting.Windows.Budgets.LowWindowCertificate
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowCertificate

/-! The (1,5) class endpoint at the actual curve stages. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The first entries of the low and middle five-stage budgets pay for
the degree-five cofactor curves throughout their respective intervals. -/
theorem curveLeftWindowClassBound {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f : IntPoly) (degree : 3≤f.natDegree) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (A C ε : ℝ) (hA : 0≤A) (hC : 0<C) (pos : 0<ε) :
    ∃ (B : ℝ) (N : ℕ),0 < B ∧ ∀ᶠ X : ℝ in atTop,∀ η : ℝ,1≤η → η≤1.485 →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (deg : ℕ → ℕ),
      D.f=f → MixedDegrees D 1 deg → deg 0=1 → deg 1=5 →
      ∃ bad : ℤ,bad≠0 ∧ |(bad:ℝ)|≤X^N ∧
      ∀ (mesh : ℕ) (l r : Fin 5) (c d : Fin 4 → ℤ),0 < mesh →
      let j := (gridLayerIndex mesh X (4*0.15605) 0.00001 c d:ℝ)*0.00001
      ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) → let q := ∏ p∈S,p
      IsCoprime (q:ℤ) bad → ∀ ρ : ℝ,
      ((η≤1.2501 ∧ lowWindowLayerExponents η j 0≤ρ) ∨
        (1.2501≤η ∧ ∃ row : MiddleWindowRow,middleWindowLayerExponents row η j 0≤ρ)) →
      X^ρ≤(q:ℝ) → ∀ base,((curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l r c d S base).ncard:ℝ)≤B*X^ε := by
  obtain ⟨B,N,pB,all⟩ := curveGridClassBound T f degree θ model σ ord μ m 5 hμ hm A C ε 0.000001 hA hC pos (by norm_num)
  refine ⟨B,N,pB,?_⟩
  filter_upwards [all,eventually_gt_atTop (1:ℝ)] with X all one η low high K _ _ D deg df mixed linear five
  have xp := zero_lt_one.trans one
  have lo : X≤X^η := (Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one.le low)
  have hi : X^η≤X^(5/2:ℝ) := Real.rpow_le_rpow_of_exponent_le one.le (by linarith)
  obtain ⟨bad,nz,bound,count⟩ := all _ lo hi D deg df mixed linear (by omega) (by omega)
  refine ⟨bad,nz,bound,?_⟩
  intro mesh l r c d pm j S prime q good ρ stage product base
  have left : (X^η)^(1/5:ℝ)≤X^(η/5) := by rw [←Real.rpow_mul xp.le,div_eq_mul_inv η]; norm_num
  have right : X*(X^η)^(-2/5:ℝ)≤X^((5-2*η)/5) := by
    rw [←Real.rpow_mul xp.le,show (5-2*η)/5=1+η*(-2/5) by ring,Real.rpow_add xp,Real.rpow_one]
  have jpos : 0≤j := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
  have jle : j≤4*0.15605/5 := by
    have h := (gridLayerIndex_spec mesh one (by norm_num : 0≤(4*0.15605:ℝ)) (by norm_num : 0<(0.00001:ℝ)) c d).1
    have size : (gridLayerIndex mesh X (4*0.15605) 0.00001 c d:ℝ)≤⌊(4*0.15605/5:ℝ)/0.00001⌋₊ := by exact_mod_cast h
    have bound := size.trans (Nat.floor_le (by norm_num))
    exact (le_div_iff₀ (by norm_num : 0<(0.00001:ℝ))).mp bound
  let U := leftWindowGridWeight η
  let V := leftWindowGridWeight (5-2*η)
  have compare : min (U+j) ((V+j)/5)+0.000001≤ρ := by
    rcases stage with ⟨_,budget⟩|⟨start,row,budget⟩
    · change max _ (min U (V/5)+0.000001)+j≤ρ at budget
      have charged := (add_le_add (le_max_right ..) (le_refl j)).trans budget
      rcases le_total U (V/5) with h|h
      · rw [min_eq_left h] at charged
        linarith [min_le_left (U+j) ((V+j)/5)]
      · rw [min_eq_right h] at charged
        linarith [min_le_right (U+j) ((V+j)/5)]
    · change middleSurfaceExponent row.tSurface η+j≤ρ at budget
      have floor : 0.0837 ≤ middleSurfaceExponent row.tSurface η := (le_max_left ..).trans (le_max_left ..)
      calc
        _ ≤ (V+j)/5+0.000001 := add_le_add (min_le_right ..) le_rfl
        _ ≤ 0.0837+j := by dsimp only [V,leftWindowGridWeight]; linarith only [start,jpos]
        _ ≤ ρ := (add_le_add floor (le_refl j)).trans budget
  have eqU : (η-4*0.15605)/5+j+0.00001=U+j := by dsimp [U,leftWindowGridWeight]; ring
  have eqV : ((5-2*η)-4*0.15605)/5+j+0.00001=V+j := by dsimp [V,leftWindowGridWeight]; ring
  have exps : 0≤U+j ∧ U+j≤1 ∧ 0≤V+j := by
    refine ⟨?_,?_,?_⟩ <;> dsimp only [U,V,leftWindowGridWeight] <;> linarith only [low,high,jpos,jle]
  apply count mesh l r c d (4*0.15605) 0.00001 η (5-2*η) pm (by norm_num) (by norm_num) left right
    (eqU.symm ▸ exps.1) (eqU.symm ▸ exps.2.1) (eqV.symm ▸ exps.2.2) S prime good _ base
  change X^(min ((η-4*0.15605)/5+j+0.00001) (((5-2*η-4*0.15605)/5+j+0.00001)/(deg 1))+0.000001)≤(q:ℝ)
  rw [eqU,eqV,five]
  exact (Real.rpow_le_rpow_of_exponent_le one.le compare).trans product

/-- For the windows around 3/2 and their right extension, the degree-four
and degree-five cases both fit the curve stage with half a layer. -/
theorem curveCentralWindowClassBound {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f : IntPoly) (degree : 3≤f.natDegree) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (A C ε : ℝ) (hA : 0≤A) (hC : 0<C) (pos : 0<ε) :
    ∃ (B : ℝ) (N : ℕ),0 < B ∧ ∀ᶠ X : ℝ in atTop,∀ η a ω ρ : ℝ,
      1≤η → |η-a|≤0.0001 →
      ((1.485≤a ∧ a≤1.5 ∧ ω=0.608 ∧ ρ=0.091) ∨ (1.5≤a ∧ a≤5/3 ∧ ω=0.6 ∧ ρ=0.092)) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (deg : ℕ → ℕ),
      D.f=f → MixedDegrees D 1 deg → deg 0=1 → (deg 1=4 ∨ deg 1=5) →
      ∃ bad : ℤ,bad≠0 ∧ |(bad:ℝ)|≤X^N ∧ ∀ (mesh : ℕ) (l r : Fin 5) (c d : Fin 4 → ℤ),0 < mesh →
      let j := (gridLayerIndex mesh X ω 0.00001 c d:ℝ)*0.00001
      ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) → let q := ∏ p∈S,p
      IsCoprime (q:ℤ) bad → X^(ρ+j/2)≤(q:ℝ) →
      ∀ base,((curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l r c d S base).ncard:ℝ)≤B*X^ε := by
  obtain ⟨B,N,pB,all⟩ := curveGridClassBound T f degree θ model σ ord μ m 5 hμ hm A C ε 0.000001 hA hC pos (by norm_num)
  refine ⟨B,N,pB,?_⟩
  filter_upwards [all,eventually_gt_atTop (1:ℝ)] with X all one η a ω ρ low near window K _ _ D deg df mixed lin hb
  obtain ⟨lower,upper⟩ := abs_le.mp near
  have arange : 1.485≤a ∧ a≤5/3 ∧ 0.6≤ω ∧ ω≤0.608 ∧ 0.091≤ρ := by
    rcases window with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨bad,nz,bound,count⟩ := all (X^η) ((Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one.le low))
    (Real.rpow_le_rpow_of_exponent_le one.le (by linarith [arange.2.1])) D deg df mixed lin (by omega) (by omega)
  refine ⟨bad,nz,bound,?_⟩
  intro mesh l r c d pm j S prime q good product base
  have xp := zero_lt_one.trans one
  have left : (X^η)^(1/5:ℝ)≤X^((a+0.0001)/5) := by
    rw [←Real.rpow_mul xp.le]
    exact Real.rpow_le_rpow_of_exponent_le one.le (by linarith)
  have right : X*(X^η)^(-2/5:ℝ)≤X^((5-2*a+0.0002)/5) := by
    rw [←Real.rpow_mul xp.le,show (5-2*a+0.0002)/5=1+(-2*a+0.0002)/5 by ring,Real.rpow_add xp,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one.le (by linarith)) xp.le
  have jpos : 0≤j := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
  have pw : 0≤ω := by linarith [arange.2.2.1]
  have jle : j≤ω/5 := by
    have h := (gridLayerIndex_spec mesh one pw (by norm_num : 0<(0.00001:ℝ)) c d).1
    have size : (gridLayerIndex mesh X ω 0.00001 c d:ℝ)≤⌊(ω/5)/0.00001⌋₊ := by exact_mod_cast h
    have bound := size.trans (Nat.floor_le (by positivity))
    exact (le_div_iff₀ (by norm_num : 0<(0.00001:ℝ))).mp bound
  let U := (a+0.0001-ω)/5+j+0.00001
  let V := (5-2*a+0.0002-ω)/5+j+0.00001
  have exps : 0≤U ∧ U≤1 ∧ 0≤V := by
    refine ⟨?_,?_,?_⟩ <;> dsimp only [U,V] <;> linarith [arange.1,arange.2.1,arange.2.2.2.1]
  have compare : min U (V/(deg 1))+0.000001≤ρ+j/2 := by
    have h := min_le_right U (V/(deg 1))
    apply le_trans (add_le_add h (le_refl _))
    dsimp only [V]
    rcases hb with h|h <;> rw [h] <;> norm_num <;> linarith [arange.1,arange.2.2.1,arange.2.2.2.2]
  exact count mesh l r c d ω 0.00001 (a+0.0001) (5-2*a+0.0002) pm pw (by norm_num) left right
    exps.1 exps.2.1 exps.2.2 S prime good ((Real.rpow_le_rpow_of_exponent_le one.le compare).trans product) base

end
end SquareFreeQuintic
