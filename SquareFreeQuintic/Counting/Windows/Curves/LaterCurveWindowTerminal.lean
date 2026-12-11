/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveWindowTerminal
public import SquareFreeQuintic.Counting.Windows.Fivefolds.LaterAmbientWindowParent
import SquareFreeQuintic.Counting.Curves.CurveConicEndpoint

/-! The horizontal and low-degree curve comparisons. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

def laterCurveMinDegree : LaterWindowRow → ℕ
  | .centralLeft | .centralRight => 7
  | .rightEndpoint => 6

def laterCurveLinearRow (row : LaterWindowRow) (d : ℕ → ℕ) : Prop :=
  row ≠ .rightEndpoint ∧ d 0=1 ∧ (d 1=4 ∨ d 1=5)

theorem laterWindowRange (row : LaterWindowRow) {η : ℝ} (mem : η ∈ laterWindowInterval row) :
    1 ≤ η ∧ η ≤ 5/2 := by
  cases row
  · have l : (1.485:ℝ) ≤ η := mem.1
    have r : η ≤ (1.5:ℝ) := mem.2
    constructor <;> linarith only [l,r]
  · have l : (1.5:ℝ) ≤ η := mem.1
    have r : η ≤ (5:ℝ)/3 := mem.2
    constructor <;> linarith only [l,r]
  · have l : (5:ℝ)/3 ≤ η := mem.1
    have r : η ≤ (2.10:ℝ) := mem.2
    constructor <;> linarith only [l,r]

/-- The sum of the two short-coordinate heights on the
half ray fits the curve threshold at every grid layer. -/
theorem laterCurveHorizontalBudget (row : LaterWindowRow) (η j : ℝ) (hj : 0 ≤ j) :
    (1-3*(4*laterWindowGridWidth row)/5+0.00003+3*j)/(laterCurveMinDegree row:ℝ) ≤
      laterWindowExponents row η j 0 := by
  cases row
  · change (1-3*(4*0.152)/5+0.00003+3*j)/7 ≤ 0.091+j/2
    linarith only [hj]
  · change (1-3*(4*0.15)/5+0.00003+3*j)/7 ≤ 0.092+j/2
    linarith only [hj]
  · change (1-3*(4*0.125)/5+0.00003+3*j)/6 ≤ 0.118+j/2
    linarith only [hj]

set_option maxHeartbeats 1200000 in
/-- A small curve class in a later window has a uniform counting bound.
The two central left-linear rows use the original grid class and choose
their extra forbidden integer before any residue primes. -/
theorem laterCurveTerminal
    {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f : IntPoly) (degree : 3 ≤ f.natDegree) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x)
    (μ m cap : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 1 ≤ A) (hC : 0 < C) (hε : 0 < ε) :
    ∃ (B : ℝ) (N : ℕ), 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ η (row : LaterWindowRow),
      η ∈ laterWindowInterval row →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f=f → D.θ=(fun i => σ i (θ:L)) → Algebra.trdeg ℂ K=1 → MixedDegrees D 1 d →
      d 0+d 1≤cap → (2*d 0+d 1<laterCurveMinDegree row ∨ laterCurveLinearRow row d) →
      ∃ bad : ℤ, bad≠0 ∧ |(bad:ℝ)|≤X^N ∧
      ∀ (mesh : ℕ) (l b : Fin 5) (c v : Fin 4 → ℤ), 0 < mesh →
      let j := (gridLayerIndex mesh X (4*laterWindowGridWidth row) 0.00001 c v:ℝ)*0.00001
      ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) →
      IsCoprime ((∏ p ∈ S,p:ℕ):ℤ) bad →
      X^(laterWindowExponents row η j 0) ≤ ((∏ p ∈ S,p:ℕ):ℝ) →
      ∀ base, ((curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l b c v S base).ncard:ℝ) ≤ B*X^ε := by
  classical
  obtain ⟨E,ep,endpoint⟩ := curveEndpoint f θ model σ μ m cap hμ hm A C ε hA hC hε
  obtain ⟨Q,qp,conic⟩ := curveConicGridClassBound f θ model σ μ m hμ hm A C ε
    (zero_le_one.trans hA) hC.le hε
  obtain ⟨L₀,N,lp,linear⟩ := curveCentralWindowClassBound T f degree θ model σ ord μ m hμ hm A C ε
    (zero_le_one.trans hA) hC hε
  let B := max E (max Q L₀)
  have eB : E ≤ B := le_max_left ..
  have qB : Q ≤ B := (le_max_left ..).trans (le_max_right ..)
  have lB : L₀ ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,N,ep.trans_le eB,?_⟩
  filter_upwards [endpoint,conic,linear,eventually_gt_atTop (1:ℝ)] with X endpoint conic linear hX
  intro η row window K _ _ D d df roots dim mixed capBound terminal
  obtain ⟨lo,hi⟩ := laterWindowRange row window
  have scale := Real.rpow_nonneg (zero_le_one.trans hX.le) ε
  have plo : X ≤ X^η := (Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hX.le lo)
  have phi : X^η ≤ X^(5/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hX.le hi
  by_cases central : laterCurveLinearRow row d
  · let ω := 4*laterWindowGridWidth row
    let ρ := laterWindowExponents row η 0 0
    have rowData : (1.485≤η ∧ η≤1.5 ∧ ω=0.608 ∧ ρ=0.091) ∨
        (1.5≤η ∧ η≤5/3 ∧ ω=0.6 ∧ ρ=0.092) := by
      cases row
      · exact Or.inl ⟨window.1,window.2,by norm_num [ω,laterWindowGridWidth],
          by norm_num [ρ,laterWindowExponents,centralLeftLayerExponents]⟩
      · exact Or.inr ⟨window.1,window.2,by norm_num [ω,laterWindowGridWidth],
          by norm_num [ρ,laterWindowExponents,centralRightLayerExponents]⟩
      · exact (central.1 rfl).elim
    obtain ⟨bad,live,height,count⟩ := linear η η ω ρ lo (by norm_num) rowData D d df mixed central.2.1 central.2.2
    refine ⟨bad,live,height,?_⟩
    intro mesh l b c v mp j S primes cop product base
    have exponent : ρ+j/2 = laterWindowExponents row η j 0 := by
      cases row
      · change 0.091+(0:ℝ)/2+j/2=0.091+j/2
        ring
      · change 0.092+(0:ℝ)/2+j/2=0.092+j/2
        ring
      · exact (central.1 rfl).elim
    rw [←exponent] at product
    exact (count mesh l b c v mp S primes cop product base).trans (mul_le_mul_of_nonneg_right lB scale)
  · have small : 2*d 0+d 1 < laterCurveMinDegree row := terminal.resolve_right central
    refine ⟨1,one_ne_zero,by simpa using one_le_pow₀ (n := N) hX.le,?_⟩
    intro mesh l b c v mp j S primes cop product base
    let all := curvePairs D σ θ μ m A C X (X^η)
    let grid := curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l b c v S base
    have sub : grid ⊆ all := curveGridClassPairs_subset_pairs ..
    have transfer (bound : (all.ncard:ℝ) ≤ E*X^ε) : (grid.ncard:ℝ) ≤ B*X^ε :=
      ((Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard sub (curvePairsFinite ..))).trans
        (bound.trans (mul_le_mul_of_nonneg_right eB scale))
    obtain ⟨fixed,_,subSix⟩ := endpoint (X^η) plo phi K D d df roots dim mixed capBound
    by_cases zero : d 0=0 ∨ d 1=0
    · exact transfer ((fixed zero).trans (le_mul_of_one_le_right ep.le (Real.one_le_rpow hX.le hε.le)))
    by_cases tiny : 2*d 0+d 1<6
    · exact transfer (subSix tiny)
    have side : row ≠ .rightEndpoint := by
      intro right
      subst row
      exact tiny (by simpa [laterCurveMinDegree] using small)
    have dsix : 2*d 0+d 1=6 := by
      have bound : laterCurveMinDegree row ≤ 7 := by cases row <;> decide
      omega
    have two : d 0=2 := by
      by_contra ne
      have left : d 0=1 := by omega
      have right : d 1=4 := by omega
      exact central ⟨side,left,Or.inl right⟩
    have right : d 1=2 := by omega
    exact (conic (X^η) plo phi D d df dim mixed two right.ge (by omega) T mesh l b c v S base).trans
      (mul_le_mul_of_nonneg_right qB scale)

end
end SquareFreeQuintic
