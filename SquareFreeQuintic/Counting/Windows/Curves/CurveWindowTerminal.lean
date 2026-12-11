/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveWindowClass
import SquareFreeQuintic.Counting.Curves.CurveConicEndpoint
public import SquareFreeQuintic.Counting.Curves.CurveEndpointCounts
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow
import Mathlib.Tactic

/-! The low and middle counting-tree rows of dimension one. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Both curve budgets include the base horizontal term and a full grid layer. -/
theorem lowMiddleCurveBaseBudget (row : LowMiddleWindowRow) (η j : ℝ) :
    0.62551/8+j ≤ windowParentRowExponents row η j 0 := by
  cases row with
  | low =>
    let U := leftWindowGridWeight η
    let V := leftWindowGridWeight (5-2*η)
    have height : 2*U+V=0.62551 := by dsimp [U,V,leftWindowGridWeight]; ring
    change 0.62551/8+j ≤ max ((2*U+V)/8) (min U (V/5)+0.000001)+j
    rw [height]
    exact add_le_add (le_max_left ..) le_rfl
  | middle i =>
    have floor : (0.0837:ℝ) ≤ middleSurfaceExponent (middleWindowRows i).tSurface η :=
      (le_max_left ..).trans (le_max_left ..)
    exact add_le_add ((by norm_num : (0.62551:ℝ)/8 ≤ 0.0837).trans floor) le_rfl

/-- Curves of horizontal degree at least eight fit the first stage in both
windows. The cumulative prime-product reserve supplies the strict margin. -/
theorem lowMiddleCurveHorizontalThreshold (row : LowMiddleWindowRow) (η j : ℝ) (hj : 0 ≤ j)
    (d : ℕ → ℕ) (horizontal : 8 ≤ 2*d 0+d 1) :
    shortLatticeThreshold 1 d (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j) (1/2) ≤
      windowParentRowExponents row η j 0 := by
  let U := leftWindowGridWeight η
  let V := leftWindowGridWeight (5-2*η)
  have hdeg : (8:ℝ) ≤ 2*(d 0:ℝ)+(d 1:ℝ) := by exact_mod_cast horizontal
  have vol : 0 < mixedVolume 1 d 1 (1/2) := by
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose]
    linarith
  have eqn : mixedVolume 1 d 2 1 = 2*(d 0:ℝ)+(d 1:ℝ) := by
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose]
    ring
  have positive : 0 ≤ 2*(U+j)+(V+j) := by
    dsimp [U,V,leftWindowGridWeight]
    linarith
  rw [shortLatticeThresholdHalf 1 (by decide) d _ _ vol,eqn]
  norm_num only [Nat.cast_one,div_one,Real.rpow_one]
  calc
    _ ≤ (2*(U+j)+(V+j))/8 := div_le_div_of_nonneg_left positive (by norm_num) hdeg
    _ ≤ 0.62551/8+j := by dsimp [U,V,leftWindowGridWeight]; linarith
    _ ≤ _ := lowMiddleCurveBaseBudget row η j

/-- Forgetting the grid restrictions preserves the curve-pair equations. -/
theorem curveGridClassPairs_subset_pairs {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L)
    (μ m : ℕ) (A C X P : ℝ) (mesh : ℕ) (l b : Fin 5) (c d : Fin 4 → ℤ)
    (S : Finset ℕ) (base : PrimitiveGridBlock × PrimitiveGridBlock) :
    curveGridClassPairs T D σ θ μ m A C X P mesh l b c d S base ⊆ curvePairs D σ θ μ m A C X P := by
  rintro q ⟨lo,hi,pr,pl,pu,α,β,inc,norm,compare,on,_⟩
  exact ⟨lo,hi,pr,pl,pu,α,β,inc,norm,compare,on⟩

set_option maxHeartbeats 1000000 in
/-- The terminal rows of horizontal degree below eight in the low and
middle windows. The global single-pole inputs have already been charged.
Only the degree-five cofactor row uses the additional forbidden integer. -/
theorem lowMiddleCurveSmallHorizontalPairs
    {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f : IntPoly) (degree : 3 ≤ f.natDegree) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x)
    (μ m cap : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 1 ≤ A) (hC : 0 < C) (hε : 0 < ε) :
    ∃ (B : ℝ) (N : ℕ), 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ η (row : LowMiddleWindowRow),
      windowParentRowContains row η →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f=f → D.θ=(fun i => σ i (θ:L)) → Algebra.trdeg ℂ K=1 → MixedDegrees D 1 d →
      d 0+d 1≤cap → 2*d 0+d 1<8 →
      ∃ bad : ℤ, bad≠0 ∧ |(bad:ℝ)|≤X^N ∧
      ∀ (mesh : ℕ) (l b : Fin 5) (c v : Fin 4 → ℤ), 0 < mesh →
      let j := (gridLayerIndex mesh X (4*0.15605) 0.00001 c v:ℝ)*0.00001
      ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) →
      IsCoprime ((∏ p ∈ S,p:ℕ):ℤ) bad →
      X^(windowParentRowExponents row η j 0) ≤ ((∏ p ∈ S,p:ℕ):ℝ) →
      ∀ base, ({q ∈ curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l b c v S base |
        q.1 ∉ exceptionalCurveInputs f θ σ μ m A C X}.ncard:ℝ) ≤ B*X^ε := by
  classical
  obtain ⟨E,Epos,endpoint⟩ := curveEndpoint f θ model σ μ m cap hμ hm A C ε hA hC hε
  obtain ⟨Q,Qpos,conic⟩ := curveConicGridClassBound f θ model σ μ m hμ hm A C ε
    (zero_le_one.trans hA) hC.le hε
  obtain ⟨L₀,N,Lpos,left⟩ := curveLeftWindowClassBound T f degree θ model σ ord μ m hμ hm A C ε
    (zero_le_one.trans hA) hC hε
  let B := max E (max Q L₀)
  have hE : E ≤ B := le_max_left ..
  have hQ : Q ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hL : L₀ ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,N,Epos.trans_le hE,?_⟩
  filter_upwards [endpoint,conic,left,eventually_gt_atTop (1:ℝ)] with X endpoint conic left hX
  intro η row window K _ _ D d poly roots dim mixed capBound small
  obtain ⟨lo,hi⟩ := lowMiddleWindowRowRange row window
  have powNonneg : 0 ≤ X^ε := Real.rpow_nonneg (zero_le_one.trans hX.le) _
  have plo : X ≤ X^η := (Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hX.le lo)
  have phi : X^η ≤ X^(5/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
  by_cases five : d 0=1 ∧ d 1=5
  · obtain ⟨bad,live,height,count⟩ := left η lo hi D d poly mixed five.1 five.2
    refine ⟨bad,live,height,?_⟩
    intro mesh l b c v mpos j S primes cop product base
    have stage : (η≤1.2501 ∧ lowWindowLayerExponents η j 0≤windowParentRowExponents row η j 0) ∨
        (1.2501≤η ∧ ∃ r : MiddleWindowRow, middleWindowLayerExponents r η j 0≤windowParentRowExponents row η j 0) := by
      cases row with
      | low => exact Or.inl ⟨window.2,le_rfl⟩
      | middle i =>
        have mid := middleWindowRowSide i window
        have lower : 1.2501 ≤ η := by
          split at mid
          · linarith only [mid.1]
          · exact mid.1
        exact Or.inr ⟨lower,⟨middleWindowRows i,le_rfl⟩⟩
    have bound := count mesh l b c v mpos S primes cop _ stage product base
    have finite : (curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l b c v S base).Finite :=
      (curvePairsFinite ..).subset (curveGridClassPairs_subset_pairs ..)
    have sub : {q ∈ curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l b c v S base |
        q.1 ∉ exceptionalCurveInputs f θ σ μ m A C X} ⊆
        curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l b c v S base := fun _ h => h.1
    exact ((Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard sub finite)).trans
      (bound.trans (mul_le_mul_of_nonneg_right hL powNonneg))
  · refine ⟨1,one_ne_zero,by simpa using one_le_pow₀ (n := N) hX.le,?_⟩
    intro mesh l b c v mpos j S primes cop product base
    let all := curvePairs D σ θ μ m A C X (X^η)
    let grid := curveGridClassPairs T D σ θ μ m A C X (X^η) mesh l b c v S base
    let ordinary := {q ∈ grid | q.1 ∉ exceptionalCurveInputs f θ σ μ m A C X}
    have sub : grid ⊆ all := curveGridClassPairs_subset_pairs ..
    have finite : all.Finite := curvePairsFinite ..
    have ordinarySub : ordinary ⊆ grid := fun _ h => h.1
    have transfer (bound : (all.ncard:ℝ) ≤ E*X^ε) : (ordinary.ncard:ℝ) ≤ B*X^ε :=
      ((Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard (ordinarySub.trans sub) finite)).trans
        (bound.trans (mul_le_mul_of_nonneg_right hE powNonneg))
    obtain ⟨constant,linear,subSix⟩ := endpoint (X^η) plo phi K D d poly roots dim mixed capBound
    by_cases fixed : d 0=0 ∨ d 1=0
    · exact transfer ((constant fixed).trans (le_mul_of_one_le_right Epos.le (Real.one_le_rpow hX.le hε.le)))
    by_cases tiny : 2*d 0+d 1<6
    · exact transfer (subSix tiny)
    by_cases one : d 0=1 ∨ d 1=1
    · rcases linear one with ordinaryCount | ⟨pole,degreeConstraint,_⟩
      · exact transfer ordinaryCount
      · have a : d 0=1 := by omega
        have b₄ : d 1=4 := by omega
        have empty : ordinary=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro u mem
          exact mem.2 ⟨X^η,u.2,K,inferInstance,inferInstance,D,d,plo,phi,poly,roots,dim,mixed,a,b₄,pole,sub mem.1⟩
        change (ordinary.ncard:ℝ) ≤ B*X^ε
        rw [empty]
        simpa using (mul_nonneg (Epos.le.trans hE) powNonneg)
    · have two : d 0=2 := by omega
      have lower : 2≤d 1 := by omega
      have upper : d 1≤3 := by omega
      have estimate := conic (X^η) plo phi D d poly dim mixed two lower upper T mesh l b c v S base
      exact ((Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard ordinarySub (finite.subset sub))).trans
        (estimate.trans (mul_le_mul_of_nonneg_right hQ powNonneg))

end
end SquareFreeQuintic
