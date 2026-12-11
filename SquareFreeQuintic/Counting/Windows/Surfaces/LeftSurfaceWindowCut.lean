/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.LeftLinearContactLimits
public import SquareFreeQuintic.Counting.Windows.Sections.LeftLinearWindowSection
public import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowThresholdPowers
public import SquareFreeQuintic.Counting.Windows.Budgets.LowWindowCertificate
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowCertificate

@[expose] public section
namespace SquareFreeQuintic
open Filter Set OAI.QuarticPowerFree
open scoped NumberField Topology
noncomputable section
universe u

/-- The actual cut from the order-four bound for a birational (1,2)
surface, at any strictly admissible height and prime product. -/
theorem surfaceLeftQuadraticSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hi lo ξ w ρ H J B : ℝ) (hξ₀ : 0≤ξ) (hξ : ξ<1) (hw : 0<w) (hH : 0<H) (hJ : 0<J) (hB : 0<B)
    (left right : Fin 5) (I : Fin 3 ↪ Fin 5) (axis : I 0=0) :
    let V := pairedVolume 2 1 2
    let t := (b:ℝ)/a
    jointThreshold 2 (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w (4*w) < ρ →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 2 → ∀ d : ℕ → ℕ, MixedDegrees Z 2 d →
      mixedVolume 2 d 1 1 ≤ bound → ∀ P : BiPoly 3, birationalSection Z I P 1 2 →
      pairedClassSampleSection T θ Z 2 a b m hi lo w ρ H J B X left right := by
  intro V t strict
  let θ₀ := fun i => T.σ i (θ:K)
  let W : Set (BiPoly 3 × ℝ × 𝓞 K) := {v | (bidegree v.1 1 2 ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A) ∧ birationalWindowRealized.{u} 2 1 2 θ₀ I v.1}
  have data (v) (hv : v ∈ W) := hv.1
  have contact (σ : gridCoefficientField K →+* ℂ) :
      ∀ v ∈ pairedRelationLimits (windowClearedEquation 1 2 (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
        (realizedWindowParameters 1 2 (windowCellEquations T σ I ξ W)),
        ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 2 => w)) m ≤ 4*w ∧ v m ≠ 0 := by
    obtain ⟨J₀,transport⟩ := conjugateBirationalWindowRealized.{u} (l := 1) (s := 2) T θ I σ
    apply surfaceLeftQuadraticLimitOrder.{u} θ₀ J₀ _ (max 1 (B^2)) _ _ (le_max_left ..) hw.le
    intro v hv
    obtain ⟨_,_,sc,upper⟩ := windowCellEquationBounds T σ I ξ B hξ₀ hB W data v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := (data v₀ h₀).2.2.2
    refine ⟨transport _ h₀.2,sc,fun i => ⟨?_,upper i⟩⟩
    exact (one_div_le_one_div_of_le (sq_pos_of_pos hB) (le_max_right 1 (B^2))).trans
      (by simpa only [one_div] using (balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I i.succ)).1)
  filter_upwards [pairedWindowCellSection.{u} T θ model 2 bound a b 1 1 2 (by decide) (Or.inl rfl) ha hb (by decide)
    hi lo ξ w (4*w) ρ H J B hξ₀ hξ hw (by positivity) hH hJ hB left right I axis 1 (by decide) W data contact] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots full d mixed bounded P sec
    S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P ≠ 0 := fun hz => sec.1.2.1 (hz ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨⟨sec.1.1,nz,one,A,ap,fun i => (bal i).1⟩,
    F,inferInstance,inferInstance,Z,funext roots,full,sec⟩
  let := pairedProjectionFinite Z 2 I full.1 full.2.1
  exact cutX F Z roots full.1 full.2.1 Module.finrank_pos d mixed bounded P sec.1 (by simpa using strict)
    S prime prod base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

/-- Both comparisons hold even after enlarging the height slightly.
This reserve allows a common degree cutoff on a whole interval. -/
theorem leftSurfaceDirectBudgets (h γ : ℝ) (height : h ≤ 0.5001) :
    jointThreshold 2 (pairedVolume 2 1 2 1 (1/2)) h 0 γ 0.15605 (4*0.15605) < 0.0837 ∧
    jointThreshold 2 (pairedVolume 2 1 3 1 (1/2)) h 0 γ 0.15605 (7*0.15605) < 0.0837 := by
  have go (s a : ℕ) (v q : ℝ) (pos : 0<a) (vol : 0 < pairedVolume 2 1 s 1 (1/2))
      (v₀ : 0≤v) (q₀ : 0≤q) (volume : v^2 ≤ pairedVolume 2 1 s 1 (1/2))
      (saving : q^2*(a*0.15605) ≤ 1) (margin : (1+1/(2:ℝ))*0.5001 < (0.0837+0.15605*q)*v) :
      jointThreshold 2 (pairedVolume 2 1 s 1 (1/2)) h 0 γ 0.15605 (a*0.15605) < 0.0837 := by
    simpa using windowThresholdFromPowers 2 _ h 0 γ 0.15605 (a*0.15605) 1 0.0837 0.5001 v q 1
      (by decide) vol (by positivity) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      v₀ q₀ zero_le_one volume (by simpa using saving) (by norm_num) (by simpa using height) (by simpa using margin)
  constructor
  · exact go 2 4 2.738 1.265 (by decide) (by norm_num [pairedVolume]) (by norm_num) (by norm_num)
      (by norm_num [pairedVolume]) (by norm_num) (by norm_num)
  · exact go 3 7 3.24 0.956 (by decide) (by norm_num [pairedVolume]) (by norm_num) (by norm_num)
      (by norm_num [pairedVolume]) (by norm_num) (by norm_num)

/-- The two direct rows have one degree cutoff for the whole low and
middle range. At each subsequent degree the starting scale is uniform in
the prime exponent, branch, row and finite sample. -/
theorem leftSurfaceDirectUniform {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (H J B : ℝ)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin 3 ↪ Fin 5) (axis : I 0=0) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y ∈ Icc (1:ℝ) 1.485, ∀ ρ : ℝ, 0.0837 ≤ ρ →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 2 →
      ∀ d : ℕ → ℕ, MixedDegrees Z 2 d → mixedVolume 2 d 1 1 ≤ bound → ∀ P : BiPoly 3,
      birationalSection Z I P 1 2 ∨ sectionEquation Z I P 1 3 →
      pairedClassSampleSection T θ Z 2 2 1 m y y 0.15605 ρ H J B X left right := by
  let cut := fun (_ : Unit) (m : ℕ) (X y : ℝ) => ∀ ρ : ℝ, 0.0837 ≤ ρ →
    ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 2 →
    ∀ d : ℕ → ℕ, MixedDegrees Z 2 d → mixedVolume 2 d 1 1 ≤ bound → ∀ P : BiPoly 3,
      birationalSection Z I P 1 2 ∨ sectionEquation Z I P 1 3 →
      pairedClassSampleSection T θ Z 2 2 1 m y y 0.15605 ρ H J B X left right
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice (s := Icc (1:ℝ) 1.485) isCompact_Icc cut (by
    intro x _
    let lo := x-0.0001
    let hi := x+0.0001
    let h := (hi+1/2*(5-2*lo))/5
    have height : h ≤ 0.5001 := by dsimp [h,lo,hi]; linarith
    have strict (s) := leftSurfaceDirectBudgets h (filtrationMean (pairedVolume 2 1 s) (1/2)) height
    refine ⟨(),Ioo lo hi,Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith),?_⟩
    filter_upwards [surfaceLeftQuadraticSection.{u} T θ model bound 2 1 (by decide) (by decide)
      hi lo 0 0.15605 0.0837 H J B (by norm_num) (by norm_num) (by norm_num) hH hJ hB left right I axis
      (by simpa only [Nat.cast_one,Nat.cast_ofNat] using (strict 2).1),
      leftLinearWindowSection.{u} T θ model 2 bound 2 1 1 3 (by decide) (Or.inl rfl) (by decide) (by decide)
        hi lo 0 0.15605 0.0837 H J B (by norm_num) (by norm_num) (by norm_num) hH hJ hB left right I axis 1
        (by decide)] with m quad cubic
    filter_upwards [quad,cubic,eventually_ge_atTop (1:ℝ)] with X q c hX y mem ρ hp F _ _ Z roots full d mixed bounded P sec
    apply pairedClassSampleSectionMono T θ Z 2 2 1 m hi lo y y _ 0.0837 ρ H J B X left right hX hH.le hJ.le mem.2.le mem.1.le hp
    rcases sec with bir | sectionEq
    · exact q F Z roots full d mixed bounded P bir
    · let := pairedProjectionFinite Z 2 I full.1 full.2.1
      apply c F Z roots full.1 full.2.1 Module.finrank_pos d mixed bounded P sectionEq
      simpa only [Nat.cast_one,Nat.cast_ofNat,Real.one_rpow,div_one,show 2*(3:ℝ)+1=7 by norm_num] using (strict 3).2)
  filter_upwards [uniform] with m good
  filter_upwards [good] with X actual y mem
  exact actual ⟨y,mem⟩

/-- The actual surface-stage exponents meet the uniform
direct cutoff at every nonnegative grid layer. -/
theorem leftSurfaceLayerCutoffs (y j : ℝ) (hj : 0≤j) (r : MiddleWindowRow) :
    0.0837 ≤ lowWindowLayerExponents y j 1 ∧ 0.0837 ≤ middleWindowLayerExponents r y j 1 := by
  constructor
  · change 0.0837 ≤ 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (y-1.16) 0+j
    linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ (0.0854-0.08385)/(1.2501-1.16)) (le_max_right (y-1.16) 0)]
  · change 0.0837 ≤ middleSurfaceExponent r.tSurface y+j
    have h : 0.0837 ≤ middleSurfaceExponent r.tSurface y := (le_max_left ..).trans (le_max_left ..)
    linarith


/-- Actual surface-stage cuts in the two counting budgets, including
both choices of window at the shared endpoint 1.2501. -/
theorem leftSurfaceWindowStages {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (H J B : ℝ)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin 3 ↪ Fin 5) (axis : I 0=0) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ y ∈ Icc (1:ℝ) 1.485, ∀ j : ℝ, 0≤j →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 2 →
      ∀ d : ℕ → ℕ, MixedDegrees Z 2 d → mixedVolume 2 d 1 1 ≤ bound → ∀ P : BiPoly 3,
      let cut := fun ρ => pairedClassSampleSection T θ Z 2 2 1 m y y 0.15605 ρ H J B X left right
      (y ≤ 1.2501 → birationalSection Z I P 1 2 → cut (lowWindowLayerExponents y j 1)) ∧
      (1.2501 ≤ y → birationalSection Z I P 1 2 ∨ sectionEquation Z I P 1 3 →
        ∀ i : Fin 9, cut (middleWindowLayerExponents (middleWindowRows i) y j 1)) := by
  filter_upwards [leftSurfaceDirectUniform.{u} T θ model bound H J B hH hJ hB left right I axis] with m degree
  filter_upwards [degree] with X cuts y hy j hj F _ _ Z roots full d mixed bounded P
  constructor
  · intro _ sec
    exact cuts y hy _ (leftSurfaceLayerCutoffs y j hj (middleWindowRows 0)).1 F Z roots full d mixed bounded P (Or.inl sec)
  · intro _ sec i
    exact cuts y hy _ (leftSurfaceLayerCutoffs y j hj (middleWindowRows i)).2 F Z roots full d mixed bounded P sec

end
end SquareFreeQuintic
