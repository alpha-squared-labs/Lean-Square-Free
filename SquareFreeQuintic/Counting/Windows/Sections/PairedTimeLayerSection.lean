/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection
public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLimit

/-! Application of the layered contact bound to the actual good-class matrix. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- Spatial interpolation in each surviving time layer gives for
the actual conjugate equations. A lower bound on the ratio
field degree fixes the number of independent groups of columns. -/
theorem pairedTimeLayerWindowSectionWithGroups {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b l s c : ℕ) (cp : 0 < c)
    (hr : r=2 ∨ r=3) (ha : 0<a) (hb : 0<b) (ls : 0<l+s)
    (hi lo ξ w D ρ H J B : ℝ) (hξ₀ : 0≤ξ) (hξ : ξ<1) (hw : 0<w) (hD : 0<D)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0=0)
    (d : WindowTimeOrder l s → ℕ)
    (fit : ∀ k, Interpolates (r+1) (l-2*k.val) (s-k.val) (d k) ∨ Interpolates r (l-2*k.val) (s-k.val) (d k))
    (weight : ∀ k, (k.val:ℝ)*(1-ξ)+(d k:ℝ)*w ≤ D) :
    let V := pairedVolume r l s
    let t := (b:ℝ)/a
    jointThreshold r (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w D/(c:ℝ)^(1/(r:ℝ)) < ρ →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), (∀ k,Z.θ k=T.σ k (θ:K)) →
      Algebra.trdeg ℂ F=r → Algebra.trdeg ℂ (blockField Z.a)=r → c ≤ Module.finrank (pairedField Z I) F →
      ∀ (δ : ℕ → ℕ), MixedDegrees Z r δ → mixedVolume r δ 1 1 ≤ bound →
      ∀ P : BiPoly (r+1), sectionEquation Z I P l s →
        pairedClassSampleSection T θ Z r (m*a+(c-1)) (m*b+(c-1)) 1 hi lo w ρ H J B X left right := by
  intro V t strict
  let W : Set (BiPoly (r+1) × ℝ × 𝓞 K) := {v | bidegree v.1 l s ∧ v.1≠0 ∧ 1≤v.2.1 ∧
    ∃ A : ℝ, 0<A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A}
  let L := max 1 (B^2)
  have contact (σ : gridCoefficientField K →+* ℂ) :
      ∀ v ∈ pairedRelationLimits (windowClearedEquation l s (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
        (realizedWindowParameters l s (windowCellEquations T σ I ξ W)),
        ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin r => w)) m ≤ D ∧ v m≠0 := by
    apply windowTimeLayerLimitOrderOfInterpolation _ _ _ _ L (le_max_left ..) hw.le d fit weight
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨_,_,scale,upper⟩ := windowCellEquationBounds T σ I ξ B hξ₀ hB W (fun _ h => h) v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := h₀.2.2.2
    refine ⟨scale,fun j => ⟨?_,upper j⟩⟩
    change 1/L ≤ ‖gridConjugateRatio T σ v₀.2.2 (I j.succ)‖
    exact (one_div_le_one_div_of_le (sq_pos_of_pos hB) (le_max_right 1 (B^2))).trans
      (by simpa only [one_div] using (balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I j.succ)).1)
  let j : Fin (r+1) := ⟨1,by omega⟩
  have diff : 0≠j := fun eq => by have := congrArg Fin.val eq; simp [j] at this
  filter_upwards [pairedWindowCellSection.{u} T θ model r bound a b c l s cp hr ha hb ls
    hi lo ξ w D ρ H J B hξ₀ hξ hw hD hH hJ hB left right I axis j diff W (fun _ h => h) contact] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots dim dimA rank md mixed bounded P sec
    S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P≠0 := fun h => sec.2.1 (h ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨sec.1,nz,one,A,ap,fun i => (bal i).1⟩
  let := pairedProjectionFinite Z r I dim dimA
  simpa only [Nat.one_mul] using cutX F Z roots dim dimA rank md mixed bounded P sec strict
    S prime prod base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

/-- The one-group form of the layered contact cut. -/
theorem pairedTimeLayerWindowSectionOfInterpolation {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b l s : ℕ)
    (hr : r=2 ∨ r=3) (ha : 0<a) (hb : 0<b) (ls : 0<l+s)
    (hi lo ξ w D ρ H J B : ℝ) (hξ₀ : 0≤ξ) (hξ : ξ<1) (hw : 0<w) (hD : 0<D)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0=0)
    (d : WindowTimeOrder l s → ℕ)
    (fit : ∀ k, Interpolates (r+1) (l-2*k.val) (s-k.val) (d k) ∨ Interpolates r (l-2*k.val) (s-k.val) (d k))
    (weight : ∀ k, (k.val:ℝ)*(1-ξ)+(d k:ℝ)*w ≤ D) :
    let V := pairedVolume r l s
    let t := (b:ℝ)/a
    jointThreshold r (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w D < ρ →
      pairedImageCellCut.{u} T θ r bound a b l s hi lo w ρ H J B left right I := by
  intro V t strict
  have grouped := pairedTimeLayerWindowSectionWithGroups.{u} T θ model r bound a b l s 1 (by decide)
    hr ha hb ls hi lo ξ w D ρ H J B hξ₀ hξ hw hD hH hJ hB left right I axis d fit weight
    (by simpa only [Nat.cast_one,Real.one_rpow,div_one] using strict)
  unfold pairedImageCellCut pairedImageDegreeCut
  filter_upwards [grouped] with m atDegree
  filter_upwards [atDegree] with X cut F _ _ Z roots dim dimA δ mixed bounded P sec
  let _ := pairedProjectionFinite Z r I dim dimA
  simpa only [Nat.sub_self,Nat.add_zero,pairedClassSampleSection,Nat.one_mul] using
    cut F Z roots dim dimA Module.finrank_pos δ mixed bounded P sec

/-- Good-class cuts using interpolation in all Laurent indices. -/
theorem pairedTimeLayerWindowSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b l s : ℕ)
    (hr : r=2 ∨ r=3) (ha : 0<a) (hb : 0<b) (ls : 0<l+s)
    (hi lo ξ w D ρ H J B : ℝ) (hξ₀ : 0≤ξ) (hξ : ξ<1) (hw : 0<w) (hD : 0<D)
    (hH : 0<H) (hJ : 0<J) (hB : 0<B) (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0=0)
    (d : WindowTimeOrder l s → ℕ) (fit : ∀ k, Interpolates (r+1) (l-2*k.val) (s-k.val) (d k))
    (weight : ∀ k, (k.val:ℝ)*(1-ξ)+(d k:ℝ)*w ≤ D) :
    let V := pairedVolume r l s
    let t := (b:ℝ)/a
    jointThreshold r (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w D < ρ →
      pairedImageCellCut.{u} T θ r bound a b l s hi lo w ρ H J B left right I :=
  pairedTimeLayerWindowSectionOfInterpolation.{u} T θ model r bound a b l s hr ha hb ls hi lo ξ w D ρ H J B
    hξ₀ hξ hw hD hH hJ hB left right I axis d (fun k => Or.inl (fit k)) weight

end
end SquareFreeQuintic
