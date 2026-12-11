/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.JetMargin
public import SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Quartic.PlaneUnitWindow

/-! Finite column budgets for the horizontal plane rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter
open scoped Topology
noncomputable section

/-- Exponent of a short-coordinate determinant at a fixed bidegree,
after extracting the indicated sum of boundary orders. -/
def shortLatticeColumnExponent (ℓ A B : ℕ) (orders U V : ℝ) : ℝ :=
  (ℓ:ℝ)*((A:ℝ)*U+(B:ℝ)*V)-(2*U+V)*orders

/-- The finite short-lattice exponent comparison depends on the ray and
filtration limits of the section counts. -/
theorem shortLatticeMarginOfHilbert {r : ℕ} (hr : 0 < r) (H : ℕ → ℕ → ℕ)
    {d : ℕ → ℕ} (rays : MovingHilbertRays r (mixedVolume r d) (fun _ => H))
    (mono : ∀ {A B A' B'}, A ≤ A' → B ≤ B' → H A B ≤ H A' B')
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (U V ρ : ℝ) (positive : 0 < mixedVolume r d 1 ((b:ℝ)/a))
    (strict : shortLatticeThreshold r d U V ((b:ℝ)/a) < ρ) :
    ∀ᶠ m : ℕ in atTop,
      let A := m*a
      let B := m*b
      let L := H A B
      let orders := ∑ k ∈ Icc 1 (min (A/2) B),(H (A-2*k) (B-k):ℝ)
      0 < L ∧ shortLatticeColumnExponent L A B orders U V < ρ*monomialWeight r L := by
  let t : ℝ := (b:ℝ)/a
  let vol := mixedVolume r d 1 t
  let A (m : ℕ) := ((m*a:ℕ):ℝ)
  let L (m : ℕ) := H (m*a) (m*b)
  let orders (m : ℕ) := ∑ k ∈ Icc 1 (min (m*a/2) (m*b)),(H (m*a-2*k) (m*b-k):ℝ)
  let mean (m : ℕ) := orders m/(A m*(L m:ℝ))
  have ap : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have bp : (a:ℝ)*t = b := by dsimp [t]; field_simp [ap.ne']
  have ray : mixedVolume r d a b = (a:ℝ)^r*vol := by
    simpa only [mul_one,bp,vol] using mixedVolume_homogeneous r d (a:ℝ) 1 t
  have grow : Tendsto A atTop atTop := by
    simpa only [A,Nat.cast_mul] using tendsto_natCast_atTop_atTop.atTop_mul_const ap
  have volume : Tendsto (fun m => (r.factorial:ℝ)*(L m:ℝ)/(A m)^r) atTop (𝓝 vol) := by
    have scaled := (rays a b ha hb id tendsto_id).div_const ((a:ℝ)^r)
    rw [ray,mul_div_cancel_left₀ _ (pow_ne_zero _ ap.ne')] at scaled
    apply scaled.congr'
    filter_upwards with m
    simp only [A,L,id_eq,Nat.cast_mul,mul_pow,div_div,Nat.mul_comm a m,Nat.mul_comm b m]
  have cont : Continuous (fun x : ℝ × ℝ => mixedVolume r d x.1 x.2) := by
    unfold mixedVolume
    fun_prop
  have filtration : Tendsto mean atTop (𝓝 (filtrationMean (mixedVolume r d) t)) :=
    movingFiltrationMean rays (fun _ {_ _ _ _} ha hb => mono ha hb) cont (mixedVolume_homogeneous r d)
      a b ha hb (by rw [ray]; exact mul_pos (pow_pos ap _) positive)
  obtain ⟨C,error⟩ := monomialWeightEstimate r hr
  have bound := jetCuttingMargin r hr vol 1 (U+t*V) (2*U+V) (filtrationMean (mixedVolume r d) t)
    (ρ-1) C positive one_pos A L mean grow volume filtration
    (sub_lt_sub_right strict 1)
  filter_upwards [bound,grow.eventually_gt_atTop 0,volume.eventually (lt_mem_nhds positive)] with m h am vm
  have lp : 0 < L m := by
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at vm
  have lm : 0 < (L m:ℝ) := Nat.cast_pos.mpr lp
  have bt : A m*t = ((m*b:ℕ):ℝ) := by simp only [A,Nat.cast_mul,mul_assoc,bp]
  have numerator : (L m:ℝ)*A m*(U+t*V-(2*U+V)*mean m) =
      shortLatticeColumnExponent (L m) (m*a) (m*b) (orders m) U V := by
    unfold shortLatticeColumnExponent
    rw [← bt]
    dsimp only [mean]
    field_simp [am.ne',lm.ne']; ring
  dsimp only at h
  rw [numerator] at h
  have reciprocal : (1:ℝ)/(1/(r:ℝ)+1) = (r:ℝ)/(r+1) := by
    have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    field_simp [hp.ne']
    ring
  have leading (x : ℝ) : ((1/((r.factorial:ℝ)*1^r))⁻¹)^(1/(r:ℝ))*x^(1/(r:ℝ)+1)/(1/(r:ℝ)+1) =
      (r:ℝ)/(r+1)*(r.factorial:ℝ)^(1/(r:ℝ))*x^(1+1/(r:ℝ)) := by
    rw [one_pow,mul_one,one_div,inv_inv,add_comm (1/(r:ℝ)) 1,← reciprocal]
    ring
  rw [leading] at h
  have lower := (abs_le.mp (error (L m))).1
  exact ⟨lp,by linarith only [h,lower,lm]⟩

/-- The finite comparison for surfaces, with the local weight in dimension two. -/
theorem shortLatticeSurfaceMarginOfHilbert (H : ℕ → ℕ → ℕ)
    {d : ℕ → ℕ} (rays : MovingHilbertRays 2 (mixedVolume 2 d) (fun _ => H))
    (mono : ∀ {A B A' B'}, A ≤ A' → B ≤ B' → H A B ≤ H A' B')
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (U V ρ : ℝ) (positive : 0 < mixedVolume 2 d 1 ((b:ℝ)/a))
    (strict : shortLatticeThreshold 2 d U V ((b:ℝ)/a) < ρ) :
    ∀ᶠ m : ℕ in atTop,
      let A := m*a
      let B := m*b
      let L := H A B
      let orders := ∑ k ∈ Icc 1 (min (A/2) B),(H (A-2*k) (B-k):ℝ)
      0 < L ∧ shortLatticeColumnExponent L A B orders U V < ρ*monomialWeight 2 L :=
  shortLatticeMarginOfHilbert (by decide : 0 < 2) H rays mono a b ha hb U V ρ positive strict

/-- A strict determinant comparison with the actual
Hilbert count, filtration orders and prime weight. -/
theorem shortLatticeSurfaceMargin {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (U V ρ : ℝ) (positive : 0 < mixedVolume 2 d 1 ((b:ℝ)/a))
    (strict : shortLatticeThreshold 2 d U V ((b:ℝ)/a) < ρ) :
    ∀ᶠ m : ℕ in atTop,
      let A := m*a
      let B := m*b
      let L := biHilbert D.a D.b A B
      let orders := ∑ k ∈ Icc 1 (min (A/2) B),(biHilbert D.a D.b (A-2*k) (B-k):ℝ)
      0 < L ∧ shortLatticeColumnExponent L A B orders U V < ρ*monomialWeight 2 L :=
  shortLatticeSurfaceMarginOfHilbert (biHilbert D.a D.b)
    (fun a b ha hb _k hk => (mixed a b ha hb).comp hk) (branchBiHilbertMono D) a b ha hb U V ρ positive strict

/-- On the ray (2m,m) the sum of the residual right degrees, divided by
the good-prime weight, is eventually less than 0.1337 whenever
(2H+J)² ≥ 56. This reserves a strict margin at every grid layer. -/
theorem horizontalSurfaceMargin {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (degree : 56≤ mixedVolume 2 d 2 1) :
    ∀ᶠ m : ℕ in atTop,
      let L := biHilbert D.a D.b (m*2) m
      let orders := ∑ k ∈ Icc 1 m,(biHilbert D.a D.b (m*2-2*k) (m-k):ℝ)
      (L:ℝ)*m-orders < 0.1337*monomialWeight 2 L := by
  let V := mixedVolume 2 d 2 1
  let L := fun m => biHilbert D.a D.b (m*2) m
  let orders := fun m => ∑ k ∈ Icc 1 m,(biHilbert D.a D.b (m*2-2*k) (m-k):ℝ)
  let A := fun m : ℕ => (m:ℝ)
  let mean := fun m => orders m/(m*(L m:ℝ))
  have pos : 0<V := lt_of_lt_of_le (by norm_num : (0:ℝ)<56) degree
  have volume : Tendsto (fun m => ((2:ℕ).factorial:ℝ)*(L m:ℝ)/(A m)^2) atTop (𝓝 V) := by
    simpa only [V,A,L,Nat.cast_ofNat,Nat.cast_one,Nat.mul_comm 2,Nat.one_mul] using mixed 2 1 (by decide) (by decide)
  have half := mixedVolume_homogeneous 2 d (1/2) 2 1
  norm_num at half
  have hp : 0 < mixedVolume 2 d 1 (1/2) := by linarith
  have filt := filtrationMeanLimit D d mixed 2 1 (by decide) (by decide) (by simpa only [Nat.cast_ofNat,Nat.cast_one] using pos)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,Nat.mul_one,Nat.mul_div_cancel _ (by decide : 0<2),min_self,
    filtrationMeanHalf 2 d hp] at filt
  have filtered : Tendsto mean atTop (𝓝 (1/3:ℝ)) := by
    convert filt.const_mul 2 using 1
    · funext m
      dsimp [mean,orders,L]
      push_cast
      ring
    · norm_num
  obtain ⟨C,err⟩ := monomialWeightEstimate 2 (by decide)
  have sq : 7.48 ≤ Real.sqrt V := by
    change 56≤V at degree
    nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg V]
  have strict : (1+1/(2:ℝ))*(1-1*(1/3))/V^(1/(2:ℝ))-1<0.1337-1 := by
    rw [←Real.sqrt_eq_rpow]
    norm_num
    have h := (div_lt_iff₀ (Real.sqrt_pos.mpr pos)).mpr (by linarith : (1:ℝ)<0.1337*Real.sqrt V)
    rw [one_div] at h
    linarith
  have budget := jetCuttingMargin 2 (by decide) V 1 1 1 (1/3) (0.1337-1) C pos one_pos
    A L mean tendsto_natCast_atTop_atTop volume filtered strict
  filter_upwards [budget,volume.eventually (lt_mem_nhds pos),eventually_gt_atTop 0] with m cut vpos mp
  have lp : 0<(L m:ℝ) := by
    by_contra! bad
    simp [le_antisymm bad (Nat.cast_nonneg _)] at vpos
  have denom : (L m:ℝ)*A m*(1-1*mean m)=(L m:ℝ)*m-orders m := by
    dsimp [A,mean]
    field_simp [(Nat.cast_pos.mpr mp : 0<(m:ℝ)).ne',lp.ne']
  dsimp only at cut
  rw [denom] at cut
  have lower := (abs_le.mp (err (L m))).1
  norm_num [Nat.factorial] at lower cut
  change (L m:ℝ)*m-orders m < _
  linarith only [cut,lower,lp]

/-- The finite degree budget yields both a positive fixed exponent gap
and the full j-slope in the actual short-coordinate height comparison. -/
theorem horizontalLayerMargin {ℓ m : ℕ} (s : ℝ) (good : (ℓ:ℝ)*m-s < 0.1337*monomialWeight 2 ℓ)
    (nonneg : 0≤(ℓ:ℝ)*m-s) :
    ∃ δ : ℝ, 0<δ ∧ ∀ η j : ℝ, 0≤j →
      let U := leftWindowGridWeight η+j
      let V := leftWindowGridWeight (5-2*η)+j
      (ℓ:ℝ)*((m*2:ℕ)*U+(m:ℝ)*V)-(2*U+V)*s+δ ≤ (0.0837+j)*monomialWeight 2 ℓ := by
  let W : ℝ := monomialWeight 2 ℓ
  have weight : 0<W := by change (ℓ:ℝ)*m-s<0.1337*W at good; linarith
  refine ⟨0.00001*W,by positivity,?_⟩
  intro η j hj U V
  have height : 2*U+V=0.62551+3*j := by dsimp [U,V,leftWindowGridWeight]; ring
  have slope := mul_le_mul_of_nonneg_left good.le (show 0≤2*U+V by rw [height]; linarith)
  rw [height] at slope
  change _ ≤ (0.0837+j)*W
  push_cast
  calc
    _ = (0.62551+3*j)*((ℓ:ℝ)*m-s)+0.00001*W := by rw [←height]; ring
    _ ≤ _ := by change _≤(0.62551+3*j)*(0.1337*W) at slope
                nlinarith only [slope,weight,mul_nonneg hj weight.le]

end
end SquareFreeQuintic
