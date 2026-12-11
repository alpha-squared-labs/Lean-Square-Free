/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbert
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import Mathlib.Tactic

/-! A maximal-multiplicity integral surface is a cone at the centre. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset Filter
open scoped Topology
noncomputable section

private theorem globalGrowth {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) (dim : affineDimension I=2) :
    Tendsto (fun n : ℕ => (fibreCentreHilbert I n:ℝ)/(n:ℝ)^2) atTop (𝓝 ((affineDegree I:ℝ)/2)) := by
  have poly := polynomial_coefficient_limit (coordinateHilbert I) 2 dim.le
  have lim : Tendsto (fun n : ℕ => (fibreCentreHilbert I n:ℚ)/(n:ℚ)^2) atTop (𝓝 ((coordinateHilbert I).coeff 2)) :=
    poly.congr' ((coordinateHilbert_eventually I).mono fun _ eqn => by rw [←eqn]; rfl)
  have cont := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  have realLim := cont.continuousAt.tendsto.comp lim
  convert realLim using 1 <;> simp [Function.comp_def,affineDegree,dim]

/-- The multiplicity at the centre of an integral surface component is at
most its degree. The numerator is the dimension of its actual jet algebra. -/
theorem fibreCentreMultiplicityLeDegree {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ))
    (dim : affineDimension I=2) (mu : ℝ)
    (jets : Tendsto (fun n : ℕ => (Module.finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ (I ⊔ fibreCentreOrigin r ℂ^n)):ℝ)/(n:ℝ)^2)
      atTop (𝓝 (mu/2))) : mu≤affineDegree I := by
  have bound : mu/2 ≤ (affineDegree I:ℝ)/2 :=
    le_of_tendsto_of_tendsto jets (globalGrowth I dim) (by
      filter_upwards with n
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [←fibreCentreJetRank I n]
      exact_mod_cast quotient_hilbert_le I _ le_sup_left n)
  linarith

private theorem maximalStrict {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) [I.IsPrime]
    (dim : affineDimension I=2)
    (jets : Tendsto (fun n : ℕ => (Module.finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ (I ⊔ fibreCentreOrigin r ℂ^n)):ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((affineDegree I:ℝ)/2)))
    (p : MvPolynomial (Fin r) ℂ) (d : ℕ) (deg : p.totalDegree≤d)
    (high : p∈I ⊔ fibreCentreOrigin r ℂ^(d+1)) : p∈I := by
  by_contra nonzero
  let N := d+1
  let a := (affineDegree I:ℝ)/2
  have pos : 0<a := by
    have h : (1:ℝ) ≤ affineDegree I := by exact_mod_cast one_le_affineDegree I Ideal.IsPrime.ne_top'
    dsimp [a]
    linarith
  have grow := globalGrowth I dim
  have stride : Tendsto (fun n : ℕ => N*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.succ_pos d)) tendsto_id
  have rescale (f : ℕ → ℕ) (lim : Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 a)) :
      Tendsto (fun n : ℕ => (f (N*n):ℝ)/(n:ℝ)^2) atTop (𝓝 (a*(N:ℝ)^2)) := by
    apply ((lim.comp stride).mul_const ((N:ℝ)^2)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (f (N*n):ℝ)/((N*n:ℕ):ℝ)^2*(N:ℝ)^2=_
    have hN : (N:ℝ)≠0 := by exact_mod_cast Nat.succ_ne_zero d
    push_cast
    field_simp
  have bound : a*(N:ℝ)^2+a ≤ a*(N:ℝ)^2 :=
    le_of_tendsto_of_tendsto ((rescale _ jets).add grow) (rescale _ grow) (by
      filter_upwards with n
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast fibreCentreJetDeficit I p d deg nonzero high n) (sq_nonneg _))
  linarith

/-- For an integral affine surface, equality between the two-dimensional
jet multiplicity at the origin and the total degree forces every homogeneous
component of every equation to vanish on the surface. -/
theorem fibreCentreMaximalHomogeneous {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) [I.IsPrime]
    (dim : affineDimension I=2)
    (jets : Tendsto (fun n : ℕ => (Module.finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ (I ⊔ fibreCentreOrigin r ℂ^n)):ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((affineDegree I:ℝ)/2))) (p : MvPolynomial (Fin r) ℂ) (hp : p∈I) (d : ℕ) :
    homogeneousComponent d p∈I := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d lower =>
    by_cases hd : d≤p.totalDegree
    · let J := I ⊔ fibreCentreOrigin r ℂ^(d+1)
      let indices := range (p.totalDegree+1)
      have rest : ∑ j∈indices.erase d, homogeneousComponent j p ∈ J := by
        apply Submodule.sum_mem
        intro j hj
        rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with small|large
        · exact Ideal.mem_sup_left (lower j small)
        · have mem : homogeneousComponent j p∈fibreCentreOrigin r ℂ^j :=
            fibreCentreHomogeneousPower p j
          exact Ideal.mem_sup_right (Ideal.pow_le_pow_right large mem)
      apply maximalStrict I dim jets _ d (homogeneousComponent_isHomogeneous d p).totalDegree_le
      have sum := (sum_erase_add indices (fun j => homogeneousComponent j p) (mem_range.mpr (Nat.lt_succ_of_le hd))).trans
        (sum_homogeneousComponent p)
      exact (eq_sub_of_add_eq' sum) ▸ J.sub_mem (Ideal.mem_sup_left hp) rest
    · rw [homogeneousComponent_eq_zero _ _ (by omega)]
      exact I.zero_mem

/-- In coordinates centred at the point, the entire affine line from the
centre to any surface point lies on the surface when its multiplicity is
the degree. -/
theorem fibreCentreMaximalCone {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) [I.IsPrime]
    (dim : affineDimension I=2)
    (jets : Tendsto (fun n : ℕ => (Module.finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ (I ⊔ fibreCentreOrigin r ℂ^n)):ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((affineDegree I:ℝ)/2))) (x : Fin r → ℂ) (point : ∀ p∈I,eval x p=0)
    (a : ℂ) (p : MvPolynomial (Fin r) ℂ) (hp : p∈I) : eval (a • x) p=0 := by
  conv_lhs => rw [←sum_homogeneousComponent p,map_sum]
  apply sum_eq_zero
  intro j _
  rw [(homogeneousComponent_isHomogeneous j p).eval_smul,point _ (fibreCentreMaximalHomogeneous I dim jets p hp j)]
  simp


/-- If a surface cycle attains its total degree as multiplicity, every
positive-weight integral component is itself a cone at the centre. -/
theorem fibreCentreCycleCones {r : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℕ)
    (I : ι → Ideal (MvPolynomial (Fin r) ℂ)) (prime : ∀ i∈S, (I i).IsPrime)
    (dim : ∀ i∈S, affineDimension (I i)=2) (mu : ι → ℝ)
    (jets : ∀ i∈S, Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ (I i ⊔ fibreCentreOrigin r ℂ^n)):ℝ)/(n:ℝ)^2)
      atTop (𝓝 (mu i/2)))
    (maximal : ∑ i∈S,(w i:ℝ)*mu i = ∑ i∈S,(w i:ℝ)*affineDegree (I i)) :
    ∀ i∈S, 0<w i → ∀ x : Fin r → ℂ, (∀ p∈I i,eval x p=0) →
      ∀ a : ℂ, ∀ p∈I i, eval (a • x) p=0 := by
  intro i hi positive
  let : (I i).IsPrime := prime i hi
  have bound (j) (hj : j∈S) := fibreCentreMultiplicityLeDegree (I j) (dim j hj) (mu j) (jets j hj)
  have equality : mu i = affineDegree (I i) := by
    apply (bound i hi).eq_of_not_lt
    intro lt
    have strict := Finset.sum_lt_sum (s := S)
      (fun j hj => mul_le_mul_of_nonneg_left (bound j hj) (Nat.cast_nonneg (w j)))
      ⟨i,hi,mul_lt_mul_of_pos_left lt (by exact_mod_cast positive : (0:ℝ)<w i)⟩
    exact strict.ne maximal
  exact fibreCentreMaximalCone (I i) (dim i hi) (equality ▸ jets i hi)

end
end SquareFreeQuintic
