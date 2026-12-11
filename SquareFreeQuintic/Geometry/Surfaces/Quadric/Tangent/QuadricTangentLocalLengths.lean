/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionLengths
public import Mathlib.Analysis.SpecificLimits.Basic
import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowers
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Local intersection expansion for two distinct root members of the time pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter
open scoped Topology
noncomputable section

private theorem pairIdealLe {R : Type*} [CommRing R] {x y : R} {I : Ideal R}
    (hx : x∈I) (hy : y∈I) : Ideal.span ({x,y} : Set R) ≤ I := by
  apply Ideal.span_le.mpr
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · exact hx
  · rwa [Set.mem_singleton_iff.mp hp]

private theorem pairIdealReplace {R : Type*} [CommRing R] (x y a b : R) (unit : IsUnit a) :
    Ideal.span ({x,x*b+a*y} : Set R) = Ideal.span {x,y} := by
  let I : Ideal R := Ideal.span {x,x*b+a*y}
  let J : Ideal R := Ideal.span {x,y}
  have xI : x∈I := Ideal.subset_span (Set.mem_insert _ _)
  have xJ : x∈J := Ideal.subset_span (Set.mem_insert _ _)
  have yJ : y∈J := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have mI : x*b+a*y∈I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have yI : y∈I := by
    apply (I.unit_mul_mem_iff_mem unit).mp
    simpa only [add_sub_cancel_left] using I.sub_mem mI (I.mul_mem_right b xI)
  exact le_antisymm (pairIdealLe xJ (J.add_mem (J.mul_mem_right b xJ) (J.mul_mem_left a yJ)))
    (pairIdealLe xI yI)

private theorem rootPencilIdeal {R : Type*} [CommRing R] (N L F G θ φ : R)
    (apart : IsUnit (θ-φ)) (first : N-θ*L=F) (second : N-φ*L=G) :
    Ideal.span ({F,G} : Set R) = Ideal.span {N,L} := by
  have difference : G=F+(θ-φ)*L := by linear_combination first-second
  have shape : F=L*(-θ)+1*N := by linear_combination -first
  calc
    _ = Ideal.span ({F,F*1+(θ-φ)*L} : Set R) := by rw [mul_one,← difference]
    _ = Ideal.span ({F,L} : Set R) := pairIdealReplace F L (θ-φ) 1 apart
    _ = Ideal.span ({L,L*(-θ)+1*N} : Set R) := by rw [Set.pair_comm F L,← shape]
    _ = Ideal.span ({L,N} : Set R) := pairIdealReplace L N 1 (-θ) isUnit_one
    _ = Ideal.span ({N,L} : Set R) := congrArg Ideal.span (Set.pair_comm L N)

/-- For two distinct root values, the pair of reduced cofactors and the
two restrictions of the denominator give the full local intersection
of the primitive time pencil, with the crossing term counted four times. -/
theorem quadricTangentLocalRootPair {R : Type*} [CommRing R] [DecompositionMonoid R]
    (N L a b U V θ φ : R) (apart : IsUnit (θ-φ)) (primitive : IsRelPrime N L)
    (first : N-θ*L=a^2*U) (second : N-φ*L=b^2*V) :
    planeLocalIntersection N L + 4 • planeLocalIntersection a b =
      planeLocalIntersection U V + 2 • planeLocalIntersection a L + 2 • planeLocalIntersection b L := by
  have difference : b^2*V=a^2*U+(θ-φ)*L := by linear_combination first-second
  have backwards : a^2*U=b^2*V+(φ-θ)*L := by linear_combination second-first
  have invDiff : IsUnit (φ-θ) := by rw [← neg_sub]; exact apart.neg
  have pencil : Ideal.span ({a^2*U,b^2*V} : Set R) = Ideal.span {N,L} := by
    exact rootPencilIdeal N L _ _ θ φ apart first second
  have split (x : R) (hx : x∣a^2*U) (y : R) (hy : y∣b^2*V) : IsRelPrime x y := by
    intro g hg hg'
    let I : Ideal R := Ideal.span {g}
    have all : Ideal.span ({a^2*U,b^2*V} : Set R) ≤ I :=
      pairIdealLe (Ideal.mem_span_singleton.mpr (hg.trans hx)) (Ideal.mem_span_singleton.mpr (hg'.trans hy))
    rw [pencil] at all
    exact primitive (Ideal.mem_span_singleton.mp (all (Ideal.subset_span (Set.mem_insert _ _))))
      (Ideal.mem_span_singleton.mp (all (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have ha : a∣a^2*U := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _
  have hb : b∣b^2*V := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _
  have hU : U∣a^2*U := dvd_mul_left ..
  have hV : V∣b^2*V := dvd_mul_left ..
  have onA : Ideal.span ({a,L} : Set R) = Ideal.span {a,b^2*V} := by
    have step : b^2*V=a*(a*U)+(θ-φ)*L := by rw [difference]; ring
    rw [step,pairIdealReplace a L (θ-φ) (a*U) apart]
  have onB : Ideal.span ({b,L} : Set R) = Ideal.span {b,a^2*U} := by
    have step : a^2*U=b*(b*V)+(φ-θ)*L := by rw [backwards]; ring
    rw [step,pairIdealReplace b L (φ-θ) (b*V) invDiff]
  have eq : planeLocalIntersection (a^2*U) (b^2*V)=planeLocalIntersection N L :=
    congrArg (fun I : Ideal R => Module.length R (R ⧸ I)) pencil
  rw [← eq]
  exact planeDoubleLinePencilLoss a b U V L (split a ha b hb) (split a ha V hV)
    (split U hU b hb).symm (split U hU V hV) onA onB

private theorem basePowerLePair {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    (I : Ideal R) (U V : R) (Uin : U∈I) (Vin : V∈I) (proper : IsRelPrime U V) (m : ℕ) :
    Module.length R (R ⧸ (I^m : Ideal R))≤(m+1).choose 2 • planeLocalIntersection U V := by
  let J := Ideal.span ({U,V}:Set R)
  have incl : J^m≤I^m := pow_le_pow_left' (pairIdealLe Uin Vin) m
  calc
    _ ≤ Module.length R (R ⧸ (J^m : Ideal R)) :=
      Module.length_le_of_surjective (Submodule.factor incl) (Submodule.factor_surjective incl)
    _ = _ := planeBasePowerLength U V proper m

private theorem baseMultiplicityLePair {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    (I : Ideal R) (U V : R) (Uin : U∈I) (Vin : V∈I) (proper : IsRelPrime U V)
    (finite : planeLocalIntersection U V ≠ ⊤) (μ : ℕ)
    (limit : Tendsto (fun m : ℕ => ((Module.length R (R ⧸ (I^m : Ideal R))).toNat : ℝ)/(m:ℝ)^2)
      atTop (𝓝 ((μ:ℝ)/2))) : (μ:ℕ∞) ≤ planeLocalIntersection U V := by
  let J : Ideal R := Ideal.span {U,V}
  let k := (planeLocalIntersection U V).toNat
  have powers (m : ℕ) : Module.length R (R ⧸ (J^m : Ideal R)) = (m+1).choose 2 • planeLocalIntersection U V :=
    planeBasePowerLength U V proper m
  have finitePower (m : ℕ) : Module.length R (R ⧸ (J^m : Ideal R)) ≠ ⊤ := by
    rw [powers,nsmul_eq_mul,← ENat.natCast_toNat finite,← ENat.natCast_mul]
    exact ENat.natCast_ne_top _
  have inv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have asymptotic : Tendsto (fun m : ℕ => ((Module.length R (R ⧸ (J^m : Ideal R))).toNat : ℝ)/(m:ℝ)^2)
      atTop (𝓝 ((k:ℝ)/2)) := by
    have h : Tendsto (fun m : ℕ => (k:ℝ)/2*(1+(m:ℝ)⁻¹)) atTop (𝓝 ((k:ℝ)/2)) := by
      simpa only [add_zero,mul_one] using (inv.const_add 1).const_mul ((k:ℝ)/2)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m positive
    rw [powers,nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast,Nat.cast_mul,Nat.cast_choose_two,Nat.cast_add,Nat.cast_one]
    change (k:ℝ)/2*(1+(m:ℝ)⁻¹) = ((m+1)*(m+1-1)/2)*(k:ℝ)/(m:ℝ)^2
    have mn : (m:ℝ)≠0 := by exact_mod_cast positive.ne'
    field_simp [mn]
    ring
  have ordered := le_of_tendsto_of_tendsto limit asymptotic (Eventually.of_forall fun m => by
    have len : Module.length R (R ⧸ (I^m : Ideal R))≤Module.length R (R ⧸ (J^m : Ideal R)) := by
      rw [powers]
      exact basePowerLePair I U V Uin Vin proper m
    exact div_le_div_of_nonneg_right (by exact_mod_cast ENat.toNat_le_toNat len (finitePower m)) (sq_nonneg _))
  have bound : μ≤k := by exact_mod_cast (show (μ:ℝ) ≤ (k:ℝ) by linarith only [ordered])
  exact (Nat.cast_le.mpr bound).trans (ENat.natCast_toNat finite).le

private theorem cofactorPairProper {R : Type*} [CommRing R]
    (N L : R) (a b θ : Fin 5 → R) (primitive : IsRelPrime N L)
    (root : ∀ i, N-θ i*L=(a i)^2*b i) (i j : Fin 5) (apart : IsUnit (θ i-θ j)) :
    IsRelPrime (b i) (b j) ∧ planeLocalIntersection (b i) (b j)≤planeLocalIntersection N L := by
  let J : Ideal R := Ideal.span {b i,b j}
  have pair : Ideal.span ({(a i)^2*b i,(a j)^2*b j} : Set R) = Ideal.span {N,L} :=
    rootPencilIdeal N L _ _ _ _ apart (root i) (root j)
  have smaller : Ideal.span ({N,L} : Set R) ≤ J := by
    rw [← pair]
    exact pairIdealLe (J.mul_mem_left _ (Ideal.subset_span (Set.mem_insert _ _)))
      (J.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have proper : IsRelPrime (b i) (b j) := by
    intro c cu cv
    have containment : J ≤ Ideal.span {c} :=
      pairIdealLe (Ideal.mem_span_singleton.mpr cu) (Ideal.mem_span_singleton.mpr cv)
    have h := smaller.trans containment
    exact primitive (Ideal.mem_span_singleton.mp (h (Ideal.subset_span (Set.mem_insert _ _))))
      (Ideal.mem_span_singleton.mp (h (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  exact ⟨proper,Module.length_le_of_surjective (Submodule.factor smaller) (Submodule.factor_surjective smaller)⟩

/-- At every power the actual cofactor base colength is bounded by the
colength of the chosen pair of root cofactors. This retains the loss as
an inequality of local lengths before taking any asymptotic limit. -/
theorem quadricTangentLocalBasePowerLoss {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    (N L : R) (a b θ : Fin 5 → R) (primitive : IsRelPrime N L)
    (root : ∀ i, N-θ i*L=(a i)^2*b i) (i j : Fin 5) (apart : IsUnit (θ i-θ j)) (m : ℕ) :
    let I := Ideal.span (Set.range b)
    Module.length R (R ⧸ (I^m : Ideal R)) +
        (m+1).choose 2 • (2 • planeLocalIntersection (a i) L+2 • planeLocalIntersection (a j) L) ≤
      (m+1).choose 2 • (planeLocalIntersection N L+4 • planeLocalIntersection (a i) (a j)) := by
  intro I
  obtain ⟨proper,_⟩ := cofactorPairProper N L a b θ primitive root i j apart
  have bound := basePowerLePair I (b i) (b j) (Ideal.subset_span (Set.mem_range_self i))
    (Ideal.subset_span (Set.mem_range_self j)) proper m
  have eq := quadricTangentLocalRootPair N L (a i) (a j) (b i) (b j) (θ i) (θ j) apart primitive (root i) (root j)
  rw [eq,add_assoc,smul_add ((m+1).choose 2) (planeLocalIntersection (b i) (b j))]
  exact add_le_add_left bound _

/-- The cofactor ideal's Samuel multiplicity is bounded by the
intersection of any two distinct root cofactors. This gives the
local loss, also when one of the two coordinates is a unit. -/
theorem quadricTangentLocalBaseLoss {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    (N L : R) (a b θ : Fin 5 → R) (primitive : IsRelPrime N L)
    (root : ∀ i, N-θ i*L=(a i)^2*b i) (finite : planeLocalIntersection N L≠⊤)
    (μ : ℕ) (limit : let I := Ideal.span (Set.range b)
      Tendsto (fun m : ℕ => ((Module.length R (R ⧸ (I^m : Ideal R))).toNat : ℝ)/(m:ℝ)^2)
        atTop (𝓝 ((μ:ℝ)/2))) (i j : Fin 5) (apart : IsUnit (θ i-θ j)) :
    (μ:ℕ∞)+2 • planeLocalIntersection (a i) L+2 • planeLocalIntersection (a j) L ≤
      planeLocalIntersection N L+4 • planeLocalIntersection (a i) (a j) := by
  obtain ⟨proper,lengthBound⟩ := cofactorPairProper N L a b θ primitive root i j apart
  have bound := baseMultiplicityLePair (Ideal.span (Set.range b)) (b i) (b j)
    (Ideal.subset_span (Set.mem_range_self i)) (Ideal.subset_span (Set.mem_range_self j))
    proper (ne_top_of_le_ne_top finite lengthBound) μ limit
  rw [quadricTangentLocalRootPair N L (a i) (a j) (b i) (b j) (θ i) (θ j) apart primitive (root i) (root j)]
  exact add_le_add_left (add_le_add_left bound _) _

end
end SquareFreeQuintic
