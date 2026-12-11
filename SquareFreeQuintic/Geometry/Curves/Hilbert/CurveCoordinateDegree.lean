/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.HilbertNormalization
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Finiteness.Subalgebra
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import Mathlib.Tactic

/-! The single-block Hilbert degree on a projective curve is the degree of
each nonzero coordinate section on its normalization. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter TauCeti TauCeti.AlgebraicGeometry
open scoped Topology Pointwise IntermediateField
noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- The effective pole bound of the normalized projective coordinates. At each
place its coefficient is minus the smallest coordinate order. -/
def coordinatePoleDivisor {ι : Type*} [Fintype ι] [Nonempty ι] (hF : IsFunctionField ℂ F) (v : ι → Fˣ) : Divisor ℂ F :=
  -(univ.inf' univ_nonempty (fun i => Divisor.principal hF (v i)))

private theorem coordinateMinimum {ι : Type*} [Fintype ι] [Nonempty ι] (hF : IsFunctionField ℂ F) (v : ι → Fˣ) (P : Place ℂ F) :
    ∃ i, P.ord (v i : F) = -(coordinatePoleDivisor hF v).coeff P := by
  let ev : InfHom (Divisor ℂ F) ℤ :=
    ⟨fun D => D.coeff P,fun D E => WeilDivisor.coeff_inf D E P⟩
  obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_inf' univ_nonempty (fun i => ev (Divisor.principal hF (v i)))
  refine ⟨i,?_⟩
  rw [coordinatePoleDivisor,WeilDivisor.coeff_neg,neg_neg]
  change P.ord (v i : F) = ev (univ.inf' univ_nonempty (fun i => Divisor.principal hF (v i)))
  rw [map_finset_inf']
  exact (Divisor.coeff_principal hF (v i) P).symm.trans hi.symm


private theorem coordinateEffective {ι : Type*} [Fintype ι] [Nonempty ι] (hF : IsFunctionField ℂ F) (v : ι → Fˣ) (i : ι) :
    0 ≤ Divisor.principal hF (v i) + coordinatePoleDivisor hF v := by
  rw [coordinatePoleDivisor,← sub_eq_add_neg,sub_nonneg]
  exact inf'_le _ (mem_univ i)

private theorem coordinatePoleDivisorEffective {ι : Type*} [Fintype ι] [Nonempty ι] {o : ι} (hF : IsFunctionField ℂ F) (v : ι → Fˣ)
    (one : v o = 1) : 0 ≤ coordinatePoleDivisor hF v := by
  have h := coordinateEffective hF v o
  rwa [one,Divisor.principal_one,zero_add] at h

private theorem commonPolePencil {ι : Type*} [Fintype ι] [Nonempty ι] {o : ι} (hF : IsFunctionField ℂ F) (v : ι → Fˣ)
    (one : v o = 1) (gen : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤) :
    let V := Submodule.span ℂ (Set.range (fun i => (v i:F)))
    let D := coordinatePoleDivisor hF v
    ∃ t : Fˣ, (t:F) ∈ V ∧ Transcendental ℂ (t:F) ∧ Divisor.poles hF t = D := by
  classical
  intro V D
  have eff : 0 ≤ D := coordinatePoleDivisorEffective hF v one
  have inc : V ≤ riemannRochSpace D := Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (fun i => (mem_riemannRochSpace_units_iff hF).mpr (coordinateEffective hF v i)))
  let A := (algebraicClosure ℂ F).toSubalgebra.toSubmodule
  let bad : Option D.support → Submodule ℂ V
    | none => A.submoduleOf V
    | some P => (riemannRochSpace (D-WeilDivisor.ofPoint P.val)).submoduleOf V
  have proper (o) : bad o ≠ ⊤ := by
    cases o with
    | none =>
      intro h
      have le := Submodule.submoduleOf_eq_top.mp (show A.submoduleOf V = ⊤ from h)
      have sub : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) ≤ algebraicClosure ℂ F :=
        IntermediateField.adjoin_le_iff.mpr (fun _ hx => le (Submodule.subset_span hx))
      rw [gen] at sub
      obtain ⟨x,tr⟩ := hF.exists_transcendental
      exact tr (mem_algebraicClosure_iff.mp (sub (show x ∈ ⊤ from trivial)))
    | some P =>
      intro h
      obtain ⟨i,hi⟩ := coordinateMinimum hF v P
      have le : V ≤ riemannRochSpace (D-WeilDivisor.ofPoint P.val) := Submodule.submoduleOf_eq_top.mp h
      have ord := (mem_riemannRochSpace_iff_neg_le_ord (Units.ne_zero (v i))).mp
        (le (Submodule.subset_span ⟨i,rfl⟩)) P.val
      rw [WeilDivisor.coeff_sub,WeilDivisor.coeff_ofPoint_self] at ord
      change P.val.ord (v i:F) = -D.coeff P.val at hi
      omega
  obtain ⟨t,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  have tr : Transcendental ℂ (t:F) := fun h => avoid none (mem_algebraicClosure_iff.mpr h)
  let z := Units.mk0 (t:F) tr.ne_zero
  have upper : Divisor.poles hF z ≤ D := (poles_le_iff_mem_riemannRochSpace hF eff z).mpr (inc t.property)
  refine ⟨z,t.property,tr,le_antisymm upper (WeilDivisor.le_iff.mpr fun P => ?_)⟩
  by_cases hP : P ∈ D.support
  · have ord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint (inc t.property) (fun hm => avoid (some ⟨P,hP⟩) hm)
    rw [Divisor.coeff_poles]
    change D.coeff P ≤ max (-P.ord (t:F)) 0
    change P.ord (t:F) = -D.coeff P at ord
    rw [ord,neg_neg]
    exact le_max_left ..
  · have zero := Finsupp.notMem_support_iff.mp hP
    change D.coeff P = 0 at zero
    rw [zero]
    exact WeilDivisor.coeff_nonneg (Divisor.poles_nonneg hF z) P

/-- The finite-degree form of the squeeze on a projective curve.
Both bounds depend only on the degree of the coordinate
pole divisor. The upper bound also holds below that degree. -/
theorem curveCoordinateHilbertBounds {ι : Type*} [Fintype ι] [Nonempty ι] {o : ι}
    (hF : IsFunctionField ℂ F) (v : ι → Fˣ) (one : v o = 1)
    (gen : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤) :
    let D := coordinatePoleDivisor hF v
    let V := Submodule.span ℂ (Set.range (fun i => (v i:F)))
    ∃ d : ℕ, 0 < d ∧ Divisor.degree D = (d:ℤ) ∧
      (∀ M : ℕ, Module.finrank ℂ (V^M : Submodule ℂ F) ≤ M*d+1) ∧
      (∀ M : ℕ, d ≤ M → d*(M-d+2) ≤ Module.finrank ℂ (V^M : Submodule ℂ F)) := by
  classical
  intro D V
  obtain ⟨t,ht,tr,poles⟩ := commonPolePencil hF v one gen
  let E := IntermediateField.adjoin ℂ {(t:F)}
  have : FiniteDimensional E F := hF.finiteDimensional_adjoin tr
  let d := Module.finrank E F
  have eqdeg : Divisor.degree D = (d:ℤ) := by
    rw [show D = Divisor.poles hF t from poles.symm,Divisor.degree_poles hF t tr]
  have eff : 0 ≤ D := coordinatePoleDivisorEffective hF v one
  have inc : V ≤ riemannRochSpace D := Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (fun i => (mem_riemannRochSpace_units_iff hF).mpr (coordinateEffective hF v i)))
  have upper (n : ℕ) : Module.finrank ℂ (V^n : Submodule ℂ F) ≤ n*d+1 := by
    have := finiteDimensional_riemannRochSpace hF (n • D)
    have le := Submodule.finrank_mono ((pow_le_pow_left' inc n).trans (riemannRochSpace_pow_le_riemannRochSpace_nsmul D n))
    have est := Divisor.dim_le_degree_posPart_add_one hF isIntegrallyClosedIn_of_isAlgClosed (n • D)
    rw [posPart_eq_self.mpr (nsmul_nonneg eff _),map_nsmul,eqdeg,nsmul_eq_mul] at est
    rw [Divisor.dim_def] at est
    exact le.trans (by exact_mod_cast est)
  refine ⟨d,Module.finrank_pos,eqdeg,upper,?_⟩
  have top : IntermediateField.adjoin E (Set.range (fun i => (v i:F))) = ⊤ := by
    let T := IntermediateField.adjoin E (Set.range (fun i => (v i:F)))
    have inc : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) ≤ T.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.mpr (fun _ h => IntermediateField.subset_adjoin E _ h)
    rw [gen] at inc
    exact top_unique (fun x _ => inc (show x ∈ ⊤ from trivial))
  let y : Fin 1 → E := fun _ => IntermediateField.AdjoinSimple.gen ℂ (t:F)
  have ind : AlgebraicIndependent ℂ y := (algebraicIndependent_singleton_iff 0).mpr
    ((transcendental_algebraMap_iff (algebraMap E F).injective).mp tr)
  intro M large
  simpa only [Nat.choose_one_right,Nat.add_assoc] using
    normalizationHilbertLower (fun i => (v i:F)) o (by simp [one]) E top y ind (fun _ => ht) M large

/-- In a normalized coordinate system generating the curve function field,
the coordinate Hilbert slope is the degree of the common pole divisor. -/
theorem curveCoordinateHilbertSlope {ι : Type*} [Fintype ι] [Nonempty ι] {o : ι} (hF : IsFunctionField ℂ F) (v : ι → Fˣ)
    (one : v o = 1) (gen : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤) :
    let D := coordinatePoleDivisor hF v
    let V := Submodule.span ℂ (Set.range (fun i => (v i:F)))
    Tendsto (fun n : ℕ => (Module.finrank ℂ (V^n : Submodule ℂ F) : ℝ) / n)
      atTop (𝓝 (Divisor.degree D : ℝ)) := by
  intro D V
  obtain ⟨d,dp,eqdeg,upper,lower⟩ := curveCoordinateHilbertBounds hF v one gen
  have invlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [eqdeg,Int.cast_natCast]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => (d:ℝ)-((d:ℝ)*d)*(n:ℝ)⁻¹)
    (h := fun n : ℕ => (d:ℝ)+(n:ℝ)⁻¹)
    (by simpa using (tendsto_const_nhds (x := (d:ℝ))).sub (invlim.const_mul ((d:ℝ)*d)))
    (by simpa using (tendsto_const_nhds (x := (d:ℝ))).add invlim) ?_ ?_
  · filter_upwards [eventually_ge_atTop d,eventually_gt_atTop (0:ℕ)] with n hn hp
    have low := lower n hn
    have hlow : d*(n-d) ≤ Module.finrank ℂ (V^n : Submodule ℂ F) :=
      (Nat.mul_le_mul_left d (Nat.le_add_right _ 2)).trans low
    have realLow := (Nat.cast_le (α := ℝ)).mpr hlow
    rw [Nat.cast_mul,Nat.cast_sub hn] at realLow
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := (Nat.cast_le (α := ℝ)).mpr (upper n)
    push_cast at h
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp
    linarith

/-- Scaling all coordinate values by the same nonzero factor preserves the
dimension in each degree, including when the coordinate algebra is polynomial. -/
theorem scaledCoordinatePowerRank {A ι : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (a b : ι → A) (c : A) (nz : c ≠ 0) (scale : ∀ i, a i = c*b i) (n : ℕ) :
    Module.finrank ℂ ((Submodule.span ℂ (Set.range a))^n : Submodule ℂ A) =
      Module.finrank ℂ ((Submodule.span ℂ (Set.range b))^n : Submodule ℂ A) := by
  have eqn : Set.range a = c • Set.range b := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨b i,⟨i,rfl⟩,(scale i).symm.trans hi⟩,
      fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,(scale i).trans h⟩⟩
  rw [eqn,← Submodule.smul_span,smul_pow]
  let L := LinearMap.mulLeft ℂ (c^n)
  exact (Submodule.equivMapOfInjective L (mul_right_injective₀ (pow_ne_zero n nz)) _).finrank_eq.symm

/-- A generating coordinate system of arbitrary scale on the curve, with a
sharp divisor bound at each place, has Hilbert slope equal to its degree. -/
theorem curveSectionHilbertSlope {ι : Type*} [Fintype ι] [Nonempty ι] (o : ι)
    (hF : IsFunctionField ℂ F) (z : ι → Fˣ) (Δ : Divisor ℂ F)
    (bound : ∀ i, (z i:F) ∈ riemannRochSpace Δ)
    (tight : ∀ P : Place ℂ F, ∃ i, P.ord (z i:F) = -Δ.coeff P)
    (gen : IntermediateField.adjoin ℂ (Set.range (fun i => (z i:F)/z o)) = ⊤) :
    Tendsto (fun j : ℕ => (Module.finrank ℂ ((Submodule.span ℂ (Set.range
      (fun i => (z i:F))))^j : Submodule ℂ F) : ℝ) / j) atTop (𝓝 (Divisor.degree Δ : ℝ)) := by
  let v (i : ι) := z i / z o
  have one : v o = 1 := by simp [v]
  have poles : coordinatePoleDivisor hF v = Δ + Divisor.principal hF (z o) := by
    apply WeilDivisor.ext
    intro P
    rw [WeilDivisor.coeff_add,Divisor.coeff_principal]
    have ord (i) : P.ord (v i:F) = P.ord (z i:F) - P.ord (z o:F) := by
      simpa only [v,Units.val_div_eq_div_val] using P.ord_div (z i).ne_zero (z o).ne_zero
    obtain ⟨i,hi⟩ := coordinateMinimum hF v P
    have lo := (mem_riemannRochSpace_iff_neg_le_ord (z i).ne_zero).mp (bound i) P
    obtain ⟨j,hj⟩ := tight P
    have nonneg := WeilDivisor.coeff_nonneg (coordinateEffective hF v j) P
    rw [WeilDivisor.coeff_add,Divisor.coeff_principal] at nonneg
    rw [ord] at hi nonneg
    omega
  have dim (j) := scaledCoordinatePowerRank (fun i => (v i:F)) (fun i => (z i:F)) (z o:F)⁻¹
    (inv_ne_zero (z o).ne_zero) (fun i => by simp [v,div_eq_mul_inv,mul_comm]) j
  have lim := curveCoordinateHilbertSlope hF v one (by simpa only [v,Units.val_div_eq_div_val] using gen)
  simpa only [poles,map_add,Divisor.degree_principal,add_zero,dim] using lim

/-- The zero divisor of each homogeneous coordinate section has degree e.
At each place one section is a unit in the normalized trivialization. -/
theorem curveCoordinateZeroDivisors (hF : IsFunctionField ℂ F) (v : Fin 5 → Fˣ)
    (one : v 0 = 1) (gen : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤)
    (e : ℕ) (slope : Tendsto (fun n : ℕ =>
      (Module.finrank ℂ ((Submodule.span ℂ (Set.range (fun i => (v i:F))))^n : Submodule ℂ F) : ℝ)/n)
      atTop (𝓝 (e:ℝ))) :
    let D := coordinatePoleDivisor hF v
    let Z i := Divisor.principal hF (v i) + D
    Divisor.degree D = e ∧ (∀ i, 0 ≤ Z i ∧ Divisor.degree (Z i) = e) ∧
      ∀ P : Place ℂ F, ∃ i, (Z i).coeff P = 0 := by
  intro D Z
  have eqn : Divisor.degree D = (e:ℤ) := by
    exact_mod_cast tendsto_nhds_unique (curveCoordinateHilbertSlope hF v one gen) slope
  refine ⟨eqn,fun i => ⟨coordinateEffective hF v i,?_⟩,fun P => ?_⟩
  · simp [Z,Divisor.degree_principal,eqn]
  · obtain ⟨i,hi⟩ := coordinateMinimum hF v P
    refine ⟨i,?_⟩
    simp [Z,D,WeilDivisor.coeff_add,hi]

/-- After. Suppose any rank-sized subfamily of the coordinates
is linearly independent. At most e coordinate sections can
vanish at the same point of a projective curve of degree e. -/
theorem curveCoordinateZeroCount (hF : IsFunctionField ℂ F) (v : Fin 5 → Fˣ)
    (one : v 0 = 1) (e : ℕ) (degree : Divisor.degree (coordinatePoleDivisor hF v) = e)
    (uniform : ∀ s : Finset (Fin 5), s.card = Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun i => (v i:F)))) → LinearIndependent ℂ (fun i : s => (v i:F)))
    (P : Place ℂ F) :
    (univ.filter fun i => 0 < (Divisor.principal hF (v i)+coordinatePoleDivisor hF v).coeff P).card ≤ e := by
  classical
  let D := coordinatePoleDivisor hF v
  let W := Submodule.span ℂ (Set.range (fun i => (v i:F)))
  let Z := univ.filter (fun i => 0 < (Divisor.principal hF (v i)+D).coeff P)
  have eff : 0 ≤ D := coordinatePoleDivisorEffective hF v one
  have mem (i) : (v i:F) ∈ riemannRochSpace D :=
    (mem_riemannRochSpace_units_iff hF).mpr (coordinateEffective hF v i)
  have : Module.Finite ℂ (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have : Module.Finite ℂ W := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))
  have inc : W ≤ riemannRochSpace D := Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)
  have bd := Divisor.dim_le_degree_posPart_add_one hF isIntegrallyClosedIn_of_isAlgClosed D
  rw [posPart_eq_self.mpr eff,degree,Divisor.dim_def] at bd
  have rank : Module.finrank ℂ W ≤ e+1 := (Submodule.finrank_mono inc).trans (by exact_mod_cast bd)
  change Z.card ≤ e
  by_contra! large
  obtain ⟨s,sub,card⟩ := Finset.exists_subset_card_eq (show Module.finrank ℂ W ≤ Z.card by omega)
  let U := Submodule.span ℂ (Set.range (fun i : s => (v i:F)))
  have all : U = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun i => Submodule.subset_span ⟨i.val,rfl⟩)))
    (by simpa [U] using (finrank_span_eq_card (uniform s card)).trans (by simpa using card))
  have vanish : U ≤ riemannRochSpace (D-WeilDivisor.ofPoint P) := by
    apply Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
    intro i
    by_contra bad
    have ord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint (mem i) bad
    have pos := (Finset.mem_filter.mp (sub i.property)).2
    rw [WeilDivisor.coeff_add,Divisor.coeff_principal,ord] at pos
    omega
  obtain ⟨i,hit⟩ := coordinateMinimum hF v P
  have low := (mem_riemannRochSpace_iff_neg_le_ord (v i).ne_zero).mp
    (vanish (all ▸ (Submodule.subset_span (Set.mem_range_self i) : (v i:F) ∈ W))) P
  rw [WeilDivisor.coeff_sub,WeilDivisor.coeff_ofPoint_self] at low
  change P.ord (v i:F) = -D.coeff P at hit
  omega

/-- The common trivialization shifts the five function orders by the same
integer, makes them nonnegative, and leaves at least one order zero. -/
theorem coordinateOrdersAtPlace (hF : IsFunctionField ℂ F) (v : Fin 5 → Fˣ) (P : Place ℂ F) :
    let a i := ((Divisor.principal hF (v i) + coordinatePoleDivisor hF v).coeff P).toNat
    (∀ i, (a i:ℤ) = P.ord (v i:F) + (coordinatePoleDivisor hF v).coeff P) ∧ ∃ i, a i = 0 := by
  intro a
  have eqn (i) : (a i:ℤ) = P.ord (v i:F) + (coordinatePoleDivisor hF v).coeff P := by
    dsimp only [a]
    rw [Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg (coordinateEffective hF v i) P),
      WeilDivisor.coeff_add,Divisor.coeff_principal]
  obtain ⟨i,hi⟩ := coordinateMinimum hF v P
  refine ⟨eqn,i,?_⟩
  have := eqn i
  omega

/-- At P, the orders of the five homogeneous sections after the common
trivialization of their line bundle, rearranged in decreasing order. -/
def sortedCoordinateOrders (hF : IsFunctionField ℂ F) (v : Fin 5 → Fˣ) (P : Place ℂ F) : Fin 5 → ℕ :=
  let m i := ((Divisor.principal hF (v i) + coordinatePoleDivisor hF v).coeff P).toNat
  m ∘ Tuple.sortDesc m

/-- The places at which at least one homogeneous coordinate section vanishes. -/
def coordinateZeroSupport (hF : IsFunctionField ℂ F) (v : Fin 5 → Fˣ) : Finset (Place ℂ F) := by
  classical
  exact univ.biUnion (fun i => (Divisor.principal hF (v i) + coordinatePoleDivisor hF v).support)

/-- The finite zero support and the normalized orders on it
give exactly 5e. Off that support all five orders vanish. -/
theorem curveCoordinateOrderSum (hF : IsFunctionField ℂ F) (v : Fin 5 → Fˣ)
    (one : v 0 = 1) (gen : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤)
    (e : ℕ) (slope : Tendsto (fun n : ℕ =>
      (Module.finrank ℂ ((Submodule.span ℂ (Set.range (fun i => (v i:F))))^n : Submodule ℂ F) : ℝ)/n)
      atTop (𝓝 (e:ℝ))) :
    let m := sortedCoordinateOrders hF v
    let S := coordinateZeroSupport hF v
    (∀ P, Antitone (m P)) ∧ (∀ P, m P 4 = 0) ∧
      (∀ P ∉ S, ∀ i, m P i = 0) ∧ (∑ P ∈ S, ∑ i, m P i) = 5*e := by
  classical
  intro m S
  let Z i := Divisor.principal hF (v i) + coordinatePoleDivisor hF v
  let a P i := ((Z i).coeff P).toNat
  have ⟨_,sections,unit⟩ := curveCoordinateZeroDivisors hF v one gen e slope
  have sorted (P) : Antitone (m P) := Tuple.antitone_sortDesc (a P)
  have incl (i) : (Z i).support ⊆ S :=
    subset_biUnion_of_mem (fun j => (Z j).support) (mem_univ i)
  have card (i) : ∑ P ∈ S, a P i = e := by
    have eqn := (sections i).2
    change Divisor.degree (Z i) = e at eqn
    rw [Divisor.degree_eq_sum_support] at eqn
    have total : ∑ P ∈ S, (Z i).coeff P = (e:ℤ) := by
      change ∑ P ∈ S, (Z i) P = (e:ℤ)
      rw [← sum_subset (incl i) (fun P _ hP => Finsupp.notMem_support_iff.mp hP)]
      simpa [WeilDivisor.coeff_eq_apply,fun P : Place ℂ F => P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF] using eqn
    have nz (P) : 0 ≤ (Z i).coeff P := WeilDivisor.coeff_nonneg (sections i).1 P
    exact_mod_cast (by simpa only [Nat.cast_sum,a,Int.toNat_of_nonneg (nz _)] using total :
      (↑(∑ P ∈ S, a P i) : ℤ) = e)
  refine ⟨sorted,fun P => ?_,fun P hp i => ?_,?_⟩
  · obtain ⟨i,hi⟩ := unit P
    let σ := Tuple.sortDesc (a P)
    have le := sorted P (show σ.symm i ≤ 4 from Fin.le_last _)
    change a P (σ 4) ≤ a P (σ (σ.symm i)) at le
    rw [Equiv.apply_symm_apply] at le
    have eqn : a P i = 0 := congrArg Int.toNat hi
    exact Nat.eq_zero_of_le_zero (le.trans_eq eqn)
  · let j := Tuple.sortDesc (a P) i
    have h : P ∉ (Z j).support := fun h => hp (incl j h)
    change ((Z j) P).toNat = 0
    rw [Finsupp.notMem_support_iff.mp h]; rfl
  · have perm (P) : ∑ i, m P i = ∑ i, a P i := Equiv.sum_comp (Tuple.sortDesc (a P)) (a P)
    simp_rw [perm]
    rw [sum_comm]
    simp [card]

end
end SquareFreeQuintic
