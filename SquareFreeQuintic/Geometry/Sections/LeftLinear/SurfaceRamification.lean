/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceSlices
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! The two completed fibres over n=θℓ. The series variable
is n−θℓ and the shared direction is in the residue field. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
open scoped PowerSeries
noncomputable section

/-- Every integral root specializing to zero contributes a factor of the
uniformizer to the constant coefficient of a split polynomial. -/
private theorem uniformizerDvdRoots {k : Type*} [Field k] [DecidableEq k] (m : Multiset k⟦X⟧) :
    PowerSeries.X^((m.map PowerSeries.constantCoeff).count (0:k)) ∣ (m.map Neg.neg).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases h : PowerSeries.constantCoeff a = 0
    · simpa [Multiset.count_cons,h,pow_succ'] using
        mul_dvd_mul (PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (-a) = 0 by simp [h])) ih
    · simpa [Multiset.count_cons,h,Ne.symm h] using dvd_mul_of_dvd_right ih (-a)

/-- A unit leading coefficient puts all Laurent-series roots in the integral
series ring. If four roots reduce to zero, their product has order at least
four, incompatible with a constant term of exact order two. -/
theorem complementarySeriesNotSplit {k : Type*} [Field k] (F : k⟦X⟧[X])
    (lead : IsUnit F.leadingCoeff) (low : X^4 ∣ F.map PowerSeries.constantCoeff)
    (bot : PowerSeries.coeff 2 (F.coeff 0) ≠ 0) :
    ¬ (F.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))).Splits := by
  classical
  let j := algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
  let π := PowerSeries.constantCoeff (R := k)
  intro hs
  have integralSplit : F.Splits := by
    apply hs.of_splits_map_of_injective (IsFractionRing.injective _ _)
    intro a ha
    let u := lead.unit
    refine IsIntegrallyClosed.algebraMap_eq_of_integral (K := FractionRing k⟦X⟧) ?_
    refine ⟨C (↑u⁻¹ : k⟦X⟧)*F,monic_C_mul_of_mul_leadingCoeff_eq_one ?_,?_⟩
    · rw [← lead.unit_spec]; exact u.inv_mul
    · have hr := isRoot_of_mem_roots ha
      rw [eval₂_mul,eval₂_eq_eval_map]
      rw [eval₂_eq_eval_map]
      change _ * (F.map j).eval a = 0
      rw [show (F.map j).eval a = 0 from hr,mul_zero]
  have lead0 : π F.leadingCoeff ≠ 0 := (lead.map π).ne_zero
  have residue : F.map π ≠ 0 := by
    intro h
    have z := congrArg (fun p : k[X] => p.coeff F.natDegree) h
    simp only [coeff_map,coeff_natDegree,coeff_zero] at z
    exact lead0 z
  have count : 4 ≤ (F.roots.map π).count 0 := by
    rw [← integralSplit.roots_map_of_ne_zero residue,count_roots,le_rootMultiplicity_iff residue]
    simpa using low
  have prod := (pow_dvd_pow (PowerSeries.X : k⟦X⟧) count).trans (uniformizerDvdRoots F.roots)
  have div : PowerSeries.X^4 ∣ F.coeff 0 := by
    conv_rhs => rw [integralSplit.eq_prod_roots]
    rw [coeff_C_mul,coeff_zero_eq_eval_zero,eval_multiset_prod]
    simpa [Multiset.map_map,Function.comp_def] using dvd_mul_of_dvd_right prod F.leadingCoeff
  exact bot (PowerSeries.X_pow_dvd_iff.mp div 2 (by decide))

/-- Five simple residue roots of the external fibre give splitting over the
same Laurent-series field. The coefficients may vary with the series variable. -/
theorem externalSeriesSplits {k : Type*} [Field k] [IsAlgClosed k] (F : k⟦X⟧[X])
    (deg : F.natDegree ≤ 5) (full : (F.map PowerSeries.constantCoeff).natDegree = 5)
    (sep : (F.map PowerSeries.constantCoeff).Separable) :
    (F.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))).Splits := by
  classical
  let f := F.map PowerSeries.constantCoeff
  let Z := f.roots.toFinset
  have size : Fintype.card Z = 5 := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots sep),
      splits_iff_card_roots.mp (IsAlgClosed.splits _),full]
  have simple (a : Z) : f.IsRoot a.val ∧ f.derivative.eval a.val ≠ 0 := by
    have root : f.IsRoot a.val := isRoot_of_mem_roots (Multiset.mem_toFinset.mp a.property)
    exact ⟨root,by simpa [f,aeval_def] using sep.aeval_derivative_ne_zero (x := a.val) (by simpa [aeval_def] using root)⟩
  choose y hy hcy _ using fun a : Z => liftSimpleSeriesRoot F (simple a).1 (simple a).2
  let j := algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
  let r : Z ↪ FractionRing k⟦X⟧ := ⟨fun a => j (y a),fun a b eqn => Subtype.ext
    (by simpa only [hcy] using congrArg PowerSeries.constantCoeff ((IsFractionRing.injective _ _) eqn))⟩
  have nz : F.map j ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr
    intro zero; simp [zero] at full
  have sub : (Finset.univ.map r).val ≤ (F.map j).roots := by
    apply Multiset.le_iff_subset (Finset.univ.map r).nodup |>.mpr
    intro a ha
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (show a ∈ Finset.univ.map r from ha)
    apply (mem_roots nz).mpr
    change (F.map j).eval (j (y a)) = 0
    rw [eval_map_apply,show F.eval (y a) = 0 from hy a,map_zero]
  have bound := Multiset.card_le_card sub
  simp only [Finset.card_val,Finset.card_map,Finset.card_univ,size] at bound
  exact splits_iff_card_roots.mpr (le_antisymm (card_roots' _) ((natDegree_map_le.trans deg).trans bound))

/-- Complete the actual surface equation at n=θℓ. The index weights become
qᵢ=δᵢ+t and π embeds the shared direction x into the residue field. -/
def surfaceCompletedFibre {k : Type*} [Field k] (π : ℂ[X] →+* k) (b : Fin 18 → ℂ)
    (δ : Fin 3 → ℂ) : k⟦X⟧[X] :=
  let q (i : Fin 3) := PowerSeries.C (π (C (δ i))) + PowerSeries.X
  ∑ c, monomial (surfaceBoundaryColumn c 1).val
    (PowerSeries.C (π (C (b c) * X^(surfaceBoundaryColumn c 0).val)) *
      q (surfaceMonomial c).2.1 * q (surfaceMonomial c).2.2)

private theorem completedDegree {k : Type*} [Field k] (π : ℂ[X] →+* k) (b : Fin 18 → ℂ) (δ : Fin 3 → ℂ) :
    (surfaceCompletedFibre π b δ).natDegree ≤ 5 := by
  apply natDegree_sum_le_of_forall_le
  intro c _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (surfaceBoundaryColumn c 1).isLt)

private theorem completedResidue {k : Type*} [Field k] (π : ℂ[X] →+* k) (b : Fin 18 → ℂ)
    (δ : Fin 3 → ℂ) :
    (surfaceCompletedFibre π b δ).map PowerSeries.constantCoeff =
      (surfaceSliceAt C (fun c => δ (surfaceMonomial c).2.1 * δ (surfaceMonomial c).2.2 * b c) X).map π := by
  simp only [surfaceCompletedFibre,surfaceSliceAt,Polynomial.map_sum,map_monomial,map_mul,map_add,
    PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero]
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (monomial _)
  ring

private theorem completedSectionResidue {k : Type*} [Field k]
    (π : ℂ[X] →+* k) (hi : Function.Injective π) (P : BiPoly 3) (hp : bidegree P 1 2)
    (z q : Fin 3 → ℂ) (s : ℂ) :
    let F := surfaceSliceAt C (surfaceSliceWeights P z q s) X
    let f := F.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
    let b c := s * boundaryCoefficient P z (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
    (surfaceCompletedFibre π b q).map PowerSeries.constantCoeff = f.map (IsFractionRing.lift hi) := by
  intro F f b
  let i := algebraMap ℂ[X] (FractionRing ℂ[X])
  let j : FractionRing ℂ[X] →+* k := IsFractionRing.lift hi
  have ji : j.comp i = π := RingHom.ext fun v => IsFractionRing.lift_algebraMap hi v
  have red : (surfaceCompletedFibre π b q).map PowerSeries.constantCoeff = f.map j := by
    change _ = (F.map i).map j
    rw [completedResidue,Polynomial.map_map,ji]
    congr 2
    funext c
    simp only [b,surfaceSliceWeights,surfaceExternalWeight P hp]
    ring
  exact red

/-- For an actual normalized section, the completed fibre specializes to the
same external quintic tested by the resultant. -/
theorem surfaceExternalFibreSplits {k : Type*} [Field k] [IsAlgClosed k]
    (π : ℂ[X] →+* k) (hi : Function.Injective π) (P : BiPoly 3) (hp : bidegree P 1 2)
    (z q : Fin 3 → ℂ) (s : ℂ) :
    let F := surfaceSliceAt C (surfaceSliceWeights P z q s) X
    let f := F.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
    let b c := s * boundaryCoefficient P z (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
    f.natDegree = 5 → f.Separable →
      ((surfaceCompletedFibre π b q).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))).Splits := by
  intro F f b deg sep
  have red := completedSectionResidue π hi P hp z q s
  apply externalSeriesSplits _ (completedDegree ..)
  · rw [red,natDegree_map]; exact deg
  · rw [red]; exact sep.map

/-- Full degree, nonzero constant coefficient, and separability persist
over the completed field. The input weights may vary with the uniformizer. -/
theorem surfaceExternalFibreDegree {k : Type*} [Field k] [CharZero k]
    (π : ℂ[X] →+* k) (hi : Function.Injective π) (P : BiPoly 3) (hp : bidegree P 1 2)
    (z q : Fin 3 → ℂ) (s : ℂ) :
    let F := (surfaceSliceAt C (surfaceSliceWeights P z q s) X).map (algebraMap ℂ[X] (FractionRing ℂ[X]))
    let b c := s * boundaryCoefficient P z (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
    let G := (surfaceCompletedFibre π b q).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))
    F.natDegree = 5 → F.coeff 0 ≠ 0 → F.Separable → G.natDegree = 5 ∧ G.coeff 0 ≠ 0 ∧ G.Separable := by
  intro F b G deg bot sep
  let j := algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
  let : CharZero (FractionRing k⟦X⟧) := charZero_of_injective_ringHom (j.comp (PowerSeries.C (R := k))).injective
  have red : (surfaceCompletedFibre π b q).map PowerSeries.constantCoeff = F.map (IsFractionRing.lift hi) :=
    completedSectionResidue π hi P hp z q s
  apply quinticFromResidue (surfaceCompletedFibre π b q) PowerSeries.constantCoeff j
    (IsFractionRing.injective _ _) (completedDegree ..)
  · rw [red,natDegree_map]; exact deg
  · rw [red,coeff_map]; exact (_root_.map_ne_zero (IsFractionRing.lift hi)).mpr bot
  · rw [red]; exact sep.map

private theorem binomialRows {R : Type*} [CommRing R] (u : Fin 18 → R) (n : ℕ) :
    (∑ c, monomial (surfaceBoundaryColumn c 1).val (u c)).coeff n =
      ∑ c ∈ Finset.univ.filter (fun c => (surfaceBoundaryColumn c 1).val = n), u c := by
  simp only [finsetSum_coeff,coeff_monomial_apply,Finset.sum_filter]

/-- In the complementary chart the coefficients of y⁰ through y³ vanish
modulo t. Width five supplies a nonzero coefficient at each endpoint.
Distinct x powers at both ends prevent cancellation over the shared field. -/
theorem surfaceComplementaryFibreNotSplit {k : Type*} [Field k] (π : ℂ[X] →+* k)
    (hi : Function.Injective π) (b : Fin 18 → ℂ) (δ : Fin 3 → ℂ)
    (hx : δ 0 ≠ 0) (hz : δ 1 = 0) (hr : δ 2 ≠ 0)
    (base : b 3 ≠ 0 ∨ b 15 ≠ 0) (top : b 6 ≠ 0 ∨ b 8 ≠ 0 ∨ b 11 ≠ 0) :
    ¬ ((surfaceCompletedFibre π b δ).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))).Splits := by
  let F := surfaceCompletedFibre π b δ
  let A : ℂ[X] := monomial 5 (b 3) + monomial 4 (b 15)
  let B : ℂ[X] := monomial 0 (b 6*δ 0^2) + monomial 2 (b 8*δ 0*δ 2) + monomial 4 (b 11*δ 2^2)
  have anz : A ≠ 0 := by
    intro h
    rcases base with h3 | h15
    · apply h3; simpa [A,coeff_monomial_apply] using congrArg (fun p : ℂ[X] => p.coeff 5) h
    · apply h15; simpa [A,coeff_monomial_apply] using congrArg (fun p : ℂ[X] => p.coeff 4) h
  have bnz : B ≠ 0 := by
    intro h
    rcases top with h6 | h8 | h11
    · have v := congrArg (fun p : ℂ[X] => p.coeff 0) h; simp only [B,coeff_add,coeff_monomial_apply,coeff_zero] at v; norm_num [h6,hx] at v
    · have v := congrArg (fun p : ℂ[X] => p.coeff 2) h; simp only [B,coeff_add,coeff_monomial_apply,coeff_zero] at v; norm_num [h8,hx,hr] at v
    · have v := congrArg (fun p : ℂ[X] => p.coeff 4) h; simp only [B,coeff_add,coeff_monomial_apply,coeff_zero] at v; norm_num [h11,hr] at v
  have c0 : F.coeff 0 = PowerSeries.C (π A) * PowerSeries.X^2 := by
    simp only [F,surfaceCompletedFibre,binomialRows,
      show (Finset.univ.filter (fun c => (surfaceBoundaryColumn c 1).val = 0)) = {3,15} by decide]
    norm_num [A,surfaceBoundaryColumn,surfaceMonomial,hz,← C_mul_X_pow_eq_monomial,map_add]
    ring
  let ρ := PowerSeries.constantCoeff (R := k)
  have row (k' : ℕ) : (F.map ρ).coeff k' = ∑ c ∈ Finset.univ.filter
      (fun c => (surfaceBoundaryColumn c 1).val = k'),
      π (C (δ (surfaceMonomial c).2.1 * δ (surfaceMonomial c).2.2 * b c) * X^(surfaceBoundaryColumn c 0).val) := by
    rw [completedResidue,coeff_map,surfaceSliceAt,binomialRows,map_sum]
  have c5 : ρ (F.coeff 5) = π B := by
    rw [← coeff_map,row,show (Finset.univ.filter (fun c => (surfaceBoundaryColumn c 1).val = 5)) = {6,8,11} by decide]
    norm_num [B,surfaceBoundaryColumn,surfaceMonomial,← C_mul_X_pow_eq_monomial,map_add,map_pow,map_mul]
    ring
  have c5n : ρ (F.coeff 5) ≠ 0 := c5.trans_ne (fun h => bnz ((map_eq_zero_iff π hi).mp h))
  have deg : F.natDegree = 5 := le_antisymm (completedDegree ..) (le_natDegree_of_ne_zero
    (show F.coeff 5 ≠ 0 from fun h => c5n (by rw [h,map_zero])))
  apply complementarySeriesNotSplit F
  · rw [← coeff_natDegree,deg]
    exact PowerSeries.isUnit_iff_constantCoeff.mpr c5n.isUnit
  · apply X_pow_dvd_iff.mpr
    intro i h
    rw [row]
    apply Finset.sum_eq_zero
    intro c hc
    have e := (Finset.mem_filter.mp hc).2
    have hasY : ∀ c : Fin 18, (surfaceBoundaryColumn c 1).val < 4 →
        (surfaceMonomial c).2.1 = 1 ∨ (surfaceMonomial c).2.2 = 1 := by decide
    rcases hasY c (e.trans_lt h) with a | a <;> simp [a,hz]
  · rw [c0,PowerSeries.coeff_C_mul]
    simpa using (fun h => anz ((map_eq_zero_iff π hi).mp h) : π A ≠ 0)

/-- Two primitive coordinates on the same extension have the same
irreducible equation degree. Splitting of either equation forces
splitting of the other after any further base-field extension. -/
theorem sharedSurfaceEquations {F L M : Type*} [Field F] [Field L] [Algebra F L] [Field M] [Algebra F M]
    (y v : L) (P Q : F[X]) (hp : Irreducible P) (hq : Irreducible Q)
    (py : aeval y P = 0) (qv : aeval v Q = 0)
    (genY : IntermediateField.adjoin F {y} = ⊤) (genV : IntermediateField.adjoin F {v} = ⊤) :
    P.natDegree = Q.natDegree ∧ ((P.map (algebraMap F M)).Splits → (Q.map (algebraMap F M)).Splits) := by
  have iy : IsIntegral F y := (show IsAlgebraic F y from ⟨P,hp.ne_zero,py⟩).isIntegral
  have iv : IsIntegral F v := (show IsAlgebraic F v from ⟨Q,hq.ne_zero,qv⟩).isIntegral
  have degree {x : L} (p : F[X]) (ip : Irreducible p) (hx : aeval x p = 0) (ix : IsIntegral F x)
      (gen : IntermediateField.adjoin F {x} = ⊤) : p.natDegree = Module.finrank F L := by
    have h := congrArg Polynomial.natDegree (minpoly.eq_of_irreducible ip hx)
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr ip.ne_zero)),← IntermediateField.adjoin.finrank ix,gen] at h
    exact h.trans IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  refine ⟨(degree P hp py iy genY).trans (degree Q hq qv iv genV).symm,?_⟩
  intro hs
  have ms : ((minpoly F y).map (algebraMap F M)).Splits :=
    hs.of_dvd (Polynomial.map_ne_zero hp.ne_zero) (Polynomial.map_dvd _ (minpoly.dvd F y py))
  have mv := IntermediateField.splits_of_mem_adjoin F L (L := M) (S := {y})
    (fun x hx => by obtain rfl := Set.mem_singleton_iff.mp hx; exact ⟨iy,ms⟩)
    (genY ▸ show v ∈ (⊤ : IntermediateField F L) from trivial)
  have h := (Splits.C ((algebraMap F M) Q.leadingCoeff)).mul mv
  simpa only [← map_C,← Polynomial.map_mul,← minpoly.Irreducible.eq_minpoly hq qv] using h

end
end SquareFreeQuintic
