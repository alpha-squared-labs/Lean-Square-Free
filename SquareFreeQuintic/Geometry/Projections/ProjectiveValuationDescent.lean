/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.ProjectiveGraphFibre
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! A normal local ring admits a right chart if all dominating valuation
rings have constant normalized right residues. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial IsLocalRing
open scoped nonZeroDivisors
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem chartResiduePolynomial (R : LocalSubring K)
    [Algebra ℂ R.toSubring] [IsScalarTower ℂ R.toSubring K] (y : Fin 5 → K)
    (q i : Fin 5)
    (constant : ∀ (V : ValuationSubring K), R ≤ V.toLocalSubring →
      (∀ j, y j/y q ∈ V) → ∃ c : ℂ, y i/y q - algebraMap ℂ K c ∈ V.nonunits) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∀ (V : ValuationSubring K), R ≤ V.toLocalSubring →
      (∀ j, y j/y q ∈ V) → P.eval₂ (algebraMap ℂ K) (y i/y q) ∈ V.nonunits := by
  let A := Subring.closure ((R.toSubring : Set K) ∪ Set.range (fun j => y j/y q))
  have inc : R.toSubring ≤ A := fun x hx => Subring.subset_closure (Or.inl hx)
  let r : R.toSubring →+* A := Subring.inclusion inc
  let c : ℂ →+* A := r.comp (algebraMap ℂ R.toSubring)
  have cK : A.subtype.comp c = algebraMap ℂ K :=
    RingHom.ext fun a => (IsScalarTower.algebraMap_apply ℂ R.toSubring K a).symm
  let u (j : Fin 5) : A := ⟨y j/y q,Subring.subset_closure (Or.inr (Set.mem_range_self j))⟩
  let f := eval₂RingHom c (u i)
  let J := (maximalIdeal R.toSubring).map r
  have eval (P : ℂ[X]) : (f P : K) = P.eval₂ (algebraMap ℂ K) (y i/y q) := by
    change A.subtype (P.eval₂ c (u i)) = _
    rw [hom_eval₂,cK]
    rfl
  have relation : ∃ P : ℂ[X], P ≠ 0 ∧ f P ∈ J := by
    by_contra! none
    let U := (ℂ[X]⁰).map f
    have disjoint : Disjoint (J : Set A) U := by
      rw [Set.disjoint_left]
      rintro _ hm ⟨P,hP,rfl⟩
      exact none P (nonZeroDivisors.ne_zero hP) hm
    obtain ⟨p,prime,above,avoid⟩ := J.exists_le_prime_disjoint U disjoint
    let S := LocalSubring.ofPrime A p
    let incl := LocalSubring.le_ofPrime A p
    obtain ⟨V,dom⟩ := S.exists_le_valuationSubring
    have below : R ≤ V.toLocalSubring := by
      refine le_trans ⟨inc.trans incl, ?_⟩ dom
      refine ⟨fun x hx => ?_⟩
      by_contra nx
      have small : ¬IsUnit (algebraMap A S.toSubring (r x)) := by
        rw [IsLocalization.AtPrime.isUnit_to_map_iff S.toSubring p]
        exact fun hp => hp (above (Ideal.mem_map_of_mem r nx))
      exact small hx
    obtain ⟨a,ha⟩ := constant V below (fun j => dom.1 (incl (u j).property))
    let P : ℂ[X] := X - C a
    have member : f P ∈ U := ⟨P,mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero a),rfl⟩
    have unit : IsUnit (algebraMap A S.toSubring (f P)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff S.toSubring p _).mpr (fun hp =>
        Set.disjoint_left.mp avoid hp member)
    have value : (f P : K) = y i/y q - algebraMap ℂ K a := by rw [eval]; simp [P]
    have unitV := unit.map (Subring.inclusion dom.1)
    exact (V.coe_mem_nonunits_iff.mp (value.symm ▸ ha)) unitV
  obtain ⟨P,np,hp⟩ := relation
  refine ⟨P,np,fun V dom integral => ?_⟩
  have AV : A ≤ V.toSubring := by
    apply Subring.closure_le.mpr
    rintro x (h | ⟨j,rfl⟩)
    · exact dom.1 (show x ∈ R.toSubring from h)
    · exact integral j
  let b : A →+* V := Subring.inclusion AV
  let iR : R.toSubring →+* V := Subring.inclusion dom.1
  let _ : IsLocalHom iR := dom.2
  have small : J ≤ (maximalIdeal V).comap b := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change iR x ∈ maximalIdeal V
    exact map_nonunit iR x hx
  exact eval P ▸ V.coe_mem_nonunits_iff.mpr (small hp)

private theorem chartResidueRoot (R : LocalSubring K)
    [Algebra ℂ R.toSubring] [IsScalarTower ℂ R.toSubring K]
    (V : ValuationSubring K) (dom : R ≤ V.toLocalSubring) (x : V) (c : ℂ)
    (point : (x:K) - algebraMap ℂ K c ∈ V.nonunits) {P : ℂ[X]} (np : P ≠ 0)
    (vanish : P.eval₂ (algebraMap ℂ K) (x:K) ∈ V.nonunits) : c ∈ P.roots := by
  let a : ℂ →+* V := (Subring.inclusion dom.1).comp (algebraMap ℂ R.toSubring)
  let f := V.toSubring.subtype
  have coeff : f.comp a = algebraMap ℂ K :=
    RingHom.ext fun z => (IsScalarTower.algebraMap_apply ℂ R.toSubring K z).symm
  have xr : residue V x = residue V (a c) := by
    have small : x - a c ∈ maximalIdeal V :=
      V.coe_mem_nonunits_iff.mp (by change (x:K) - f (a c) ∈ V.nonunits; rwa [←RingHom.comp_apply,coeff])
    exact sub_eq_zero.mp (by simpa only [map_sub] using (residue_eq_zero_iff _).mpr small)
  have hx : f (P.eval₂ a x) ∈ V.nonunits := by rwa [hom_eval₂,coeff]
  have hz := (residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp hx)
  rw [hom_eval₂,xr,←RingHom.comp_apply,eval₂_hom] at hz
  apply (mem_roots np).mpr
  exact (map_eq_zero_iff _ (RingHom.injective ((residue V).comp a))).mp hz

private theorem finiteChartLinearForm (P : Fin 5 → Fin 5 → ℂ[X]) :
    ∃ t : ℂ, ∀ (q : Fin 5) (w : Fin 5 → ℂ), w q = 1 →
      (∀ i, w i ∈ (P q i).roots) → ∑ i, t ^ i.val * w i ≠ 0 := by
  classical
  let C (q : Fin 5) := {w : Fin 5 → ℂ | w q = 1 ∧ ∀ i, w i ∈ (P q i).roots}
  let F (w : Fin 5 → ℂ) := ∑ i, Polynomial.C (w i)*X^i.val
  have finiteC (q : Fin 5) : (C q).Finite :=
    (Set.Finite.pi' fun i => ((P q i).roots.toFinset.finite_toSet)).subset (fun w hw i =>
      Multiset.mem_toFinset.mpr (hw.2 i))
  let bad := ⋃ w ∈ ⋃ q, C q, ((F w).roots.toFinset : Set ℂ)
  have finiteBad : bad.Finite :=
    (Set.finite_iUnion finiteC).biUnion (fun w _ => (F w).roots.toFinset.finite_toSet)
  obtain ⟨t,ht⟩ := finiteBad.exists_notMem
  refine ⟨t,fun q w hq hw zero => ht ?_⟩
  have coeff : (F w).coeff q.val = 1 := by
    simp [F,←Fin.ext_iff,hq]
  have nf : F w ≠ 0 := fun e => one_ne_zero (coeff.symm.trans (by rw [e,coeff_zero]))
  have root : (F w).eval t = 0 := by
    simpa only [F,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_comm] using zero
  exact Set.mem_iUnion₂.mpr ⟨w,Set.mem_iUnion.mpr ⟨q,hq,hw⟩,
    Multiset.mem_toFinset.mpr ((mem_roots nf).mpr root)⟩

set_option maxHeartbeats 800000 in
/-- If every dominating valuation sees only constant coordinate ratios
in its live right chart, a linear form is live in all these charts.
Normality puts the ratios with that denominator in the left local ring.
A unit among their coordinates then supplies an actual right pivot. -/
theorem projectiveValuationDescent (R : LocalSubring K)
    [Algebra ℂ R.toSubring] [IsScalarTower ℂ R.toSubring K] [IsIntegrallyClosedIn R.toSubring K]
    (y : Fin 5 → K) (live : ∀ i, y i ≠ 0)
    (constant : ∀ (V : ValuationSubring K), R ≤ V.toLocalSubring → ∀ q : Fin 5,
      (∀ i, y i/y q ∈ V) → ∀ i, ∃ c : ℂ, y i/y q - algebraMap ℂ K c ∈ V.nonunits) :
    ∃ q : Fin 5, ∀ i, y i/y q ∈ R.toSubring := by
  classical
  choose P np vanish using fun q i => chartResiduePolynomial R y q i
    (fun V dom chart => constant V dom q chart i)
  obtain ⟨t,nt⟩ := finiteChartLinearForm P
  let linear := ∑ i, algebraMap ℂ K (t^i.val) * y i
  have chart (V : ValuationSubring K) (dom : R ≤ V.toLocalSubring) :
      linear ≠ 0 ∧ ∀ i, y i/linear ∈ V := by
    let a : ℂ →+* V := (Subring.inclusion dom.1).comp (algebraMap ℂ R.toSubring)
    have aK (c : ℂ) : (a c : K) = algebraMap ℂ K c :=
      (IsScalarTower.algebraMap_apply ℂ R.toSubring K c).symm
    obtain ⟨q,_,largest⟩ := (univ : Finset (Fin 5)).exists_max_image
      (fun i => V.valuation (y i)) univ_nonempty
    have ratios (i : Fin 5) : y i/y q ∈ V := V.mem_of_valuation_le_one _ (by
      rw [Valuation.map_div,div_le_one₀ ((map_ne_zero V.valuation).mpr (live q)).pos]
      exact largest i (mem_univ i))
    let x (i : Fin 5) : V := ⟨_,ratios i⟩
    choose w hw using constant V dom q ratios
    have value (i : Fin 5) : residue V (x i) = residue V (a (w i)) := by
      apply sub_eq_zero.mp
      rw [←map_sub,residue_eq_zero_iff,←V.coe_mem_nonunits_iff]
      change y i/y q - (a (w i):K) ∈ V.nonunits
      rw [aK]
      exact hw i
    have pivot : w q = 1 := (RingHom.injective ((residue V).comp a)) (by
      change residue V (a (w q)) = residue V (a 1)
      rw [←value,map_one,show x q = 1 from Subtype.ext (div_self (live q))])
    have roots (i : Fin 5) : w i ∈ (P q i).roots :=
      chartResidueRoot R V dom (x i) (w i) (hw i) (np q i) (vanish q i V dom ratios)
    let b : V := ∑ i, a (t^i.val) * x i
    have beq : (b:K) = linear / y q := by
      change V.toSubring.subtype b = _
      simp only [b,linear,map_sum,map_mul,Finset.sum_div,mul_div_assoc]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun c => c * (y i/y q)) (aK _)
    have bunit : IsUnit b := by
      by_contra h
      have hz := (residue_eq_zero_iff _).mpr h
      have hsum : residue V b = ((residue V).comp a) (∑ i, t^i.val * w i) := by
        simp only [b,map_sum,map_mul,value,RingHom.comp_apply]
      rw [hsum,map_eq_zero_iff _ (RingHom.injective ((residue V).comp a))] at hz
      exact nt q w pivot roots hz
    have nonzero : linear ≠ 0 := fun h => bunit.ne_zero
      (Subtype.ext (show (b:K) = 0 by rw [beq,h,zero_div]))
    refine ⟨nonzero,fun i => ?_⟩
    obtain ⟨u,hu⟩ := bunit
    have huK : (↑(↑u⁻¹ : V) : K) = (linear/y q)⁻¹ := by
      have h := congrArg V.toSubring.subtype u.mul_inv
      rw [map_mul,map_one,hu] at h
      exact eq_inv_of_mul_eq_one_right (beq ▸ h)
    have eq : (x i:K) * (↑(↑u⁻¹ : V):K) = y i/linear := by
      rw [huK]
      change y i/y q*(linear/y q)⁻¹ = _
      field_simp [live q,nonzero]
    exact eq ▸ V.mul_mem _ _ (x i).property (↑u⁻¹ : V).property
  obtain ⟨V,dom⟩ := R.exists_le_valuationSubring
  have linearLive := (chart V dom).1
  have mem (i : Fin 5) : y i/linear ∈ R.toSubring := by
    by_contra h
    obtain ⟨W,domW,off⟩ := R.exists_le_valuationSubring_of_isIntegrallyClosedIn h
    exact off ((chart W domW).2 i)
  let x (i : Fin 5) : R.toSubring := ⟨_,mem i⟩
  have scalar (c : ℂ) : ((algebraMap ℂ R.toSubring c : R.toSubring) : K) = algebraMap ℂ K c :=
    (IsScalarTower.algebraMap_apply ℂ R.toSubring K c).symm
  have sum : ∑ i, algebraMap ℂ R.toSubring (t^i.val) * x i = 1 := by
    apply Subtype.ext
    change R.toSubring.subtype (∑ i, algebraMap ℂ R.toSubring (t^i.val) * x i) = (1 : K)
    simp only [map_sum,map_mul,Subring.subtype_apply,scalar]
    change (∑ i, algebraMap ℂ K (t^i.val) * (y i/linear)) = 1
    simpa only [linear,mul_div_assoc,Finset.sum_div] using div_self linearLive
  obtain ⟨q,hq⟩ : ∃ i, IsUnit (x i) := by
    by_contra! none
    have small : (1 : R.toSubring) ∈ maximalIdeal R.toSubring := by
      rw [←sum]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (none i)
    exact (maximalIdeal.isMaximal R.toSubring).ne_top ((maximalIdeal R.toSubring).eq_top_iff_one.mpr small)
  refine ⟨q,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hq
  have zinv : (↑(↑z⁻¹ : R.toSubring):K) = (y q/linear)⁻¹ := by
    have h := congrArg R.toSubring.subtype z.mul_inv
    rw [map_mul,map_one,hz] at h
    exact eq_inv_of_mul_eq_one_right h
  have eq : (x i:K) * (↑(↑z⁻¹ : R.toSubring):K) = y i/y q := by
    rw [zinv]
    change y i/linear*(y q/linear)⁻¹ = _
    field_simp [live q,linearLive]
  exact eq ▸ R.toSubring.mul_mem (x i).property (↑z⁻¹ : R.toSubring).property

end
end SquareFreeQuintic
