/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreInfinityChart
public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-! Lifting a closed point of a block image to the two projective blocks. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial IsLocalRing
noncomputable section

set_option maxHeartbeats 1200000 in
private theorem graphPointInValuationChart {K : Type} [Field K] [Algebra ℂ K]
    (V : ValuationSubring K) [Algebra ℂ V] [IsScalarTower ℂ V K]
    (u : Fin 5 → V) (c : Fin 5 → ℂ)
    (reduce : ∀ i, residue V (u i) = residue V (algebraMap ℂ V (c i)))
    (y : Fin 5 → K) (live : ∀ i, y i ≠ 0) :
    ∃ (q : Fin 5) (w : Fin 5 → ℂ), (∀ i, y i/y q ∈ V) ∧ w q=1 ∧
      (∀ i, y i/y q ∈ V.nonunits → w i=0) ∧
      ∀ P : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ,
        aeval (Sum.elim (fun i => (u i : K)) (fun i => y i/y q)) P = 0 →
        aeval (Sum.elim c w) P = 0 := by
  classical
  let L := ResidueField V
  let _ : Algebra ℂ L := ((residue V).comp (algebraMap ℂ V)).toAlgebra
  let _ : IsScalarTower ℂ V L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨q,_,largest⟩ := (univ : Finset (Fin 5)).exists_max_image
    (fun i => V.valuation (y i)) univ_nonempty
  have ratios (i : Fin 5) : y i/y q ∈ V := V.mem_of_valuation_le_one _ (by
    rw [Valuation.map_div,div_le_one₀ ((map_ne_zero V.valuation).mpr (live q)).pos]
    exact largest i (mem_univ i))
  let v (i : Fin 5) : V := ⟨y i/y q, ratios i⟩
  let coordinates := Sum.elim u v
  let T := MvPolynomial (Fin 5 ⊕ Fin 5) ℂ
  let g : T →ₐ[ℂ] V := aeval coordinates
  have onX (i : Fin 5 ⊕ Fin 5) : g (X i) = coordinates i := aeval_X _ _
  let evalK := IsScalarTower.toAlgHom ℂ V K
  let evalL := IsScalarTower.toAlgHom ℂ V L
  have rightPivot : v q = 1 := Subtype.ext (div_self (live q))
  have eqK : evalK.comp g = aeval (Sum.elim (fun i => (u i : K)) (fun i => y i/y q)) := by
    apply MvPolynomial.algHom_ext
    rintro (i|i)
    all_goals (rw [AlgHom.comp_apply,onX,aeval_X]; rfl)
  let I := RingHom.ker g.toRingHom
  let J₀ : Ideal T := I ⊔ Ideal.span (Set.range (fun i => X (Sum.inl i) - C (c i)))
  let N := {i : Fin 5 // y i/y q ∈ V.nonunits}
  let J : Ideal T := J₀ ⊔ Ideal.span (Set.range (fun i : N => X (Sum.inr i.val)))
  have small₀ : J₀ ≤ RingHom.ker (evalL.comp g).toRingHom := by
    apply sup_le
    · intro P hp
      change g P = 0 at hp
      change evalL (g P) = 0
      rw [hp,map_zero]
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (evalL.comp g) (X (Sum.inl i) - C (c i)) = 0
      rw [map_sub,sub_eq_zero]
      have cval : (evalL.comp g) (C (c i)) = algebraMap ℂ L (c i) := (evalL.comp g).commutes (c i)
      rw [cval,AlgHom.comp_apply,onX]
      exact reduce i
  have small : J ≤ RingHom.ker (evalL.comp g).toRingHom := by
    refine sup_le small₀ (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    change evalL (g (X (Sum.inr i.val)))=0
    rw [onX]
    exact (residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp i.property)
  have proper : J ≠ ⊤ := fun h => RingHom.ker_ne_top (evalL.comp g).toRingHom (top_unique (h ▸ small))
  obtain ⟨M,mM,leM⟩ := Ideal.exists_le_maximal J proper
  obtain ⟨s,hs⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ mM
  have vanish (P : T) (mem : P ∈ J) : aeval s P = 0 :=
    (mem_vanishingIdeal_singleton_iff _ _).mp (hs ▸ leM mem)
  have first (i : Fin 5) : s (Sum.inl i) = c i := by
    have eq := vanish _ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))))
    simpa only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero] using eq
  refine ⟨q,s ∘ Sum.inr,ratios,?_,?_,fun P hp => ?_⟩
  · have eq := vanish (X (Sum.inr q)-1) (Ideal.mem_sup_left (Ideal.mem_sup_left (show g (X (Sum.inr q)-1) = 0 by
      simp only [map_sub,onX,coordinates,Sum.elim_inr,rightPivot,map_one,sub_self])))
    simpa only [Function.comp_apply,map_sub,aeval_X,map_one,sub_eq_zero] using eq
  · intro i hi
    have mem : X (Sum.inr i) ∈ J := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self (⟨i,hi⟩ : N)))
    simpa only [Function.comp_apply,aeval_X] using vanish _ mem
  · have hs' : Sum.elim c (s ∘ Sum.inr) = s := by
      funext i
      cases i with
      | inl j => exact (first j).symm
      | inr j => rfl
    rw [hs']
    apply vanish _ (Ideal.mem_sup_left (Ideal.mem_sup_left ?_))
    change g P = 0
    apply (map_eq_zero_iff evalK Subtype.val_injective).mp
    exact (DFunLike.congr_fun eqK P).trans hp

set_option maxHeartbeats 1200000 in
/-- A point in a live chart of the first projective image has a lift to
the graph. The second pivot is chosen using a valuation ring centred at
the given point. Both blocks satisfy all relations of the same affine
chart of the generic graph. -/
theorem projectiveGraphFibre {K : Type} [Field K] [Algebra ℂ K]
    (x y : Fin 5 → K) (live : ∀ i, y i ≠ 0) (z : Fin 5 → ℂ) (p : Fin 5)
    (xp : x p ≠ 0) (zp : z p ≠ 0) (point : fibreCentreOnProjectedSurface x z) :
    ∃ (q : Fin 5) (w : Fin 5 → ℂ), w q = 1 ∧
      ∀ P : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ,
        aeval (Sum.elim (fun i => x i / x p) (fun i => y i / y q)) P = 0 →
        aeval (Sum.elim (fun i => z i / z p) w) P = 0 := by
  classical
  let b := fibreBoundaryBaseEvaluation x p
  let f := (blockField x).val.comp b
  let A := f.range
  let a (j : Fin 4) : A := f.rangeRestrict (X j)
  let c (i : Fin 5) := z i / z p
  obtain ⟨φ,values⟩ := fibreCentreChartPoint x z p xp zp point
  have ker : RingHom.ker f.toRingHom = RingHom.ker b.toRingHom :=
    RingHom.ker_comp_of_injective _ (blockField x).val.injective
  let e := Ideal.quotientKerEquivRange f
  let ψ : A →ₐ[ℂ] ℂ := φ.comp ((Ideal.Quotient.factorₐ ℂ ker.le).comp e.symm.toAlgHom)
  have value (j : Fin 4) : ψ (a j) = c (p.succAbove j) := by
    have eq : e (Ideal.Quotient.mk _ (X j)) = a j := rfl
    have v := values (p.succAbove j)
    rw [Fin.insertNth_apply_succAbove] at v
    change φ (Ideal.Quotient.mk _ (X j)) = c (p.succAbove j) at v
    rw [←eq]
    change φ ((Ideal.Quotient.factorₐ ℂ ker.le) (e.symm (e (Ideal.Quotient.mk _ (X j))))) = _
    rw [e.symm_apply_apply]
    exact v
  obtain ⟨V,includes,centre⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := A.toSubring) (RingHom.ker ψ.toRingHom) (RingHom.ker_ne_top _)
  let iA : A →+* V := Subring.inclusion includes
  let const : ℂ →+* V := iA.comp (algebraMap ℂ A)
  let _ : Algebra ℂ V := const.toAlgebra
  let _ : IsScalarTower ℂ V K := IsScalarTower.of_algebraMap_eq' rfl
  have reduce (v : A) : residue V (iA v) = residue V (const (ψ v)) := by
    let u := v-algebraMap ℂ A (ψ v)
    have hu : u ∈ RingHom.ker ψ.toRingHom := by
      change ψ u = 0
      simp [u]
    have nonunit : (iA u : K) ∈ V.nonunits := centre ⟨u,hu,rfl⟩
    have eq := (residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp nonunit)
    change residue V (iA (v-algebraMap ℂ A (ψ v))) = 0 at eq
    rw [map_sub,map_sub] at eq
    exact sub_eq_zero.mp eq
  let u : Fin 5 → V := p.insertNth 1 (iA ∘ a)
  have left (i : Fin 5) : (u i : K) = x i/x p := by
    cases i using Fin.succAboveCases p with
    | x =>
      rw [show u p = 1 from Fin.insertNth_apply_same ..]
      exact (div_self xp).symm
    | p j =>
      rw [show u (p.succAbove j) = iA (a j) from Fin.insertNth_apply_succAbove ..]
      change f (X j) = _
      simp [f,b,fibreBoundaryBaseEvaluation]
  have leftPoint (i : Fin 5) : residue V (u i) = residue V (const (c i)) := by
    cases i using Fin.succAboveCases p with
    | x => simp [u,c,zp]
    | p j =>
      rw [show u (p.succAbove j) = iA (a j) from Fin.insertNth_apply_succAbove ..]
      rw [reduce,value]
  obtain ⟨q,w,_,unit,_,van⟩ := graphPointInValuationChart V u c leftPoint y live
  simp_rw [left] at van
  exact ⟨q,w,unit,van⟩

/-- If a fixed right coordinate is live at every graph lift of a closed
left point, all ratios with that denominator belong to the normal left
local ring. The local ring is embedded in the generic graph field. -/
theorem projectiveGraphLocalCoordinates {K : Type} [Field K] [Algebra ℂ K]
    (R : LocalSubring K) [IsIntegrallyClosedIn R.toSubring K]
    [Algebra ℂ R.toSubring] [IsScalarTower ℂ R.toSubring K]
    (x : Fin 5 → R.toSubring) (z : Fin 5 → ℂ)
    (point : ∀ i, x i - algebraMap ℂ R.toSubring (z i) ∈ maximalIdeal R.toSubring)
    (y : Fin 5 → K) (live : ∀ i, y i ≠ 0) (p : Fin 5)
    (pivot : ∀ (q : Fin 5) (w : Fin 5 → ℂ), w q=1 →
      (∀ P : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ,
        aeval (Sum.elim (fun i => (x i : K)) (fun i => y i/y q)) P=0 →
        aeval (Sum.elim z w) P=0) → w p≠0) :
    ∀ j, y j/y p ∈ R.toSubring := by
  intro j
  by_contra h
  obtain ⟨V,dom,excluded⟩ := R.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  let iR : R.toSubring →+* V := Subring.inclusion dom.1
  let _ : IsLocalHom iR := dom.2
  let _ : Algebra ℂ V := (iR.comp (algebraMap ℂ R.toSubring)).toAlgebra
  let _ : IsScalarTower ℂ V K := IsScalarTower.of_algebraMap_eq fun a =>
    IsScalarTower.algebraMap_apply ℂ R.toSubring K a
  have reduce (i : Fin 5) : residue V (iR (x i)) = residue V (algebraMap ℂ V (z i)) := by
    have low := (residue_eq_zero_iff _).mpr (map_nonunit iR _ (point i))
    rw [map_sub,map_sub] at low
    exact sub_eq_zero.mp low
  obtain ⟨q,w,ratios,unit,zero,van⟩ := graphPointInValuationChart V (iR ∘ x) z reduce y live
  have bad : y p/y q ∈ V.nonunits := by
    apply V.mem_nonunits_iff_or.mpr
    right
    intro inverse
    apply excluded
    have eq : (y j/y q)*(y p/y q)⁻¹=y j/y p := by field_simp [live]
    rw [←eq]
    exact V.mul_mem _ _ (ratios j) inverse
  exact (pivot q w unit van) (zero p bad)

end
end SquareFreeQuintic
