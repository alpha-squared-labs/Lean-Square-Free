/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartLinearNormalization
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Data.Fintype.Pi

/-! Bounded equations for the affine parent components. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section

private theorem integralChartFibreFinite {n m : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (L : Fin m → MvPolynomial (Fin n) ℂ) (v : Fin m → ℂ)
    (integral : ((Ideal.Quotient.mkₐ ℂ I).comp (aeval L)).toRingHom.IsIntegral) :
    Set.Finite {z : Fin n → ℂ | z ∈ zeroLocus ℂ I ∧ (fun j => aeval z (L j)) = v} := by
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := (q.comp (aeval L)).toRingHom
  choose p monic root using fun j : Fin n => integral (q (X j))
  let roots : Fin n → Set ℂ := fun j => {c | ((p j).map (aeval v).toRingHom).IsRoot c}
  have finite (j) : (roots j).Finite := Polynomial.finite_setOfPred_isRoot ((monic j).map _).ne_zero
  apply (Set.Finite.pi finite).subset
  rintro z ⟨van,project⟩
  let ψ := Ideal.Quotient.liftₐ I (aeval z) van
  have lift : ψ.comp q = aeval z := Ideal.Quotient.liftₐ_comp ..
  have comp : RingHom.comp ψ.toRingHom f = (aeval v).toRingHom := by
    change ((ψ.comp q).comp (aeval L)).toRingHom = (aeval v).toRingHom
    rw [lift,comp_aeval,project]
  have coord (j : Fin n) : ψ (q (X j)) = z j := by
    rw [← AlgHom.comp_apply, lift, aeval_X]
  intro j _
  change Polynomial.eval (z j) ((p j).map (aeval v).toRingHom) = 0
  rw [Polynomial.eval_map, ← comp, ← coord]
  calc
    _ = ψ.toRingHom ((p j).eval₂ f (q (X j))) :=
      (Polynomial.hom_eval₂ (f := f) (g := ψ.toRingHom) (p := p j) (q (X j))).symm
    _ = 0 := by rw [show (p j).eval₂ f (q (X j)) = 0 from root j, map_zero]

private theorem integralChartProjectionLift {n m : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (L : Fin m → MvPolynomial (Fin n) ℂ) (v : Fin m → ℂ)
    (integral : ((Ideal.Quotient.mkₐ ℂ I).comp (aeval L)).toRingHom.IsIntegral)
    (hit : v ∈ zeroLocus ℂ (RingHom.ker ((Ideal.Quotient.mkₐ ℂ I).comp (aeval L)).toRingHom)) :
    ∃ z ∈ zeroLocus ℂ I, (fun j => aeval z (L j)) = v := by
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := (q.comp (aeval L)).toRingHom
  let P := vanishingIdeal ℂ {v}
  let _ : P.IsMaximal := inferInstanceAs (vanishingIdeal ℂ {v}).IsMaximal
  let _ : Algebra (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) := f.toAlgebra
  let _ : Algebra.IsIntegral (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) := ⟨integral⟩
  have incl : RingHom.ker f ≤ P := fun g hg => (mem_vanishingIdeal_singleton_iff v g).mpr (hit g hg)
  obtain ⟨M,hM,contraction⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P incl
  let J := M.comap q.toRingHom
  have maximal : J.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (H := hM)
  obtain ⟨z,hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ maximal
  refine ⟨z,?_,?_⟩
  · intro g hg
    apply (mem_vanishingIdeal_singleton_iff z g).mp
    rw [← hz]
    change q g ∈ M
    rw [show q g = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg]
    exact M.zero_mem
  · funext j
    apply sub_eq_zero.mp
    change aeval z (L j) - algebraMap ℂ ℂ (v j) = 0
    rw [← aeval_C, ← map_sub]
    apply (mem_vanishingIdeal_singleton_iff z _).mp
    rw [← hz]
    have mem : X j - C (v j) ∈ P := (mem_vanishingIdeal_singleton_iff v _).mpr (by simp)
    have overP : f (X j - C (v j)) ∈ M := by
      change X j - C (v j) ∈ M.under (MvPolynomial (Fin m) ℂ)
      rwa [contraction]
    change q (L j - C (v j)) ∈ M
    simpa [f, aeval_C] using overP

private theorem chartLinearFibreSeparates {n : ℕ} (z : Fin n → ℂ) (S : Set (Fin n → ℂ))
    (finite : S.Finite) (outside : z ∉ S) :
    ∃ c : Fin n → ℂ, ∀ x ∈ S, (∑ j, c j * x j) ≠ ∑ j, c j * z j := by
  classical
  let _ := finite.fintype
  let form (x : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ j, C (x j - z j) * X j
  have nonzero (x : S) : form x ≠ 0 := by
    have ne : x.val ≠ z := fun h => outside (h ▸ x.property)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    intro h
    have failure := congrArg (eval (Pi.single j (1 : ℂ))) h
    apply sub_ne_zero.mpr hj
    simpa [form, Pi.single_apply] using failure
  let P := ∏ x : S, form x
  have live : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => nonzero x)
  obtain ⟨c,hc⟩ : ∃ c, eval c P ≠ 0 := by
    by_contra! none
    exact live (MvPolynomial.funext (fun c => (none c).trans (map_zero _).symm))
  refine ⟨c,fun x hx => ?_⟩
  have value : eval c (form x) ≠ 0 := by
    change eval c (∏ x : S, form x) ≠ 0 at hc
    rw [map_prod] at hc
    exact Finset.prod_ne_zero_iff.mp hc ⟨x,hx⟩ (Finset.mem_univ _)
  have formula : eval c (form x) = (∑ j, c j * x j) - ∑ j, c j * z j := by
    simp only [form, map_sum, map_mul, eval_C, eval_X, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun j _ => mul_comm (x j) (c j)),
      Finset.sum_congr rfl (fun j _ => mul_comm (z j) (c j))]
  apply sub_ne_zero.mp
  exact formula ▸ value

private theorem chartLinearFormDegree {n : ℕ} (c : Fin n → ℂ) :
    (∑ j, (C (c j) * X j : MvPolynomial (Fin n) ℂ)).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul ..).trans (by simp)

private theorem chartNormalizationDimension {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) [I.IsPrime]
    (y : Fin r → MvPolynomial (Fin n) ℂ ⧸ I) (ind : AlgebraicIndependent ℂ y)
    (integ : (aeval (R := ℂ) y).toRingHom.IsIntegral) :
    Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ I) = r := by
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  let S := Algebra.adjoin ℂ (Set.range y)
  let g := (aeval (R := ℂ) y).codRestrict S (fun p => by
    change aeval y p ∈ Algebra.adjoin ℂ (Set.range y)
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩)
  have algebraic : Algebra.IsAlgebraic S A := ⟨fun x => by
    have h : ((algebraMap S A).comp g.toRingHom).IsIntegralElem x := integ x
    exact (show IsIntegral S x from h.of_comp).isAlgebraic⟩
  have basis := ind.isTranscendenceBasis_iff_isAlgebraic.mpr algebraic
  rw [← basis.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_fin]

/-- A point outside an irreducible affine variety is separated by a
polynomial of degree no greater than the affine degree of the variety. -/
theorem chartSeparatingEquation {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) [I.IsPrime]
    (z : Fin n → ℂ) (outside : z ∉ zeroLocus ℂ I) :
    ∃ P ∈ I, (P.totalDegree : ℚ) ≤ affineDegree I ∧ aeval z P ≠ 0 := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ I
  let x := fun j => q (X j)
  have original : aeval (R := ℂ) x = q := by ext j; simp [x]
  have integ : (aeval (R := ℂ) x).toRingHom.IsIntegral := by
    rw [original]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).to_isIntegral
  obtain ⟨r,y,hy,ind,integ⟩ := chartLinearNormalization x integ
  have trdeg := chartNormalizationDimension I y ind integ
  have dim : affineDimension I = r := by
    apply Nat.cast_injective (R := Cardinal)
    exact (hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)).trans trdeg
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ..).mp (hy j)
  let L (j : Fin r) : MvPolynomial (Fin n) ℂ := ∑ l, C (c j l) * X l
  have qL (j) : q (L j) = y j := by
    simpa only [L, x, map_sum, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.smul_def] using hc j
  let v := fun j => aeval z (L j)
  let S := {w : Fin n → ℂ | w ∈ zeroLocus ℂ I ∧ (fun j => aeval w (L j)) = v}
  let base := q.comp (aeval L)
  have baseEq : base = aeval y := by ext j; simp [base,qL]
  have baseInt : base.toRingHom.IsIntegral := baseEq ▸ integ
  obtain ⟨a,sep⟩ := chartLinearFibreSeparates z S (integralChartFibreFinite I L v baseInt) (fun h => outside h.1)
  let l : MvPolynomial (Fin n) ℂ := ∑ j, C (a j) * X j
  let W : Fin (r+1) → MvPolynomial (Fin n) ℂ := Fin.cases l L
  let f := q.comp (aeval W)
  have principalMap : f = aeval (Fin.cases (q l) y) := by
    apply algHom_ext
    intro j
    exact Fin.cases (by simp [f,W]) (fun j => by simp [f,W,qL]) j
  have dep : ¬ AlgebraicIndependent ℂ (Fin.cases (q l) y) := by
    intro independent
    have bad := independent.lift_cardinalMk_le_trdeg
    simp only [Cardinal.mk_fintype,Fintype.card_fin,Cardinal.lift_natCast,trdeg] at bad
    exact (Nat.not_succ_le_self r) (by exact_mod_cast bad)
  obtain ⟨Q,irr,_,kernel⟩ := exists_principal_relation_of_dependent (q l) y ind dep
  have ker (g) : f g = 0 ↔ Q ∣ g := by rw [principalMap]; exact kernel g
  have degree (j) : (W j).totalDegree ≤ 1 :=
    Fin.cases (chartLinearFormDegree a) (fun j => chartLinearFormDegree (c j)) j
  have bounded := affine_polynomial_projection_degree_bound (Equiv.refl (Fin (r+1))) I dim W 1
    Nat.one_pos degree Q irr.ne_zero ker
  let w := fun j => aeval z (W j)
  have nz : aeval w Q ≠ 0 := by
    intro van
    have restriction : f.comp (rename Fin.succ) = base := by ext j; simp [f,W,base]
    have full : f.toRingHom.IsIntegral := by
      rw [← restriction] at baseInt
      exact fun g => (baseInt g).of_comp
    have closed : w ∈ zeroLocus ℂ (RingHom.ker f.toRingHom) := by
      intro g hg
      obtain ⟨u,rfl⟩ := (ker g).mp hg
      rw [map_mul,van,zero_mul]
    obtain ⟨b,onI,project⟩ := integralChartProjectionLift I W w full closed
    have shared : (fun j => aeval b (L j)) = v := by
      funext j
      exact congrFun project j.succ
    apply sep b ⟨onI,shared⟩
    simpa [l, w, W] using congrFun project 0
  refine ⟨aeval W Q, Ideal.Quotient.eq_zero_iff_mem.mp ((ker Q).mpr dvd_rfl),?_,?_⟩
  · have small : (aeval W Q).totalDegree ≤ Q.totalDegree := by
      simpa using mem_totalSpace.mp (totalSpace_aeval W 1 degree Q _ (mem_totalSpace.mpr le_rfl))
    exact (by exact_mod_cast small : ((aeval W Q).totalDegree : ℚ) ≤ Q.totalDegree).trans (by simpa using bounded)
  · rwa [← AlgHom.comp_apply, comp_aeval]

/-- Equations through the inherited degree cap define an affine prime set-theoretically. -/
theorem chartEquationDegree {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) [I.IsPrime]
    (e : ℕ) (bound : affineDegree I ≤ e) :
    (Ideal.span {g : MvPolynomial (Fin n) ℂ | g ∈ I ∧ g.totalDegree ≤ e}).radical = I := by
  let J := Ideal.span {g : MvPolynomial (Fin n) ℂ | g ∈ I ∧ g.totalDegree ≤ e}
  have incl : J ≤ I := Ideal.span_le.mpr (fun _ hg => hg.1)
  have same : zeroLocus ℂ J = zeroLocus ℂ I := by
    refine le_antisymm (fun z hz => ?_) (zeroLocus_anti_mono incl)
    by_contra h
    obtain ⟨P,hP,deg,live⟩ := chartSeparatingEquation I z h
    exact live (hz P (Ideal.subset_span ⟨hP,by exact_mod_cast deg.trans bound⟩))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),same,IsPrime.vanishingIdeal_zeroLocus]

end
end SquareFreeQuintic
