/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilLimit
public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilNorm
import Mathlib.Tactic

/-! Specialization of the marked point order for projective surface cycles. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset
open scoped Topology
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Vanishing of the first m coefficients on the pencil survives an
ambient coefficientwise Chow limit in any fixed bounded degree. -/
theorem fibreCentrePencilDivisorLimit (d m : ℕ) (b : Fin 3 → Fin 5 → ℂ) (l : ℂ)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ d) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (fixed : ∀ᶠ n in atTop,Polynomial.X^m ∣ fibreCentrePencilRestriction b l (P n).val) :
    Polynomial.X^m ∣ fibreCentrePencilRestriction b l Q.val := by
  classical
  let V := restrictTotalDegree FibreCentrePluckerIndex ℂ d
  let E := (basisRestrictTotalDegree FibreCentrePluckerIndex ℂ d).equivFun
  have coords : Tendsto (fun n => E (P n)) atTop (𝓝 (E Q)) := by
    apply tendsto_pi_nhds.mpr
    intro t
    simpa only [E,Module.Basis.equivFun_apply,basisRestrictTotalDegree_repr_apply] using conv t.val
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  let L := (Polynomial.lcoeff ℂ j).comp (((fibreCentrePencilRestriction b l).toLinearMap.comp V.subtype).comp E.symm.toLinearMap)
  have lim : Tendsto (fun n => (fibreCentrePencilRestriction b l (P n).val).coeff j) atTop
      (𝓝 ((fibreCentrePencilRestriction b l Q.val).coeff j)) := by
    simpa [L,Function.comp_def] using (L.continuous_of_finiteDimensional.tendsto (E Q)).comp coords
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (fixed.mono fun n hn => (Polynomial.X_pow_dvd_iff.mp hn j hj).symm))

/-- A pencil with source order at least m and limit residual factor
nonzero at zero charges at least m to the marked component. -/
theorem fibreCentrePencilWeight (d m s : ℕ) (b : Fin 3 → Fin 5 → ℂ) (l : ℂ)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ d) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (conv : ∀ u,Tendsto (fun n => (P n).val.coeff u) atTop (𝓝 (Q.val.coeff u)))
    (fixed : ∀ᶠ n in atTop,Polynomial.X^m ∣ fibreCentrePencilRestriction b l (P n).val)
    (R : Polynomial ℂ) (live : R.eval 0≠0) (eqn : fibreCentrePencilRestriction b l Q.val=Polynomial.X^s*R) : m ≤ s := by
  by_contra! less
  have div := fibreCentrePencilDivisorLimit d m b l P Q conv fixed
  rw [eqn] at div
  have zero := Polynomial.X_pow_dvd_iff.mp div s less
  exact live (by simpa [Polynomial.coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero] using zero)

/-- Divisibility by the one-variable source characteristic polynomial and the projective
weighted-cycle product suffice for the plane weight bound on the common
proper section. Limit incidences require no component norm identities. -/
theorem fibreCentrePencilPlaneWeight {κ : Type} [Fintype κ] [DecidableEq κ]
    (K : ℕ → Type) [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (I : κ → Ideal A₅) [∀ a,(I a).IsPrime] (hom : ∀ a F,F∈I a → ∀ n,homogeneousComponent n F∈I a)
    (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (excluded : Set ℂ) (L : FibreCentreProperSection K x I o i k h excluded)
    (planes : Finset κ) (weight : κ → ℕ) (avoid : Set ℂ) (sparse : avoid.Countable)
    (component : ∀ a,a∈planes ↔ I a=RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom)
    (m q : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ q) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ q)
    (conv : ∀ u,Tendsto (fun n => (P n).val.coeff u) atTop (𝓝 (Q.val.coeff u)))
    (forms : κ → Pl) (inc : ∀ a,fibreCentreLineIncidence (I a) (forms a))
    (linear : ∀ a∈planes,(forms a).IsHomogeneous 1)
    (product : fibreCentreChowProduct Q.val forms weight)
    (pivot : ∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) i {a | a≠k} 1 m) :
    let B := fibreCentreAffineCut L.c L.b
    let D := fibreCentreLinearNormal L.d
    let J (n : ℕ) := (RingHom.ker (fibreBoundaryBaseEvaluation (x n) i).toRingHom).map (fibreCentrePlaneChart k h B D).toRingHom
    (∀ l∉avoid,∀ᶠ n in atTop,@fibreCentrePencilCharacteristic (J n) (L.sourceFinite n) l ∣
      fibreCentrePencilRestriction (fibreCentreSliceBasis i k h L.c L.b L.d) l (P n).val) → m≤∑ a∈planes,weight a := by
  intro B D J source
  obtain ⟨l,R,outside,live,eqn⟩ := fibreCentrePencilLimitOrder K x I hom o i k h excluded L planes weight avoid sparse component Q.val forms inc linear product
  apply fibreCentrePencilWeight q m _ _ l P Q conv _ R live eqn
  have through : D∈fibreCentreOrigin 2 ℂ := by
    apply Ideal.sum_mem
    intro v _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v,rfl⟩)
  filter_upwards [pivot,source l outside] with n hn div
  exact (fibreCentrePencilPivotFactor (x n) i k m hn h B D through l (L.sourceFinite n)).trans div

end
end SquareFreeQuintic
