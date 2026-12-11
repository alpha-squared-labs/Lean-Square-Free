/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreLinePencil
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-! Separating the marked plane from all other components in the pencil.
Only the incidence support is used for the other components. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- A parallel pencil can separate all distinct points in a countable
collection of finite affine sections, and can include the marked origin. -/
theorem fibreCentreSeparatingPencil (Z : Set (Fin 2 → ℂ)) (small : Z.Countable)
    (avoid : Set ℂ) (sparse : avoid.Countable) :
    ∃ l : ℂ,l∉avoid ∧ Set.InjOn (fun z : Fin 2 → ℂ => z 0 + l*z 1) Z := by
  let bad : Set ℂ := (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (p.2 0-p.1 0)/(p.1 1-p.2 1)) '' (Z ×ˢ Z)
  have count : bad.Countable := (small.prod small).image _
  obtain ⟨l,good⟩ := (Set.ne_univ_iff_exists_notMem (bad ∪ avoid)).mp (fun eqn => not_countable_complex (eqn ▸ count.union sparse))
  refine ⟨l,fun h => good (Or.inr h),fun z hz w hw eqn => ?_⟩
  change z 0 + l * z 1 = w 0 + l * w 1 at eqn
  have same : z 1=w 1 := by
    by_contra ne
    apply fun mem => good (Or.inl mem)
    refine ⟨(z,w),⟨hz,hw⟩,?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr ne)).mpr (by linear_combination -eqn)
  have first : z 0=w 0 := add_right_cancel (same ▸ eqn)
  funext j
  fin_cases j <;> assumption

/-- The common direction can be chosen injective on the union of the
actual closed supports and the origin, including nonreduced sections. -/
theorem fibreCentreSeparateSections {ι : Type} [Countable ι] (J : ι → Ideal A₂)
    (finite : ∀ j,Module.Finite ℂ (A₂ ⧸ J j)) (avoid : Set ℂ) (sparse : avoid.Countable) :
    ∃ l : ℂ,l∉avoid ∧ Set.InjOn (fun z : Fin 2 → ℂ => z 0+l*z 1)
      (insert 0 {z | ∃ j,J j ≤ vanishingIdeal ℂ {z}}) := by
  classical
  choose pts cover _ using fun j => @planeAffineIdealPoints ℂ _ 2 _ (J j) (finite j)
  have eqn : {z | ∃ j,J j ≤ vanishingIdeal ℂ {z}} = ⋃ j,(pts j : Set (Fin 2 → ℂ)) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_coe,cover]
  apply fibreCentreSeparatingPencil _ _ avoid sparse
  rw [eqn]
  exact (Set.countable_iUnion (fun j => (pts j).finite_toSet.countable)).insert _

/-- Restricting a homogeneous Plücker form to this pencil costs at most
its original degree. In particular a plane Chow factor restricts linearly. -/
theorem fibreCentrePencilDegree (basis : Fin 3 → Fin 5 → ℂ) (l : ℂ) (P : Pl) {n : ℕ} (hom : P.IsHomogeneous n) :
    (fibreCentrePencilRestriction basis l P).natDegree ≤ n := by
  let u : Fin 3 → Polynomial ℂ := ![Polynomial.X,1,Polynomial.C l]
  change (aeval u (aeval (fibreCentreLineRestriction basis) P)).natDegree ≤ n
  rw [comp_aeval_apply]
  apply hom.natDegree_aeval_le
  intro s
  simp only [fibreCentreLineRestriction,map_add,map_smul,aeval_X,Polynomial.smul_eq_C_mul]
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le <;> apply (Polynomial.natDegree_C_mul_le ..).trans <;> simp [u]
  · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp [u])

private theorem originSupport (z : Fin 2 → ℂ) :
    fibreCentreOrigin 2 ℂ ≤ vanishingIdeal ℂ {z} ↔ z=0 := by
  constructor
  · intro inc
    funext j
    simpa only [aeval_X,Pi.zero_apply] using (mem_vanishingIdeal_singleton_iff z (X j : A₂)).mp
      (inc (Ideal.subset_span (Set.mem_range_self j)))
  · rintro rfl
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (mem_vanishingIdeal_singleton_iff 0 _).mpr (by simp)

/-- A transverse marked component of degree one gives exactly one factor
of the pencil parameter. Both the coefficient and its nonvanishing follow
from incidence on the original projective lines. -/
theorem fibreCentreMarkedPencil (I : Ideal A₅) [I.IsPrime] (hom : ∀ F∈I, ∀ n,homogeneousComponent n F∈I)
    (P : Pl) (inc : fibreCentreLineIncidence I P) (degree : P.IsHomogeneous 1)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (infty : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b)
    (point : I.map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom = fibreCentreOrigin 2 ℂ) (l : ℂ) :
    ∃ a : ℂ,a≠0 ∧ fibreCentrePencilRestriction (fibreCentreSliceBasis i k h c b d) l P=Polynomial.X*Polynomial.C a := by
  let F := fibreCentrePencilRestriction (fibreCentreSliceBasis i k h c b d) l P
  have zero (t) : F.eval t=0 ↔ t=0 := by
    rw [show F.eval t=0 ↔ _ from fibreCentrePencilIncidence I hom P inc i k h c b d infty l t,point]
    simp [originSupport,eq_comm]
  have atZero : F.coeff 0=0 := (Polynomial.coeff_zero_eq_eval_zero F).trans ((zero 0).mpr rfl)
  have eqn := Polynomial.eq_X_add_C_of_natDegree_le_one (fibreCentrePencilDegree (fibreCentreSliceBasis i k h c b d) l P degree)
  change F=Polynomial.C (F.coeff 1)*Polynomial.X+Polynomial.C (F.coeff 0) at eqn
  rw [atZero,Polynomial.C_0,add_zero,mul_comm] at eqn
  refine ⟨_,fun dead => one_ne_zero ((zero 1).mp ?_),eqn⟩
  rw [eqn,dead,Polynomial.C_0,mul_zero]
  exact Polynomial.eval_zero

end
end SquareFreeQuintic
