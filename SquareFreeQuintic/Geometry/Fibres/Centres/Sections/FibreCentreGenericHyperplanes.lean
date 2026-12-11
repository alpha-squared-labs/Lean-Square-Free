/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreFilterRegularDegree
public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreRegularCut
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import all SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreCutPencil
import Mathlib.Tactic

/-! Two generally chosen homogeneous hyperplanes, also regular on prescribed affine quotients. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

/-- Linear equation of a hyperplane from its complete coefficient vector. -/
def fibreCentreLinearEquation (z : Fin r → ℂ) : A := ∑ j,C (z j)*X j

theorem fibreCentreLinearEquationHom (z : Fin r → ℂ) : (fibreCentreLinearEquation z).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)

/-- Adding a homogeneous linear equation preserves the graded ideal. -/
theorem fibreCentreLinearCutHomogeneous (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (x : A) (hx : x.IsHomogeneous 1) : ∀ f∈I⊔Ideal.span {x},∀ n,homogeneousComponent n f∈I⊔Ideal.span {x} :=
  (graded _).mpr (((graded I).mp hom).sup (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨1,hx⟩)))

/-- The filter-regular hyperplanes contain an explicit nonempty polynomial open. -/
theorem fibreCentreFilterRegularOpen (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I) :
    ∃ D : A,D≠0 ∧ ∀ z,eval z D≠0 → fibreCentreFilterRegular I (fibreCentreLinearEquation z) := by
  classical
  obtain ⟨W,live,reg⟩ := fibreCentreFilterRegularPrimes I hom
  let S := PrimeSpectrum.asIdeal '' (↑W.toFinset : Set (PrimeSpectrum A))
  obtain ⟨D,nz,good⟩ := pencilOutside S (W.toFinset.finite_toSet.image _) (0 : A) X (by
    rintro _ ⟨p,hp,rfl⟩; exact Or.inr (live p (List.mem_toFinset.mp hp)))
  refine ⟨D,nz,fun z hz => reg _ (fun p hp => ?_)⟩
  simpa only [zero_sub,Submodule.neg_mem_iff,smul_eq_C_mul,fibreCentreLinearEquation] using
    good z hz p.asIdeal ⟨p,List.mem_toFinset.mpr hp,rfl⟩

/-- A single hyperplane at infinity misses the generic point of every top
component of countably many surface cones. Its coefficient vector can meet
any further nonempty polynomial open. -/
theorem fibreCentreCommonChartForm {ι : Type} [Countable ι]
    (I : ι → Ideal A) (hom : ∀ j f,f∈I j → ∀ n,homogeneousComponent n f∈I j)
    (dim : ∀ j,affineDimension (I j)=3) (D : A) (nz : D≠0) :
    ∃ z,eval z D≠0 ∧ ∀ j (p : PrimeSpectrum A),I j≤p.asIdeal → affineDimension p.asIdeal=3 →
      fibreCentreLinearEquation z∉p.asIdeal := by
  choose E ne reg using fun j => fibreCentreFilterRegularOpen (I j) (hom j)
  let obs : Unit ⊕ ι → A := Sum.elim (fun _ => D) E
  obtain ⟨z,ok⟩ := fibreCentreCountableSlopes r obs (by rintro (_|j); exact nz; exact ne j)
  refine ⟨z,ok (.inl ()),?_⟩
  intro j p le dp mem
  have cut := fibreCentreFilterRegularDimension (I j) (hom j) (fibreCentreLinearEquation z)
    (fibreCentreLinearEquationHom z) (reg j z (ok (.inr j))) 2 (dim j).le
  have bad := (fibreCentreQuotientDimension (sup_le le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)))).trans cut
  rw [dp] at bad
  omega

private theorem chartRegularOpen (J : Ideal A) (i : Fin r) (chart : X i-1∈J) :
    ∃ D : A,D≠0 ∧ ∀ z,eval z D≠0 → J.colon {fibreCentreLinearEquation z}=J := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ J
  let S := associatedPrimes (A ⧸ J) (A ⧸ J)
  have unit : q (X i)=1 := sub_eq_zero.mp (by
    rw [←map_one q,←map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr chart)
  obtain ⟨D,nz,good⟩ := pencilOutside S (associatedPrimes.finite ..) (0 : A ⧸ J) (fun j => q (X j)) (by
    intro p hp; refine Or.inr ⟨i,?_⟩; rw [unit]; exact fun h => hp.isPrime.ne_top (p.eq_top_iff_one.mpr h))
  refine ⟨D,nz,fun z hz => le_antisymm (fun f hf => ?_) Ideal.le_colon⟩
  have reg : q (fibreCentreLinearEquation z)∈nonZeroDivisors (A ⧸ J) := by
    by_contra bad
    have mem : q (fibreCentreLinearEquation z)∈(nonZeroDivisors (A ⧸ J) : Set _)ᶜ := bad
    rw [←biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at mem
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp mem
    obtain ⟨hs,hit⟩ := Set.mem_iUnion.mp hp
    change q (fibreCentreLinearEquation z)∈p at hit
    apply good z hz p hs
    simpa only [zero_sub,Submodule.neg_mem_iff,fibreCentreLinearEquation,←smul_eq_C_mul,map_sum,map_smul] using hit
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (mul_right_mem_nonZeroDivisors_eq_zero_iff reg).mp
  change q f * q (fibreCentreLinearEquation z)=0
  rw [←map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp hf)

private theorem jointOpen {ι κ : Type} [Countable ι] [Countable κ]
    (I : ι → Ideal A) (hom : ∀ j f,f∈I j → ∀ n,homogeneousComponent n f∈I j)
    (J : κ → Ideal A) (i : Fin r) (chart : ∀ j,X i-1∈J j) (extra : A) (nz : extra≠0) :
    ∃ z,eval z extra≠0 ∧ (∀ j,fibreCentreFilterRegular (I j) (fibreCentreLinearEquation z)) ∧
      ∀ j,(J j).colon {fibreCentreLinearEquation z}=J j := by
  choose D nd good using fun j => fibreCentreFilterRegularOpen (I j) (hom j)
  choose E ne better using fun j => chartRegularOpen (J j) i (chart j)
  let obs : Unit ⊕ ι ⊕ κ → A := Sum.elim (fun _ => extra) (Sum.elim D E)
  obtain ⟨z,ok⟩ := fibreCentreCountableSlopes r obs (by rintro (_|j); exact nz; rcases j with j|j; exact nd j; exact ne j)
  exact ⟨z,ok (.inl ()),fun j => good j _ (ok (.inr (.inl j))),fun j => better j _ (ok (.inr (.inr j)))⟩

/-- One pair works for countably many homogeneous cones and affine
quotients. A prescribed nonempty two-stage polynomial open may be
imposed at the same time, including on the second cut after the first. -/
theorem fibreCentreCommonHyperplanes {ι κ : Type} [Countable ι] [Countable κ]
    (I : ι → Ideal A) (hom : ∀ j f,f∈I j → ∀ n,homogeneousComponent n f∈I j)
    (J : κ → Ideal A) (i : Fin r) (chart : ∀ j,X i-1∈J j)
    (D : A) (nz : D≠0) (E : (Fin r → ℂ) → A) (live : ∀ z,eval z D≠0 → E z≠0) :
    ∃ z t,let x := fibreCentreLinearEquation z; let y := fibreCentreLinearEquation t
      eval z D≠0 ∧ eval t (E z)≠0 ∧
      (∀ j,fibreCentreFilterRegular (I j) x ∧ fibreCentreFilterRegular (I j⊔Ideal.span {x}) y) ∧
      ∀ j,fibreCentreCutsRegular (J j) [x,y] := by
  obtain ⟨z,hz,ri,rj⟩ := jointOpen I hom J i chart D nz
  let x := fibreCentreLinearEquation z
  obtain ⟨t,ht,si,sj⟩ := jointOpen (fun j => I j⊔Ideal.span {x})
    (fun j => fibreCentreLinearCutHomogeneous (I j) (hom j) x (fibreCentreLinearEquationHom z)) (fun j => J j⊔Ideal.span {x}) i (fun j => Ideal.mem_sup_left (chart j)) (E z) (live z hz)
  exact ⟨z,t,hz,ht,fun j => ⟨ri j,si j⟩,fun j => ⟨rj j,sj j,trivial⟩⟩

end
end SquareFreeQuintic
