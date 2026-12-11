/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreRegularPairSamuel
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic

/-! The local conclusion from colength one on a finite birational algebra. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter IsLocalRing
open scoped Pointwise Topology
noncomputable section

private theorem firstColengthOne {k A B : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsLocalRing A]
    [CommRing B] [Nontrivial B] [Algebra k A] [Algebra A B] [Module.Finite A B]
    (inj : Function.Injective (algebraMap A B)) (I : Ideal A) (radical : I.radical = maximalIdeal A)
    (residue : Function.Surjective (algebraMap k (A ⧸ maximalIdeal A)))
    (bound : Module.length B (B ⧸ I.map (algebraMap A B)) ≤ 1) :
    I = maximalIdeal A ∧ Function.Surjective (algebraMap A B) := by
  let H := I.map (algebraMap A B)
  have small : I ≤ maximalIdeal A := I.le_radical.trans radical.le
  have proper : H ≠ ⊤ := by
    intro eq
    have annihilated : (⊤ : Submodule A B) = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤
      Module.Finite.fg_top (by rw [Ideal.smul_top_eq_map,show I.map (algebraMap A B) = H from rfl,eq,Submodule.restrictScalars_top])
      (small.trans (ringJacobson_eq_maximalIdeal A).symm.le)
    exact top_ne_bot annihilated
  let _ : Nontrivial (B ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr proper
  have len : Module.length B (B ⧸ H) = 1 := bound.antisymm (Order.one_le_iff_pos.mpr Module.length_pos)
  let _ : H.IsMaximal := ⟨isSimpleModule_iff_isCoatom.mp (Module.length_eq_one_iff.mp len)⟩
  have contraction : maximalIdeal A = H.under A := by
    have contains : I ≤ H.under A := Ideal.le_comap_map
    have prime : (H.under A).IsPrime := Ideal.IsPrime.comap _
    exact (radical ▸ prime.radical_le_iff.mpr contains).antisymm (le_maximalIdeal prime.ne_top)
  let _ : H.LiesOver (maximalIdeal A) := ⟨contraction⟩
  let E := A ⧸ maximalIdeal A
  let L := B ⧸ H
  let _ : Field L := Ideal.Quotient.field H
  let _ : Algebra k L := ((algebraMap E L).comp (algebraMap k E)).toAlgebra
  let _ : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module.Finite k E := Module.Finite.of_surjective (Algebra.linearMap k E) residue
  let _ : Module.Finite k L := Module.Finite.trans E L
  have onto : Function.Surjective (algebraMap A L) := by
    intro z
    obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := L)).2 z
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (algebraMap k E c)
    refine ⟨a,?_⟩
    rw [IsScalarTower.algebraMap_apply A E L,show algebraMap A E a = _ from ha,←IsScalarTower.algebraMap_apply]
    exact hc
  let D := (Algebra.linearMap A B).range
  have full : (⊤ : Submodule A B) ≤ D ⊔ I • ⊤ := by
    intro b _
    obtain ⟨a,ha⟩ := onto (Ideal.Quotient.mk H b)
    have diff : b - algebraMap A B a ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub]
      exact sub_eq_zero.mpr ha.symm)
    rw [Ideal.smul_top_eq_map]
    exact Submodule.mem_sup.mpr ⟨algebraMap A B a,⟨a,rfl⟩,b-algebraMap A B a,diff,by abel⟩
  obtain ⟨r,hr,inside⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl full
  have unit : IsUnit r := notMem_maximalIdeal.mp (fun hm =>
    (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr (by
      simpa only [sub_sub_cancel] using (maximalIdeal A).sub_mem hm (small hr))))
  obtain ⟨u,rfl⟩ := unit
  have ontoB : Function.Surjective (Algebra.linearMap A B) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    intro b _
    apply inside
    rw [←show (u : A) • ((↑u⁻¹ : A) • b) = b by rw [smul_smul,Units.mul_inv,one_smul]]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  have same : H.under A = I := Ideal.comap_map_of_bijective (algebraMap A B) ⟨inj,ontoB⟩
  exact ⟨same.symm.trans contraction.symm,ontoB⟩

/-- If the closed residue field is the ground algebraically closed field,
a primary parameter pair of multiplicity one generates the maximal ideal
and the finite birational algebra equals the base whenever the images of
the parameters form a regular pair. -/
theorem fibreCentreBirationalMultiplicityOne {k A K : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
    [Field K] [Algebra A K] [IsFractionRing A K] (B : Subalgebra A K) [Module.Finite A B] (g f : A)
    (radical : (Ideal.span {g,f}).radical = maximalIdeal A)
    (residue : Function.Surjective (algebraMap k (A ⧸ maximalIdeal A)))
    (regularG : IsSMulRegular B (algebraMap A B g))
    (regularF : IsSMulRegular (B ⧸ Ideal.span {algebraMap A B g}) (algebraMap A B f))
    (finite : ∀ n : ℕ, Module.length A (A ⧸ ((Ideal.span {g,f})^n : Ideal A)) ≠ ⊤)
    (lim : Tendsto (fun n : ℕ => ((Module.length A (A ⧸ ((Ideal.span {g,f})^n : Ideal A))).toNat : ℝ)/(n:ℝ)^2)
      atTop (𝓝 (1/2 : ℝ))) :
    Ideal.span {g,f} = maximalIdeal A ∧ Function.Surjective (algebraMap A B) := by
  have inj : Function.Injective (algebraMap A B) := fun x y eq =>
    IsFractionRing.injective A K (congrArg Subtype.val eq)
  apply firstColengthOne inj _ radical residue
  exact fibreCentreBirationalRegularPairBound B g f 1 regularG regularF finite (by simpa only [Nat.cast_one] using lim)

end
end SquareFreeQuintic
