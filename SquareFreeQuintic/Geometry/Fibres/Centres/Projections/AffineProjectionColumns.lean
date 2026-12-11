/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Clearing the coefficients of a finite projection on a common affine chart. -/

@[expose] public section
noncomputable section
namespace SquareFreeQuintic

open Finset Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private def fractionalCoefficientRing (A : Subalgebra F K) (d : A) : Subalgebra F K where
  carrier := {z : K | ∃ n : ℕ, (d : K)^n*z∈A}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    change (d : K)^(m+n)*(x+y) ∈ A
    rw [pow_add]
    convert A.add_mem (A.mul_mem (A.pow_mem d.property n) hm) (A.mul_mem (A.pow_mem d.property m) hn) using 1
    ring
  mul_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    change (d : K)^(m+n)*(x*y) ∈ A
    rw [pow_add]
    convert A.mul_mem hm hn using 1
    ring
  algebraMap_mem' := fun z => ⟨0,by simp⟩

private theorem clearFiniteCoefficients (S : Set K) {ι : Type*} [Fintype ι]
    (v : ι → IntermediateField.adjoin F S) :
    ∃ d : Algebra.adjoin F S, (d : K) ≠ 0 ∧
      ∀ i, (d : K)*(v i : K) ∈ Algebra.adjoin F S := by
  classical
  let A := Algebra.adjoin F S
  have denom (i : ι) : ∃ d : A, (d : K)≠0 ∧ (d : K)*(v i : K) ∈ A := by
    by_cases z : (v i : K) = 0
    · exact ⟨1,one_ne_zero,by simp [z]⟩
    obtain ⟨r,hr,s,hs,eqn⟩ := IntermediateField.mem_adjoin_iff_div.mp (v i).property
    have live : s≠0 := fun h => z (by simp [eqn,h])
    refine ⟨⟨s,hs⟩,live,?_⟩
    change s*(v i:K)∈A
    simpa [eqn,mul_comm _ (r/s),div_mul_cancel₀ _ live] using hr
  choose d live mem using denom
  have cast : (((∏ i, d i) : A) : K) = ∏ i, (d i : K) := map_prod A.val d univ
  refine ⟨∏ i, d i,by rw [cast]; exact prod_ne_zero_iff.mpr (fun i _ => live i),?_⟩
  intro i
  rw [cast,←mul_prod_erase univ (fun j => (d j : K)) (mem_univ i)]
  have eq : ((d i : K)*(∏ j ∈ univ.erase i, (d j : K)))*(v i : K) =
      (∏ j ∈ univ.erase i, (d j : K))*((d i : K)*(v i : K)) := by ring
  exact eq.symm ▸ A.mul_mem (A.prod_mem (fun j _ => (d j).property)) (mem i)

/-- One denominator clears the basis coordinates of all elements of
a finitely generated affine source, by allowing a power of the denominator. -/
theorem affineProjectionCoordinateClearing {ι : Type*} [Fintype ι] {n : ℕ} (S : Set K) (x : ι → K)
    (basis : Basis (Fin n) (IntermediateField.adjoin F S) K) :
    ∃ d : Algebra.adjoin F S, (d : K) ≠ 0 ∧ ∀ z ∈ Algebra.adjoin F (Set.range x), ∀ i,
      ∃ j : ℕ, (d : K)^j*(basis.repr z i : K) ∈ Algebra.adjoin F S := by
  classical
  let E := IntermediateField.adjoin F S
  let A := Algebra.adjoin F S
  let c (z : K) (i : Fin n) : K := basis.repr z i
  let cells : Option (ι × Fin n) × Fin n → E :=
    fun t => basis.repr (t.1.elim 1 fun j => x j.1*basis j.2) t.2
  obtain ⟨d,live,all⟩ := clearFiniteCoefficients S cells
  let C := fractionalCoefficientRing A d
  have entry (j i : Fin n) (k : ι) : c (x k*basis j) i ∈ C :=
    ⟨1,by simpa only [pow_one,c,cells,Option.elim_some] using all (some (k,j),i)⟩
  have constant (i : Fin n) : c 1 i ∈ C :=
    ⟨1,by simpa only [pow_one,c,cells,Option.elim_none] using all (none,i)⟩
  have leftSum (z : K) (v : Fin n → E) (i : Fin n) :
      c (z*(∑ j, (v j : K)*basis j)) i = ∑ j, (v j : K)*c (z*basis j) i := by
    have regroup : z*(∑ j, (v j : K)*basis j) = ∑ j, v j • (z*basis j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change z*((v j : K)*basis j) = (v j : K)*(z*basis j)
      exact mul_left_comm _ _ _
    rw [regroup]
    simp [c]
  have expand (z : K) : (∑ j, (basis.repr z j : K)*basis j) = z := by
    change (∑ j, (basis.repr z j : E) • basis j) = z
    exact basis.sum_repr z
  have mulEntry (u v : K) (j i : Fin n) :
      c ((u*v)*basis j) i = ∑ t, c (v*basis j) t*c (u*basis t) i := by
    have eq := leftSum u (fun t => basis.repr (v*basis j) t) i
    rw [expand] at eq
    exact (by rw [mul_assoc]; exact eq)
  let B : Subalgebra F K :=
    { carrier := {z | ∀ j i, c (z*basis j) i ∈ C}
      zero_mem' := by simp [c]
      one_mem' := by intro j i; simp [c, basis.repr_self,Finsupp.single_apply,apply_ite]
      add_mem' := by
        intro u v hu hv j i
        rw [add_mul]
        change c (u*basis j + v*basis j) i ∈ C
        have eq : c (u*basis j + v*basis j) i = c (u*basis j) i+c (v*basis j) i := by simp [c]
        rw [eq]
        exact C.add_mem (hu j i) (hv j i)
      mul_mem' := by
        intro u v hu hv j i
        change c ((u*v)*basis j) i ∈ C
        rw [mulEntry]
        exact C.sum_mem (fun t _ => C.mul_mem (hv j t) (hu t i))
      algebraMap_mem' := by
        intro v j i
        let a := algebraMap F E v
        change ((basis.repr (a • basis j)) i : K) ∈ C
        rw [map_smul,basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
        by_cases h : j=i
        · simp [smul_eq_mul,h,a]
        · simp [h] }
  have incl : Algebra.adjoin F (Set.range x) ≤ B := Algebra.adjoin_le_iff.mpr (by
    rintro z ⟨j,rfl⟩
    change ∀ a b, c (x j*basis a) b ∈ C
    exact fun a b => entry a b j)
  refine ⟨d,live,fun z hz i => ?_⟩
  have final : c z i ∈ C := by
    have eq := leftSum z (fun t => basis.repr (1:K) t) i
    rw [expand,mul_one] at eq
    rw [eq]
    apply C.sum_mem
    intro j _
    have membership : ∀ a b, c (z*basis a) b ∈ C := incl hz
    exact C.mul_mem (constant j) (membership j i)
  exact final


/-- A principal relation between lifted columns over the affine source
contracts to each normalized coefficient after multiplying by a power
of one shared denominator in the affine image. -/
theorem affineProjectionPrincipalColumnContraction {ι : Type*} [Fintype ι] {n : ℕ} (S : Set K) (x : ι → K)
    (basis : Basis (Fin n) (IntermediateField.adjoin F S) K) :
    ∃ d : Algebra.adjoin F S, (d : K) ≠ 0 ∧
      ∀ f ∈ Algebra.adjoin F S, ∀ z ∈ Algebra.adjoin F (Set.range x),
        ∀ (a : Fin n → IntermediateField.adjoin F S) (m : ℕ),
        (d : K)^m * (∑ i, (a i : K)*basis i) = f*z →
        ∀ i, ∃ j : ℕ, ∃ b ∈ Algebra.adjoin F S, (d : K)^j*(a i : K) = f*b := by
  classical
  let E := IntermediateField.adjoin F S
  let A := Algebra.adjoin F S
  have sub : A ≤ E.toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin F S)
  obtain ⟨d,live,clear⟩ := affineProjectionCoordinateClearing S x basis
  refine ⟨d,live,fun f hf z hz a m eq i => ?_⟩
  let u : E := ⟨d,sub d.property⟩
  let v : E := ⟨f,sub hf⟩
  have norm : u^m • (∑ j, a j • basis j) = v • z := by
    change (u^m : E).val * (∑ j, (a j : K)*basis j) = (v : K)*z
    simpa only [IntermediateField.coe_pow] using eq
  have coord := congrArg (fun t => basis.repr t i) norm
  simp only [map_smul,Basis.repr_sum_self,Finsupp.smul_apply,smul_eq_mul] at coord
  have power : (d : K)^m*(a i : K) = f*(basis.repr z i : K) := by
    simpa only [IntermediateField.coe_mul,IntermediateField.coe_pow] using congrArg Subtype.val coord
  obtain ⟨k,mem⟩ := clear z hz i
  refine ⟨k+m,(d:K)^k*(basis.repr z i : K),mem,?_⟩
  rw [pow_add,mul_assoc,power]
  ring

end SquareFreeQuintic
end
