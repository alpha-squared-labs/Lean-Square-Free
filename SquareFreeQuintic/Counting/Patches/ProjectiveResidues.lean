/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- Primitive integral representatives of one projective block. -/
abbrev PrimitiveGridBlock := {v : Fin 5 → ℤ // univ.gcd v = 1}

/-- Take content out over the integers, before reduction at any prime. -/
theorem primitiveGridLift (v : Fin 5 → ℤ) (hv : v ≠ 0) :
    ∃ g : ℤ, g ≠ 0 ∧ ∃ a : PrimitiveGridBlock, ∀ i, v i = g*a.val i := by
  obtain ⟨a,ha,hg⟩ := univ.extract_gcd v univ_nonempty
  refine ⟨univ.gcd v,?_,⟨a,hg⟩,fun i => ha i (mem_univ _)⟩
  intro zero
  apply hv
  funext i
  simpa [zero] using ha i (mem_univ _)

def gridResidueVector (p : ℕ) (a : PrimitiveGridBlock) : Fin 5 → ZMod p :=
  fun i => (a.val i : ZMod p)

theorem primitiveResidueNonzero (p : ℕ) [hp : Fact p.Prime] (a : PrimitiveGridBlock) :
    gridResidueVector p a ≠ 0 := by
  intro zero
  have h : (p : ℤ) ∣ univ.gcd a.val := dvd_gcd (fun i _ =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun zero i))
  rw [a.property] at h
  have : p ∣ 1 := by exact_mod_cast h
  exact hp.out.not_dvd_one this

def gridProjectiveResidue (p : ℕ) [Fact p.Prime] (a : PrimitiveGridBlock) :
    Projectivization (ZMod p) (Fin 5 → ZMod p) :=
  Projectivization.mk _ (gridResidueVector p a) (primitiveResidueNonzero p a)

/-- Rationally proportional integral representatives give the same reduction,
even at primes dividing both contents. Cross multiplication is cancelled in ℤ. -/
theorem gridResidueIndependent (p : ℕ) [Fact p.Prime] (a b : PrimitiveGridBlock)
    (v w : Fin 5 → ℤ) (g h : ℤ) (hg : g ≠ 0) (hh : h ≠ 0)
    (left : ∀ i, v i = g*a.val i) (right : ∀ i, w i = h*b.val i)
    (cross : ∀ i j, v i*w j = v j*w i) :
    gridProjectiveResidue p a = gridProjectiveResidue p b := by
  let x := gridResidueVector p a
  let y := gridResidueVector p b
  have eqn (i j : Fin 5) : x i*y j = x j*y i := by
    have z : (g*h)*(a.val i*b.val j) = (g*h)*(a.val j*b.val i) := by
      simpa only [left,right,mul_mul_mul_comm] using cross i j
    simpa [x,y,gridResidueVector] using congrArg (Int.castRingHom (ZMod p)) (mul_left_cancel₀ (mul_ne_zero hg hh) z)
  obtain ⟨k,hk⟩ : ∃ k, y k ≠ 0 := by
    by_contra! all
    exact primitiveResidueNonzero p b (funext all)
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨x k/y k,?_⟩
  funext i
  change x k / y k * y i = x i
  field_simp
  simpa only [mul_comm (y k) (x i)] using (eqn i k).symm

/-- The reduction associated to a nonzero input block, including primes
dividing its content. -/
def gridResidueOfDirection (p : ℕ) [Fact p.Prime] (v : Fin 5 → ℤ) (hv : v ≠ 0) :=
  gridProjectiveResidue p (primitiveGridLift v hv).choose_spec.2.choose

theorem gridResidueOfDirection_eq (p : ℕ) [Fact p.Prime] (v w : Fin 5 → ℤ) (hv : v ≠ 0) (hw : w ≠ 0)
    (prop : ∀ i j, v i*w j = v j*w i) :
    gridResidueOfDirection p v hv = gridResidueOfDirection p w hw :=
  gridResidueIndependent p _ _ v w _ _ (primitiveGridLift v hv).choose_spec.1
    (primitiveGridLift w hw).choose_spec.1 (primitiveGridLift v hv).choose_spec.2.choose_spec
    (primitiveGridLift w hw).choose_spec.2.choose_spec prop

/-- An integral basis change preserves primitivity before any reduction. -/
def gridUnimodularBlock (A : Matrix (Fin 5) (Fin 5) ℤ) (unit : IsUnit A.det)
    (a : PrimitiveGridBlock) : PrimitiveGridBlock := by
  refine ⟨A.mulVec a.val,?_⟩
  rw [← Finset.normalize_gcd, normalize_eq_one]
  apply isUnit_of_dvd_one
  apply dvd_trans _ a.property.dvd
  apply Finset.dvd_gcd
  intro i _
  have back : A⁻¹.mulVec (A.mulVec a.val) = a.val := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec]
  conv_rhs => rw [← back]
  change univ.gcd (A.mulVec a.val) ∣ ∑ j, A⁻¹ i j * A.mulVec a.val j
  apply Finset.dvd_sum
  exact fun j _ => dvd_mul_of_dvd_right (Finset.gcd_dvd (mem_univ j)) _

/-- A unimodular integral change of coordinates acts injectively on the
projective residue during the whole tree, including primes dividing the mesh. -/
theorem gridResidueUnimodular (p : ℕ) [Fact p.Prime] (A : Matrix (Fin 5) (Fin 5) ℤ)
    (unit : IsUnit A.det) (a b : PrimitiveGridBlock) :
    gridProjectiveResidue p (gridUnimodularBlock A unit a) =
      gridProjectiveResidue p (gridUnimodularBlock A unit b) ↔
      gridProjectiveResidue p a = gridProjectiveResidue p b := by
  let f := Int.castRingHom (ZMod p)
  let B := A.map f
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (by
    rw [show B.det = f A.det from (RingHom.map_det f A).symm]; exact unit.map f)
  have inj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_isUnit hu
  let act := Projectivization.map B.mulVecLin inj
  have action (u w : PrimitiveGridBlock) (h : A.mulVec u.val = w.val) :
      act (gridProjectiveResidue p u) = gridProjectiveResidue p w := by
    have e : B.mulVecLin (gridResidueVector p u) = gridResidueVector p w := by
      funext i
      exact (f.map_mulVec A u.val i).symm.trans (congrArg f (congrFun h i))
    change Projectivization.mk _ (B.mulVecLin _) _ = _
    simp [gridProjectiveResidue,e]
  rw [← action a (gridUnimodularBlock A unit a) rfl,← action b (gridUnimodularBlock A unit b) rfl]
  exact (Projectivization.map_injective B.mulVecLin inj).eq_iff

def pairedResidueClass (S : Finset ℕ) (u v : PrimitiveGridBlock × PrimitiveGridBlock) : Prop :=
  ∀ p ∈ S, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (gridProjectiveResidue p u.1,gridProjectiveResidue p u.2) =
      (gridProjectiveResidue p v.1,gridProjectiveResidue p v.2)

/-- Same-class tests for all primes in S are independent of both integral bases. -/
theorem pairedResidueBasisChange (S : Finset ℕ) (u v : PrimitiveGridBlock × PrimitiveGridBlock)
    (A B : Matrix (Fin 5) (Fin 5) ℤ) (ha : IsUnit A.det) (hb : IsUnit B.det) :
    pairedResidueClass S (gridUnimodularBlock A ha u.1,gridUnimodularBlock B hb u.2)
      (gridUnimodularBlock A ha v.1,gridUnimodularBlock B hb v.2) ↔ pairedResidueClass S u v := by
  constructor <;> intro same p mem hp <;> let _ : Fact p.Prime := ⟨hp⟩
  · have h := same p mem hp
    exact Prod.ext ((gridResidueUnimodular p A ha _ _).mp (congrArg Prod.fst h))
      ((gridResidueUnimodular p B hb _ _).mp (congrArg Prod.snd h))
  · have h := same p mem hp
    exact Prod.ext ((gridResidueUnimodular p A ha _ _).mpr (congrArg Prod.fst h))
      ((gridResidueUnimodular p B hb _ _).mpr (congrArg Prod.snd h))

/-- Deleting a prime enlarges the actual fibre containing the fixed point. -/
theorem residueClassDeletion {ι : Type*} (s : Finset ι) (P : ι → PrimitiveGridBlock × PrimitiveGridBlock)
    (u : ι) (S : Finset ℕ) (q : ℕ) :
    {v | v ∈ s ∧ pairedResidueClass S (P u) (P v)} ⊆
      {v | v ∈ s ∧ pairedResidueClass (S.erase q) (P u) (P v)} :=
  fun _ hv => ⟨hv.1,fun p hp => hv.2 p (mem_of_mem_erase hp)⟩

private theorem residueAxisRatios (p : ℕ) [Fact p.Prime] (a b : PrimitiveGridBlock)
    (h : gridProjectiveResidue p a = gridProjectiveResidue p b) (k : Fin 5)
    (hk : gridResidueVector p a k ≠ 0) :
    gridResidueVector p b k ≠ 0 ∧
    (fun i => gridResidueVector p a i/gridResidueVector p a k) =
      fun i => gridResidueVector p b i/gridResidueVector p b k := by
  obtain ⟨z,e⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp h
  have mul (i : Fin 5) : (z : ZMod p) * gridResidueVector p b i = gridResidueVector p a i := congrFun e i
  refine ⟨fun h => hk (by rw [← mul k,h,mul_zero]),?_⟩
  funext i
  rw [← mul i,← mul k, mul_div_mul_left _ _ z.ne_zero]

/-- On an entire paired residue class both chosen axes are units and every
minor computed from the reduced affine coordinates has the same value. -/
theorem commonResiduePatch (S : Finset ℕ) (u v : PrimitiveGridBlock × PrimitiveGridBlock)
    (same : pairedResidueClass S u v) (p : ℕ) [hp : Fact p.Prime] (mem : p ∈ S) (k l : Fin 5)
    (left : gridResidueVector p u.1 k ≠ 0) (right : gridResidueVector p u.2 l ≠ 0)
    (minor : (Fin 5 → ZMod p) → (Fin 5 → ZMod p) → ZMod p) :
    let patch := fun (a : PrimitiveGridBlock × PrimitiveGridBlock) =>
      minor (fun i => gridResidueVector p a.1 i / gridResidueVector p a.1 k)
        (fun i => gridResidueVector p a.2 i / gridResidueVector p a.2 l)
    gridResidueVector p v.1 k ≠ 0 ∧ gridResidueVector p v.2 l ≠ 0 ∧ patch u = patch v := by
  have h := same p mem hp.out
  obtain ⟨lk,leq⟩ := residueAxisRatios p u.1 v.1 (congrArg Prod.fst h) k left
  obtain ⟨rk,req⟩ := residueAxisRatios p u.2 v.2 (congrArg Prod.snd h) l right
  exact ⟨lk,rk,congrArg₂ minor leq req⟩

end
end SquareFreeQuintic
