/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionLengths
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! Colengths of all ordinary powers of the two-generator plane base ideals.
These give the local contribution to the Hilbert coefficient of the right net. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private theorem twoGeneratorPower {R : Type*} [CommRing R] (f g : R) (n : ℕ) :
    let F := Ideal.span ({f} : Set R)
    let G := Ideal.span ({g} : Set R)
    let I := Ideal.span ({f,g} : Set R)
    I^(n+1)=F*I^n ⊔ G^(n+1) := by
  intro F G I
  have sum : I=F⊔G := Ideal.span_insert _ _
  have leF : F≤I := sum ▸ le_sup_left
  have leG : G≤I := sum ▸ le_sup_right
  induction n with
  | zero => simpa using sum
  | succ n ih =>
    apply le_antisymm
    · calc
        I^(n+1+1) = (F*I^n ⊔ G^(n+1))*I := by rw [←ih,pow_succ I (n+1)]
        _ = F*I^(n+1) ⊔ G^(n+1)*I := by rw [Ideal.sup_mul,mul_assoc,pow_succ I n]
        _ ≤ F*I^(n+1) ⊔ G^(n+1+1) := by
          apply sup_le le_sup_left
          rw [show G^(n+1)*I=G^(n+1)*F ⊔ G^(n+1)*G by nth_rw 1 [sum]; rw [Ideal.mul_sup]]
          apply sup_le
          · apply le_trans _ le_sup_left
            rw [mul_comm _ F]
            exact mul_le_mul_right (pow_le_pow_left' leG _) F
          · rw [←pow_succ]; exact le_sup_right
    · apply sup_le
      · rw [pow_succ' I (n+1)]; exact mul_le_mul_left leF _
      · exact pow_le_pow_left' leG _


private theorem pairPowerStep {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    (f g : R) (nz : f≠0) (proper : IsRelPrime f g) (n : ℕ) :
    let I := Ideal.span ({f,g} : Set R)
    Module.length R (R ⧸ I^(n+1)) = Module.length R (R ⧸ I^n) + planeLocalIntersection f (g^(n+1)) := by
  intro I
  let J := Ideal.span ({f,g^(n+1)} : Set R)
  have split : I^(n+1) = Ideal.span ({f} : Set R)*I^n ⊔ Ideal.span {g^(n+1)} := by
    rw [twoGeneratorPower f g n,Ideal.span_singleton_pow]
  have gf : f∈I := Ideal.subset_span (by simp)
  have gg : g∈I := Ideal.subset_span (by simp)
  have gp : g^(n+1) ∈ I^(n+1) := Ideal.pow_mem_pow gg _
  have small : I^(n+1) ≤ J := by
    rw [split]
    apply sup_le
    · exact (Ideal.mul_le_left (I := Ideal.span ({f} : Set R))).trans
        (Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp)))
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))
  have kernel (x : R) : f*x ∈ I^(n+1) ↔ x∈I^n := by
    constructor
    · intro mem
      rw [split,Submodule.mem_sup] at mem
      obtain ⟨p,hp,q,hq,eq⟩ := mem
      obtain ⟨y,hy,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
      obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hq
      have divides : f ∣ g^(n+1)*t := ⟨x-y,by linear_combination eq⟩
      obtain ⟨a,rfl⟩ := (proper.pow_right (n := n+1)).dvd_of_dvd_mul_left divides
      have rep : x=y+a*g^(n+1) := mul_left_cancel₀ nz (by linear_combination -eq)
      exact rep ▸ (I^n).add_mem hy ((I^n).mul_mem_left a (Ideal.pow_le_pow_right (Nat.le_succ n) gp))
    · intro mem; rw [pow_succ']; exact Ideal.mul_mem_mul gf mem
  let inc := (I^n).mapQ (I^(n+1)) (LinearMap.mulLeft R f) (fun x hx => (kernel x).mpr hx)
  let sur := Submodule.factor small
  have step (x : R) : inc ((I^n).mkQ x)=(I^(n+1)).mkQ (f*x) := rfl
  have next (x : R) : sur ((I^(n+1)).mkQ x)=J.mkQ x := rfl
  apply Module.length_eq_add_of_exact inc sur
  · apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro y zero
    obtain ⟨x,rfl⟩ := (I^n).mkQ_surjective y
    rw [step] at zero
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((kernel _).mp ((Submodule.Quotient.mk_eq_zero _).mp zero))
  · exact Submodule.factor_surjective _
  · intro y
    obtain ⟨x,rfl⟩ := (I^(n+1)).mkQ_surjective y
    rw [next]
    constructor
    · intro zero
      obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp ((Submodule.Quotient.mk_eq_zero _).mp zero)
      refine ⟨(I^n).mkQ a,?_⟩
      rw [step,←sub_eq_zero,←map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (by
        convert (I^(n+1)).neg_mem ((I^(n+1)).mul_mem_left b gp) using 1; ring)
    · rintro ⟨y,eqn⟩
      obtain ⟨a,rfl⟩ := (I^n).mkQ_surjective y
      rw [step] at eqn
      have diff := (Submodule.Quotient.mk_eq_zero _).mp (show (I^(n+1)).mkQ (f*a-x)=0 by rw [map_sub,eqn,sub_self])
      have first : f*a∈J := Ideal.mem_span_pair.mpr ⟨a,0,by ring⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (by simpa only [sub_sub_cancel] using J.sub_mem first (small diff))

/-- The colength of the s-th power of a proper two-generated plane ideal
is binomial(s+1,2) times its original colength, including unit ideals. -/
theorem planeBasePowerLength {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    (f g : R) (proper : IsRelPrime f g) (s : ℕ) :
    let I := Ideal.span ({f,g} : Set R)
    Module.length R (R ⧸ I^s)=(s+1).choose 2 • Module.length R (R ⧸ I) := by
  intro I
  by_cases nz : f=0
  · have unit : IsUnit g := proper (nz ▸ dvd_zero _) dvd_rfl
    have top : I=⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) unit
    rw [top,Ideal.top_pow,Module.length_eq_zero,smul_zero]
  induction s with
  | zero => simp [Ideal.one_eq_top,Module.length_eq_zero]
  | succ s ih =>
    rw [pairPowerStep f g nz proper s,ih,planeLocalIntersectionPower f g proper]
    change _ + (s+1) • Module.length R (R ⧸ I) = _
    rw [←add_nsmul,Nat.choose_succ_succ' (s+1) 1,Nat.choose_one_right,Nat.add_comm (s+1)]

end
end SquareFreeQuintic
