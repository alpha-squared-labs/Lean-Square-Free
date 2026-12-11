/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- In the local ring at a coordinate line, integrality of y=(n−θ)/p²
forces the primitive quadratic coefficients to satisfy the trace
and norm divisibilities. The leading factor A is retained. -/
theorem planeCoverLocalCoefficients {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [Module.IsTorsionFree R K] (A B D θ p : R) (n y : K) (ap : A≠0) (pp : p≠0)
    (outside : n ∉ (algebraMap R K).range) (integral : IsIntegral R y)
    (shift : n = algebraMap R K θ + algebraMap R K p^2*y)
    (root : algebraMap R K A*n^2+algebraMap R K B*n+algebraMap R K D=0) :
    ∃ b d : R, B+2*θ*A = A*p^2*b ∧ A*θ^2+B*θ+D = A*p^4*d := by
  let L := A*p^4
  let M := p^2*(B+2*θ*A)
  let N := A*θ^2+B*θ+D
  let Q : R[X] := C L*X^2+C M*X+C N
  have yn : y ∉ (algebraMap R K).range := by
    rintro ⟨r,eqn⟩; apply outside
    exact ⟨θ+p^2*r,by rw [map_add,map_mul,map_pow,eqn,← shift]⟩
  have minDegree := (minpoly.two_le_natDegree_iff integral).mpr yn
  have zero : aeval y Q=0 := by
    rw [shift] at root
    simp only [Q,L,M,N,map_add,map_mul,map_pow,aeval_X,aeval_C,map_ofNat]
    linear_combination root
  have deg : Q.natDegree ≤ 2 := by dsimp only [Q]; compute_degree
  have lead : Q.leadingCoeff = L := by
    have nz : L≠0 := mul_ne_zero ap (pow_ne_zero 4 pp)
    have term : Q.coeff 2 = L := by simp [Q,coeff_C_mul,coeff_X_pow]
    rw [leadingCoeff,le_antisymm deg (le_natDegree_of_ne_zero (term ▸ nz)),term]
  have eqn := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic integral)
    (minpoly.isIntegrallyClosed_dvd integral zero) (deg.trans minDegree)
  rw [lead] at eqn
  have first := congrArg (fun P : R[X] => P.coeff 1) eqn
  have last := congrArg (fun P : R[X] => P.coeff 0) eqn
  simp only [Q,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at first last
  norm_num at first last
  refine ⟨(minpoly R y).coeff 1,(minpoly R y).coeff 0,?_,last⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 pp)
  change M = _
  rw [first]; dsimp only [L]; ring

/-- Primitivity of the quadratic coefficients makes its
leading term a unit in the local ring. The two local
powers in the then divide the unscaled coefficients. -/
theorem planeCoverPrimitiveLocalPencil {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [Module.IsTorsionFree R K] (A B D θ p : R) (n y : K) (ap : A≠0) (pp : p≠0)
    (outside : n ∉ (algebraMap R K).range) (integral : IsIntegral R y)
    (shift : n = algebraMap R K θ + algebraMap R K p^2*y)
    (root : algebraMap R K A*n^2+algebraMap R K B*n+algebraMap R K D=0)
    (primitive : ∀ a : R, a ∣ A → a ∣ B → a ∣ D → IsUnit a) :
    IsUnit A ∧ p^2 ∣ B+2*θ*A ∧ p^4 ∣ A*θ^2+B*θ+D := by
  obtain ⟨b,d,traceEq,normEq⟩ := planeCoverLocalCoefficients A B D θ p n y ap pp outside integral shift root
  have bc : A ∣ B := ⟨p^2*b-2*θ,by linear_combination traceEq⟩
  have dc : A ∣ D := ⟨p^4*d-θ^2-(p^2*b-2*θ)*θ,by linear_combination normEq-θ*traceEq⟩
  exact ⟨primitive A dvd_rfl bc dc,⟨A*b,by rw [traceEq]; ring⟩,⟨A*d,by rw [normEq]; ring⟩⟩


/-- The powers of a prime coordinate contract unchanged from a chart
whose denominators avoid that prime. -/
theorem planeCoverPrimePowerContraction {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] {p : R} (hp : Prime p)
    (avoid : ∀ t ∈ M, ¬p ∣ t) (r : R) (n : ℕ)
    (localDvd : (algebraMap R S p)^n ∣ algebraMap R S r) : p^n ∣ r := by
  have regular : M ≤ nonZeroDivisors R := fun t ht =>
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun eqn => avoid t ht (eqn ▸ dvd_zero _))
  obtain ⟨q,eqn⟩ := localDvd
  obtain ⟨⟨u,t⟩,clear⟩ := IsLocalization.surj M q
  apply hp.pow_dvd_of_dvd_mul_right n (avoid t t.property)
  refine ⟨u,IsLocalization.injective S regular ?_⟩
  simp only [map_mul,map_pow]; rw [eqn,mul_assoc,clear]

/-- Integrality in the local ring at one coordinate, together with
global primitivity at that coordinate, gives the two global divisibilities
and keeps the leading coefficient nonzero on the coordinate line. -/
theorem planeCoverLineDivisibilities {R S K : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [Field K] [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    [Module.IsTorsionFree S K] (M : Submonoid R) [IsLocalization M S]
    (A B D θ p : R) (ap : A≠0) (hp : Prime p) (avoid : ∀ t ∈ M, ¬p ∣ t)
    (primitive : ¬(p ∣ A ∧ p ∣ B ∧ p ∣ D)) (n y : K) (outside : n ∉ (algebraMap S K).range)
    (integral : IsIntegral S y) (shift : n = algebraMap R K θ + algebraMap R K p^2*y)
    (root : algebraMap R K A*n^2+algebraMap R K B*n+algebraMap R K D=0) :
    ¬p ∣ A ∧ p^2 ∣ B+2*θ*A ∧ p^4 ∣ A*θ^2+B*θ+D := by
  let f := algebraMap R S
  have regular : M ≤ nonZeroDivisors R := fun t ht =>
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun eqn => avoid t ht (eqn ▸ dvd_zero _))
  have inject := IsLocalization.injective S regular
  obtain ⟨b,d,tr,no⟩ := planeCoverLocalCoefficients (f A) (f B) (f D) (f θ) (f p) n y
    (by simpa only [f,map_zero] using inject.ne ap) (by simpa only [f,map_zero] using inject.ne hp.ne_zero) outside integral
    (by simpa only [f,← IsScalarTower.algebraMap_apply R S K] using shift)
    (by simpa only [f,← IsScalarTower.algebraMap_apply R S K] using root)
  have traceDvd : p^2 ∣ B+2*θ*A := by
    apply planeCoverPrimePowerContraction (S := S) M hp avoid
    refine ⟨f A*b,?_⟩
    change f (B+2*θ*A) = f p^2*(f A*b)
    rw [map_add,map_mul,map_mul,map_ofNat,tr]; ring
  have normDvd : p^4 ∣ A*θ^2+B*θ+D := by
    apply planeCoverPrimePowerContraction (S := S) M hp avoid
    refine ⟨f A*d,?_⟩
    change f (A*θ^2+B*θ+D) = f p^4*(f A*d)
    simp only [map_add,map_mul,map_pow,no]; ring
  refine ⟨?_,traceDvd,normDvd⟩
  intro bad
  have p2 := dvd_trans (dvd_pow_self p (by decide : 2≠0)) traceDvd
  have p4 := dvd_trans (dvd_pow_self p (by decide : 4≠0)) normDvd
  have bp := (dvd_add_left (bad.trans (dvd_mul_left A (2*θ)))).mp p2
  have both := dvd_add (bad.trans (dvd_mul_right A (θ^2))) (bp.trans (dvd_mul_right B θ))
  exact primitive ⟨bad,bp,(dvd_add_right both).mp p4⟩

end
end SquareFreeQuintic
