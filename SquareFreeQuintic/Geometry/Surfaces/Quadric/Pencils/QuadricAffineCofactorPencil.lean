/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricRulingPairedChart
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeSection
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricRulingLocalRing
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPairedRulingOrders
import Mathlib.Tactic

/-! Clearing the right coordinates of the actual time pencil on an affine Segre chart. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

private theorem primitiveMembers (N L : A) (prim : IsRelPrime N L) {z w : ℂ} (apart : z ≠ w) :
    IsRelPrime (N-C z*L) (N-C w*L) := by
  intro d dz dw
  have unit : IsUnit (C (w-z) : A) := (IsUnit.mk0 _ (sub_ne_zero.mpr apart.symm)).map C
  have diff : d ∣ C (w-z)*L := by
    convert dvd_sub dz dw using 1
    rw [map_sub]
    ring
  have dl : d ∣ L := unit.dvd_mul_left.mp diff
  have dn : d ∣ N := by
    convert dvd_add dz (dvd_mul_of_dvd_right dl (C z)) using 1
    ring
  exact prim dn dl

private theorem memberPreservesDenominatorDegree (N L : A) (live : L ≠ 0) (i : Fin 2) :
    ∃ w : ℂ, ∀ z, z ≠ w → N-C z*L ≠ 0 ∧ L.degreeOf i ≤ (N-C z*L).degreeOf i := by
  have nonempty : L.support.Nonempty := support_nonempty.mpr live
  obtain ⟨m,hm,hmax⟩ := exists_mem_eq_sup L.support nonempty (fun d => d i)
  let x := L.coeff m
  have nx : x ≠ 0 := mem_support_iff.mp hm
  refine ⟨N.coeff m/x,fun z hz => ?_⟩
  have coeff : (N-C z*L).coeff m ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_sub_apply,coeff_C_mul,sub_ne_zero]
    intro zero
    exact hz ((eq_div_iff nx).mpr zero.symm)
  refine ⟨fun eq => coeff (by simp [eq]),?_⟩
  rw [degreeOf_eq_sup,hmax]
  exact le_degreeOf_of_mem_support i (mem_support_iff.mpr coeff)

/-- A general scalar member retains both denominator degrees and misses the
finitely many coordinate divisors. Its right pivot is coprime to the member. -/
theorem quadricAffinePencilGeneric (N L : A) (live : L ≠ 0) (prim : IsRelPrime N L) (θ₀ : ℂ)
    (points : Fin 2 → Fin 5 → ℂ) (k : Fin 5 → ℂ) (knz : ∀ i,k i ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ z ∉ bad,
      let F := N-C z*L
      F ≠ 0 ∧ (∀ i, L.degreeOf i ≤ F.degreeOf i) ∧
      IsRelPrime F (N-C θ₀*L) ∧ ∀ i, IsRelPrime F (quadricSplitLeftForm points k i) := by
  classical
  have prime (i : Fin 2) (j : Fin 5) : Prime (X i-C (points i j) : A) :=
    rulingFactorPrime (i+1) i ((show ∀ i : Fin 2, i ≠ i+1 by decide) i) _
  let V (p : Fin 2 × Fin 5) := {z : ℂ | X p.1-C (points p.1 p.2) ∣ N-C z*L}
  have finite (p : Fin 2 × Fin 5) : (V p).Finite := by
    apply Set.Subsingleton.finite
    intro z hz w hw
    by_contra ne
    exact (prime p.1 p.2).not_isUnit (primitiveMembers N L prim ne hz hw)
  choose badCoefficient ensure using memberPreservesDenominatorDegree N L live
  let bad := ((⋃ p, V p) ∪ Set.range badCoefficient) ∪ {θ₀}
  refine ⟨bad,((Set.finite_iUnion finite).union (Set.finite_range badCoefficient)).union
    (Set.finite_singleton _),fun z hz => ?_⟩
  have deg (i : Fin 2) := ensure i z (fun eq => hz (Or.inl (Or.inr ⟨i,eq.symm⟩)))
  have no (i : Fin 2) (j : Fin 5) : IsRelPrime (N-C z*L) (X i-C (points i j)) :=
    ((prime i j).irreducible.isRelPrime_iff_not_dvd.mpr (fun h =>
      hz (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(i,j),h⟩))))).symm
  refine ⟨(deg 0).1,fun i => (deg i).2,primitiveMembers N L prim (fun h => hz (Or.inr h)),fun i => ?_⟩
  exact (((IsUnit.mk0 _ (knz i)).map C).isRelPrime_right.mul_right (no 0 i)).mul_right (no 1 i)

/-- Right coordinates after clearing the denominators on the split chart. -/
def quadricAffineRightForm (N L : A) (θ : Fin 5 → ℂ) (a : Fin 5 → A) (i : Fin 5) : A :=
  (N-C (θ i)*L)*∏ j ∈ univ.erase i,a j^2

set_option maxHeartbeats 1200000 in
/-- This single polynomial substitution evaluates the original paired cone
and specializes a time member by the same coordinate product. -/
theorem quadricAffinePencilEvaluation {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K) (a : Fin 5 → A)
    (actual : ∀ i, aeval p (a i) = s*D.a i) (N L : A) (ratio : aeval p N = D.n*aeval p L) :
    let b := quadricAffineRightForm N L D.θ a
    let φ : BiPoly 5 →ₐ[ℂ] A := aeval (Sum.elim a b)
    RingHom.ker (coneScaleEval D.a D.b) ≤ RingHom.ker φ.toRingHom ∧
      φ (branchTimePencil D.θ).2 = L*∏ i, a i^2 ∧
      ∀ z, φ (branchTimeSection D.θ z) = (N-C z*L)*∏ i, a i^2 := by
  intro b φ
  let ev : A →ₐ[ℂ] K := aeval p
  let t := (D.n-algebraMap ℂ K (D.θ 0))*ev L*s^8*∏ j,(D.a j)^2
  have right (i : Fin 5) : ev (b i) = t*D.b i := by
    have n : ev (N-C (D.θ i)*L) = (D.n-algebraMap ℂ K (D.θ i))*ev L := by
      rw [map_sub,map_mul,show ev (C (D.θ i)) = algebraMap ℂ K (D.θ i) from ev.commutes _,
        show ev N=D.n*ev L from ratio,sub_mul]
    change ev ((N-C (D.θ i)*L)*∏ j ∈ univ.erase i,a j^2) = _
    rw [map_mul,n,map_prod]
    simp only [map_pow,show ∀ j, ev (a j)=s*D.a j from actual,mul_pow,prod_mul_distrib,
      prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    rw [← D.incidence i,show (s^2)^4 = s^8 by ring]
    dsimp only [t]
    rw [← mul_prod_erase _ _ (mem_univ i)]
    ring
  let τ := eval (fun b : Bool => if b then t else s)
  have commute : ev.toRingHom.comp φ.toRingHom = τ.comp (coneScaleEval D.a D.b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ,τ,coneScaleEval]
    · rintro (i|i)
      · simpa [φ,τ,coneScaleEval] using (actual i).trans (mul_comm _ _)
      · simpa [φ,τ,coneScaleEval] using (right i).trans (mul_comm _ _)
  refine ⟨fun P h => ?_,?_⟩
  · apply ind
    change (ev.toRingHom.comp φ.toRingHom) P = ev 0
    rw [commute,RingHom.comp_apply,show coneScaleEval D.a D.b P = 0 from h,map_zero,map_zero]
  · let U := ∏ i,a i^2
    have root (i : Fin 5) : N*U - algebraMap ℂ A (D.θ i)*(L*U)=a i^2*b i := by
      change N*U - C (D.θ i)*(L*U) = _*( (N-C (D.θ i)*L)*∏ j ∈ univ.erase i,a j^2)
      dsimp only [U]
      rw [← mul_prod_erase _ _ (mem_univ i)]
      ring
    obtain ⟨n,l⟩ := pairedTimePencilValues D.θ (D.distinct.ne (by decide)) a b (N*U) (L*U) root
    change φ (branchTimePencil D.θ).1 = N*U at n
    change φ (branchTimePencil D.θ).2 = L*U at l
    refine ⟨l,fun z => ?_⟩
    rw [branchTimeSection,map_sub,map_mul,show φ (C z) = C z from φ.commutes z,n,l]
    change N*U-C z*(L*U)=(N-C z*L)*U
    ring

end
end SquareFreeQuintic
