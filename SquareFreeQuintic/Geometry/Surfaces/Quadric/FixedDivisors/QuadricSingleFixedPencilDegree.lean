/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPairedRulingOrders
import Mathlib.Tactic

/-! The actual denominator degree on the two ruling lines, c = 1. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

private def liftedRulingLinear (c : Fin 5 → ℂ) : BiPoly 5 := ∑ j,C (c j)*X (.inl j)

@[simp] private theorem evaluationLeft {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {p : Fin 2 → K} {varied fixed : Fin 2} {a : ℂ} {i : Fin 5}
    (T : QuadricPairedRulingChart D p varied fixed a i) (j : Fin 5) :
    quadricPairedRulingEvaluation T (X (.inl j)) = T.left j := aeval_X ..

@[simp] private theorem evaluationRight {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {p : Fin 2 → K} {varied fixed : Fin 2} {a : ℂ} {i : Fin 5}
    (T : QuadricPairedRulingChart D p varied fixed a i) (j : Fin 5) :
    quadricPairedRulingEvaluation T (X (.inr j)) = T.right j := aeval_X ..

private theorem liftedRulingLinearDegree (c : Fin 5 → ℂ) :
    liftedRulingLinear c ∈ coneDegreeSpace 5 (1,0) := by
  apply Submodule.sum_mem _
  intro j _
  rw [← smul_eq_C_mul]
  exact (coneDegreeSpace 5 (1,0)).smul_mem _ (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl j))

private theorem rulingLeftPivotUnit {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {p : Fin 2 → K} (points : Fin 2 → Fin 5 → ℂ) (separate : ∀ a, Function.Injective (points a))
    (k : Fin 5 → ℂ) (knz : ∀ i,k i ≠ 0) {varied fixed : Fin 2} (apart : fixed ≠ varied) (i : Fin 5)
    (T : QuadricPairedRulingChart D p varied fixed (points fixed i) i) :
    IsUnit (T.localRing.evaluate (quadricSplitLeftForm points k T.leftPivot)) := by
  have off : T.leftPivot ≠ i := by
    intro eq
    have h := T.normal.irreducible_iff.mp T.localRing.uniformizer
    have one : T.left i = 1 := (congrArg T.left eq).symm.trans T.leftOne
    apply h.not_isUnit
    rw [one]
    exact isUnit_one
  let j := T.leftPivot
  let f := quadricPencilRestrict varied (points fixed i)
  have fact : quadricSplitLeftForm points k j = C (k j)*(X varied - C (points varied j))*(X fixed - C (points fixed j)) := by
    fin_cases varied <;> fin_cases fixed <;> simp_all [quadricSplitLeftForm]; ring
  apply notMem_maximalIdeal.mp
  intro h
  have dead := (T.localRing.atLine _).mp h
  change f (quadricSplitLeftForm points k j) = 0 at dead
  rw [fact,show f (C (k j)*(X varied-C (points varied j))*(X fixed-C (points fixed j))) =
    Polynomial.C (k j)*(Polynomial.X-Polynomial.C (points varied j))*
      Polynomial.C (points fixed i-points fixed j) by simp [f,quadricPencilRestrict,apart,Polynomial.C_sub]] at dead
  exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (knz j)) (Polynomial.X_sub_C_ne_zero _))
    (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr ((separate fixed).ne off.symm))) dead

private theorem liftedRulingLinearValue {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {p : Fin 2 → K} (s : K) (A₀ : Fin 5 → A)
    (values : ∀ i, aeval p (A₀ i) = s*D.a i) {varied fixed : Fin 2} {a : ℂ} {i : Fin 5}
    (T : QuadricPairedRulingChart D p varied fixed a i) (c : Fin 5 → ℂ) (f : A)
    (identity : ∑ j, c j • A₀ j = f) :
    quadricPairedRulingEvaluation T (liftedRulingLinear c) * T.localRing.evaluate (A₀ T.leftPivot) =
      T.localRing.evaluate f := by
  let R := T.localRing.R
  let t := T.localRing.evaluate
  let ev := quadricPairedRulingEvaluation T
  have each (j : Fin 5) : ev (X (.inl j))*t (A₀ T.leftPivot) = t (A₀ j) := by
    apply (IsFractionRing.injective R K)
    rw [map_mul,T.localRing.value,T.localRing.value,values,values,show ev (X (.inl j)) = T.left j from evaluationLeft T j]
    rw [T.leftValue,mul_left_comm (D.a j/D.a T.leftPivot) s,div_mul_cancel₀ _ (D.unitCoords _).1]
  rw [← identity,map_sum]
  simp only [liftedRulingLinear,map_sum,map_mul,sum_mul,AlgHom.commutes,Algebra.smul_def]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,show quadricPairedRulingEvaluation T (C (c j)) = algebraMap ℂ R (c j) from ev.commutes _]
  exact congrArg (fun x : R => algebraMap ℂ R (c j)*x) (each j)

set_option maxHeartbeats 2000000 in
private theorem twoRulingOrders {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) (i : Fin 5)
    (fixedDegree : branchTimeCoordinateLeft D z i = 1) (p : Fin 2 → K) (s : K)
    (points : Fin 2 → Fin 5 → ℂ) (separate : ∀ a, Function.Injective (points a))
    (k : Fin 5 → ℂ) (knz : ∀ i,k i ≠ 0)
    (actual : ∀ i, aeval p (quadricSplitLeftForm points k i) = s*D.a i)
    (spans : ∀ j, quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (quadricSplitLeftForm points k)))
    (T : ∀ a : Fin 2, QuadricPairedRulingChart D p (a+1) a (points a i) i)
    (available : ∀ a m, m ≤ quadricPairedRulingTimeOrder (T a) →
      branchTimeSectionIdeal D z ≤ (Ideal.span {(T a).left i^m}).comap (quadricPairedRulingEvaluation (T a)).toRingHom) :
    quadricPairedRulingTimeOrder (T 0) + quadricPairedRulingTimeOrder (T 1) ≤ 1 := by
  classical
  let c (a : Fin 2) := quadricPairedRulingTimeOrder (T a)
  let R (a : Fin 2) := (T a).localRing.R
  let ev (a : Fin 2) := quadricPairedRulingEvaluation (T a)
  let t (a : Fin 2) := (T a).localRing.evaluate
  have leftAt (a : Fin 2) (j : Fin 5) : ev a (X (.inl j)) = (T a).left j :=
    evaluationLeft (T a) j
  have leftPivot (a : Fin 2) : ev a (X (.inl (T a).leftPivot)) = 1 :=
    (leftAt a _).trans (T a).leftOne
  have rightPivot (a : Fin 2) : ev a (X (.inr (T a).rightPivot)) = 1 :=
    (evaluationRight (T a) _).trans (T a).rightOne
  have transcend (a : Fin 2) : Transcendental ℂ (residue (R a) (ev a (X (.inl (T a).param)))) := by
    rw [leftAt]
    exact (T a).transcendental
  have contains (a : Fin 2) (m : ℕ) (h : m ≤ c a) :
      branchTimeSectionIdeal D z ≤ (Ideal.span {(ev a (X (.inl i)))^m}).comap (ev a).toRingHom := by
    rw [leftAt]
    exact available a m h
  have irred (a : Fin 2) : Irreducible ((T a).left i) := (T a).normal.irreducible_iff.mp (T a).localRing.uniformizer
  have localNZ (a : Fin 2) : ev a (X (.inl i)) ≠ 0 := (leftAt a i).symm ▸ (irred a).ne_zero
  have small (a : Fin 2) : ev a (X (.inl i)) ∈ maximalIdeal (R a) := by
    rw [leftAt]
    by_contra live
    exact (irred a).not_isUnit (notMem_maximalIdeal.mp live)
  have each (a : Fin 2) : c a ≤ 1 := by
    have one : (1 : BiPoly 5) ∈ coneDegreeSpace 5 (0,0) := isWeightedHomogeneous_one ℂ coneBlockWeight
    have bound := quadricTimeCoordinateLayerBound D full mixed z i (fun _ : Unit => R a) (fun _ => ev a)
      (fun _ => (T a).leftPivot) (fun _ => (T a).rightPivot) (fun _ => (T a).param)
      (fun _ => leftPivot a) (fun _ => rightPivot a) (c a) 0
      (fun _ => 1) (fun _ => one) (fun _ => by change IsUnit (ev a 1); rw [map_one]; exact isUnit_one)
      (fun _ => localNZ a) (fun _ => small a) (fun _ => transcend a)
      (fun _ => contains a (c a) le_rfl)
      (fun a b h => (h (Subsingleton.elim a b)).elim)
    simpa [fixedDegree] using bound
  change c 0 + c 1 ≤ 1
  by_contra! total
  have positive (a : Fin 2) : 1 ≤ c a := by
    have h₀ := each 0
    have h₁ := each 1
    fin_cases a
    · exact (show 1 ≤ c 0 by omega)
    · exact (show 1 ≤ c 1 by omega)
  let ℓ (a : Fin 2) : A := X (a+1)-C (points (a+1) i)
  let A₀ := quadricSplitLeftForm points k
  let W := Submodule.span ℂ (Set.range A₀)
  have oneW : (1 : A) ∈ W := spans 3
  have xW (a : Fin 2) : (X a : A) ∈ W := by
    fin_cases a
    · exact spans 1
    · exact spans 2
  have inW (a : Fin 2) : ℓ a ∈ W := by
    exact W.sub_mem (xW _) (by simpa only [smul_eq_C_mul,mul_one] using W.smul_mem (points (a+1) i) oneW)
  choose b eq using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (inW a)
  let S (a : Fin 2) := liftedRulingLinear (b a)
  have evaluation (a q : Fin 2) : ev a (S q) * t a (A₀ (T a).leftPivot) = t a (ℓ q) :=
    liftedRulingLinearValue s A₀ actual (T a) (b q) (ℓ q) (eq q)
  have units (a : Fin 2) : IsUnit (ev a (S a)) := by
    have good : IsUnit (t a (ℓ a)) := by
      apply notMem_maximalIdeal.mp
      intro dead
      have h := ((T a).localRing.atLine _).mp dead
      exact Polynomial.X_sub_C_ne_zero _ (by simpa [ℓ,quadricPencilRestrict] using h)
    have mulUnit := (evaluation a a).symm ▸ good
    exact isUnit_of_mul_isUnit_left mulUnit
  have crossed (a q : Fin 2) (ne : a ≠ q) : ev a (S q) ∈ Ideal.span {(ev a (X (.inl i)))^1} := by
    have coord : q+1 = a := (show ∀ a q : Fin 2, a ≠ q → q+1=a by decide) a q ne
    have turn : ℓ q = X a - C (points a i) := by simp [ℓ,coord]
    let M : Ideal (R a) := Ideal.span {(T a).left i}
    have unit := rulingLeftPivotUnit points separate k knz ((show ∀ a : Fin 2, a ≠ a+1 by decide) a) i (T a)
    rw [pow_one,leftAt]
    change ev a (S q) ∈ M
    apply (M.unit_mul_mem_iff_mem unit).mp
    rw [mul_comm,evaluation,turn]
    exact Ideal.mem_span_singleton.mpr (T a).normal.symm.dvd
  have bound := quadricTimeCoordinateLayerBound D full mixed z i R ev
    (fun a => (T a).leftPivot) (fun a => (T a).rightPivot) (fun a => (T a).param)
    leftPivot rightPivot 1 1 S
    (fun a => liftedRulingLinearDegree (b a)) units localNZ small
    transcend (fun a => contains a 1 (positive a)) crossed
  simp [fixedDegree] at bound

set_option maxHeartbeats 1700000 in
/-- With unit fixed contribution, the actual primitive time pencil on the
split affine left image has denominator bidegrees summing to at least twelve. -/
theorem quadricSingleFixedPencilDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (bad : Set ℂ) (finite : bad.Finite)
    (fixed : ∀ z ∉ bad, ∀ i : Fin 5, branchTimeCoordinateLeft D z i = 1) :
    ∃ (p : Fin 2 → K) (s : K) (N L : A) (points : Fin 2 → Fin 5 → ℂ) (k : Fin 5 → ℂ),
      AlgebraicIndependent ℂ p ∧ IntermediateField.adjoin ℂ (Set.range p) = ⊤ ∧ s ≠ 0 ∧
      L ≠ 0 ∧ IsRelPrime N L ∧ (∀ a, Function.Injective (points a)) ∧ (∀ i,k i ≠ 0) ∧
      aeval p N = D.n * aeval p L ∧ (∀ i, aeval p (quadricSplitLeftForm points k i) = s*D.a i) ∧
      (∀ j, quadricAffineSegrePoint (X : Fin 2 → A) j ∈
        Submodule.span ℂ (Set.range (quadricSplitLeftForm points k))) ∧
      12 ≤ L.degreeOf 0 + L.degreeOf 1 := by
  obtain ⟨p,s,N,L,u,v,k,ind,gen,snz,Lnz,rel,hu,hv,knz,ratio,actual,spans⟩ :=
    quadricTimeFixedAffinePencil D full degree bir mixed bad finite fixed
  let points : Fin 2 → Fin 5 → ℂ := ![u,v]
  have inj (a : Fin 2) : Function.Injective (points a) := by fin_cases a; exacts [hu,hv]
  have value (i : Fin 5) : aeval p (quadricSplitLeftForm points k i) = s*D.a i := actual i
  have spanAt : ∀ j, quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (quadricSplitLeftForm points k)) := spans
  obtain ⟨z,hz⟩ := finite.exists_notMem
  have apart : ∀ a : Fin 2, a ≠ a+1 := by decide
  let T (a : Fin 2) (i : Fin 5) := (quadricPairedRulingChart D p ind gen s snz points inj k knz
    value (a+1) a (apart a) i).some
  have orders := fun a i => quadricPairedRulingPencilOrder D full.2.2.2 p (a+1) a (apart a)
    (points a i) i (T a i) N L rel ratio
  let c (a : Fin 2) (i : Fin 5) := quadricPairedRulingTimeOrder (T a i)
  have budget (i : Fin 5) : c 0 i + c 1 i ≤ 1 :=
    twoRulingOrders D full mixed z i (fixed z hz i) p s points inj k knz value spanAt (fun a => T a i)
      (fun a m h => (orders a i).2.2 z m h)
  exact ⟨p,s,N,L,points,k,ind,gen,snz,Lnz,rel,inj,knz,ratio,value,spanAt,
    quadricSplitPencilDegreeOfFixedOrders N L rel D.θ D.distinct points inj c budget (fun a i => (orders a i).2.1)⟩

end
end SquareFreeQuintic
