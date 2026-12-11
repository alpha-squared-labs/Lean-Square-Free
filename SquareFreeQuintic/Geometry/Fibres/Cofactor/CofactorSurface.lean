/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearSurface
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Jet
import Mathlib.Tactic

/-! The local base ideal of the squared left coordinates over a cofactor
curve, including points where two maximal vanishing orders coincide. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial
open scoped PowerSeries
noncomputable section

/-- After the common vertical factor is removed, the coordinate with maximal
order supplies X−θₚ and the next largest order supplies π^(mₚ−m_q). -/
theorem cofactorSurfaceLocalSystem {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (θ : Fin 5 → k) (distinct : Function.Injective θ) (π : R) (u : Fin 5 → Rˣ) (m : Fin 5 → ℕ)
    (p q : Fin 5) (ne : p ≠ q) (first : ∀ i, m i ≤ m p) (second : ∀ i, i ≠ p → m i ≤ m q) :
    let Q (i : Fin 5) := X-C (algebraMap k R (θ i))
    let b (i : Fin 5) := C ((u i : R)*π^m i)
    let G (i : Fin 5) := Q i * C ((∏ j ∈ univ.erase i, (u j : R))*π^(m p-m i))
    (∀ i, surfaceClearedRatios Q b i = C (π^((∑ j, m j)-m p))*G i) ∧
      Ideal.span (Set.range G) = Ideal.span {C (π^(m p-m q)),Q p} := by
  classical
  intro Q b G
  let c (i : Fin 5) := ∏ j ∈ univ.erase i, (u j : R)
  let J := Ideal.span (Set.range G)
  let I := Ideal.span {C (π^(m p-m q)),Q p}
  have unit (i) : IsUnit (C (c i)) := (IsUnit.prod_iff.mpr (fun j _ => (u j).isUnit)).map C
  have form (i) : G i = C (c i) * (Q i*C (π^(m p-m i))) := by dsimp only [G,c]; rw [map_mul]; ring
  have part (i) : Q i*C (π^(m p-m i)) ∈ J :=
    (J.unit_mul_mem_iff_mem (unit i)).mp (form i ▸ Ideal.subset_span ⟨i,rfl⟩)
  have own : Q p ∈ J := by simpa using part p
  have left : C (π^(m p-m q)) ∈ I := Ideal.subset_span (Set.mem_insert ..)
  have right : Q p ∈ I := Ideal.subset_span (by simp)
  constructor
  · intro i
    have erased := sum_erase_add (s := univ) m (mem_univ i)
    have mp : m p ≤ ∑ j, m j := single_le_sum_of_canonicallyOrdered (f := m) (mem_univ p)
    have ex : ∑ j ∈ univ.erase i, m j = ((∑ j, m j)-m p)+(m p-m i) := by have := first i; omega
    dsimp only [surfaceClearedRatios,b,G]
    rw [← map_prod,prod_mul_distrib,prod_pow_eq_pow_sum,ex,pow_add]
    simp only [map_mul]
    ring
  · apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [form]
      apply I.mul_mem_left
      by_cases eqn : i = p
      · subst i
        simpa using right
      · apply I.mul_mem_left
        have le : m p-m q ≤ m p-m i := Nat.sub_le_sub_left (second i eqn) _
        rw [← Nat.add_sub_of_le le,pow_add,map_mul]
        exact I.mul_mem_right _ left
    · apply Ideal.span_le.mpr
      have diff : C (algebraMap k R (θ p-θ q))*C (π^(m p-m q)) ∈ J := by
        have h := J.sub_mem (part q) (J.mul_mem_right (C (π^(m p-m q))) own)
        convert h using 1
        dsimp only [Q]
        rw [map_sub,map_sub]
        ring
      have un : IsUnit (C (algebraMap k R (θ p-θ q))) :=
        ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (distinct.ne ne))).map (algebraMap k R)).map C
      exact Set.insert_subset ((J.unit_mul_mem_iff_mem un).mp diff) (Set.singleton_subset_iff.mpr own)

/-- Length of the residual base scheme in a formal parameter π over a
rational point. The formula gives zero also for a tie of the largest orders. -/
theorem cofactorSurfaceBaseColength (k : Type*) [Field k] (θ : k) (δ : ℕ) :
    let R := PowerSeries k
    let I : Ideal R[X] := Ideal.span {C ((PowerSeries.X : R)^δ),X-C (algebraMap k R θ)}
    Module.finrank k (R[X] ⧸ I) = δ := by
  intro R I
  let e := (quotientSpanCXSubCAlgEquiv ((PowerSeries.X : R)^δ) (algebraMap k R θ)).restrictScalars k
  let f := PowerSeries.jet k δ
  let j := Ideal.quotientKerAlgEquivOfSurjective (f := f) PowerSeries.jet_surjective
  have ker : RingHom.ker f = Ideal.span {(PowerSeries.X : R)^δ} := PowerSeries.ker_jet
  let eqv := (Ideal.quotientEquivAlgOfEq k ker.symm).trans j
  calc
    _ = Module.finrank k (R ⧸ Ideal.span {(PowerSeries.X : R)^δ}) := e.toLinearEquiv.finrank_eq
    _ = Module.finrank k (AdjoinRoot ((X : k[X])^δ)) := eqv.toLinearEquiv.finrank_eq
    _ = δ := finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow δ)

private theorem commonPencilRows {k ι : Type*} [Field k] [Infinite k] [Finite ι]
    (A B : ι → Fin 5 → k) (p q : ι → Fin 5)
    (ap : ∀ i, A i (p i) ≠ 0) (bp : ∀ i, B i (p i) = 0) (bq : ∀ i, B i (q i) ≠ 0) :
    ∃ w₁ w₂ : Fin 5 → k, ∀ i,
      (∑ j, w₁ j*A i j)*(∑ j, w₂ j*B i j) - (∑ j, w₂ j*A i j)*(∑ j, w₁ j*B i j) ≠ 0 := by
  classical
  let a i := Fintype.linearCombination k (A i)
  let b i := Fintype.linearCombination k (B i)
  obtain ⟨x,hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists a (fun i =>
    ⟨Pi.single (p i) 1,by simpa [a] using ap i⟩)
  let f i := (a i x) • b i - (b i x) • a i
  have nonzero (i) : ∃ y, f i y ≠ 0 := by
    by_cases h : b i x = 0
    · refine ⟨Pi.single (q i) 1,?_⟩
      simpa [f,h,b] using mul_ne_zero (hx i) (bq i)
    · refine ⟨Pi.single (p i) 1,?_⟩
      simpa [f,a,b,bp] using mul_ne_zero h (ap i)
  obtain ⟨y,hy⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f nonzero
  exact ⟨x,y,fun i => by simpa [f,a,b,Fintype.linearCombination_apply,mul_comm] using hy i⟩

/-- A change of the two generators by a matrix of unit determinant preserves the ideal. -/
theorem pencilIdealOfUnitMinor {R : Type*} [CommRing R] (x y a b c d : R)
    (unit : IsUnit (a*d-c*b)) : Ideal.span {a*x+b*y,c*x+d*y} = Ideal.span {x,y} := by
  let I := Ideal.span {x,y}
  let J := Ideal.span {a*x+b*y,c*x+d*y}
  have xm : x ∈ I := Ideal.subset_span (Set.mem_insert ..)
  have ym : y ∈ I := Ideal.subset_span (by simp)
  have first : a*x+b*y ∈ J := Ideal.subset_span (Set.mem_insert ..)
  have second : c*x+d*y ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · exact Ideal.span_le.mpr (Set.insert_subset (I.add_mem (I.mul_mem_left _ xm) (I.mul_mem_left _ ym))
      (Set.singleton_subset_iff.mpr (I.add_mem (I.mul_mem_left _ xm) (I.mul_mem_left _ ym))))
  · apply Ideal.span_le.mpr
    apply Set.insert_subset ((J.unit_mul_mem_iff_mem unit).mp ?_) (Set.singleton_subset_iff.mpr
      ((J.unit_mul_mem_iff_mem unit).mp ?_))
    · convert J.sub_mem (J.mul_mem_left d first) (J.mul_mem_left b second) using 1; ring
    · convert J.sub_mem (J.mul_mem_left a second) (J.mul_mem_left c first) using 1; ring

/-- One pair of hyperplanes realizes the residual base ideal simultaneously
at every point of a given finite family of formal curve charts. -/
theorem cofactorSurfaceCommonSections {k ι : Type*} [Field k] [Infinite k] [Finite ι]
    (θ : Fin 5 → k) (distinct : Function.Injective θ)
    (m : ι → Fin 5 → ℕ) (u : ι → Fin 5 → (PowerSeries k)ˣ) (p q : ι → Fin 5)
    (ne : ∀ P, p P ≠ q P) (first : ∀ P i, m P i ≤ m P (p P))
    (second : ∀ P i, i ≠ p P → m P i ≤ m P (q P)) :
    let R := PowerSeries k
    let π : R := PowerSeries.X
    let Q (i : Fin 5) := X - C (algebraMap k R (θ i))
    let G P (i : Fin 5) := Q i * C ((∏ j ∈ univ.erase i, (u P j : R))*π^(m P (p P)-m P i))
    ∃ w₁ w₂ : Fin 5 → k, ∀ P,
      Ideal.span {∑ i, w₁ i • G P i, ∑ i, w₂ i • G P i} =
        Ideal.span {C (π^(m P (p P)-m P (q P))),Q (p P)} := by
  classical
  intro R π Q G
  let v P (i : Fin 5) : R := ∏ j ∈ univ.erase i, (u P j : R)
  let A P i := v P i * π^(m P (p P)-m P i)
  let B P i := if i = p P then 0 else
    v P i * π^(m P (q P)-m P i)*algebraMap k R (θ (p P)-θ i)
  let ρ : R →ₐ[k] k := PowerSeries.constantCoeffAlgHom k
  have unit P i : IsUnit (v P i) := IsUnit.prod_iff.mpr (fun j _ => (u P j).isUnit)
  have vn P i : ρ (v P i) ≠ 0 := ((unit P i).map ρ).ne_zero
  obtain ⟨x,y,det⟩ := commonPencilRows (fun P i => ρ (A P i)) (fun P i => ρ (B P i)) p q
    (fun P => by simpa [A] using vn P (p P)) (fun P => by simp [B])
    (fun P => by simpa [B,(ne P).symm,sub_ne_zero.mpr (distinct.ne (ne P))] using vn P (q P))
  refine ⟨x,y,fun P => ?_⟩
  let δ := m P (p P)-m P (q P)
  let sumA (w : Fin 5 → k) := ∑ i, algebraMap k R (w i)*A P i
  let sumB (w : Fin 5 → k) := ∑ i, algebraMap k R (w i)*B P i
  have split (i) : G P i = C (A P i)*Q (p P) + C (B P i)*C (π^δ) := by
    by_cases h : i = p P
    · simp [h,G,A,B,v,mul_comm]
    · dsimp only [G,A,B,Q,δ,v]
      rw [ite_eq_right h]
      have exp : m P (p P)-m P i = (m P (q P)-m P i)+(m P (p P)-m P (q P)) := by
        have := first P (q P); have := second P i h; omega
      rw [exp,pow_add]
      simp only [map_mul,map_sub]
      ring
  have form (w : Fin 5 → k) : ∑ i, w i • G P i =
      C (sumA w)*Q (p P) + C (sumB w)*C (π^δ) := by
    simp only [sumA,sumB,map_sum,map_mul,sum_mul,← sum_add_distrib,split,Algebra.smul_def]
    apply sum_congr rfl
    intro i _
    change C (algebraMap k R (w i)) * _ = _
    ring
  have minor : IsUnit (sumA x*sumB y-sumA y*sumB x) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.constantCoeffAlgHom_apply (A := k),isUnit_iff_ne_zero]
    change ρ (sumA x*sumB y-sumA y*sumB x) ≠ 0
    simpa [sumA,sumB] using det P
  rw [form,form,Set.pair_comm (C (π^δ))]
  apply pencilIdealOfUnitMinor
  simpa only [map_sub,map_mul] using minor.map C

/-- The final arithmetic step. The five vanishing orders are
sorted at each point; basepoint freeness gives a zero minimum. -/
theorem cofactorSurfaceOrderBound {ι : Type*} (S : Finset ι) (m : ι → Fin 5 → ℕ) (e : ℕ)
    (sorted : ∀ P ∈ S, Antitone (m P)) (minZero : ∀ P ∈ S, m P 4 = 0)
    (total : ∑ P ∈ S, ∑ i, m P i = 5*e) :
    2*e ≤ 4*((∑ P ∈ S, (m P 0+m P 1))-2*e) := by
  have point (P) (hp : P ∈ S) : ∑ i, m P i ≤ 2*(m P 0 + m P 1) := by
    have h₂ := sorted P hp (by decide : (0:Fin 5) ≤ 2)
    have h₃ := sorted P hp (by decide : (1:Fin 5) ≤ 3)
    simp only [Fin.sum_univ_five,minZero P hp]
    omega
  have h := Finset.sum_le_sum point
  rw [total,← mul_sum] at h
  omega

end
end SquareFreeQuintic
