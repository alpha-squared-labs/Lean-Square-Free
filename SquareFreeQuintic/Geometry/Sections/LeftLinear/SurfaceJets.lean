/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.MovingBoundary
import Mathlib.Tactic

/-! The degree-four Taylor equations for bidegree (1,2). The eighteen
columns are ordered by the a index and the unordered pair of
b indices. The three free coefficients are d₀₁, d₀₂ and d₁₂. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology
noncomputable section

def surfaceMonomial : Fin 18 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),(0,2,2),
    (1,0,0),(1,0,1),(1,0,2),(1,1,1),(1,1,2),(1,2,2),
    (2,0,0),(2,0,1),(2,0,2),(2,1,1),(2,1,2),(2,2,2)]

/-- Shifted Laurent exponent of aᵢ bⱼ bₖ. -/
def surfaceBoundaryColumn (c : Fin 18) (i : Fin 3) : Fin 6 :=
  let (a,j,k) := surfaceMonomial c
  Fin.ofNat 6 (4 + (if i = a then 1 else 0) -
    2*((if i = j then 1 else 0)+(if i = k then 1 else 0)))

private theorem surfaceColumnInj : Function.Injective surfaceBoundaryColumn := by decide

private theorem surfaceColumnExhausts : ∀ (I : Fin 3 → Fin 2) (J : Fin 3 → Fin 3),
    (∑ i, (I i).val) = 1 → (∑ i, (J i).val) = 2 →
    ∃ c : Fin 18, ∀ i, (surfaceBoundaryColumn c i).val + 2*(J i).val = 4+(I i).val := by decide

private theorem surfaceColumnOfSupport (P : BiPoly 3) (hP : bidegree P 1 2)
    (m) (hm : m ∈ P.support) (e : ExponentBox 3 1 2)
    (he : ∀ i, (m (.inl i) : ℤ) - 2*(m (.inr i) : ℤ) = exponent (l := 1) (s := 2) e i) :
    e ∈ Set.range surfaceBoundaryColumn := by
  obtain ⟨ha,hb⟩ := hP m hm
  let I (i : Fin 3) : Fin 2 := ⟨m (.inl i),Nat.lt_succ_of_le (ha ▸
    Finset.single_le_sum (f := fun i => m (.inl i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  let J (i : Fin 3) : Fin 3 := ⟨m (.inr i),Nat.lt_succ_of_le (hb ▸
    Finset.single_le_sum (f := fun i => m (.inr i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  obtain ⟨c,hc⟩ := surfaceColumnExhausts I J ha hb
  refine ⟨c,funext fun i => Fin.ext ?_⟩
  have h := he i
  have b := hc i
  simp only [I,J] at b
  simp only [exponent] at h
  omega

theorem surfaceBoundarySupport (P : ℕ → BiPoly 3) (hP : ∀ t, bidegree (P t) 1 2)
    (z : ℕ → Fin 3 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 3 1 2 → ℂ)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 1) (s := 2) e)) atTop (𝓝 (v e))) :
    ∀ e ∉ Set.range surfaceBoundaryColumn, v e = 0 := by
  exact boundaryLimitSupported _ P z scale v (fun t => surfaceColumnOfSupport (P t) (hP t)) hv

/-- No coefficient of a nonzero (1,2) section is lost on the boundary.
Parity determines the a-index, then division by two recovers both b-indices. -/
theorem surfaceNonzeroCoefficient (P : BiPoly 3) (hp : bidegree P 1 2) (hn : P ≠ 0) :
    ∃ c : Fin 18, boundaryCoefficient P (fun _ => 1)
      (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c)) ≠ 0 := by
  classical
  obtain ⟨m,hm⟩ := (MvPolynomial.support_nonempty.mpr hn)
  have bound (d) (h : d ∈ P.support) (i : Fin 3) : d (.inl i) ≤ 1 ∧ d (.inr i) ≤ 2 := by
    exact ⟨(hp d h).1 ▸ Finset.single_le_sum (f := fun i => d (.inl i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i),
      (hp d h).2 ▸ Finset.single_le_sum (f := fun i => d (.inr i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  let I (i : Fin 3) : Fin 2 := ⟨_,Nat.lt_succ_of_le (bound m hm i).1⟩
  let J (i : Fin 3) : Fin 3 := ⟨_,Nat.lt_succ_of_le (bound m hm i).2⟩
  obtain ⟨c,hc⟩ := surfaceColumnExhausts I J (hp m hm).1 (hp m hm).2
  let e := exponent (l := 1) (s := 2) (surfaceBoundaryColumn c)
  have row (i : Fin 3) : (m (.inl i) : ℤ)-2*(m (.inr i):ℤ) = e i := by
    have := hc i
    dsimp only [I,J] at this
    dsimp only [e,exponent]; omega
  have unique : P.support.filter (fun d => ∀ i, (d (.inl i):ℤ)-2*(d (.inr i):ℤ) = e i) = {m} := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_singleton]
    refine ⟨?_,fun h => h ▸ ⟨hm,row⟩⟩
    rintro ⟨hd,he⟩
    ext j
    have both (i : Fin 3) : d (.inl i) = m (.inl i) ∧ d (.inr i) = m (.inr i) := by
      have := (he i).trans (row i).symm
      have := (bound d hd i).1
      have := (bound m hm i).1
      omega
    cases j with
    | inl i => exact (both i).1
    | inr i => exact (both i).2
  refine ⟨c,?_⟩
  change boundaryCoefficient P (fun _ => 1) e ≠ 0
  simpa [boundaryCoefficient,unique] using MvPolynomial.mem_support_iff.mp hm

/-- Evaluate the original bihomogeneous section on its eighteen Laurent columns. -/
theorem surfaceLaurentExpansionHom {K : Type*} [Field K] (φ : ℂ →+* K)
    (P : BiPoly 3) (hP : bidegree P 1 2) (z q : Fin 3 → ℂ) (x : Fin 3 → K)
    (hz : ∀ i, z i ≠ 0) (hx : ∀ i, x i ≠ 0) :
    MvPolynomial.eval₂Hom φ (Sum.elim (fun i => φ (z i)*x i) (fun i => φ (q i)/(φ (z i)*x i)^2)) P =
      ∑ c : Fin 18, let e := exponent (l := 1) (s := 2) (surfaceBoundaryColumn c)
                    φ (externalCoefficient P z q e) * ∏ i, x i ^ e i := by
  rw [externalLaurentExpansionHom φ P hP z q x hz hx]
  symm
  apply Fintype.sum_of_injective surfaceBoundaryColumn surfaceColumnInj
  · intro e he
    have h := Finset.filter_eq_empty_iff.mpr (fun m hm hf => he (surfaceColumnOfSupport P hP m hm e hf))
    simp [externalCoefficient,h]
  · intro _; rfl

/-- In bidegree (1,2) the parity of each boundary exponent recovers its
a exponent, which is zero or one. This identifies both b factors even when
the two indices coincide. -/
theorem surfaceExternalWeight (P : BiPoly 3) (hP : bidegree P 1 2) (z q : Fin 3 → ℂ) (c : Fin 18) :
    let e := exponent (l := 1) (s := 2) (surfaceBoundaryColumn c)
    externalCoefficient P z q e =
      (q (surfaceMonomial c).2.1 * q (surfaceMonomial c).2.2) * boundaryCoefficient P z e := by
  classical
  intro e
  unfold externalCoefficient boundaryCoefficient
  rw [mul_left_comm (q (surfaceMonomial c).2.1 * q (surfaceMonomial c).2.2)]
  apply congrArg (fun b : ℂ => (∏ i, z i ^ e i)*b)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
  have digits : ∀ c i, (surfaceBoundaryColumn c i).val +
      2*((if i = (surfaceMonomial c).2.1 then 1 else 0)+(if i = (surfaceMonomial c).2.2 then 1 else 0)) =
      4+(if i = (surfaceMonomial c).1 then 1 else 0) := by decide
  have bj (i : Fin 3) : m (.inr i) =
      (if i = (surfaceMonomial c).2.1 then 1 else 0)+(if i = (surfaceMonomial c).2.2 then 1 else 0) := by
    have a := (Finset.single_le_sum (f := fun i => m (.inl i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (hP m hm).1.le
    have dig := digits c i
    have v := he i
    dsimp only [e,exponent] at v
    have hbit : (if i = (surfaceMonomial c).1 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  congr 1
  simp only [bj,pow_add,Finset.prod_mul_distrib]
  simp

/-- Every external coefficient moves with the normalized boundary limit,
including the terms with no pole in a specified direction. -/
theorem surfaceExternalLimit (P : ℕ → BiPoly 3) (hP : ∀ t, bidegree (P t) 1 2)
    (z : ℕ → Fin 3 → ℂ) (q : Fin 3 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 3 1 2 → ℂ)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 1) (s := 2) e)) atTop (𝓝 (v e))) (c : Fin 18) :
    let e := exponent (l := 1) (s := 2) (surfaceBoundaryColumn c)
    Tendsto (fun t => scale t * externalCoefficient (P t) (z t) q e) atTop
      (𝓝 (q (surfaceMonomial c).2.1 * q (surfaceMonomial c).2.2 * v (surfaceBoundaryColumn c))) := by
  intro e
  simpa only [e,surfaceExternalWeight _ (hP _) _ q c,mul_left_comm (scale _)] using
    (hv (surfaceBoundaryColumn c)).const_mul (q (surfaceMonomial c).2.1 * q (surfaceMonomial c).2.2)

private def surfaceJetRow : Fin 15 → Fin 3 → ℕ :=
  ![![0,0,0],![0,1,0],![1,0,0],![0,2,0],![1,1,0],![2,0,0],
    ![0,3,0],![1,2,0],![2,1,0],![3,0,0],![0,4,0],![1,3,0],![2,2,0],![3,1,0],![4,0,0]]

private def surfaceJetEntry (row : Fin 15) (c : Fin 18) : ℤ :=
  ∏ i, Ring.choose (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c) i) (surfaceJetRow row i)

/-- Columns are the three oriented edge coefficients, in order
01, 02, 12. Signs on the reverse edges are included. -/
def surfaceEdgeCoefficient : Fin 18 → Fin 3 → ℤ :=
  ![![5,5,0],![10,0,0],![0,10,0],![1,0,0],![0,0,0],![0,1,0],
    ![-1,0,0],![-10,0,0],![0,0,0],![-5,0,5],![0,0,10],![0,0,1],
    ![0,-1,0],![0,0,0],![0,-10,0],![0,0,-1],![0,0,-10],![0,-5,-5]]

private def edgeSample : Fin 3 → Fin 18 := ![3,5,11]

/-- Integer elimination multipliers on the fifteen Taylor rows. At each
column they recover 24 times the difference from the three edge terms. -/
private def surfaceJetRecovery : Fin 18 → Fin 15 → ℤ :=
![
    ![0,0,-120,0,-150,-336,0,-60,-180,-312,0,0,-40,-60,-96],
    ![0,0,0,0,-90,0,0,-60,-108,0,0,0,-40,-36,0],
    ![0,0,-240,0,-210,-480,0,-60,-252,-360,0,0,-40,-84,-96],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,-30,0,0,-12,-36,0,0,0,-8,-12,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,9,0,0,6,6,0,0,0,4,0,0],
    ![0,0,0,0,0,0,0,-48,0,0,0,-36,0,0,0],
    ![0,0,0,0,-30,0,0,-36,-12,0,0,-12,-8,0,0],
    ![0,-120,0,-336,-105,0,-312,-150,-30,0,-96,-60,-20,0,0],
    ![0,-240,0,-480,-210,0,-360,-252,-60,0,-96,-84,-40,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,24,0,21,72,0,6,30,72,0,0,4,12,24],
    ![0,0,0,0,30,0,0,36,36,0,0,12,16,12,0],
    ![0,0,240,0,300,600,0,168,336,504,0,36,72,108,144],
    ![0,24,0,72,21,0,72,30,6,0,24,12,4,0,0],
    ![0,240,0,600,300,0,504,336,168,0,144,108,72,36,0],
    ![24,96,96,144,144,144,96,96,96,96,24,24,24,24,24]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem surfaceJetCertificate : ∀ c d : Fin 18,
    (∑ r, surfaceJetRecovery c r * surfaceJetEntry r d) +
      24*∑ i, surfaceEdgeCoefficient c i * (if d = edgeSample i then 1 else 0) =
      (if d = c then 24 else 0) := by decide

set_option maxHeartbeats 1000000 in
/-- Failure of the fourth jet gives exactly the edge coefficients on
all eighteen monomials of an actual normalized boundary limit. -/
theorem surfaceBoundaryExceptionalForm (P : ℕ → BiPoly 3) (hP : ∀ t, bidegree (P t) 1 2)
    (z : ℕ → Fin 3 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 3 1 2 → ℂ)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 1) (s := 2) e)) atTop (𝓝 (v e))) (v0 : v ≠ 0)
    (hjet : ¬ HasJet (l := 1) (s := 2) v 4) :
    ∃ d : Fin 3 → ℂ, d ≠ 0 ∧ ∀ c,
      v (surfaceBoundaryColumn c) = ∑ i, (surfaceEdgeCoefficient c i : ℂ)*d i := by
  exact boundaryKernelOfCertificate (h := 3) (l := 1) (s := 2) (o := 4)
    surfaceBoundaryColumn surfaceColumnInj surfaceJetRow (by decide)
    surfaceJetEntry (fun _ _ => rfl) surfaceEdgeCoefficient edgeSample surfaceJetRecovery 24
    (by decide) surfaceJetCertificate v (surfaceBoundarySupport P hP z scale v hv) v0 hjet

end
end SquareFreeQuintic
