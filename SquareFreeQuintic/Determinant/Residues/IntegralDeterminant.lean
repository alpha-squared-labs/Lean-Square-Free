/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Residues.ResidueDeterminant
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ResidueRelations

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section

/-- Dehomogenize a section by setting each pivot to one, and permute the
remaining eight variables according to the chosen Jacobian minor. -/
def axisGridSection {R σ : Type*} [CommRing R]
    (vars : σ ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (P : MvPolynomial (Fin 5 ⊕ Fin 5) R) : MvPolynomial σ R :=
  eval₂ C (Sum.elim
    (fun j => Fin.cases 1 (fun i => X (vars.symm (.inl i))) (Equiv.swap 0 a j))
    (fun j => Fin.cases 1 (fun i => X (vars.symm (.inr i))) (Equiv.swap 0 b j))) P

def dehomogenizedGridSection {R : Type*} [CommRing R] {r k : ℕ}
    (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (P : MvPolynomial (Fin 5 ⊕ Fin 5) R) : MvPolynomial (Fin r ⊕ Fin k) R := axisGridSection vars a b P

theorem scaleGridSection {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (P : MvPolynomial (ι ⊕ κ) R) (A B : ℕ)
    (deg : ∀ m ∈ P.support, (∑ i, m (.inl i)) = A ∧ (∑ i, m (.inr i)) = B)
    (x : ι → R) (y : κ → R) (g h : R) :
    eval (Sum.elim (fun i => g*x i) (fun i => h*y i)) P =
      (g^A*h^B) * eval (Sum.elim x y) P := by
  classical
  simp only [eval_eq', mul_sum]
  apply sum_congr rfl
  intro m hm
  simp only [Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    (deg m hm).1,(deg m hm).2]
  ring

/-- Exact row factor for primitive pivots and the original contents, for
sections with coefficients in any target ring of ℤₚ. -/
theorem integralGridSectionRow {R : Type*} [CommRing R] {p r k : ℕ} [Fact p.Prime] (f : ℤ_[p] →+* R)
    (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) (ha : gridResidueVector p u.1 a ≠ 0)
    (hb : gridResidueVector p u.2 b ≠ 0) (s t : ℤ) (P : MvPolynomial (Fin 5 ⊕ Fin 5) R) (A B : ℕ)
    (deg : ∀ m ∈ P.support, (∑ i, m (.inl i)) = A ∧ (∑ i, m (.inr i)) = B) :
    eval (Sum.elim (fun i => ((s*u.1.val i : ℤ) : R)) (fun i => ((t*u.2.val i : ℤ) : R))) P =
      (((s*u.1.val a : ℤ) : R)^A * ((t*u.2.val b : ℤ) : R)^B) *
        eval (f ∘ pairedPadicChart vars a b u) (dehomogenizedGridSection vars a b P) := by
  let w := f ∘ pairedPadicChart vars a b u
  let x (i : Fin 5) : R := f ((u.1.val i : ℤ_[p])*Ring.inverse (u.1.val a : ℤ_[p]))
  let y (i : Fin 5) : R := f ((u.2.val i : ℤ_[p])*Ring.inverse (u.2.val b : ℤ_[p]))
  have iden (v : PrimitiveGridBlock) (o : Fin 5) (ho : gridResidueVector p v o ≠ 0) (s : ℤ) (i : Fin 5) :
      ((s*v.val o : ℤ) : R)*f ((v.val i : ℤ_[p])*Ring.inverse (v.val o : ℤ_[p])) = ((s*v.val i : ℤ) : R) := by
    rw [Int.cast_mul,Int.cast_mul,← map_intCast f (v.val o),mul_assoc,← map_mul,
      mul_left_comm, Ring.mul_inverse_cancel _ (padicPivotUnit v o ho),mul_one,map_intCast]
  have chart : eval w (dehomogenizedGridSection vars a b P) = eval (Sum.elim x y) P := by
    rw [dehomogenizedGridSection,axisGridSection,mv_eval_substitute]
    congr 2
    funext i
    cases i with
    | inl i =>
      obtain ⟨j,rfl⟩ := (Equiv.swap 0 a).surjective i
      cases j using Fin.cases with
      | zero => simp [x, -map_mul, Ring.mul_inverse_cancel _ (padicPivotUnit u.1 a ha)]
      | succ j => simp [w,pairedPadicChart,padicGridRatios,x]
    | inr i =>
      obtain ⟨j,rfl⟩ := (Equiv.swap 0 b).surjective i
      cases j using Fin.cases with
      | zero => simp [y, -map_mul, Ring.mul_inverse_cancel _ (padicPivotUnit u.2 b hb)]
      | succ j => simp [w,pairedPadicChart,padicGridRatios,y]
  change _ = _ * eval w _
  rw [chart,← scaleGridSection P A B deg x y]
  congr 2
  funext i
  cases i <;> exact (iden _ _ (by assumption) _ _).symm

/-- The algebraic-integer coefficient ring is reduced modulo the *rational*
prime power. This also treats the ramified primes without a choice of place. -/
private def padicQuotientMap (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ℤ_[p] →+* R ⧸ Ideal.span {(p : R)^m} := by
  let I : Ideal R := Ideal.span {(p : R)^m}
  have h : ringChar (R ⧸ I) ∣ p^m := ringChar.dvd (by
    change (((p^m : ℕ) : R ⧸ I)) = 0
    rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem,Nat.cast_pow]
    exact Ideal.subset_span (Set.mem_singleton _))
  exact (ZMod.castHom h (R ⧸ I)).comp (PadicInt.toZModPow m)

/-- The pair of original integral representatives obtained from the primitive
points and their two contents. -/
def gridSectionMatrix {R : Type*} [CommRing R] {ℓ : ℕ}
    (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock) (s t : Fin ℓ → ℤ)
    (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) R) : Matrix (Fin ℓ) (Fin ℓ) R :=
  Matrix.of fun i j => eval (Sum.elim (fun z => ((s i * (pts i).1.val z : ℤ) : R))
    (fun z => ((t i * (pts i).2.val z : ℤ) : R))) (P j)

/-- The smoothness data, required only at one representative of the common
residue class. The equations cut out a patch containing the sample. -/
def goodGridResidue {r k ℓ : ℕ} (p : ℕ) [Fact p.Prime] (u : PrimitiveGridBlock × PrimitiveGridBlock)
    (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock) : Prop :=
  ∃ (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (G : Fin k → MvPolynomial (Fin r ⊕ Fin k) ℤ_[p]),
    gridResidueVector p u.1 a ≠ 0 ∧ gridResidueVector p u.2 b ≠ 0 ∧
    (∀ j, eval (pairedPadicChart vars a b u) (G j) = 0) ∧
    PadicInt.toZMod (Matrix.of fun j i => eval (pairedPadicChart vars a b u)
      (pderiv (Sum.inr i) (G j))).det ≠ 0 ∧
    ∀ i j, eval (pairedPadicChart vars a b (pts i)) (G j) = 0

/-- Local divisibility for the original bihomogeneous evaluation matrix, over
any coefficient ring, without choosing a field embedding or a place above p. -/
theorem integralGridDeterminantDvd {R : Type*} [CommRing R] {p r k ℓ : ℕ} [hp : Fact p.Prime]
    (hr : 0 < r) (S : Finset ℕ) (mem : p ∈ S) (u : PrimitiveGridBlock × PrimitiveGridBlock)
    (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock) (same : ∀ i, pairedResidueClass S u (pts i))
    (regular : goodGridResidue (r := r) (k := k) p u pts)
    (s t : Fin ℓ → ℤ) (A B : ℕ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) R)
    (deg : ∀ j, ∀ m ∈ (P j).support, (∑ i, m (.inl i)) = A ∧ (∑ i, m (.inr i)) = B) :
    (p : R)^(monomialWeight r ℓ) ∣ (gridSectionMatrix pts s t P).det := by
  obtain ⟨vars,a,b,G,left,right,root,good,onPatch⟩ := regular
  let m := monomialWeight r ℓ
  let I : Ideal R := Ideal.span {(p : R)^m}
  let φ := Ideal.Quotient.mk I
  let f := padicQuotientMap R p m
  let scale (i : Fin ℓ) : R ⧸ I := ((s i * (pts i).1.val a : ℤ) : R ⧸ I)^A *
    ((t i * (pts i).2.val b : ℤ) : R ⧸ I)^B
  let sec (j : Fin ℓ) := dehomogenizedGridSection vars a b (map φ (P j))
  have h := projectiveClassDeterminant f hr S mem vars a b u pts same left right G root good onPatch sec scale
  have zero : (p : R ⧸ I)^m = 0 := by
    rw [← map_natCast φ,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have entry (i j : Fin ℓ) : φ ((gridSectionMatrix pts s t P) i j) =
      scale i * eval (f ∘ pairedPadicChart vars a b (pts i)) (sec j) := by
    obtain ⟨ha,hb,_⟩ := commonResiduePatch S u (pts i) (same i) p mem a b left right (fun _ _ => 0)
    have row := integralGridSectionRow f vars a b (pts i) ha hb (s i) (t i) (map φ (P j)) A B
      (fun d hd => deg j d (support_map_subset φ (P j) hd))
    rw [← row]
    apply Eq.trans (mv_eval_map_at φ (P j) _).symm
    congr 2
    funext l
    cases l <;> simp
  have mat : φ.mapMatrix (gridSectionMatrix pts s t P) =
      Matrix.of (fun i j => scale i * eval (f ∘ pairedPadicChart vars a b (pts i)) (sec j)) :=
    Matrix.ext entry
  rw [← mat,← φ.map_det,show (p : R ⧸ I)^monomialWeight r ℓ = 0 from zero,zero_dvd_iff] at h
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

/-- Jointly for every good prime, for algebraic-integer
coefficients and unnormalized integral rows. -/
theorem goodPrimeGridNorm {L : Type*} [Field L] [NumberField L] {r k ℓ : ℕ} (hr : 0 < r)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (u : PrimitiveGridBlock × PrimitiveGridBlock)
    (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock) (same : ∀ i, pairedResidueClass S u (pts i))
    (regular : ∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
      goodGridResidue (r := r) (k := k) p u pts)
    (s t : Fin ℓ → ℤ) (A B : ℕ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (NumberField.RingOfIntegers L))
    (deg : ∀ j, ∀ m ∈ (P j).support, (∑ i, m (.inl i)) = A ∧ (∑ i, m (.inr i)) = B)
    (nz : (gridSectionMatrix pts s t P).det ≠ 0) :
    (∏ p ∈ S, p)^(Module.finrank ℚ L * monomialWeight r ℓ) ≤
      (Algebra.norm ℤ (gridSectionMatrix pts s t P).det).natAbs := by
  apply determinantNormLowerBound _ _ _ nz
  rw [Nat.cast_prod, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq different
    have cop := (Nat.coprime_primes (prime p hp) (prime q hq)).mpr different
    have h : IsCoprime (p : NumberField.RingOfIntegers L) (q : NumberField.RingOfIntegers L) := by
      simpa only [map_natCast] using cop.isCoprime.map (Int.castRingHom (NumberField.RingOfIntegers L))
    exact h.pow_left.pow_right
  · intro p hp
    let _ : Fact p.Prime := ⟨prime p hp⟩
    exact integralGridDeterminantDvd hr S hp u pts same (regular p hp) s t A B P deg

end
end SquareFreeQuintic
