/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.IntegralPairedColumns
public import SquareFreeQuintic.Determinant.Grid.IntegralConjugateGrid
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-! The polynomial columns, on the original integral representatives. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Module OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The inverse basis change on pivot-first integer coefficients. -/
def shortBasisMatrix (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) : Matrix (Fin 5) (Fin 5) ℤ :=
  b.toMatrix (Pi.basisFun ℤ (Fin 5))

theorem shortBasisMatrixValue (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) (x : Fin 5 → ℤ) :
    (shortBasisMatrix b).mulVec x = fun i => b.repr x i := by
  have eqn : ⇑((Pi.basisFun ℤ (Fin 5)).repr x) = x := funext (fun i => by simp)
  simpa only [shortBasisMatrix,eqn] using (Pi.basisFun ℤ (Fin 5)).toMatrix_mulVec_repr b x

/-- In each column the boundary uses conjugate coordinates, while the residual
monomial uses the two short integral bases. All are polynomials on the original blocks. -/
def shortFilteredPolynomial {R : Type*} [CommRing R] {A B : ℕ}
    (U V L J : Matrix (Fin 5) (Fin 5) R)
    (e : FilteredSectionIndex 5 A B) : MvPolynomial (Fin 5 ⊕ Fin 5) R :=
  let form := fun (side : Fin 5 → Fin 5 ⊕ Fin 5) (M : Matrix (Fin 5) (Fin 5) R) (i : Fin 5) =>
    ∑ t, C (M i t)*X (side t)
  let a := form .inl U
  let b := form .inr V
  filteredSectionValue (form .inl L) (form .inr J)
    (a 1^2*b 1-a 0^2*b 0) e

/-- The column pulled back to the two original integral blocks. -/
abbrev shortLatticeColumn {R : Type*} [CommRing R] {A B : ℕ}
    (U V : Matrix (Fin 5) (Fin 5) R) (L J : Matrix (Fin 5) (Fin 5) ℤ)
    (e : FilteredSectionIndex 5 A B) :=
  shortFilteredPolynomial U V (L.map (Int.castRingHom R)) (J.map (Int.castRingHom R)) e

theorem shortFilteredPolynomialDegree {R : Type*} [CommRing R] {A B : ℕ}
    (U V L J : Matrix (Fin 5) (Fin 5) R)
    (e : FilteredSectionIndex 5 A B) (he : e ∈ filteredSectionMenu 5 A B) :
    ∀ m ∈ (shortFilteredPolynomial U V L J e).support, (∑ i,m (.inl i))=A ∧ (∑ i,m (.inr i))=B := by
  let form := fun (side : Fin 5 → Fin 5 ⊕ Fin 5) (M : Matrix (Fin 5) (Fin 5) R) (i : Fin 5) =>
    ∑ t, C (M i t)*X (side t)
  have left (M i) : IsWeightedHomogeneous coneBlockWeight (form .inl M i) (1,0) :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ => (isWeightedHomogeneous_X R coneBlockWeight (.inl t)).C_mul _
  have right (M i) : IsWeightedHomogeneous coneBlockWeight (form .inr M i) (0,1) :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ => (isWeightedHomogeneous_X R coneBlockWeight (.inr t)).C_mul _
  have prod (i) : IsWeightedHomogeneous coneBlockWeight (form .inl U i^2*form .inr V i) (2,1) :=
    ((left U i).pow 2).mul (right V i)
  have weight := (((prod 1).sub (prod 0)).pow e.1.val).mul (IsWeightedHomogeneous.prod univ _ _ fun i _ =>
    ((left L i).pow (e.2.1 i).val).mul ((right J i).pow (e.2.2 i).val))
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  apply (gridBidegreeIffWeight _).mpr
  change IsWeightedHomogeneous _ (filteredSectionValue (form .inl L) (form .inr J) _ e) _
  dsimp only [filteredSectionValue]
  convert weight using 1
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,← Nat.cast_sum] <;> omega

theorem shortFilteredPolynomialEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {A B : ℕ}
    (U V L J : Matrix (Fin 5) (Fin 5) R) (e : FilteredSectionIndex 5 A B) (x y : Fin 5 → S) :
    eval₂ φ (Sum.elim x y) (shortFilteredPolynomial U V L J e) =
      let a := (φ.mapMatrix U).mulVec x
      let b := (φ.mapMatrix V).mulVec y
      filteredSectionValue ((φ.mapMatrix L).mulVec x) ((φ.mapMatrix J).mulVec y) (a 1^2*b 1-a 0^2*b 0) e := by
  change eval₂Hom φ _ _ = _
  simp [shortFilteredPolynomial,filteredSectionValue,mulVec,dotProduct,RingHom.mapMatrix_apply]

theorem shortLatticeColumnEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {A B : ℕ}
    (U V : Matrix (Fin 5) (Fin 5) R) (L J : Matrix (Fin 5) (Fin 5) ℤ)
    (e : FilteredSectionIndex 5 A B) (x y : Fin 5 → ℤ) :
    eval₂ φ (Sum.elim (fun i => (x i:S)) (fun i => (y i:S))) (shortLatticeColumn U V L J e) =
      let a := (φ.mapMatrix U).mulVec (fun i => (x i:S))
      let b := (φ.mapMatrix V).mulVec (fun i => (y i:S))
      filteredSectionValue (fun i => (L.mulVec x i:S)) (fun i => (J.mulVec y i:S)) (a 1^2*b 1-a 0^2*b 0) e := by
  rw [shortLatticeColumn,shortFilteredPolynomialEval]
  dsimp only
  congr 1 <;> funext i <;> simp [mulVec,dotProduct,RingHom.mapMatrix_apply]

/-- Evaluating on the two integer blocks commutes with any coefficient homomorphism. -/
theorem mapIntegralBlockEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : Fin 5 → ℤ) (P : MvPolynomial (Fin 5 ⊕ Fin 5) R) :
    φ (eval (Sum.elim (fun i => (x i:R)) (fun i => (y i:R))) P) =
      eval₂ φ (Sum.elim (fun i => (x i:S)) (fun i => (y i:S))) P := by
  rw [eval,map_eval₂Hom,RingHom.comp_id]
  apply congrArg (fun z => eval₂Hom φ z P)
  funext i
  cases i <;> simp

/-- The raw boundary value on a balanced row is constant across the entire
sample. This accounts for the fixed multiplier μ in integral coordinates. -/
theorem shortLatticeIntegralValue {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (l b : Fin 5) (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ)) {A B : ℕ}
    (e : FilteredSectionIndex 5 A B) (σ : gridCoefficientField K →+* ℂ)
    (n μ : ℕ) (α β : 𝓞 K) (inc : α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ)) :
    let x := fun i => T.coord α (Equiv.swap 0 l i)
    let y := fun i => T.coord β (Equiv.swap 0 b i)
    let φ := σ.comp (algebraMap (𝓞 (gridCoefficientField K)) (gridCoefficientField K))
    let P := shortLatticeColumn (integralConjugateMatrix T l) (integralConjugateMatrix T b)
      (shortBasisMatrix left) (shortBasisMatrix right) e
    eval₂ φ (Sum.elim (fun i => (x i:ℂ)) (fun i => (y i:ℂ))) P =
      filteredSectionValue (fun i => (left.repr x i:ℂ)) (fun i => (right.repr y i:ℂ))
        (μ*(σ (gridFieldEmbeddings T 0 (θ:K))-σ (gridFieldEmbeddings T 1 (θ:K)))) e := by
  intro x y φ P
  have row (i : Fin 5) := congrArg (fun z : 𝓞 K => σ (gridFieldEmbeddings T i (z:K))) inc
  simp only [map_mul,map_pow,map_sub,map_natCast] at row
  rw [shortLatticeColumnEval,shortBasisMatrixValue,shortBasisMatrixValue]
  dsimp only
  rw [integralConjugateMatrixValue T σ l α,integralConjugateMatrixValue T σ b β]
  congr 1
  rw [row 1,row 0]
  ring

end
end SquareFreeQuintic
