/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.BranchFilteredSections
public import SquareFreeQuintic.Determinant.Residues.IntegralDeterminant

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section

/-- The numerator of an adapted column, including its full-coordinate
multiplier. Omitting the constant root-difference denominator keeps all
coefficients integral over the chosen coefficient ring. -/
def fieldColumnNumerator {R : Type*} [CommRing R] {h A B n : ℕ} (a b : Fin 5 → R)
    (I : Fin h ↪ Fin 5) (o j : Fin h) (e : FilteredSectionIndex h A B) (u v : Fin n → Fin 5) : R :=
  ((∏ t, a (u t))*(∏ t, b (v t))) * ((a (I j))^2*b (I j)-(a (I o))^2*b (I o))^e.1.val *
    ((∏ i, a (I i)^(e.2.1 i).val)*(∏ i, b (I i)^(e.2.2 i).val))

/-- Pull a lifted column back to the original two integral coordinate blocks.
The two matrices give the conjugate linear forms in those coordinates. -/
def integralFieldColumn {R : Type*} [CommRing R] {h A B n : ℕ} (U V : Matrix (Fin 5) (Fin 5) R)
    (I : Fin h ↪ Fin 5) (o j : Fin h) (e : FilteredSectionIndex h A B) (u v : Fin n → Fin 5) :
    MvPolynomial (Fin 5 ⊕ Fin 5) R :=
  fieldColumnNumerator (fun i => ∑ t, C (U i t)*X (.inl t)) (fun i => ∑ t, C (V i t)*X (.inr t)) I o j e u v

theorem integralFieldColumnDegree {R : Type*} [CommRing R] {h A B n : ℕ} (U V : Matrix (Fin 5) (Fin 5) R)
    (I : Fin h ↪ Fin 5) (o j : Fin h) (e : FilteredSectionIndex h A B) (he : e ∈ filteredSectionMenu h A B)
    (u v : Fin n → Fin 5) : ∀ m ∈ (integralFieldColumn U V I o j e u v).support,
      (∑ i, m (.inl i)) = A+n ∧ (∑ i, m (.inr i)) = B+n := by
  let a (i : Fin 5) : MvPolynomial (Fin 5 ⊕ Fin 5) R := ∑ t, C (U i t)*X (.inl t)
  let b (i : Fin 5) : MvPolynomial (Fin 5 ⊕ Fin 5) R := ∑ t, C (V i t)*X (.inr t)
  have left i : IsWeightedHomogeneous coneBlockWeight (a i) (1,0) := IsWeightedHomogeneous.sum _ _ _ fun t _ =>
    (isWeightedHomogeneous_X R coneBlockWeight (.inl t)).C_mul _
  have right i : IsWeightedHomogeneous coneBlockWeight (b i) (0,1) := IsWeightedHomogeneous.sum _ _ _ fun t _ =>
    (isWeightedHomogeneous_X R coneBlockWeight (.inr t)).C_mul _
  have prod i : IsWeightedHomogeneous coneBlockWeight (a i^2*b i) (2,1) := ((left i).pow 2).mul (right i)
  have first := (IsWeightedHomogeneous.prod univ _ _ fun t _ => left (u t)).mul
    (IsWeightedHomogeneous.prod univ _ _ fun t _ => right (v t))
  have residual := (IsWeightedHomogeneous.prod univ _ _ fun i _ => (left (I i)).pow (e.2.1 i).val).mul
    (IsWeightedHomogeneous.prod univ _ _ fun i _ => (right (I i)).pow (e.2.2 i).val)
  have weight := (first.mul (((prod (I j)).sub (prod (I o))).pow e.1.val)).mul residual
  have ⟨hl,hs⟩ := (mem_filter.mp he).2
  apply (gridBidegreeIffWeight _).mpr
  change IsWeightedHomogeneous _ (fieldColumnNumerator a b I o j e u v) _
  dsimp only [fieldColumnNumerator]
  convert weight using 1
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,← Nat.cast_sum] <;> omega

/-- Evaluation in any coefficient embedding commutes with the full
integral pullback, before applying any of the projective row scalings. -/
theorem integralFieldColumnEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {h A B n : ℕ} (U V : Matrix (Fin 5) (Fin 5) R) (I : Fin h ↪ Fin 5) (o j : Fin h)
    (e : FilteredSectionIndex h A B) (u v : Fin n → Fin 5) (x y : Fin 5 → S) :
    eval₂ φ (Sum.elim x y) (integralFieldColumn U V I o j e u v) =
      fieldColumnNumerator ((φ.mapMatrix U).mulVec x) ((φ.mapMatrix V).mulVec y) I o j e u v := by
  change eval₂Hom φ (Sum.elim x y) _ = _
  simp [integralFieldColumn,fieldColumnNumerator,Matrix.mulVec,dotProduct]

/-- The restored root difference is a nonzero column factor, and only
its filtration-order power occurs. This equality holds at every point. -/
theorem fieldColumnNumeratorValue {K : Type*} [Field K] [Algebra ℂ K] {h A B n : ℕ}
    (a b : Fin 5 → K) (θ : Fin h → ℂ) (I : Fin h ↪ Fin 5) (o j : Fin h) (distinct : θ o ≠ θ j)
    (e : FilteredSectionIndex h A B) (u v : Fin n → Fin 5) :
    fieldColumnNumerator a b I o j e u v =
      (algebraMap ℂ K (θ o-θ j))^e.1.val*((∏ t, a (u t))*(∏ t, b (v t)))*
        aeval (Sum.elim (a ∘ I) (b ∘ I)) ((pairedBoundarySection θ o j)^e.1.val*filteredSectionMonomial e) := by
  have cn := (map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr (sub_ne_zero.mpr distinct)
  simp only [fieldColumnNumerator,map_mul,map_pow,pairedBoundarySection,aeval_C,map_inv₀,productCoordinate,
    map_sub,aeval_X,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,filteredSectionMonomial,
    aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type,Finsupp.equivFunOnFinite_symm_apply_apply,mul_pow]
  rw [map_sub] at cn
  simp only [inv_pow]
  field_simp [cn]

/-- At each complex embedding the very same integral polynomial evaluates
to the lifted chart column times its two raw pivot powers and its
root-difference factor. Either projective chart pivot may vary. -/
theorem integralFieldColumnInChart {R : Type*} [CommRing R] (φ : R →+* ℂ) {h A B n : ℕ}
    (U V : Matrix (Fin 5) (Fin 5) R) (I : Fin h ↪ Fin 5) (θ : Fin h → ℂ) (o j : Fin h)
    (distinct : θ o ≠ θ j) (e : FilteredSectionIndex h A B) (he : e ∈ filteredSectionMenu h A B)
    (u v : Fin n → Fin 5) (x y : Fin 5 → ℂ) (left right : Fin 5) :
    let a := (φ.mapMatrix U).mulVec x
    let b := (φ.mapMatrix V).mulVec y
    let α := a left
    let β := b right
    let a' := fun i => a i/α
    let b' := fun i => b i/β
    α ≠ 0 → β ≠ 0 →
    eval₂ φ (Sum.elim x y) (integralFieldColumn U V I o j e u v) =
      (α^(A+n)*β^(B+n)) * ((θ o-θ j)^e.1.val*((∏ i, a' (u i))*(∏ i, b' (v i)))*
        eval (Sum.elim (a' ∘ I) (b' ∘ I)) ((pairedBoundarySection θ o j)^e.1.val*filteredSectionMonomial e)) := by
  intro a b α β a' b' an bn
  rw [integralFieldColumnEval]
  let idM := (1 : Matrix (Fin 5) (Fin 5) ℂ)
  let Q := integralFieldColumn idM idM I o j e u v
  have ev (x' y' : Fin 5 → ℂ) : eval (Sum.elim x' y') Q = fieldColumnNumerator x' y' I o j e u v := by
    have val := integralFieldColumnEval (RingHom.id ℂ) idM idM I o j e u v x' y'
    simpa [Q,idM,RingHom.mapMatrix_apply] using val
  have scaled := scaleGridSection Q (A+n) (B+n) (integralFieldColumnDegree idM idM I o j e he u v)
    a' b' α β
  have la : (fun i => α*a' i) = a := funext fun i => mul_div_cancel₀ _ an
  have rb : (fun i => β*b' i) = b := funext fun i => mul_div_cancel₀ _ bn
  rw [la,rb,ev,ev] at scaled
  change fieldColumnNumerator a b I o j e u v = _
  rw [scaled]
  congr 1
  simpa only [Algebra.algebraMap_self_apply,aeval_eq_eval] using
    fieldColumnNumeratorValue a' b' θ I o j distinct e u v

/-- Exact determinant comparison at a complex embedding of the coefficient
ring. All columns use the same raw pivot powers in a row, and clearing
the root differences contributes one constant per column. -/
theorem integralFieldDeterminantInChart {R : Type*} [CommRing R] (φ : R →+* ℂ) {h A B n ℓ : ℕ}
    (U V : Matrix (Fin 5) (Fin 5) R) (I : Fin h ↪ Fin 5) (θ : Fin h → ℂ) (o j : Fin h)
    (distinct : θ o ≠ θ j) (e : Fin ℓ → FilteredSectionIndex h A B) (he : ∀ t, e t ∈ filteredSectionMenu h A B)
    (u v : Fin ℓ → Fin n → Fin 5) (x y : Fin ℓ → Fin 5 → R) (left right : Fin ℓ → Fin 5) :
    let a := fun i => (φ.mapMatrix U).mulVec (φ ∘ x i)
    let b := fun i => (φ.mapMatrix V).mulVec (φ ∘ y i)
    let α := fun i => a i (left i)
    let β := fun i => b i (right i)
    let a' := fun i t => a i t/α i
    let b' := fun i t => b i t/β i
    let P := fun t => integralFieldColumn U V I o j (e t) (u t) (v t)
    let M := Matrix.of fun i t => eval (Sum.elim (x i) (y i)) (P t)
    let N := Matrix.of fun i t => ((∏ j, a' i (u t j))*(∏ j, b' i (v t j)))*
      eval (Sum.elim (a' i ∘ I) (b' i ∘ I)) ((pairedBoundarySection θ o j)^(e t).1.val*filteredSectionMonomial (e t))
    (∀ i, α i ≠ 0) → (∀ i, β i ≠ 0) →
    φ M.det = (∏ i, α i^(A+n)*β i^(B+n))*(θ o-θ j)^(∑ t, (e t).1.val)*N.det := by
  intro a b α β a' b' P M N an bn
  let row := fun i => α i^(A+n)*β i^(B+n)
  let col := fun t => (θ o-θ j)^(e t).1.val
  let scaled := Matrix.of fun i t => col t*N i t
  have matrix : φ.mapMatrix M = Matrix.of fun i t => row i*scaled i t := by
    ext i t
    have h := integralFieldColumnInChart φ U V I θ o j distinct (e t) (he t) (u t) (v t)
      (φ ∘ x i) (φ ∘ y i) (left i) (right i) (an i) (bn i)
    change φ (eval (Sum.elim (x i) (y i)) (P t)) = _
    have composed : φ ∘ Sum.elim (x i) (y i) = Sum.elim (φ ∘ x i) (φ ∘ y i) := by
      funext i; cases i <;> rfl
    rw [map_eval,composed,← eval₂_eq_eval_map]
    simpa only [row,col,scaled,N,Matrix.of_apply,mul_assoc] using h
  rw [RingHom.map_det,matrix,Matrix.det_mul_column,show scaled.det = (∏ t, col t)*N.det from Matrix.det_mul_row col N]
  simp only [col,← Finset.prod_pow_eq_pow_sum, row, mul_assoc]

/-- A single rational integer clears both fixed conjugate-coordinate
matrices, before choosing any branch, degree or list of columns. -/
theorem clearGridMatrices {L : Type*} [Field L] [NumberField L] (U V : Matrix (Fin 5) (Fin 5) L) :
    ∃ δ : ℤ, δ ≠ 0 ∧ ∃ U' V' : Matrix (Fin 5) (Fin 5) (NumberField.RingOfIntegers L),
      (∀ i j, (U' i j : L) = δ*U i j) ∧ (∀ i j, (V' i j : L) = δ*V i j) := by
  classical
  let entries (M : Matrix (Fin 5) (Fin 5) L) := univ.image (fun p : Fin 5 × Fin 5 => M p.1 p.2)
  obtain ⟨δ,nz,int⟩ := exists_integral_multiples ℤ ℚ (entries U ∪ entries V)
  have mem (M : Matrix (Fin 5) (Fin 5) L) (i j) : M i j ∈ entries M := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  exact ⟨δ,nz,(fun i j => ⟨δ*U i j,by simpa [mem_integralClosure_iff,zsmul_eq_mul] using int _ (mem_union_left _ (mem U i j))⟩),
    (fun i j => ⟨δ*V i j,by simpa [mem_integralClosure_iff,zsmul_eq_mul] using int _ (mem_union_right _ (mem V i j))⟩),
    fun _ _ => rfl,fun _ _ => rfl⟩

/-- For the lifted filtered columns themselves, evaluated on
the two original integral representatives. The free
coordinates and regularity tests are on the original branch. -/
theorem integralFieldColumnNorm {L : Type*} [Field L] [NumberField L] {r d ℓ h A B n : ℕ} (hr : 0 < r)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (base : PrimitiveGridBlock × PrimitiveGridBlock)
    (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock) (same : ∀ i, pairedResidueClass S base (pts i))
    (regular : ∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
      goodGridResidue (r := r) (k := d) p base pts)
    (s t : Fin ℓ → ℤ) (U V : Matrix (Fin 5) (Fin 5) (NumberField.RingOfIntegers L)) (I : Fin h ↪ Fin 5)
    (o j : Fin h) (e : Fin ℓ → FilteredSectionIndex h A B) (inMenu : ∀ i, e i ∈ filteredSectionMenu h A B)
    (u v : Fin ℓ → Fin n → Fin 5) :
    let P := fun i => integralFieldColumn U V I o j (e i) (u i) (v i)
    (gridSectionMatrix pts s t P).det ≠ 0 →
      (∏ p ∈ S, p)^(Module.finrank ℚ L*monomialWeight r ℓ) ≤
        (Algebra.norm ℤ (gridSectionMatrix pts s t P).det).natAbs := by
  intro P nz
  exact goodPrimeGridNorm hr S prime base pts same regular s t (A+n) (B+n) P
    (fun i => integralFieldColumnDegree U V I o j _ (inMenu i) _ _) nz

end
end SquareFreeQuintic
