/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.ProjectiveResidues
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.GenericCuts

@[expose] public section
namespace SquareFreeQuintic
open Matrix Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

/-- The eight rational coordinates on a fixed pair of axes, numbered by the
chosen affine chart. -/
def gridAffineRatios {F : Type*} [Field F] (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) (j : Fin 8) : F :=
  Sum.elim (fun i => (u.1.val (Equiv.swap 0 a i.succ) : F) / (u.1.val a : F))
    (fun i => (u.2.val (Equiv.swap 0 b i.succ) : F) / (u.2.val b : F)) (vars j)

private def clearedMonomial {σ : Type*} (t : ℤ) (y : σ → ℤ) (D : ℕ) (m : σ →₀ ℕ) : ℤ :=
  t^(D-monomialOrder m) * m.prod (fun j e => y j ^ e)

private theorem clearedMonomial_cast {σ F : Type*} [CommRing F] (z : σ → F) (t : ℤ) (y : σ → ℤ)
    (clear : ∀ j, (t : F)*z j = (y j : F)) {D : ℕ} (m : σ →₀ ℕ) (md : monomialOrder m ≤ D) :
    (clearedMonomial t y D m : F) = (t : F)^D * m.prod (fun j e => z j^e) := by
  simp only [clearedMonomial, Int.cast_mul,Int.cast_pow,Finsupp.prod,Int.cast_prod,← clear,mul_pow,
    prod_mul_distrib,prod_pow_eq_pow_sum,← mul_assoc,← pow_add]
  rw [show (∑ j ∈ m.support, m j) = monomialOrder m from rfl,Nat.sub_add_cancel md]

private theorem clearedMonomial_bound {σ : Type*} (t : ℤ) (y : σ → ℤ) (H : ℝ) (hH : 1 ≤ H)
    (ht : |(t : ℝ)| ≤ H) (hy : ∀ j, |(y j : ℝ)| ≤ H) {D : ℕ} (m : σ →₀ ℕ) (md : monomialOrder m ≤ D) :
    |(clearedMonomial t y D m : ℝ)| ≤ H^D := by
  rw [clearedMonomial,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
  calc
    _ ≤ H^(D-monomialOrder m) * H^(monomialOrder m) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) (monomial_eval_abs_le y m H hH hy _ le_rfl)
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel md]

private theorem cleared_kernel {σ ι F : Type*} [Fintype σ] [Fintype ι] [Field F] [CharZero F]
    (z : ι → σ → F) (t : ι → ℤ) (y : ι → σ → ℤ) (nz : ∀ i, t i ≠ 0)
    (clear : ∀ i j, (t i : F)*z i j = (y i j : F))
    (H : ℝ) (hH : 1 ≤ H) (ht : ∀ i, |(t i : ℝ)| ≤ H) (hy : ∀ i j, |(y i j : ℝ)| ≤ H) (D : ℕ) :
    ∃ G : monomialsUpTo σ D → MvPolynomial σ ℤ, (∀ j, (G j).totalDegree ≤ D) ∧
      (∀ j m, |(((G j).coeff m : ℤ) : ℝ)| ≤ integralKernelHeight ((D+Fintype.card σ).choose (Fintype.card σ)) (H^D)) ∧
      (∀ j i, eval (z i) (MvPolynomial.map (Int.castRingHom F) (G j)) = 0) ∧
      ∀ f : MvPolynomial σ F, f.totalDegree ≤ D → (∀ i, eval (z i) f = 0) →
        f ∈ Submodule.span F (Set.range (fun j => MvPolynomial.map (Int.castRingHom F) (G j))) := by
  let S := monomialsUpTo σ D
  let A : Matrix ι S ℤ := Matrix.of fun i m => clearedMonomial (t i) (y i) D m.val
  have bound (i : ι) (m : S) : |(A i m : ℝ)| ≤ H^D :=
    clearedMonomial_bound _ _ H hH (ht i) (hy i) _ (mem_monomialsUpTo.mp m.property)
  obtain ⟨C,ker,hC,span⟩ := exists_bounded_integral_kernel_spanning (F := F) A (H^D) (one_le_pow₀ hH) bound
  let G (j : S) := polynomialFromCoefficients S (fun m => C m j)
  let poly := polynomialFromCoefficients (R := F) S
  have gmap (j : S) : poly (fun i => (C i j : F)) = MvPolynomial.map (Int.castRingHom F) (G j) :=
    (polynomialFromCoefficients_map (Int.castRingHom F) S _).symm
  have row (i : ι) (m : S) : (A i m : F) = (t i : F)^D * m.val.prod (fun j e => z i j ^ e) :=
    clearedMonomial_cast _ _ _ (clear i) _ (mem_monomialsUpTo.mp m.property)
  have evaluate (i : ι) (x : S → F) :
      ((A.map (Int.castRingHom F)) *ᵥ x) i = (t i : F)^D * eval (z i) (poly x) := by
    simp only [poly,eval_polynomialFromCoefficients,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro m _
    change (A i m : F)*x m = _
    rw [row,mul_assoc]
  refine ⟨G,fun j => polynomialFromCoefficients_totalDegree S _ D (fun m hm => mem_monomialsUpTo.mp hm),?_,?_,?_⟩
  · intro j m
    by_cases hm : m ∈ S
    · change |(((polynomialFromCoefficients S _).coeff m : ℤ) : ℝ)| ≤ _
      rw [polynomialFromCoefficients_coeff S _ ⟨m,hm⟩]
      simpa [S,card_monomialsUpTo] using hC ⟨m,hm⟩ j
    · rw [show (G j).coeff m = 0 from polynomialFromCoefficients_coeff_of_not_mem S _ m hm]
      simp only [Int.cast_zero,abs_zero]
      unfold integralKernelHeight; positivity
  · intro j i
    rw [← gmap]
    have zero : ∑ m, (A i m : F)*(C m j : F) = 0 := by
      exact_mod_cast (show ∑ m, A i m*C m j = 0 from congrArg (fun E => E i j) ker)
    exact (mul_eq_zero.mp ((evaluate i _).symm.trans zero)).resolve_left
      (pow_ne_zero _ (by exact_mod_cast nz i))
  · intro f hf van
    have supp : f.support ⊆ S := fun m hm => mem_monomialsUpTo.mpr ((le_totalDegree hm).trans hf)
    let x (m : S) := f.coeff m.val
    have repr : poly x = f := polynomialFromCoefficients_coefficients _ _ supp
    have hx : (A.map (Int.castRingHom F)) *ᵥ x = 0 := funext fun i => by rw [evaluate,repr,van,mul_zero]; rfl
    have result := Submodule.apply_mem_span_image_of_mem_span poly (span x hx)
    rw [repr,← Set.range_comp] at result
    simpa only [Function.comp_def,gmap] using result

private def axisDenominator (a b : Fin 5) (u : PrimitiveGridBlock × PrimitiveGridBlock) :=
  u.1.val a * u.2.val b

private def axisNumerators (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) (j : Fin 8) : ℤ :=
  Sum.elim (fun l => u.1.val (Equiv.swap 0 a l.succ)*u.2.val b)
    (fun l => u.2.val (Equiv.swap 0 b l.succ)*u.1.val a) (vars j)

private theorem clearAxisRatios {F : Type*} [Field F] (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) (ha : (u.1.val a : F) ≠ 0) (hb : (u.2.val b : F) ≠ 0)
    (j : Fin 8) : (axisDenominator a b u : F)*gridAffineRatios vars a b u j = (axisNumerators vars a b u j : F) := by
  cases h : vars j <;> simp [axisDenominator,axisNumerators,gridAffineRatios,h] <;> field_simp

private theorem axisHeight (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (u : PrimitiveGridBlock × PrimitiveGridBlock)
    (H : ℝ) (hH : 1 ≤ H) (coord : ∀ j, |(u.1.val j : ℝ)| ≤ H ∧ |(u.2.val j : ℝ)| ≤ H) :
    |(axisDenominator a b u : ℝ)| ≤ H^2 ∧ ∀ j, |(axisNumerators vars a b u j : ℝ)| ≤ H^2 := by
  constructor
  · simpa only [axisDenominator,Int.cast_mul,abs_mul,pow_two] using
      mul_le_mul (coord a).1 (coord b).2 (abs_nonneg _) (zero_le_one.trans hH)
  · intro j
    cases h : vars j <;> simp only [axisNumerators,h,Sum.elim_inl,Sum.elim_inr,Int.cast_mul,abs_mul,pow_two]
    · exact mul_le_mul (coord _).1 (coord b).2 (abs_nonneg _) (zero_le_one.trans hH)
    · exact mul_le_mul (coord _).2 (coord a).1 (abs_nonneg _) (zero_le_one.trans hH)

/-- Degree-e equations vanishing on the whole finite set have a spanning
family with integral coefficients of uniformly bounded height. Clearing the
two axis denominators changes H to H²; the number of points is unrestricted. -/
theorem boundedGridPatchEquations {ι F : Type*} [Fintype ι] [Field F] [CharZero F]
    (pts : ι → PrimitiveGridBlock × PrimitiveGridBlock) (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (axes : ∀ i, (pts i).1.val a ≠ 0 ∧ (pts i).2.val b ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (coord : ∀ i j, |((pts i).1.val j : ℝ)| ≤ H ∧ |((pts i).2.val j : ℝ)| ≤ H) (e : ℕ) :
    ∃ G : monomialsUpTo (Fin 8) e → MvPolynomial (Fin 8) ℤ, (∀ j, (G j).totalDegree ≤ e) ∧
      (∀ j m, |(((G j).coeff m : ℤ) : ℝ)| ≤ integralKernelHeight ((e+8).choose 8) ((H^2)^e)) ∧
      (∀ j i, eval (gridAffineRatios vars a b (pts i)) (MvPolynomial.map (Int.castRingHom F) (G j)) = 0) ∧
      ∀ f : MvPolynomial (Fin 8) F, f.totalDegree ≤ e →
        (∀ i, eval (gridAffineRatios vars a b (pts i)) f = 0) →
        f ∈ Submodule.span F (Set.range (fun j => MvPolynomial.map (Int.castRingHom F) (G j))) := by
  let t (i : ι) := axisDenominator a b (pts i)
  let y (i : ι) := axisNumerators vars a b (pts i)
  have clear (i : ι) := clearAxisRatios (F := F) vars a b (pts i)
    (by exact_mod_cast (axes i).1) (by exact_mod_cast (axes i).2)
  have bounds (i : ι) := axisHeight vars a b (pts i) H hH (coord i)
  simpa only [Fintype.card_fin] using cleared_kernel
    (fun i => gridAffineRatios (F := F) vars a b (pts i)) t y
    (fun i => mul_ne_zero (axes i).1 (axes i).2) clear (H^2) (one_le_pow₀ hH) (fun i => (bounds i).1) (fun i => (bounds i).2) e

/-- On an integral component in the eight-dimensional affine chart, either
one bounded equation cuts it properly while retaining all sample points, or
bounded integral equations of the component have a generically nonzero minor. -/
theorem gridPatchCutOrMinor {ι F : Type*} [Fintype ι] [Field F] [CharZero F]
    (pts : ι → PrimitiveGridBlock × PrimitiveGridBlock) (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (axes : ∀ i, (pts i).1.val a ≠ 0 ∧ (pts i).2.val b ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (coord : ∀ i j, |((pts i).1.val j : ℝ)| ≤ H ∧ |((pts i).2.val j : ℝ)| ≤ H)
    (h e : ℕ) (I : Ideal (MvPolynomial (Fin 8) F)) [I.IsPrime] (P : Polynomial ℚ)
    (degree : P.natDegree ≤ h) (hilbert : ∀ᶠ t : ℕ in Filter.atTop,
      (Module.finrank F ((totalSpace t).map (Ideal.Quotient.mkₐ F I).toLinearMap) : ℚ) = P.eval (t : ℚ))
    (leading : (h.factorial : ℚ)*P.coeff h ≤ e) (free : Fin h → Fin 8)
    (indep : AlgebraicIndependent F (fun l => Ideal.Quotient.mk I (X (free l))))
    (onI : ∀ f ∈ I, ∀ i, eval (gridAffineRatios vars a b (pts i)) f = 0) :
    let bounded := fun g : MvPolynomial (Fin 8) ℤ => g.totalDegree ≤ e ∧
      ∀ m, |(g.coeff m : ℝ)| ≤ integralKernelHeight ((e+8).choose 8) ((H^2)^e)
    (∃ g, bounded g ∧ MvPolynomial.map (Int.castRingHom F) g ∉ I ∧
      ∀ i, eval (gridAffineRatios vars a b (pts i)) (MvPolynomial.map (Int.castRingHom F) g) = 0) ∨
    (∃ J : Set (Fin 8), Nat.card J = h ∧ ∃ g : ↥(Jᶜ) → MvPolynomial (Fin 8) ℤ,
      (∀ i, bounded (g i) ∧ MvPolynomial.map (Int.castRingHom F) (g i) ∈ I) ∧
      Matrix.det (fun i j : ↥(Jᶜ) => pderiv j.val (MvPolynomial.map (Int.castRingHom F) (g i))) ∉ I) := by
  intro bounded
  obtain ⟨G,deg,height,van,span⟩ := boundedGridPatchEquations (F := F) pts vars a b axes H hH coord e
  by_cases inside : ∀ l, MvPolynomial.map (Int.castRingHom F) (G l) ∈ I
  · obtain ⟨J,hJ,f,df,mem,minor⟩ := bounded_generic_jacobian I P degree hilbert leading free indep
    have nz : Matrix.det (fun i j : ↥(Jᶜ) => aeval (genericPoint I) (pderiv j.val (f i))) ≠ 0 := by
      rw [← aeval_jacobian_det]
      exact mt (aeval_genericPoint_eq_zero_iff I _).mp minor
    obtain ⟨idx,_,unit⟩ := exists_nonsingular_jacobian_of_span (genericPoint I) (fun j : ↥(Jᶜ) => j.val)
      (fun l => MvPolynomial.map (Int.castRingHom F) (G l)) f
      (fun i => span (f i) (df i) (onI _ (mem i))) nz
    refine Or.inr ⟨J,hJ,fun i => G (idx i),fun i => ⟨⟨deg _,height _⟩,inside _⟩,?_⟩
    intro hm
    apply unit
    rw [← aeval_jacobian_det]
    exact (aeval_genericPoint_eq_zero_iff I _).mpr hm
  · obtain ⟨l,out⟩ := not_forall.mp inside
    exact Or.inl ⟨G l,⟨deg l,height l⟩,out,van l⟩

private def clearedValue (t : ℤ) (y : Fin 8 → ℤ) (e : ℕ) (f : MvPolynomial (Fin 8) ℤ) : ℤ :=
  ∑ m ∈ f.support, f.coeff m * clearedMonomial t y e m

private theorem clearedValue_cast {F : Type*} [CommRing F] (z : Fin 8 → F) (t : ℤ) (y : Fin 8 → ℤ)
    (clear : ∀ j, (t : F)*z j = (y j : F)) (e : ℕ) (f : MvPolynomial (Fin 8) ℤ) (deg : f.totalDegree ≤ e) :
    (clearedValue t y e f : F) = (t : F)^e * eval z (MvPolynomial.map (Int.castRingHom F) f) := by
  simp only [clearedValue,Int.cast_sum,Int.cast_mul,eval_map,eval₂_eq,mul_sum,Int.coe_castRingHom]
  apply sum_congr rfl
  intro m hm
  rw [clearedMonomial_cast z t y clear m ((le_totalDegree hm).trans deg)]
  change _ = (t : F)^e * ((f.coeff m : F) * m.prod _)
  ring

private theorem clearedValue_bound (t : ℤ) (y : Fin 8 → ℤ) (H : ℝ) (hH : 1 ≤ H)
    (ht : |(t : ℝ)| ≤ H) (hy : ∀ j, |(y j : ℝ)| ≤ H) (e : ℕ) (f : MvPolynomial (Fin 8) ℤ)
    (deg : f.totalDegree ≤ e) (C : ℝ) (hC : 0 ≤ C) (coeff : ∀ m, |(f.coeff m : ℝ)| ≤ C) :
    |(clearedValue t y e f : ℝ)| ≤ ((e+8).choose 8 : ℝ)*C*H^e := by
  have card : f.support.card ≤ (e+8).choose 8 := by
    simpa [card_monomialsUpTo] using (card_le_card (s := f.support) (t := monomialsUpTo (Fin 8) e)
      (fun m hm => mem_monomialsUpTo.mpr ((le_totalDegree hm).trans deg)))
  rw [clearedValue,Int.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _m ∈ f.support, C*H^e := sum_le_sum fun m hm => by
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul (coeff m) (clearedMonomial_bound t y H hH ht hy m ((le_totalDegree hm).trans deg))
        (abs_nonneg _) hC
    _ = f.support.card*(C*H^e) := by simp
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- Value of the affine Jacobian minor in any field, on the two chosen axes. -/
def gridChartJacobian {F : Type*} [CommRing F] {β : Type*} [Fintype β] [DecidableEq β] (G : β → MvPolynomial (Fin 8) ℤ)
    (col : β → Fin 8) (z : Fin 8 → F) : Matrix β β F :=
  Matrix.of fun i j => eval z (pderiv (col j) (MvPolynomial.map (Int.castRingHom F) (G i)))

/-- A point where the rational minor is nonzero has one nonzero integral
obstruction. Away from its prime factors both axes, all the reduced equations
and the reduced Jacobian minor satisfy the smooth-chart tests. -/
theorem gridPatchIntegerObstruction {K : Type} [Field K] [CharZero K] {β : Type*} [Fintype β] [DecidableEq β] (G : β → MvPolynomial (Fin 8) ℤ)
    (col : β → Fin 8) (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) (axes : u.1.val a ≠ 0 ∧ u.2.val b ≠ 0)
    (e : ℕ) (deg : ∀ i, (G i).totalDegree ≤ e) (H C : ℝ) (hH : 1 ≤ H) (hC : 0 ≤ C)
    (coord : ∀ j, |(u.1.val j : ℝ)| ≤ H ∧ |(u.2.val j : ℝ)| ≤ H)
    (coeff : ∀ i m, |((G i).coeff m : ℝ)| ≤ C)
    (root : ∀ i, eval (gridAffineRatios vars a b u) (MvPolynomial.map (Int.castRingHom K) (G i)) = 0)
    (smooth : (gridChartJacobian G col (gridAffineRatios (F := K) vars a b u)).det ≠ 0) :
    ∃ v : ℤ, v ≠ 0 ∧ |(v : ℝ)| ≤ H^2*((Fintype.card β).factorial*(((e+8).choose 8 : ℝ)*(e*C)*(H^2)^e)^(Fintype.card β)) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ v → gridResidueVector p u.1 a ≠ 0 ∧ gridResidueVector p u.2 b ≠ 0 ∧
        (∀ i, eval (gridAffineRatios vars a b u) (MvPolynomial.map (Int.castRingHom (ZMod p)) (G i)) = 0) ∧
        (gridChartJacobian G col (gridAffineRatios (F := ZMod p) vars a b u)).det ≠ 0 := by
  let t := axisDenominator a b u
  let y := axisNumerators vars a b u
  let L : Matrix β β ℤ := Matrix.of (fun i j => clearedValue t y e (pderiv (col j) (G i)))
  have deriv (i j : β) := (pderiv_degree_le_sub_one _ e (deg i) (col j)).trans (Nat.sub_le _ _)
  have det (F : Type) [Field F] (ha : (u.1.val a : F) ≠ 0) (hb : (u.2.val b : F) ≠ 0) :
      (L.det : F) = ((t : F)^e)^(Fintype.card β) * (gridChartJacobian G col (gridAffineRatios (F := F) vars a b u)).det := by
    let J := gridChartJacobian G col (gridAffineRatios (F := F) vars a b u)
    have eqn : (Int.castRingHom F).mapMatrix L = (t : F)^e • J := by
      ext i j
      simpa only [L,J,gridChartJacobian,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,pderiv_map,
        RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom] using
        clearedValue_cast _ t y (clearAxisRatios vars a b u ha hb) e _ (deriv i j)
    rw [show (L.det : F) = ((Int.castRingHom F).mapMatrix L).det from (Int.castRingHom F).map_det L,
      eqn,Matrix.det_smul]
  have ha : (u.1.val a : K) ≠ 0 := by exact_mod_cast axes.1
  have hb : (u.2.val b : K) ≠ 0 := by exact_mod_cast axes.2
  have ht : t ≠ 0 := mul_ne_zero axes.1 axes.2
  have nonzero : L.det ≠ 0 := by
    have det_cast := det K ha hb
    have t_cast : (t : K) ≠ 0 := by exact_mod_cast ht
    exact_mod_cast (show (L.det : K) ≠ 0 by rw [det_cast]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ t_cast)) smooth)
  obtain ⟨h₁,h₂⟩ := axisHeight vars a b u H hH coord
  have bound := det_abs_le_uniform L (((e+8).choose 8 : ℝ)*(e*C)*(H^2)^e) (fun i j =>
    clearedValue_bound t y (H^2) (one_le_pow₀ hH) h₁ h₂ e _ (deriv i j) _ (by positivity)
      (pderiv_coeff_abs_le _ e (deg i) C hC (coeff i) (col j)))
  refine ⟨t*L.det,mul_ne_zero ht nonzero,?_,?_⟩
  · rw [Int.cast_mul,abs_mul]
    exact mul_le_mul h₁ bound (abs_nonneg _) (sq_nonneg H)
  intro p hp good
  have product : ((t*L.det : ℤ) : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp good
  rw [Int.cast_mul] at product
  have tunit := left_ne_zero_of_mul product
  have detunit := right_ne_zero_of_mul product
  have axes' : (u.1.val a : ZMod p)*(u.2.val b : ZMod p) ≠ 0 := by simpa [t,axisDenominator] using tunit
  have aunit := left_ne_zero_of_mul axes'
  have bunit := right_ne_zero_of_mul axes'
  refine ⟨aunit,bunit,?_,?_⟩
  · intro i
    have zero : clearedValue t y e (G i) = 0 := by
      exact_mod_cast (show (clearedValue t y e (G i) : K) = 0 by
        rw [clearedValue_cast _ t y (clearAxisRatios vars a b u ha hb) e _ (deg i),root,mul_zero])
    have transfer := clearedValue_cast _ t y (clearAxisRatios vars a b u aunit bunit) e _ (deg i)
    rw [zero,Int.cast_zero] at transfer
    exact (mul_eq_zero.mp transfer.symm).resolve_left (pow_ne_zero _ tunit)
  · rw [det (ZMod p) aunit bunit] at detunit
    exact right_ne_zero_of_mul detunit

end
end SquareFreeQuintic
