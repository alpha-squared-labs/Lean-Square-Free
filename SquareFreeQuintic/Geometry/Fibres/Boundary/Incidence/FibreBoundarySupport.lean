/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundarySurfaceChart
import Mathlib.RingTheory.Polynomial.Quotient

/-! The three incidence equations on the support and its complement. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- At the generic point of a contained coordinate stratum, exactly the
surviving affine coordinates become units. The projective pivot is one. -/
theorem fibreBoundaryChartSupportUnits {k σ : Type} [Field k]
    (I : Ideal (MvPolynomial σ k)) (s : Set σ) (contains : I ≤ Ideal.span (X '' s)) :
    let A := MvPolynomial σ k ⧸ I
    let P := (Ideal.span ((X : σ → MvPolynomial σ k) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let S := Localization.AtPrime P
    ∀ i : σ, IsUnit (algebraMap A S (Ideal.Quotient.mk I (X i))) ↔ i ∉ s := by
  classical
  intro A P S i
  have inst : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  rw [IsLocalization.AtPrime.isUnit_to_map_iff S P]
  change X i ∉ P.comap (Ideal.Quotient.mk I) ↔ _
  rw [Ideal.comap_map_mk contains,span_X_image_eq_ker_aeval_ite_mem]
  by_cases hi : i ∈ s <;> simp [RingHom.mem_ker,hi]

private theorem mappedPivotSpan {R : Type} [CommRing R] [Algebra ℂ R] (θ : Fin 5 → ℂ)
    (o j : Fin 5) (distinct : θ j ≠ θ o) (φ : BiPoly 5 →ₐ[ℂ] R) :
    let F := incidenceRelation θ o j
    (ambientIdeal θ (Function.Embedding.refl _)).map φ.toRingHom = Ideal.span (Set.range fun i => φ (F i)) := by
  classical
  intro F
  rw [ambientIdeal_pivots θ (Function.Embedding.refl _) o j distinct,partialIncidenceIdeal,Ideal.map_span]
  let s := (Finset.univ.erase o).erase j
  change Ideal.span (φ '' (F '' (s : Set (Fin 5)))) = _
  rw [Set.image_image]
  refine le_antisymm (Ideal.span_mono (Set.image_subset_range ..)) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  by_cases h : i = o
  · simp [h,F,incidenceRelation,incidenceWeight]
  by_cases h' : i = j
  · simp [h',F,incidenceRelation,incidenceWeight,sub_ne_zero.mpr distinct]
  exact Ideal.subset_span ⟨i,by simp [s,h,h'],rfl⟩

/-- The image of the actual three-equation incidence ideal splits into the
pivot forms on the vanishing coordinates and one monic equation on each
supported coordinate. Its right-hand side lies in the chosen centre ideal.
The exponent pairs are (2,1) for the prime-factor base and (1,2) for the
cofactor base. -/
theorem fibreBoundarySupportEquations {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (θ : Fin 5 → ℂ) (ι : Fin n ↪ Fin 5) (o j : Fin n) (distinct : θ (ι j) ≠ θ (ι o))
    (base opp : Fin 5 → R) (m : Ideal R) (small : ∀ i,base (ι i) ∈ m)
    (units : ∀ i ∉ Set.range ι, IsUnit (base i)) (d h : ℕ)
    (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    let c := algebraMap ℂ R
    let U (i : Fin 5) := opp i^h * base i^d
    let w (i : Fin 5) := incidenceWeight θ (ι o) (ι j) i
    let V (i : Fin 5) := c (1-w i)*U (ι o) + c (w i)*U (ι j)
    let a (i : {i : Fin 5 // i ∉ Set.range ι}) := Ring.inverse (base i.val^d) * V i.val
    let φ := aeval (R := ℂ) (if d=2 then Sum.elim base opp else Sum.elim opp base)
    let Q := Ideal.span (Set.range fun i =>
      (fibreBoundaryPivotForm (c ∘ θ ∘ ι) (fun l => opp (ι l)^h) d o j i).eval (base ∘ ι))
    let M := Ideal.span (Set.range fun i : {i : Fin 5 // i ∉ Set.range ι} => opp i.val^h - a i)
    (ambientIdeal θ (Function.Embedding.refl _)).map φ.toRingHom = Q ⊔ M ∧ ∀ i,a i ∈ m := by
  intro c U w V a φ Q M
  have prod (i) : φ (productCoordinate i) = U i := by
    rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [φ,U,productCoordinate,mul_comm]
  let F (i) := U i - V i
  have hc (z : ℂ) : φ (C z) = c z := φ.commutes z
  have rel (i) : φ (incidenceRelation θ (ι o) (ι j) i) = F i := by
    simp only [incidenceRelation,map_sub,map_mul,hc,prod,F,V,w,map_one,sub_add_eq_sub_sub]
  have ambient : (ambientIdeal θ (Function.Embedding.refl _)).map φ.toRingHom = Ideal.span (Set.range F) := by
    rw [mappedPivotSpan θ (ι o) (ι j) distinct φ]
    exact congrArg (fun g : Fin 5 → R => Ideal.span (Set.range g)) (funext rel)
  let den := θ (ι j)-θ (ι o)
  have nd : den ≠ 0 := sub_ne_zero.mpr distinct
  have unit : IsUnit (c den) := nd.isUnit.map c
  have pivot (i) :
      (fibreBoundaryPivotForm (c ∘ θ ∘ ι) (fun l => opp (ι l)^h) d o j i).eval (base ∘ ι) =
      c den * F (ι i) := by
    have identity : den*w (ι i) = θ (ι i)-θ (ι o) := by
      dsimp [w,incidenceWeight,den]; field_simp [nd,sub_ne_zero.mpr distinct]
    have coef : c (θ (ι i)) - c (θ (ι o)) = c den * c (w (ι i)) :=
      (map_sub c _ _).symm.trans ((congrArg c identity).symm.trans (map_mul c _ _))
    simp only [fibreBoundaryPivotForm,map_sub,map_mul,eval_C,eval_X,map_pow,Function.comp_apply]
    change (c (θ (ι j))-c (θ (ι o)))*(U (ι i)-U (ι o)) -
      (c (θ (ι i))-c (θ (ι o)))*(U (ι j)-U (ι o)) = _
    rw [coef,←map_sub c]
    dsimp only [F,V]
    simp only [den,map_sub,map_one]
    ring
  have support (i : {i : Fin 5 // i ∉ Set.range ι}) :
      F i.val = base i.val^d * (opp i.val^h - a i) := by
    dsimp only [F,U,a]
    rw [mul_sub,Ring.mul_inverse_cancel_left _ _ ((units _ i.property).pow d),mul_comm]
  constructor
  · rw [ambient]
    refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
    · rintro _ ⟨i,rfl⟩
      by_cases mem : i ∈ Set.range ι
      · obtain ⟨l,rfl⟩ := mem
        apply Ideal.mem_sup_left
        exact (Q.unit_mul_mem_iff_mem unit).mp ((pivot l) ▸ Ideal.subset_span (Set.mem_range_self l))
      · let z : {i : Fin 5 // i ∉ Set.range ι} := ⟨i,mem⟩
        exact Ideal.mem_sup_right ((support z).symm ▸ M.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self z)))
    · rintro _ ⟨i,rfl⟩
      exact (congrArg (fun z => z ∈ Ideal.span (Set.range F)) (pivot i)).mpr
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)))
    · rintro _ ⟨i,rfl⟩
      apply ((Ideal.span (Set.range F)).unit_mul_mem_iff_mem ((units _ i.property).pow d)).mp
      rw [←support]
      exact Ideal.subset_span (Set.mem_range_self _)
  · have hd : 0<d := by rcases orientation with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    have centre (i) : U (ι i) ∈ m := m.mul_mem_left _ (Ideal.pow_mem_of_mem m (small i) d hd)
    exact fun i => m.mul_mem_left _ (m.add_mem (m.mul_mem_left _ (centre o)) (m.mul_mem_left _ (centre j)))

open Polynomial in
/-- The monic quadratic support equation presents precisely the rank-two
algebra used for the local length calculation, with the original support
coordinate mapping to its distinguished square root. -/
theorem fibreBoundaryQuadraticPresentation {R : Type} [CommRing R] (a : R) :
    let J := Ideal.span ({Polynomial.X^2-Polynomial.C a} : Set (Polynomial R))
    ∃ e : (Polynomial R ⧸ J) ≃ₐ[R] QuadraticAlgebra R a 0,
      e (Ideal.Quotient.mk J Polynomial.X) = QuadraticAlgebra.omega := by
  intro J
  let B := Polynomial R ⧸ J
  let T := QuadraticAlgebra R a 0
  let q := Ideal.Quotient.mkₐ R J
  let z := q Polynomial.X
  let ev := Polynomial.aeval (R := R) (QuadraticAlgebra.omega : T)
  have vanish : J ≤ RingHom.ker ev.toRingHom := by
    apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change ev (Polynomial.X^2-Polynomial.C a) = 0
    simp only [ev,map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,QuadraticAlgebra.omega_pow_two_eq_add,
      zero_smul,add_zero,←Algebra.algebraMap_eq_smul_one,sub_self]
  let f := Ideal.Quotient.liftₐ J ev vanish
  have square : z*z = a • (1:B) + (0:R) • z := by
    have rel : q (Polynomial.X^2-Polynomial.C a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_pow,sub_eq_zero] at rel
    simpa only [z,←pow_two,zero_smul,add_zero,←Algebra.algebraMap_eq_smul_one] using
      rel.trans (q.commutes a)
  let g := QuadraticAlgebra.lift ⟨z,square⟩
  have forward : f z = QuadraticAlgebra.omega := Polynomial.aeval_X _
  have backward : g QuadraticAlgebra.omega = z := by simp [g,QuadraticAlgebra.lift_apply_apply]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_,forward⟩
  · apply QuadraticAlgebra.algHom_ext
    exact (congrArg f backward).trans forward
  · apply Ideal.Quotient.algHom_ext R
    apply Polynomial.algHom_ext
    exact (congrArg g forward).trans backward

private theorem colengthUnderEquiv {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (I : Ideal R) (n : ℕ) :
    Module.length A (A ⧸ (I.map (algebraMap R A))^n) =
    Module.length B (B ⧸ (I.map (algebraMap R B))^n) := by
  let J := (I.map (algebraMap R A))^n
  have eqn : J.map e.toRingEquiv.toRingHom = (I.map (algebraMap R B))^n := by
    dsimp only [J]
    rw [Ideal.map_pow,Ideal.map_map]
    exact congrArg (fun f : R →+* B => (I.map f)^n) (RingHom.ext e.commutes)
  calc
    _ = Order.coheight J := Module.length_quotient
    _ = Order.coheight (J.map e.toRingEquiv.toRingHom) :=
      (Order.coheight_orderIso (Ideal.relIsoOfBijective _ e.bijective).symm J).symm
    _ = _ := eqn ▸ Module.length_quotient.symm

/-- Successively cutting a supported coordinate by its actual monic
polynomial multiplies every extended colength by one or two, including at
singular centres. The quotient is already local at the unique point over
the maximal ideal. -/
theorem fibreBoundaryMonicSupportLength {R : Type} [CommRing R] [IsLocalRing R]
    (h : ℕ) (power : h=1 ∨ h=2) (a : R) (ha : a ∈ maximalIdeal R) :
    let J := Ideal.span ({Polynomial.X^h-Polynomial.C a} : Set (Polynomial R))
    let B := Polynomial R ⧸ J
    IsLocalRing B ∧ ∀ (I : Ideal R) (n : ℕ),
      Module.length B (B ⧸ (I.map (algebraMap R B))^n) = h*Module.length R (R ⧸ I^n) := by
  rcases power with rfl | rfl
  · intro J B
    let e : B ≃ₐ[R] R := (Ideal.quotientEquivAlgOfEq R (show J = Ideal.span {Polynomial.X-Polynomial.C a} by simp [J])).trans
      (Polynomial.quotientSpanXSubCAlgEquiv a)
    have : Nontrivial B := e.symm.injective.nontrivial
    refine ⟨IsLocalRing.of_surjective' e.symm.toRingEquiv.toRingHom e.symm.surjective,fun I n => ?_⟩
    have same : I.map (algebraMap R R) = I := Ideal.map_id I
    exact (colengthUnderEquiv e I n).trans ((congrArg (fun J : Ideal R => Module.length R (R ⧸ J^n)) same).trans (one_mul _).symm)
  · intro J B
    obtain ⟨e,_⟩ := fibreBoundaryQuadraticPresentation a
    obtain ⟨loc,length⟩ := fibreBoundaryQuadraticLength a ha
    have : Nontrivial B := e.symm.injective.nontrivial
    refine ⟨IsLocalRing.of_surjective' e.symm.toRingEquiv.toRingHom e.symm.surjective,fun I n => ?_⟩
    exact (colengthUnderEquiv e I n).trans (length I n)

end
end SquareFreeQuintic
