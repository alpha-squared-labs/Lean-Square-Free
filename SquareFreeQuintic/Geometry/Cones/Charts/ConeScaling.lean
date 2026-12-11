/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Separate cone scales and homogeneous representatives of principal image ideals. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

private def scaleIndex {h : ℕ} (m : (Fin h ⊕ Fin h) →₀ ℕ) : Bool →₀ ℕ :=
  Finsupp.single false (∑ i, m (.inl i)) + Finsupp.single true (∑ i, m (.inr i))

private theorem scaleIndex_eq {h : ℕ} (m : (Fin h ⊕ Fin h) →₀ ℕ) (d : Bool →₀ ℕ) :
    scaleIndex m = d ↔ (∑ i, m (.inl i)) = d false ∧ (∑ i, m (.inr i)) = d true := by
  have val (b : Bool) : scaleIndex m b = (if b then ∑ i, m (.inr i) else ∑ i, m (.inl i)) := by
    cases b <;> simp [scaleIndex]
  constructor
  · rintro rfl
    simp [val]
  · rintro ⟨hf,ht⟩
    ext b; cases b <;> simp [val,hf,ht]

private def scalePiece {h : ℕ} (p : BiPoly h) (d : Bool →₀ ℕ) : BiPoly h :=
  ∑ m ∈ p.support with scaleIndex m = d, monomial m (p.coeff m)

private theorem scalePiece_degree {h : ℕ} (p : BiPoly h) (d : Bool →₀ ℕ) :
    bidegree (scalePiece p d) (d false) (d true) := by
  classical
  intro m hm
  apply (scaleIndex_eq m d).mp
  by_contra bad
  apply (mem_support_iff.mp hm)
  rw [scalePiece,coeff_sum]
  apply sum_eq_zero
  intro n hn
  rw [coeff_monomial,ite_eq_right_iff]
  intro e; subst n; exact (bad (mem_filter.mp hn).2).elim

variable {R : Type*} [CommRing R] [Algebra ℂ R] {h : ℕ}

def coneScaleEval (a b : Fin h → R) : BiPoly h →+* MvPolynomial Bool R :=
  eval₂Hom (C.comp (algebraMap ℂ R))
    (Sum.elim (fun i => C (a i)*X false) (fun i => C (b i)*X true))

/-- The two scales preserve every ambient relation, including their polynomial multiples. -/
theorem ambientScaleKernel (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5) :
    let I := ambientIdeal θ ι
    let q := Ideal.Quotient.mk I
    I ≤ RingHom.ker (coneScaleEval (fun i => q (X (.inl i))) (fun i => q (X (.inr i)))) := by
  intro I q
  let f := coneScaleEval (fun i => q (X (.inl i))) (fun i => q (X (.inr i)))
  let t := (X false : MvPolynomial Bool (BiPoly h ⧸ I))^2 * X true
  have row (c : ℂ) (i : Fin h) : f (C c * productCoordinate i) = C (q (C c * productCoordinate i)) * t := by
    simp [f,coneScaleEval,productCoordinate,t,show algebraMap ℂ (BiPoly h ⧸ I) c = q (C c) from rfl]; ring
  apply Ideal.span_le.mpr
  rintro p ⟨c,hc,ht,rfl⟩
  change f (∑ i, C (c i)*productCoordinate i) = 0
  have mem : (∑ i, C (c i)*productCoordinate i) ∈ I := Ideal.subset_span ⟨c,hc,ht,rfl⟩
  rw [map_sum]
  simp only [row,← sum_mul,← map_sum]
  rw [show q _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr mem,map_zero,zero_mul]

private theorem scale_monomial (a b : Fin h → R) (m : (Fin h ⊕ Fin h) →₀ ℕ) (c : ℂ) :
    coneScaleEval a b (monomial m c) = monomial (scaleIndex m) (aeval (Sum.elim a b) (monomial m c)) := by
  classical
  simp only [coneScaleEval, eval₂Hom_monomial, aeval_monomial, RingHom.comp_apply,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← map_pow, ← map_prod]
  rw [scaleIndex, monomial_add_single, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul]
  ring

private theorem scale_coeff (a b : Fin h → R) (p : BiPoly h) (d : Bool →₀ ℕ) :
    (coneScaleEval a b p).coeff d = aeval (Sum.elim a b) (scalePiece p d) := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, coeff_sum, scale_monomial, coeff_monomial, scalePiece, sum_filter, apply_ite, map_zero]

private theorem scale_homogeneous (a b : Fin h → R) (p : BiPoly h) (d : Bool →₀ ℕ)
    (hp : bidegree p (d false) (d true)) :
    coneScaleEval a b p = monomial d (aeval (Sum.elim a b) p) := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => arg 2; rw [p.as_sum]
  simp only [map_sum]
  apply sum_congr rfl
  intro m hm
  rw [scale_monomial,(scaleIndex_eq m d).mpr (hp m hm)]

/-- Select the required bidegree of another representative of a cone class.
The selection only removes monomials, so it preserves any restriction on support. -/
theorem coneScaleDegreeRepresentative (a b : Fin h → R) (p q : BiPoly h) (l s : ℕ)
    (hp : bidegree p l s) (he : coneScaleEval a b p = coneScaleEval a b q) :
    ∃ f : BiPoly h, f.support ⊆ q.support ∧ bidegree f l s ∧ coneScaleEval a b f = coneScaleEval a b p := by
  classical
  let d : Bool →₀ ℕ := Finsupp.single false l + Finsupp.single true s
  have dl : d false = l := by simp [d]
  have ds : d true = s := by simp [d]
  have hd := scalePiece_degree q d
  have hp' : bidegree p (d false) (d true) := by rwa [dl,ds]
  refine ⟨scalePiece q d,?_,by simpa [dl,ds] using hd,?_⟩
  · intro m hm
    by_contra hn
    apply mem_support_iff.mp hm
    rw [scalePiece,coeff_sum]
    apply sum_eq_zero
    intro e he
    rw [coeff_monomial,ite_eq_right_iff]
    rintro rfl
    exact (hn (mem_filter.mp he).1).elim
  · rw [scale_homogeneous a b _ d hd,← scale_coeff,← he,scale_homogeneous a b _ d hp',coeff_monomial,ite_eq_left rfl]

private theorem scale_at_one (a b : Fin h → R) (p : BiPoly h) :
    eval (fun _ => 1) (coneScaleEval a b p) = aeval (Sum.elim a b) p := by
  suffices (eval (fun _ => (1:R))).comp (coneScaleEval a b) = (aeval (R := ℂ) (Sum.elim a b)).toRingHom by
    exact DFunLike.congr_fun this p
  apply ringHom_ext
  · intro c; simp [coneScaleEval]
  · rintro (i|i) <;> simp [coneScaleEval]

/-- A nonzero generator of a two-scale evaluation ideal modulo a homogeneous
ambient ideal has a bihomogeneous representative of the very same class. -/
theorem conePrincipalRepresentative (a b : Fin h → R) (I : Ideal (BiPoly h)) (prime : I.IsPrime)
    (stable : ∀ p ∈ I, coneScaleEval
      (fun i => Ideal.Quotient.mk I (X (.inl i))) (fun i => Ideal.Quotient.mk I (X (.inr i))) p = 0)
    (g : BiPoly h ⧸ I) (ng : g ≠ 0)
    (gen : ∀ p, coneScaleEval a b p = 0 ↔ g ∣ Ideal.Quotient.mk I p) :
    ∃ (l s : ℕ) (P : BiPoly h), bidegree P l s ∧ Ideal.Quotient.mk I P = g := by
  classical
  let q := Ideal.Quotient.mk I
  let x (i : Fin h) := q (X (.inl i))
  let y (i : Fin h) := q (X (.inr i))
  have evalq : (aeval (R := ℂ) (Sum.elim x y)).toRingHom = q := by
    apply ringHom_ext
    · intro c; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; rfl
    · rintro (i|i) <;> simp [x,y]
  have atq (p : BiPoly h) : aeval (Sum.elim x y) p = q p := DFunLike.congr_fun evalq p
  let φ := Ideal.Quotient.lift I (coneScaleEval x y) stable
  have lift (p : BiPoly h) : φ (q p) = coneScaleEval x y p := rfl
  obtain ⟨p,pg⟩ := Ideal.Quotient.mk_surjective g
  change q p = g at pg
  have eval1 := (scale_at_one x y p).trans ((atq p).trans pg)
  have nz : coneScaleEval x y p ≠ 0 := fun bad => ng <| eval1.symm.trans (by rw [bad,map_zero])
  obtain ⟨d,hd⟩ := (support_nonempty.mpr nz)
  have cn := mem_support_iff.mp hd
  rw [scale_coeff,atq] at cn
  have mem := (gen p).mpr (pg ▸ dvd_refl g)
  have van : aeval (Sum.elim a b) (scalePiece p d) = 0 := by rw [← scale_coeff,mem]; simp
  have dvd := (gen (scalePiece p d)).mp (by rw [scale_homogeneous _ _ _ d (scalePiece_degree p d),van,monomial_zero])
  have mapped := map_dvd φ dvd
  rw [lift,scale_homogeneous _ _ _ d (scalePiece_degree p d),atq] at mapped
  obtain ⟨e,c,_,_,mono⟩ := (dvd_monomial_iff_exists cn).mp mapped
  rw [← pg,lift] at mono
  have cg : c = g := by simpa [mono,eval_monomial] using eval1
  refine ⟨e false,e true,scalePiece p e,scalePiece_degree p e,?_⟩
  rw [← atq,← scale_coeff,mono,coeff_monomial,ite_eq_left rfl,cg]

/-- The scaled image ring recovers the Hilbert function of any two coordinate
tuples in a domain, including a projected base with a freely varying opposite block. -/
theorem coneScaleKernelDimension [IsDomain R] (x y : Fin h → R) (a b : ℕ) :
    conePieceDimension (RingHom.ker (coneScaleEval x y)) (a,b) = (biHilbert x y a b : ℝ) := by
  let S := MvPolynomial Bool R
  let c : R →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ R S
  let z : Fin h ⊕ Fin h → S := Sum.elim (fun i => c (x i)*MvPolynomial.X false)
    (fun i => c (y i)*MvPolynomial.X true)
  let e := MvPolynomial.aeval (R := ℂ) z
  let q := Ideal.Quotient.mk (RingHom.ker (coneScaleEval x y))
  let f : BiPoly h ⧸ RingHom.ker (coneScaleEval x y) →ₐ[ℂ] S := Ideal.kerLiftAlg e
  have inj : Function.Injective f := Ideal.kerLiftAlg_injective e
  have val (i) : f (q (MvPolynomial.X i)) = z i := MvPolynomial.aeval_X z i
  have eqn := biHilbertScaledImage f inj
    (fun i => q (MvPolynomial.X (.inl i))) (fun i => q (MvPolynomial.X (.inr i)))
    (c ∘ x) (c ∘ y) (MvPolynomial.X false) (MvPolynomial.X true)
    (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
    (fun i => (val (.inl i)).trans (mul_comm ..)) (fun i => (val (.inr i)).trans (mul_comm ..)) a b
  have cs := biHilbertScaledImage c (MvPolynomial.C_injective Bool R) x y (c ∘ x) (c ∘ y) 1 1 one_ne_zero one_ne_zero
    (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm) a b
  rw [coneQuotientHilbert]
  exact_mod_cast eqn.trans cs.symm

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The kernel with two independent scale variables is bihomogeneous, even
when the evaluation of the unscaled coordinates does not respect bidegree. -/
theorem coneScaleKernelHomogeneous (x y : Fin h → R) :
    (RingHom.ker (coneScaleEval x y)).IsHomogeneous (coneDegreeSpace h) := by
  classical
  rintro ⟨a,b⟩ p hp
  let q := DirectSum.decompose (coneDegreeSpace h) p (a,b)
  change coneScaleEval x y q.val=0
  by_cases neg : a<0 ∨ b<0
  · have zero : q.val=0 := (le_of_eq (piece_negative (h := h) (d := (a,b)) neg)) q.property
    rw [zero,map_zero]
  push Not at neg
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le neg.1
  obtain ⟨s,rfl⟩ := Int.eq_ofNat_of_zero_le neg.2
  let d : Bool →₀ ℕ := Finsupp.single false l + Finsupp.single true s
  have same : q.val=scalePiece p d := by
    change (((MvPolynomial.weightedDecomposition ℂ coneBlockWeight).decompose' p _ : coneDegreeSpace h _) : BiPoly h) = _
    rw [weightedDecomposition.decompose'_apply,weightedHomogeneousComponent_apply,scalePiece]
    apply congrArg (fun T => ∑ m ∈ T, monomial m (p.coeff m))
    ext m
    simp [blockWeight_sum,scaleIndex_eq,d,-Nat.cast_sum]
  rw [same,scale_homogeneous x y _ d (scalePiece_degree p d),←scale_coeff,
    show coneScaleEval x y p=0 from hp]
  simp

end
end SquareFreeQuintic
