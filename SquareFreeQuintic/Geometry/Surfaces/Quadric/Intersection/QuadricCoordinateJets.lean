/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseDerivatives
public import Mathlib.RingTheory.AdjoinRoot
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseDerivatives
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import Mathlib.RingTheory.Nilpotent.Basic
import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTriplePencilOrder
import Mathlib.Tactic

/-! Prescribing polynomial jets on a smooth coordinate section of a quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "P" => Fin 2 → ℂ
local notation "B" => MvPolynomial (Fin 4) ℂ

/-- Univariate polynomial jets of length (n). -/
abbrev quadricJetRing (n : ℕ) := Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)^n}

/-- Reduction of a polynomial to the jet of length `n` at zero. -/
abbrev quadricJetQuotient (n : ℕ) : Polynomial ℂ →ₐ[ℂ] quadricJetRing n :=
  Ideal.Quotient.mkₐ ℂ (Ideal.span {(Polynomial.X : Polynomial ℂ)^n})

set_option maxHeartbeats 2000000 in
private theorem jetAfterElimination (f : A) (x : P) (n : ℕ)
    (i j : Fin 2) (apart : i ≠ j) (u v a b : ℂ) (live : u ≠ 0)
    (formula : taylor x f = (C u+C v*X j)*X i+(C a+C b*X j)*X j) :
    ∃ ψ : A →ₐ[ℂ] quadricJetRing n, Function.Surjective ψ ∧ ψ f=0 ∧
      vanishingIdeal ℂ ({x}:Set P)^n ≤ RingHom.ker ψ.toRingHom ∧
      (∀ g : A, (n:ℕ∞) ≤ g.orderAt x → ψ g=0) ∧
      ψ (X j) = quadricJetQuotient n (Polynomial.X+Polynomial.C (x j)) := by
  let R := quadricJetRing n
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {(Polynomial.X : Polynomial ℂ)^n})
  let t : R := q Polynomial.X
  have tn : t^n=0 := by
    rw [show t^n=q (Polynomial.X^n) from (map_pow q _ _).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let C' (z : ℂ) : R := q (Polynomial.C z)
  let pivot : R := C' u+C' v*t
  have hu : IsUnit pivot := by
    have nil : IsNilpotent (C' v*t) := ⟨n, by rw [mul_pow,tn,mul_zero]⟩
    have unit : IsUnit (C' u) := ((IsUnit.mk0 _ live).map Polynomial.C).map q
    exact nil.isUnit_add_left_of_commute unit (Commute.all _ _)
  let c : Rˣ := hu.unit
  have coeff : (c:R)=pivot := hu.unit_spec
  let r (k : Fin 2) : R := if k=i then -((↑c⁻¹:R)*(C' a+C' b*t)*t) else t
  have ri : r i = -((↑c⁻¹:R)*(C' a+C' b*t)*t) := ite_eq_left rfl
  have rj : r j = t := ite_eq_right apart.symm
  have values (k : Fin 2) : r k ∈ Ideal.span {t} := by
    by_cases eq : k=i
    · subst k
      rw [ri]
      exact (Ideal.span {t}).neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    · rw [show r k=t from ite_eq_right eq]
      exact Ideal.mem_span_singleton_self _
  let ev : A →ₐ[ℂ] R := aeval r
  let ψ : A →ₐ[ℂ] R := ev.comp (taylor x)
  have constant (z : ℂ) : ev (C z) = C' z := by
    rw [aeval_C]
    rfl
  have eqn : ψ f=0 := by
    change ev (taylor x f)=0
    simp only [formula,map_add,map_mul,constant,show ev (X j)=r j from aeval_X r j,
      show ev (X i)=r i from aeval_X r i,rj,ri]
    change pivot * -(↑c⁻¹*(C' a+C' b*t)*t)+(C' a+C' b*t)*t=0
    rw [← coeff]
    have inv : (c:R)*(↑c⁻¹:R)=1 := Units.mul_inv c
    linear_combination -((C' a+C' b*t)*t)*inv
  have generator : ev.comp (Polynomial.toMvPolynomial j)=q := by
    apply Polynomial.algHom_ext
    change ev ((Polynomial.toMvPolynomial j) Polynomial.X)=t
    rw [Polynomial.toMvPolynomial_X,show ev (X j)=r j from aeval_X r j,rj]
  have onto : Function.Surjective ev := by
    intro y
    obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(Polynomial.toMvPolynomial j) g,(AlgHom.congr_fun generator g).trans hg⟩
  let m := idealOfVars (Fin 2) ℂ
  have vars : m.map ev.toRingHom ≤ Ideal.span {t} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change ev (X k) ∈ Ideal.span {t}
    rw [aeval_X]
    exact values k
  have kills : m^n ≤ RingHom.ker ev.toRingHom := by
    rw [RingHom.ker_eq_comap_bot,← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    refine (Ideal.pow_right_mono vars _).trans ?_
    rw [Ideal.span_singleton_pow,tn,Ideal.span_singleton_zero]
  have translate : (vanishingIdeal ℂ ({x}:Set P)).map (taylor x).toRingHom ≤ m := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro g hg
    exact (quadricTaylorMemIdealOfVars g x).mpr ((mem_vanishingIdeal_singleton_iff _ _).mp hg)
  have translates : (vanishingIdeal ℂ ({x}:Set P))^n ≤ (m^n).comap (taylor x).toRingHom := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono translate _
  have translateSurjective : Function.Surjective (taylor x) := by
    simpa only [coe_taylorEquiv] using (taylorEquiv x).surjective
  refine ⟨ψ,onto.comp translateSurjective,eqn,fun g hg => kills (translates hg),?_,?_⟩
  · intro g hg
    apply kills
    apply (mem_pow_idealOfVars_iff' n _).mpr
    intro d hd
    exact le_orderAt_iff.mp hg d (by exact_mod_cast hd)
  · change ev (taylor x (X j)) = _
    rw [taylor_X,map_add,aeval_X,rj,constant]
    exact (map_add q _ _).symm

set_option maxHeartbeats 1000000 in
/-- For a coordinate of the actual quadric cone the derivative in the
variable linear in that coordinate is the nonzero coefficient at the vertex. -/
theorem quadricConeCoordinatePartial {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (e : Equiv.Perm (Fin 5)) (c : V) (live : c (e 3) ≠ 0) (relation : ∑ i,c i • D.a i=0)
    (F : B) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F∣G)
    (Q : QuadraticForm ℂ W) (form : ∀ w, Q w=aeval w F)
    (E : W ≃ₗ[ℂ] W) (chart : ∀ w, quadricChartForm 0 (E w)=Q w) (i : Fin 5) (x : P) :
    eval x (pderiv 1 (quadricChartCoordinate 0 e c E i)) ≠ 0 := by
  rw [coordinateExpression 0 e c E i]
  simpa [Derivation.leibniz,pderiv_X_of_ne,show (1:Fin 2)≠0 by decide] using
    coneChartVertexCoefficient D full degree e c live relation F hom irr kernel Q form E chart i

set_option maxHeartbeats 1100000 in
/-- Every smooth coordinate section with a live linear elimination at a
point admits jets of all lengths, killing the indicated power of the point ideal. -/
theorem quadricChartPointJets (h : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (i : Fin 5) (x : P) (n : ℕ) :
    let f := quadricChartCoordinate h e c E i
    eval x f=0 → (∃ k : Fin 2, eval x (pderiv k f) ≠ 0) →
    (h=0 → eval x (pderiv 1 f)≠0) →
    ∃ ψ : A →ₐ[ℂ] quadricJetRing n, Function.Surjective ψ ∧ ψ f=0 ∧
      vanishingIdeal ℂ ({x}:Set P)^n ≤ RingHom.ker ψ.toRingHom ∧
      ∀ g : A, (n:ℕ∞) ≤ g.orderAt x → ψ g=0 := by
  intro f zero smooth cone
  obtain ⟨b,shape⟩ := centredChartExpansion h e c E i x zero
  let u (j : Fin 2) := eval x (pderiv j f)
  change taylor x f = quadricCentredForm h b u at shape
  suffices ∃ (i j : Fin 2) (ne : i ≠ j) (v a w : ℂ) (live : u i ≠ 0),
      taylor x f = (C (u i)+C v*X j)*X i+(C a+C w*X j)*X j by
    obtain ⟨i,j,ne,v,a,w,live,shape⟩ := this
    obtain ⟨ψ,onto,hf,ideal,kill,_⟩ := jetAfterElimination f x n i j ne (u i) v a w live shape
    exact ⟨ψ,onto,hf,ideal,kill⟩
  rcases (show ∀ k : Fin 2, k=0 ∨ k=1 by decide) h with hh | hh
  · have live := cone hh
    refine ⟨1,0,by decide,0,u 0,b,live,?_⟩
    rw [shape,hh]
    simp only [quadricCentredForm,map_zero,zero_mul,add_zero]
    ring
  · obtain ⟨k,hk⟩ := smooth
    rcases (show ∀ k : Fin 2, k=0 ∨ k=1 by decide) k with rfl | rfl
    · refine ⟨0,1,by decide,b,u 1,0,hk,?_⟩
      rw [shape,hh]
      simp only [quadricCentredForm,map_zero,zero_mul,add_zero]
      ring
    · refine ⟨1,0,by decide,b,u 0,0,hk,?_⟩
      rw [shape,hh]
      simp only [quadricCentredForm,map_zero,zero_mul,add_zero]
      ring

set_option maxHeartbeats 1000000 in
/-- If the second axis can be eliminated, the jet uses the first axis
minus its value at the point as parameter. -/
theorem quadricChartFirstAxisJets (h : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (i : Fin 5) (x : P) (n : ℕ) :
    let f := quadricChartCoordinate h e c E i
    eval x f=0 → eval x (pderiv 1 f)≠0 →
    ∃ ψ : A →ₐ[ℂ] quadricJetRing n, ψ f=0 ∧
      (∀ g : A, (n:ℕ∞) ≤ g.orderAt x → ψ g=0) ∧
      ψ (X 0) = quadricJetQuotient n (Polynomial.X+Polynomial.C (x 0)) := by
  intro f zero live
  obtain ⟨b,shape⟩ := centredChartExpansion h e c E i x zero
  let u (j : Fin 2) := eval x (pderiv j f)
  change taylor x f = quadricCentredForm h b u at shape
  obtain ⟨ψ,_,hf,_,kill,axis⟩ := jetAfterElimination f x n 1 0 (by decide) (u 1)
    (if h=1 then b else 0) (u 0) (if h=0 then b else 0) live (by
      rw [shape]
      fin_cases h <;> simp [quadricCentredForm] <;> ring)
  exact ⟨ψ,hf,kill,axis⟩

end
end SquareFreeQuintic
