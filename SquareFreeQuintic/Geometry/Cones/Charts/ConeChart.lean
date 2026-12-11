/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.ConeIncidence
import Mathlib.RingTheory.Polynomial.Basic

/-! Polynomial coordinates on the open incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

variable {h : ℕ} (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5) (o j : Fin h)

open scoped Classical in
def coneChartFactors : Finset (BiPoly h ⧸ ambientIdeal θ ι) :=
  let q := Ideal.Quotient.mk (ambientIdeal θ ι)
  insert (q (productCoordinate j-productCoordinate o))
    (univ.image fun i : Fin h => q (X (.inl i)))

abbrev coneChartSet : Submonoid (BiPoly h ⧸ ambientIdeal θ ι) :=
  Submonoid.closure (↑(coneChartFactors θ ι o j) : Set (BiPoly h ⧸ ambientIdeal θ ι))
abbrev coneChartRing := Localization (coneChartSet θ ι o j)
def coneChartMap : BiPoly h →+* coneChartRing θ ι o j :=
  (algebraMap _ _).comp (Ideal.Quotient.mk (ambientIdeal θ ι))

private theorem left_unit (i : Fin h) : IsUnit (coneChartMap θ ι o j (X (.inl i))) := by
  classical
  apply IsLocalization.map_units (coneChartRing θ ι o j) (⟨_,Submonoid.subset_closure ?_⟩ : coneChartSet θ ι o j)
  exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

private theorem diff_unit : IsUnit (coneChartMap θ ι o j (productCoordinate j-productCoordinate o)) := by
  classical
  apply IsLocalization.map_units (coneChartRing θ ι o j) (⟨_,Submonoid.subset_closure ?_⟩ : coneChartSet θ ι o j)
  exact mem_insert_self ..

/-- On the open cone all products are (n−θᵢ)t for a single parameter n and
a unit t. This describes the whole incidence ring after inversion. -/
theorem coneChartParameters (hne : θ (ι j) ≠ θ (ι o)) :
    let f := coneChartMap θ ι o j
    ∃ n t : coneChartRing θ ι o j, IsUnit t ∧
      ∀ i, f (productCoordinate i) = (n-f (C (θ (ι i)))) * t := by
  classical
  intro f
  let u (i : Fin h) := f (productCoordinate i)
  let c := f.comp (C : ℂ →+* BiPoly h)
  let δ := θ (ι o)-θ (ι j)
  have nz : δ ≠ 0 := sub_ne_zero.mpr hne.symm
  let d := u j-u o
  have du : IsUnit d := by simpa only [map_sub] using diff_unit θ ι o j
  let t := c δ⁻¹*d
  have tu : IsUnit t := ((isUnit_iff_ne_zero.mpr (inv_ne_zero nz)).map c).mul du
  let n := c (θ (ι o)) + u o * ↑(tu.unit⁻¹)
  have nt : (n-c (θ (ι o)))*t = u o := by
    change (_+u o*↑tu.unit⁻¹-_) * (tu.unit : coneChartRing θ ι o j) = _
    rw [add_sub_cancel_left,mul_assoc,Units.inv_mul,mul_one]
  refine ⟨n,t,tu,fun i => ?_⟩
  let w := incidenceWeight (θ ∘ ι) o j
  have rel : incidenceRelation (θ ∘ ι) o j i ∈ ambientIdeal θ ι := by
    rw [ambientIdeal_pivots θ ι o j hne]
    by_cases hi : i = o
    · simp [hi,incidenceRelation,incidenceWeight]
    by_cases hj : i = j
    · simp [hj,incidenceRelation,incidenceWeight,sub_ne_zero.mpr hne]
    exact Ideal.subset_span ⟨i,by simp [hi,hj],rfl⟩
  have zero : f (incidenceRelation (θ ∘ ι) o j i) = 0 :=
    (congrArg (algebraMap _ (coneChartRing θ ι o j)) (Ideal.Quotient.eq_zero_iff_mem.mpr rel)).trans (map_zero _)
  change f (productCoordinate i-C (1-w i)*productCoordinate o-C (w i)*productCoordinate j) = 0 at zero
  simp only [map_sub,map_mul,map_one] at zero
  change u i-(1-c (w i))*u o-c (w i)*u j = 0 at zero
  have wt : (c (θ (ι o))-c (θ (ι i)))*t = c (w i)*d := by
    change _ * (c δ⁻¹*d) = _
    rw [← map_sub,← mul_assoc,← map_mul]
    congr 2
    dsimp [δ,w,incidenceWeight]; field_simp; ring
  change u i = (n-c (θ (ι i)))*t
  dsimp only [d] at wt
  linear_combination zero - nt - wt

/-- Evaluation in a field at a point of the open chart extends to the
localized ambient ring, for any nonzero value of its common scale. -/
theorem coneChartSpecialize {F : Type*} [Field F] (c : ℂ →+* F) (a b : Fin h → F)
    (n t : F) (hn : θ (ι j) ≠ θ (ι o)) (ha : ∀ i, a i ≠ 0) (ht : t ≠ 0)
    (eqn : ∀ i, a i^2*b i = (n-c (θ (ι i)))*t) :
    ∃ v : coneChartRing θ ι o j →+* F, ∀ p, v (coneChartMap θ ι o j p) = eval₂Hom c (Sum.elim a b) p := by
  classical
  let f := eval₂Hom c (Sum.elim a b)
  have val (i : Fin h) : f (productCoordinate i) = (n-c (θ (ι i)))*t := by
    simpa [f,productCoordinate] using eqn i
  let I := ambientIdeal θ ι
  have ker : I ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro p ⟨k,hk,hθ,rfl⟩
    change f (∑ i, C (k i)*productCoordinate i) = 0
    rw [map_sum]
    simp only [map_mul,val,show ∀ z, f (C z) = c z from fun _ => eval₂Hom_C ..,
      ← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib]
    simp only [← map_mul,← map_sum,hk,hθ,map_zero,zero_mul,sub_self]
  let g := Ideal.Quotient.lift I f ker
  have units (x : coneChartSet θ ι o j) : IsUnit (g x.val) := by
    have sub : coneChartSet θ ι o j ≤ (IsUnit.submonoid F).comap g.toMonoidHom := by
      apply Submonoid.closure_le.mpr
      intro z hz
      rcases mem_insert.mp hz with rfl | h'
      · change IsUnit (f (productCoordinate j-productCoordinate o))
        simpa only [map_sub,val,← sub_mul,sub_sub_sub_cancel_left,isUnit_iff_ne_zero] using
          mul_ne_zero (sub_ne_zero.mpr (c.injective.ne hn.symm)) ht
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
        change IsUnit (f (X (.inl i))); simpa [f] using ha i
    exact sub x.property
  exact ⟨IsLocalization.lift (S := coneChartRing θ ι o j) units,fun p =>
    IsLocalization.lift_eq (S := coneChartRing θ ι o j) units (Ideal.Quotient.mk I p)⟩

/-- Two pivot products recover both parameters under specialization. -/
theorem coneChartParameterUnique {F : Type*} [Field F] {x y n t n' t' : F} (ne : x ≠ y)
    (ht : t ≠ 0) (hx : (n-x)*t = (n'-x)*t') (hy : (n-y)*t = (n'-y)*t') :
    n = n' ∧ t = t' := by
  have z : (x-y)*(t-t') = 0 := by linear_combination hy-hx
  have tt := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))
  subst t'
  exact ⟨sub_left_inj.mp (mul_right_cancel₀ ht hx),rfl⟩

abbrev coneChartPolynomial (h : ℕ) := Polynomial (MvPolynomial (Fin (h+1)) ℂ)

/-- Polynomial coordinates indexed by n, the h left variables, and the
extra independent scale in the outer polynomial variable. -/
def coneParameterEval {A : Type*} [CommRing A] (c : ℂ →+* A) (a : Fin h → A) (n t : A) :
    coneChartPolynomial h →+* A :=
  Polynomial.eval₂RingHom (eval₂Hom c (Fin.cases n a)) t

/-- Every cone polynomial is a quotient of parameter polynomials on the
open chart. The denominator is a unit there, including for mixed degrees. -/
theorem coneChartClear (n t : coneChartRing θ ι o j)
    (eqn : ∀ i, coneChartMap θ ι o j (productCoordinate i) =
      (n-coneChartMap θ ι o j (C (θ (ι i))))*t) (p : BiPoly h) :
    let f := coneChartMap θ ι o j
    let v := coneParameterEval (f.comp C) (fun i => f (X (.inl i))) n t
    ∃ d H, IsUnit (v d) ∧ v d * f p = v H := by
  intro f v
  let lc (i : Fin h) : coneChartPolynomial h := Polynomial.C (X i.succ)
  have vl (i : Fin h) : v (lc i) = f (X (.inl i)) := by simp [v,lc,coneParameterEval]
  have gen (k : Fin h ⊕ Fin h) : ∃ d H, IsUnit (v d) ∧ v d*f (X k) = v H := by
    cases k with
    | inl i => exact ⟨1,lc i,(map_one v ▸ isUnit_one),by rw [map_one,one_mul,vl]⟩
    | inr i =>
      refine ⟨lc i^2,Polynomial.C (X 0-C (θ (ι i)))*Polynomial.X,?_,?_⟩
      · rw [map_pow,vl]; exact (left_unit θ ι o j i).pow 2
      · rw [map_pow,vl,← map_pow,← map_mul]
        exact (eqn i).trans (by simp [v,coneParameterEval,f])
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨1,Polynomial.C (C c),(map_one v ▸ isUnit_one),by simp [v,coneParameterEval]⟩
  | add p q hp hq =>
    obtain ⟨d,H,du,he⟩ := hp
    obtain ⟨e,G,eu,ge⟩ := hq
    exact ⟨d*e,e*H+d*G,(map_mul v _ _ ▸ du.mul eu),by
      simp only [map_mul,map_add,← he,← ge]; ring⟩
  | mul_X p i hp =>
    obtain ⟨d,H,du,he⟩ := hp
    obtain ⟨e,G,eu,ge⟩ := gen i
    exact ⟨d*e,H*G,(map_mul v _ _ ▸ du.mul eu),by
      simp only [map_mul,← he,← ge]; ring⟩

/-- Evaluating the universal chart at prescribed left coordinates and two
parameters commutes with evaluation in the ambient ring. -/
theorem coneChartEvaluation {F : Type*} [Field F] (c : ℂ →+* F) (a b : Fin h → F)
    (n' t' : F) (hn : θ (ι j) ≠ θ (ι o)) (ha : ∀ i, a i ≠ 0) (ht : t' ≠ 0)
    (row : ∀ i, a i^2*b i = (n'-c (θ (ι i)))*t') (n t : coneChartRing θ ι o j)
    (eqn : ∀ i, coneChartMap θ ι o j (productCoordinate i) =
      (n-coneChartMap θ ι o j (C (θ (ι i))))*t) :
    let f := coneChartMap θ ι o j
    let e := coneParameterEval (f.comp C) (fun i => f (X (.inl i))) n t
    ∃ v : coneChartRing θ ι o j →+* F,
      (∀ p, v (f p) = eval₂Hom c (Sum.elim a b) p) ∧ v.comp e = coneParameterEval c a n' t' := by
  intro f e
  obtain ⟨v,hv⟩ := coneChartSpecialize θ ι o j c a b n' t' hn ha ht row
  have vc (z : ℂ) : v (f (C z)) = c z := (hv _).trans (eval₂Hom_C ..)
  have vv (i : Fin h) : (n'-c (θ (ι i)))*t' = (v n-c (θ (ι i)))*v t := by
    have h := congrArg v (eqn i)
    rw [map_mul,map_sub,vc,hv] at h
    simpa [productCoordinate,← row] using h
  obtain ⟨vn,vt⟩ := coneChartParameterUnique (c.injective.ne hn) ht (vv j) (vv o)
  refine ⟨v,hv,Polynomial.ringHom_ext ?_ ?_⟩
  · intro H
    simp only [RingHom.comp_apply,e,coneParameterEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    rw [map_eval₂Hom (f.comp C) (Fin.cases n (fun i => f (X (.inl i)))) v H]
    apply eval₂Hom_congr _ _ rfl
    · ext z; exact vc z
    · funext i; refine Fin.cases vn.symm (fun k => ?_) i
      exact (hv _).trans (eval₂Hom_X' ..)
  · simpa [e,coneParameterEval] using vt.symm

/-- The parameters n and the h left cone coordinates are free in the
ambient chart. Specializing the extra scale to one already detects their
polynomial relations. -/
theorem coneChartAffineInjective (hn : θ (ι j) ≠ θ (ι o)) (n t : coneChartRing θ ι o j)
    (eqn : ∀ i, coneChartMap θ ι o j (productCoordinate i) =
      (n-coneChartMap θ ι o j (C (θ (ι i))))*t) :
    let f := coneChartMap θ ι o j
    Function.Injective (eval₂Hom (f.comp C) (Fin.cases n (fun i => f (X (.inl i))))) := by
  intro f
  let A := MvPolynomial (Fin (h+1)) ℂ
  let F := FractionRing A
  let k := algebraMap A F
  have ki : Function.Injective k := IsFractionRing.injective _ _
  let c := k.comp C
  let a (i : Fin h) := k (X i.succ)
  have ha (i) : a i ≠ 0 := (map_ne_zero_iff k ki).mpr (X_ne_zero _)
  let m := k (X 0)
  let b (i : Fin h) := (m-c (θ (ι i)))/a i^2
  have row (i : Fin h) : a i^2*b i = (m-c (θ (ι i)))*1 := by
    rw [mul_one,mul_comm]; exact div_mul_cancel₀ _ (pow_ne_zero _ (ha i))
  obtain ⟨v,_,hv⟩ := coneChartEvaluation θ ι o j c a b m 1 hn ha one_ne_zero row n t eqn
  have id : eval₂Hom c (Fin.cases m a) = k := by
    apply ringHom_ext
    · intro x; simp [c]
    · intro i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [m,a]
  apply Function.Injective.of_comp (f := v)
  intro H G eqHG
  have comm (p : A) := DFunLike.congr_fun hv (Polynomial.C p)
  simp only [RingHom.comp_apply,coneParameterEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,id] at comm
  exact ki <| (comm H).symm.trans (eqHG.trans (comm G))

/-- A principal relation in the chart parameters generates the full
evaluation kernel on the open incidence cone. -/
theorem coneChartKernelGenerator {F : Type*} [Field F] (c : ℂ →+* F) (a b : Fin h → F)
    (n' t' : F) (hn : θ (ι j) ≠ θ (ι o)) (ha : ∀ i, a i ≠ 0) (ht : t' ≠ 0)
    (row : ∀ i, a i^2*b i = (n'-c (θ (ι i)))*t') (Q : MvPolynomial (Fin (h+1)) ℂ) (qn : Q ≠ 0)
    (principal : ∀ H, coneParameterEval c a n' t' H = 0 ↔ Polynomial.C Q ∣ H) :
    ∃ G : coneChartRing θ ι o j, G ≠ 0 ∧ ∀ p, eval₂Hom c (Sum.elim a b) p = 0 ↔ G ∣ coneChartMap θ ι o j p := by
  obtain ⟨n,t,_,eqn⟩ := coneChartParameters θ ι o j hn
  let f := coneChartMap θ ι o j
  let e := coneParameterEval (f.comp C) (fun i => f (X (.inl i))) n t
  obtain ⟨v,hv,he⟩ := coneChartEvaluation θ ι o j c a b n' t' hn ha ht row n t eqn
  have comm (H) : v (e H) = coneParameterEval c a n' t' H := DFunLike.congr_fun he H
  let G := e (Polynomial.C Q)
  have gn : G ≠ 0 := by
    simpa [G,e,coneParameterEval] using
      (map_ne_zero_iff _ (coneChartAffineInjective θ ι o j hn n t eqn)).mpr qn
  have gz : v G = 0 := (comm _).trans ((principal _).mpr (dvd_refl _))
  refine ⟨G,gn,fun p => ⟨fun hp => ?_,fun dvd => ?_⟩⟩
  · obtain ⟨d,H,du,hd⟩ := coneChartClear θ ι o j n t eqn p
    have zero : v (e H) = 0 := by rw [← hd,map_mul,hv,hp,mul_zero]
    have div := map_dvd e ((principal H).mp ((comm H).symm.trans zero))
    exact (IsUnit.dvd_mul_left (a := G) (b := f p) (u := e d) du).mp (hd ▸ div)
  · have div := map_dvd v dvd
    rwa [gz,hv,zero_dvd_iff] at div

end
end SquareFreeQuintic
