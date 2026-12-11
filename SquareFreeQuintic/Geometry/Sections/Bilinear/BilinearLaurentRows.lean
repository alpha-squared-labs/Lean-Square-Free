/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearSection
public import SquareFreeQuintic.Geometry.Sections.SectionPlaces
import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import Mathlib.Tactic

/-! The Laurent rows of a bilinear section in the shared field ℂ(x,β). -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial TauCeti
noncomputable section

/-- Embed the Laurent fraction field used in the support classification in
the shared function field of the two charts, taking its monomials to x,β. -/
theorem bilinearSharedEmbedding :
    let k := FractionRing ℂ[X][X]
    let m := algebraMap ℂ[X][X] k
    let R := LaurentRing ℂ (Fin 2)
    ∃ f : FractionRing R →+* k, ∀ e : Fin 2 →₀ ℤ, ∀ c : ℂ,
      f (algebraMap R (FractionRing R) (AddMonoidAlgebra.single e c)) =
        algebraMap ℂ k c * (m (C X))^(e 0) * (m X)^(e 1) := by
  intro k m R
  have inj : Function.Injective m := IsFractionRing.injective _ _
  have xn : m (C X) ≠ 0 := (map_eq_zero_iff m inj).not.mpr (C_ne_zero.mpr X_ne_zero)
  have bn : m X ≠ 0 := (map_eq_zero_iff m inj).not.mpr X_ne_zero
  let x : Fin 2 → kˣ := ![Units.mk0 _ xn,Units.mk0 _ bn]
  let toL := (LaurentRing.aeval (R := ℂ) x).toRingHom
  have embed : Function.Injective toL := by
    apply (LaurentRing.aeval_injective_iff x).mpr
    let e := (MvPolynomial.finSuccEquiv ℂ 1).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))
    let swap := MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
    let g := m.comp (swap.trans e).toRingEquiv.toRingHom
    have eqn : (MvPolynomial.aeval (R := ℂ) (fun i => (x i : k))).toRingHom = g := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change MvPolynomial.aeval _ (MvPolynomial.C c) = m ((swap.trans e) (algebraMap ℂ _ c))
        rw [MvPolynomial.aeval_C,AlgEquiv.commutes]
        exact IsScalarTower.algebraMap_apply ℂ ℂ[X][X] k c
      · intro i
        fin_cases i <;> simp [g,swap,e,x,MvPolynomial.finSuccEquiv_X_zero,
          Polynomial.mapAlgEquiv]
        rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide,MvPolynomial.finSuccEquiv_X_succ,map_C]
        simp [MvPolynomial.uniqueAlgEquiv_apply]
    change Function.Injective (MvPolynomial.aeval (R := ℂ) (fun i => (x i : k))).toRingHom
    rw [eqn]
    exact inj.comp (swap.trans e).injective
  refine ⟨IsFractionRing.lift embed,fun e c => ?_⟩
  rw [IsFractionRing.lift_algebraMap]
  change LaurentRing.aeval x (AddMonoidAlgebra.single e c) = _
  rw [LaurentRing.aeval_single,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two,x,Algebra.smul_def,mul_assoc]


/-- The Laurent cubic agrees with the cleared polynomial evaluated by the
branch charts. Clearing the two shared parameters contributes the same
nonzero scalar to each member of the pencil. -/
theorem bilinearExternalPolynomial (P : BiPoly 4) (hp : bidegree P 1 1) (q : Fin 4 → ℂ)
    (f : LaurentRing ℂ (Fin 2) →+* FractionRing ℂ[X][X]) :
    let k := FractionRing ℂ[X][X]
    let m := algebraMap ℂ[X][X] k
    let x := m (C X)
    let β := m X
    let w := bilinearSectionRows P q
    (∀ e : Fin 2 →₀ ℤ, ∀ c : ℂ, f (AddMonoidAlgebra.single e c) = algebraMap ℂ k c * x^(e 0) * β^(e 1)) →
    (externalParameterPolynomial P (fun _ => 1) q 1 1).map m =
      C (β^2*x^2) * (bilinearCubic (bilinearLaurentRow (-2) w.incoming) (bilinearMiddleRow w.shared)
        (AddMonoidAlgebra.single 0 w.diagonal) (bilinearLaurentRow 1 w.outgoing)).map f := by
  intro k m x β w term
  let φ := algebraMap ℂ k
  have inj : Function.Injective m := IsFractionRing.injective _ _
  have xn : x ≠ 0 := (map_eq_zero_iff m inj).not.mpr (C_ne_zero.mpr X_ne_zero)
  have bn : β ≠ 0 := (map_eq_zero_iff m inj).not.mpr X_ne_zero
  have inner : eval₂RingHom φ x = m.comp C := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [coe_eval₂RingHom,eval₂_C]
      exact IsScalarTower.algebraMap_apply ℂ ℂ[X][X] k c
    · simp [x]
  have outer : eval₂RingHom (eval₂RingHom φ x) β = m := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [inner]
    · simp [β]
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : k)).infinite_compl.mono
  intro y hy
  change y ≠ 0 at hy
  have val := externalParameterPolynomial_eval₂ φ P hp (fun _ => 1) q (fun _ => one_ne_zero)
    1 x y β xn hy bn
  rw [outer] at val
  change eval y _ = eval y _
  rw [eval_map,val,eval_mul,eval_C,eval_map]
  conv_lhs => rw [bilinearSectionExpansion P hp]
  simp only [map_sum,MvPolynomial.eval₂Hom_C,map_mul,
    map_one,one_mul,mul_one,bilinearCubic,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
    bilinearLaurentRow,bilinearMiddleRow,term]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_four,w,bilinearSectionRows,bilinearShared,
    bilinearDirectionExponent,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    map_mul,Finsupp.zero_apply,φ]
  norm_num [term,Finsupp.single_apply]
  field_simp [hy,xn,bn]
  ring

theorem bilinearCubicDegree {k : Type*} [Field k] [DecidableEq k] (a b c d : k) :
    (bilinearCubic a b c d).natDegree = (if a ≠ 0 then 3 else if b ≠ 0 then 2 else if c ≠ 0 then 1 else 0) := by
  classical
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · simp [bilinearCubic,ha,hb,hc]
      · simp [bilinearCubic,ha,hb,hc]
    · simp [bilinearCubic,ha,hb]; compute_degree <;> simp [hb]
  · simp [bilinearCubic,ha]; compute_degree <;> simp [ha]

/-- Nonzero row weights leave the zero pattern of all four coefficients
unchanged, hence also the upper and lower y-degrees. -/
theorem bilinearExternalWidth (P : BiPoly 4) (q : Fin 4 → ℂ) (hq : ∀ i, q i ≠ 0)
    {k : Type*} [Field k] (f : LaurentRing ℂ (Fin 2) →+* k) (hf : Function.Injective f) :
    let raw (w : BilinearChartRows) := (bilinearCubic (bilinearLaurentRow (-2) w.incoming)
      (bilinearMiddleRow w.shared) (AddMonoidAlgebra.single 0 w.diagonal) (bilinearLaurentRow 1 w.outgoing)).map f
    let shift (w : BilinearChartRows) := bilinearCoordinatePower (bilinearMiddleRow w.shared)
      (AddMonoidAlgebra.single 0 w.diagonal) (bilinearLaurentRow 1 w.outgoing)
    let w := bilinearSectionRows P q
    let u := bilinearSectionRows P (fun _ => 1)
    (raw w).natDegree = (raw u).natDegree ∧ shift w = shift u := by
  classical
  intro raw shift w u
  have a : bilinearLaurentRow (-2) w.incoming = 0 ↔ bilinearLaurentRow (-2) u.incoming = 0 := by
    simp [bilinearLaurentRowZero _ (by decide : (-2 : ℤ) ≠ 0),w,u,bilinearSectionRows,hq]
  have b : bilinearMiddleRow w.shared = 0 ↔ bilinearMiddleRow u.shared = 0 := by
    simp [bilinearMiddleRowZero,w,u,bilinearSectionRows,hq]
  have c : (AddMonoidAlgebra.single 0 w.diagonal : LaurentRing ℂ (Fin 2)) = 0 ↔
      (AddMonoidAlgebra.single 0 u.diagonal : LaurentRing ℂ (Fin 2)) = 0 := by
    simp [w,u,bilinearSectionRows,hq]
  have d : bilinearLaurentRow 1 w.outgoing = 0 ↔ bilinearLaurentRow 1 u.outgoing = 0 := by
    simp [bilinearLaurentRowZero 1 one_ne_zero,w,u,bilinearSectionRows,hq]
  constructor
  · have mapCubic (a b c d : LaurentRing ℂ (Fin 2)) :
        (bilinearCubic a b c d).map f = bilinearCubic (f a) (f b) (f c) (f d) := by simp [bilinearCubic]
    simp only [raw,mapCubic,bilinearCubicDegree,ne_eq,map_eq_zero_iff f hf,a,b,c]
  · simp only [shift,bilinearCoordinatePower,ne_eq,b,c,d]
    split_ifs <;> rfl

/-- After cancelling the same structural y-power in both members, the
external quotient has zeros of order at most one at every place of the
shared function field, including infinity. -/
theorem bilinearExternalOrders (P : BiPoly 4) (hp : bidegree P 1 1) (q : Fin 4 → ℂ)
    (hq : ∀ i, q i ≠ 0) (hw : ¬ bilinearPairSupport (bilinearSectionRows P q))
    (hu : ¬ bilinearPairSupport (bilinearSectionRows P fun _ => 1)) :
    let k := FractionRing ℂ[X][X]
    let m := algebraMap ℂ[X][X] k
    let F := (externalParameterPolynomial P (fun _ => 1) q 1 1).map m
    let B := (externalParameterPolynomial P (fun _ => 1) (fun _ => 1) 1 1).map m
    B ≠ 0 ∧ ∀ p : Place k (RatFunc k),
      p.ord (algebraMap k[X] (RatFunc k) F / algebraMap k[X] (RatFunc k) B) ≤ 1 := by
  intro k m F B
  let R := LaurentRing ℂ (Fin 2)
  let j := algebraMap R (FractionRing R)
  obtain ⟨g,term⟩ := bilinearSharedEmbedding
  let f := g.comp j
  have fi : Function.Injective f := g.injective.comp (IsFractionRing.injective _ _)
  let w := bilinearSectionRows P q
  let u := bilinearSectionRows P fun _ => 1
  let A (s : BilinearChartRows) := bilinearLaurentRow (-2) s.incoming
  let M (s : BilinearChartRows) := bilinearMiddleRow s.shared
  let G (s : BilinearChartRows) : R := AddMonoidAlgebra.single 0 s.diagonal
  let D (s : BilinearChartRows) := bilinearLaurentRow 1 s.outgoing
  let raw (s : BilinearChartRows) := (bilinearCubic (A s) (M s) (G s) (D s)).map f
  let red (s : BilinearChartRows) := (bilinearReducedPencil (A s) (M s) (G s) (D s)).map f
  let e (s : BilinearChartRows) := bilinearCoordinatePower (M s) (G s) (D s)
  have shape (s) : raw s = X^(e s)*red s := by
    simp only [raw,bilinearReducedFactorization,Polynomial.map_mul,Polynomial.map_pow,map_X,e,red]
  have sep (s : BilinearChartRows) (hs : ¬ bilinearPairSupport s) : (red s).Separable := by
    have h := bilinearReducedSeparable s.incoming s.outgoing s.shared s.diagonal hs
    simpa only [Polynomial.map_map] using h.map (f := g)
  have sw := sep w hw
  have su := sep u hu
  obtain ⟨dg,es⟩ := bilinearExternalWidth P q hq f fi
  change (raw w).natDegree = (raw u).natDegree at dg
  change e w = e u at es
  have deg : (red w).natDegree = (red u).natDegree := by
    rwa [shape w,shape u,natDegree_mul (pow_ne_zero _ X_ne_zero) sw.ne_zero,
      natDegree_mul (pow_ne_zero _ X_ne_zero) su.ne_zero,es,add_right_inj] at dg
  let scale := (m X)^2*(m (C X))^2
  let den : k[X] := C scale*X^(e u)
  have den0 : den ≠ 0 := by
    have mn (p : ℂ[X][X]) := (map_eq_zero_iff m (IsFractionRing.injective _ _) (x := p)).not
    have : scale ≠ 0 := mul_ne_zero (pow_ne_zero _ ((mn _).mpr X_ne_zero)) (pow_ne_zero _ ((mn _).mpr (C_ne_zero.mpr X_ne_zero)))
    exact mul_ne_zero (C_ne_zero.mpr this) (pow_ne_zero _ X_ne_zero)
  have H (q' : Fin 4 → ℂ) :
      (externalParameterPolynomial P (fun _ => 1) q' 1 1).map m =
        C scale * raw (bilinearSectionRows P q') :=
    bilinearExternalPolynomial P hp q' f term
  have F' : F = den*red w := by
    change _ = C scale * X^(e u) * red w
    rw [show F = _ from H q,show bilinearSectionRows P q = w from rfl,shape,es,mul_assoc]
  have B' : B = den*red u := by
    change _ = C scale * X^(e u) * red u
    rw [show B = _ from H _,show (bilinearSectionRows P fun _ => 1) = u from rfl,shape,mul_assoc]
  rw [F',B']
  refine ⟨mul_ne_zero den0 su.ne_zero,fun p => ?_⟩
  let embed := algebraMap k[X] (RatFunc k)
  change p.ord (embed (den*red w) / embed (den*red u)) ≤ 1
  have dn : embed den ≠ 0 := RatFunc.algebraMap_ne_zero den0
  rw [map_mul embed den (red w),map_mul embed den (red u),mul_div_mul_left (embed (red w)) (embed (red u)) dn]
  exact externalSectionOrder _ _ sw (by omega) su.ne_zero p

end
end SquareFreeQuintic
