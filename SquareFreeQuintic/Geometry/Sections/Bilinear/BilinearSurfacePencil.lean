/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearLaurentRows
import Mathlib.Tactic

/-! The one-shared-ratio version of the Laurent pencil. Setting
coefficients of the unused shared index to zero embeds the
surface support problem into the threefold classification. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial TauCeti
noncomputable section

/-- In a triple, positions 0,1,2 contain x,y,1. The β-row and
column in the Laurent classification have zero coefficients. -/
def bilinearSurfaceRows (P : BiPoly 3) (q : Fin 3 → ℂ) : BilinearChartRows :=
  let c (i j : Fin 3) := q i * bilinearSectionCoefficient P (i,j)
  { incoming := ![c 2 1,c 0 1,0]
    shared := fun p => (![![c 2 2,c 2 0,0],![c 0 2,c 0 0,0],![0,0,0]] : Fin 3 → Fin 3 → ℂ) p.1 p.2
    diagonal := c 1 1
    outgoing := ![c 1 2,c 1 0,0] }

/-- A two-index external support in the surface rows is a two-index
support of the actual bilinear form. Nonzero row weights can be removed
coefficient by coefficient. -/
theorem bilinearSurfacePairSection (P : BiPoly 3) (hp : bidegree P 1 1) (q : Fin 3 → ℂ)
    (hq : ∀ i, q i ≠ 0) (pair : bilinearPairSupport (bilinearSurfaceRows P q)) :
    ∃ i : Fin 3, i ≠ 1 ∧
      let term (j k : Fin 3) := MvPolynomial.C (bilinearSectionCoefficient P (j,k)) *
        MvPolynomial.X (.inl k) * MvPolynomial.X (.inr j)
      P = term i i + term i 1 + term 1 i + term 1 1 := by
  obtain ⟨k,edges,inside⟩ := pair
  let select (k : Fin 3) := (![2,0,0] : Fin 3 → Fin 3) k
  have ne (k : Fin 3) : select k ≠ 1 := by fin_cases k <;> decide
  refine ⟨select k,ne k,bilinearSectionRestrictPair P hp _ _ (ne k) ?_⟩
  have incoming (i : Fin 3) := edges i
  have shared (i j : Fin 3) := inside (i,j)
  have E₀ := incoming 0
  have E₁ := incoming 1
  have S₀₀ := shared 0 0
  have S₀₁ := shared 0 1
  have S₁₀ := shared 1 0
  have S₁₁ := shared 1 1
  intro i j outside
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [select] at outside <;>
    norm_num [bilinearSurfaceRows,hq] at E₀ E₁ S₀₀ S₀₁ S₁₀ S₁₁ <;> tauto

/-- Coefficients of the cleared pencil in the added coordinate, in descending
degree. The other two projective coordinates are the shared ratio x and 1. -/
def bilinearSurfaceCoefficients {k : Type*} [Field k] [Algebra ℂ k] (P : BiPoly 3)
    (q : Fin 3 → ℂ) (x : k) : Fin 4 → k :=
  let c (i j : Fin 3) := algebraMap ℂ k (q i * bilinearSectionCoefficient P (i,j))
  ![c 2 1 + c 0 1 / x^2, c 2 2 + c 2 0*x + c 0 2/x^2 + c 0 0/x,
    c 1 1, c 1 2 + c 1 0*x]

private def surfaceLaurentCoefficients (s : BilinearChartRows) : Fin 4 → LaurentRing ℂ (Fin 2) :=
  ![bilinearLaurentRow (-2) s.incoming, bilinearMiddleRow s.shared,
    AddMonoidAlgebra.single 0 s.diagonal, bilinearLaurentRow 1 s.outgoing]

/-- Extend the shared coefficient field by a free β. The Laurent support
classification applies there, and all four rows come from the original
field because their β entries vanish. -/
private theorem surfaceLaurentEmbedding {k : Type*} [Field k] [Algebra ℂ k] (x : k)
    (tr : Transcendental ℂ x) :
    let R := LaurentRing ℂ (Fin 2)
    let j := algebraMap R (FractionRing R)
    ∃ g : FractionRing R →+* RatFunc k, ∀ (P : BiPoly 3) (q : Fin 3 → ℂ) (i : Fin 4),
      g (j (surfaceLaurentCoefficients (bilinearSurfaceRows P q) i)) =
        RatFunc.C (bilinearSurfaceCoefficients P q x i) := by
  intro R j
  let e := (aeval (R := ℂ) x).toRingHom
  have ei : Function.Injective e := transcendental_iff_injective.mp tr
  let π := (algebraMap k[X] (RatFunc k)).comp (mapRingHom e)
  have πi : Function.Injective π := (IsFractionRing.injective _ _).comp (Polynomial.map_injective _ ei)
  let t : FractionRing ℂ[X][X] →+* RatFunc k := IsFractionRing.lift πi
  obtain ⟨f,hf⟩ := bilinearSharedEmbedding
  let m := algebraMap ℂ[X][X] (FractionRing ℂ[X][X])
  have lift (p : ℂ[X][X]) : t (m p) = π p := IsFractionRing.lift_algebraMap πi p
  have cx : t (m (C X)) = RatFunc.C x := by simp [lift,π,e]
  have cb : t (m X) = RatFunc.X := by simp [lift,π,e]
  have cc (c : ℂ) : t (algebraMap ℂ (FractionRing ℂ[X][X]) c) = RatFunc.C (algebraMap ℂ k c) := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X][X] (FractionRing ℂ[X][X])]
    change t (m (C (C c))) = _
    simp [lift,π,e]
  let g := t.comp f
  let h := g.comp j
  have term (s : Fin 2 →₀ ℤ) (c : ℂ) : h (AddMonoidAlgebra.single s c) =
      RatFunc.C (algebraMap ℂ k c) * (RatFunc.C x)^(s 0) * RatFunc.X^(s 1) := by
    change t (f (j _)) = _
    rw [hf,map_mul,map_mul,map_zpow₀,map_zpow₀,cc,cx,cb]
  refine ⟨g,fun P q i => ?_⟩
  change h _ = _
  fin_cases i <;>
    norm_num [surfaceLaurentCoefficients,bilinearSurfaceCoefficients,bilinearSurfaceRows,
      bilinearLaurentRow,bilinearMiddleRow,bilinearDirectionExponent,Fintype.sum_prod_type,
      Fin.sum_univ_three,term,Finsupp.single_apply,div_eq_mul_inv]
  ring

/-- The reduced polynomial commutes with an injective change of coefficient
ring, including the three possible nontrivial structural powers of y. -/
private theorem mapReducedSurface {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (a b c d : R) :
    (bilinearReducedPencil a b c d).map f = bilinearReducedPencil (f a) (f b) (f c) (f d) := by
  classical
  simp only [bilinearReducedPencil,ne_eq,map_eq_zero_iff f hf]
  split_ifs <;> simp [bilinearCubic]

/-- Separable external fibre over the one-ratio shared field itself. -/
theorem bilinearSurfaceReducedSeparable {k : Type*} [Field k] [Algebra ℂ k] (P : BiPoly 3)
    (q : Fin 3 → ℂ) (x : k) (tr : Transcendental ℂ x)
    (hp : ¬ bilinearPairSupport (bilinearSurfaceRows P q)) :
    let c := bilinearSurfaceCoefficients P q x
    (bilinearReducedPencil (c 0) (c 1) (c 2) (c 3)).Separable := by
  intro c
  let s := bilinearSurfaceRows P q
  let a := surfaceLaurentCoefficients s
  let j := algebraMap (LaurentRing ℂ (Fin 2)) (FractionRing (LaurentRing ℂ (Fin 2)))
  obtain ⟨g,hg⟩ := surfaceLaurentEmbedding x tr
  let h := g.comp j
  have hi : Function.Injective h := g.injective.comp (IsFractionRing.injective _ _)
  have eqn (i : Fin 4) : h (a i) = RatFunc.C (c i) := hg P q i
  have sep := (bilinearReducedSeparable s.incoming s.outgoing s.shared s.diagonal hp).map (f := g)
  rw [Polynomial.map_map] at sep
  change ((bilinearReducedPencil (a 0) (a 1) (a 2) (a 3)).map h).Separable at sep
  rw [mapReducedSurface h hi,eqn,eqn,eqn,eqn] at sep
  rwa [← mapReducedSurface RatFunc.C RatFunc.C_injective, Polynomial.separable_map] at sep

def bilinearSurfacePolynomial {k : Type*} [Field k] [Algebra ℂ k]
    (P : BiPoly 3) (q : Fin 3 → ℂ) (x : k) : k[X] :=
  let c := bilinearSurfaceCoefficients P q x
  bilinearCubic (c 0) (c 1) (c 2) (c 3)

/-- Nonzero weights preserve the four row supports. The shared ratio is
transcendental, so a row cannot vanish through cancellation of distinct powers. -/
theorem bilinearSurfaceRowZero {k : Type*} [Field k] [Algebra ℂ k] (P : BiPoly 3)
    (q : Fin 3 → ℂ) (hq : ∀ i, q i ≠ 0) (x : k) (tr : Transcendental ℂ x) (i : Fin 4) :
    bilinearSurfaceCoefficients P q x i = 0 ↔ bilinearSurfaceCoefficients P (fun _ => 1) x i = 0 := by
  obtain ⟨g,hg⟩ := surfaceLaurentEmbedding x tr
  let j := algebraMap (LaurentRing ℂ (Fin 2)) (FractionRing (LaurentRing ℂ (Fin 2)))
  have refl (w : Fin 3 → ℂ) : bilinearSurfaceCoefficients P w x i = 0 ↔
      surfaceLaurentCoefficients (bilinearSurfaceRows P w) i = 0 := by
    rw [← map_eq_zero_iff RatFunc.C RatFunc.C_injective,← hg, map_eq_zero_iff g g.injective]
    exact map_eq_zero_iff j (IsFractionRing.injective _ _)
  rw [refl,refl]
  fin_cases i <;> simp [surfaceLaurentCoefficients,bilinearLaurentRowZero _ (by decide : (-2:ℤ) ≠ 0),
      bilinearLaurentRowZero 1 one_ne_zero,bilinearMiddleRowZero,bilinearSurfaceRows,hq,
      Fin.forall_fin_succ,Prod.forall]

/-- In the one-ratio field every zero of the quotient, including infinity,
has order at most one. A common structural power cancels in both charts. -/
theorem bilinearSurfaceExternalOrders {k : Type*} [Field k] [Algebra ℂ k] (P : BiPoly 3)
    (q : Fin 3 → ℂ) (hq : ∀ i, q i ≠ 0) (x : k) (tr : Transcendental ℂ x)
    (hw : ¬ bilinearPairSupport (bilinearSurfaceRows P q))
    (hu : ¬ bilinearPairSupport (bilinearSurfaceRows P fun _ => 1)) :
    let raw := fun w => bilinearSurfacePolynomial P w x
    let j := algebraMap k[X] (RatFunc k)
    raw (fun _ => 1) ≠ 0 ∧ ∀ p : Place k (RatFunc k), p.ord (j (raw q) / j (raw (fun _ => 1))) ≤ 1 := by
  classical
  intro raw j
  let c w := bilinearSurfaceCoefficients P w x
  let red w := bilinearReducedPencil (c w 0) (c w 1) (c w 2) (c w 3)
  let e w := bilinearCoordinatePower (c w 1) (c w 2) (c w 3)
  let u : Fin 3 → ℂ := fun _ => 1
  have sw : (red q).Separable := bilinearSurfaceReducedSeparable P q x tr hw
  have su : (red u).Separable := bilinearSurfaceReducedSeparable P u x tr hu
  have z (i) : c q i = 0 ↔ c u i = 0 := bilinearSurfaceRowZero P q hq x tr i
  have shift : e q = e u := by simp only [e,bilinearCoordinatePower,ne_eq,z]
  have eqn (w) : raw w = X^(e w)*red w := bilinearReducedFactorization ..
  have dg : (raw q).natDegree = (raw u).natDegree := by
    change (bilinearCubic (c q 0) (c q 1) (c q 2) (c q 3)).natDegree =
      (bilinearCubic (c u 0) (c u 1) (c u 2) (c u 3)).natDegree
    simp only [bilinearCubicDegree,ne_eq,z]
  rw [eqn q,eqn u,natDegree_mul (pow_ne_zero _ X_ne_zero) sw.ne_zero,
    natDegree_mul (pow_ne_zero _ X_ne_zero) su.ne_zero,shift,add_right_inj] at dg
  change raw u ≠ 0 ∧ _
  refine ⟨eqn u ▸ mul_ne_zero (pow_ne_zero _ X_ne_zero) su.ne_zero,fun p => ?_⟩
  change p.ord (j (raw q) / j (raw u)) ≤ 1
  rw [eqn q,eqn u,shift,map_mul,map_mul,mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero))]
  exact externalSectionOrder _ _ sw (by omega) su.ne_zero p

/-- At the added root, its two low coefficients vanish. At weight one the
constant coefficient detects each of the two outgoing matrix entries. -/
theorem bilinearSurfaceComplementary {k : Type*} [Field k] [Algebra ℂ k] (P : BiPoly 3)
    (q : Fin 3 → ℂ) (hq : q 1 = 0) (x : k) (tr : Transcendental ℂ x)
    (row : bilinearSectionCoefficient P (1,2) ≠ 0 ∨ bilinearSectionCoefficient P (1,0) ≠ 0) :
    X^2 ∣ bilinearSurfacePolynomial P q x ∧
    (bilinearSurfacePolynomial P (fun _ => 1) x).coeff 0 ≠ 0 := by
  constructor
  · let c := bilinearSurfaceCoefficients P q x
    refine ⟨C (c 0)*X+C (c 1),?_⟩
    change bilinearCubic (c 0) (c 1) (c 2) (c 3) = _
    simp only [bilinearCubic,show c 2 = 0 by simp [c,bilinearSurfaceCoefficients,hq],
      show c 3 = 0 by simp [c,bilinearSurfaceCoefficients,hq],map_zero,zero_mul,add_zero]
    ring
  · obtain ⟨g,hg⟩ := surfaceLaurentEmbedding x tr
    let u : Fin 3 → ℂ := fun _ => 1
    have eqn := hg P u 3
    intro z
    have zd : bilinearSurfaceCoefficients P u x 3 = 0 := by
      simpa [bilinearSurfacePolynomial,bilinearCubic,coeff_zero_eq_eval_zero,u] using z
    rw [zd,map_zero,map_eq_zero_iff g g.injective] at eqn
    have zr := (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp eqn
    change bilinearLaurentRow 1 (bilinearSurfaceRows P u).outgoing = 0 at zr
    have all := (bilinearLaurentRowZero 1 one_ne_zero _).mp zr
    rcases row with h | h
    · exact h (by simpa [bilinearSurfaceRows,u] using all 0)
    · exact h (by simpa [bilinearSurfaceRows,u] using all 1)

/-- Evaluate the cleared cubic on any triple of actual nonzero directions.
The common factor is independent of the row weights. -/
theorem bilinearSurfaceEval {k L : Type*} [Field k] [Field L] [Algebra ℂ k] (f : k →+* L)
    (P : BiPoly 3) (hp : bidegree P 1 1) (q : Fin 3 → ℂ) (x : k) (a : Fin 3 → L)
    (ha : ∀ i, a i ≠ 0) (hx : f x = a 0/a 2) :
    let φ := f.comp (algebraMap ℂ k)
    let y := a 1/a 2
    eval₂ f y (bilinearSurfacePolynomial P q x) =
      y^2 * a 2 * MvPolynomial.eval₂Hom φ (Sum.elim a (fun i => φ (q i)/(a i)^2)) P := by
  intro φ y
  conv_rhs => rw [bilinearSectionExpansion P hp]
  simp only [bilinearSurfacePolynomial,bilinearCubic,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
    map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,Fin.sum_univ_three,bilinearSurfaceCoefficients,y,φ,RingHom.comp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    map_add,map_div₀,map_pow,hx]
  simp [Matrix.vecHead,Matrix.vecTail,hx]
  field_simp [ha]
  ring

end
end SquareFreeQuintic
