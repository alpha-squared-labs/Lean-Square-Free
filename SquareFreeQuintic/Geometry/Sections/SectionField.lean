/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic

/-! The coordinates (x, β, y) in the two direction charts. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- Substitute x, β, y, in that order from the coefficient ring outwards. -/
def sectionChartEval {A : Type*} [CommRing A] (φ : ℂ →+* A) (x β y : A) : ℂ[X][X][X] →+* A :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom φ x) β) y

theorem sectionChartEval_comp {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (φ : ℂ →+* A) (x β y : A) :
    f.comp (sectionChartEval φ x β y) = sectionChartEval (f.comp φ) (f x) (f β) (f y) := by
  ext <;> simp [sectionChartEval]

/-- After inverting the reference cone coordinate, setting it to one splits
the inclusion of the three direction variables. Hence evaluation at the
normalized generic point is injective for any nonzero rescalings. -/
theorem sectionChartEval_injective {K : Type*} [Field K] [Algebra ℂ K] (a : Fin 4 → K)
    (ha : AlgebraicIndependent ℂ (fun i => C (a i)*X)) (z : Fin 4 → ℂ)
    (hz : ∀ i, z i ≠ 0) (ha₂ : a 2 ≠ 0) :
    let φ := algebraMap ℂ K
    let u (i : Fin 4) := (φ (z 2)/a 2)*a i/φ (z i)
    Function.Injective (sectionChartEval φ (u 0) (u 3) (u 1)) := by
  intro φ u
  let R := MvPolynomial (Fin 4) ℂ
  let ref : R := MvPolynomial.X 2
  let L := Localization.Away ref
  let j := algebraMap R L
  let inv : L := IsLocalization.Away.invSelf ref
  let c := j.comp MvPolynomial.C
  let v (i : Fin 4) := c (z 2 / z i) * j (MvPolynomial.X i) * inv
  let inc := sectionChartEval c (v 0) (v 3) (v 1)
  let T := ℂ[X][X][X]
  let scalar : ℂ →+* T := C.comp (C.comp C)
  let vars : Fin 4 → T := ![C (C X),X,1,C X]
  let e := MvPolynomial.eval₂Hom scalar (fun i => scalar (z i / z 2) * vars i)
  have eunit : e ref = 1 := by simp [e,ref,vars,hz]
  let s : L →+* T := IsLocalization.Away.lift ref (eunit ▸ isUnit_one : IsUnit (e ref))
  have sj (p : R) : s (j p) = e p := IsLocalization.Away.lift_eq _ _ _
  have isinv : j ref * inv = 1 := IsLocalization.Away.mul_invSelf ref
  have si : s inv = 1 := by simpa only [map_mul,sj,eunit,one_mul,map_one] using congrArg s isinv
  have sc : s.comp c = scalar := by
    apply RingHom.ext; intro q
    change s (j (MvPolynomial.C q)) = _
    rw [sj]; exact MvPolynomial.eval₂Hom_C _ _ _
  have sv (i : Fin 4) : s (v i) = vars i := by
    change s (c _ * j _ * inv) = _
    rw [map_mul,map_mul,← RingHom.comp_apply s c,sc,sj,si,mul_one]
    rw [show e (MvPolynomial.X i) = _ from MvPolynomial.eval₂Hom_X' _ _ i]
    rw [← mul_assoc,← map_mul,div_mul_div_cancel₀ (hz i),div_self (hz 2),map_one,one_mul]
  have leftInv : s.comp inc = RingHom.id T := by
    refine (sectionChartEval_comp (A := L) (B := T) s c (v 0) (v 3) (v 1)).trans ?_
    rw [sc,sv,sv,sv]
    ext <;> simp [sectionChartEval,vars,scalar]; rfl
  have incl : Function.Injective inc :=
    Function.Injective.of_comp (f := s) (show Function.Injective (s.comp inc) by rw [leftInv]; exact Function.injective_id)
  let h := algebraMap K[X] (RatFunc K)
  let g := h.comp (MvPolynomial.aeval (R := ℂ) (fun i => C (a i)*X)).toRingHom
  have gi : Function.Injective g :=
    (IsFractionRing.injective _ _).comp (algebraicIndependent_iff_injective_aeval.mp ha)
  have gu : IsUnit (g ref) := isUnit_iff_ne_zero.mpr ((injective_iff_map_eq_zero' g).mp gi ref |>.not.mpr (MvPolynomial.X_ne_zero 2))
  let t : L →+* RatFunc K := IsLocalization.Away.lift ref gu
  have tj (p : R) : t (j p) = g p := IsLocalization.Away.lift_eq _ _ _
  have ti : Function.Injective t := by
    apply IsLocalization.injective_of_map_algebraMap_zero L (M := Submonoid.powers ref) t
    intro p hp
    rw [show t (algebraMap R L p) = g p from tj p] at hp
    rw [(injective_iff_map_eq_zero' g).mp gi p |>.mp hp,map_zero]
  let k := h.comp C
  have tc : t.comp c = k.comp φ := by
    apply RingHom.ext; intro q
    change t (j (MvPolynomial.C q)) = _
    rw [tj]
    change h (MvPolynomial.aeval _ (MvPolynomial.C q)) = _
    rw [MvPolynomial.aeval_C]; rfl
  have tv (i : Fin 4) : t (v i) = k (u i) := by
    apply mul_right_cancel₀ gu.ne_zero
    have unit : t inv * g ref = 1 := by simpa only [map_mul,tj,map_one,mul_comm] using congrArg t isinv
    rw [show t (v i) = (t.comp c) (z 2 / z i) * g (MvPolynomial.X i) * t inv by simp only [v,map_mul,tj,RingHom.comp_apply],tc,
      mul_assoc,unit,mul_one]
    have gx (m : Fin 4) : g (MvPolynomial.X m) = k (a m) * h X := by
      change h (MvPolynomial.aeval _ (MvPolynomial.X m)) = _
      rw [MvPolynomial.aeval_X,map_mul]; rfl
    change k (φ _) * g (MvPolynomial.X i) = k (u i) * g (MvPolynomial.X 2)
    rw [gx,gx,← mul_assoc,← mul_assoc,← map_mul,← map_mul]
    congr 2
    simp only [u,map_div₀]
    field_simp [ha₂, (map_ne_zero φ).mpr (hz i)]
  have eval : t.comp inc = k.comp (sectionChartEval φ (u 0) (u 3) (u 1)) := by
    refine (sectionChartEval_comp (A := L) (B := RatFunc K) t c (v 0) (v 3) (v 1)).trans ?_
    rw [sectionChartEval_comp k,tc,tv,tv,tv]
  apply Function.Injective.of_comp (f := k)
  change Function.Injective (k.comp _)
  rw [← eval]
  exact ti.comp incl

/-- Embed a three-variable polynomial in the rational function field over
the two shared parameters. -/
def sectionChartPolynomial : ℂ[X][X][X] →+* RatFunc (FractionRing ℂ[X][X]) :=
  (algebraMap (FractionRing ℂ[X][X])[X] _).comp (mapRingHom (algebraMap ℂ[X][X] _))

/-- An injective polynomial substitution extends to the rational function
field. Clearing the coefficient denominators justifies the second lift. -/
theorem sectionChartLift {K : Type*} [Field K] (φ : ℂ →+* K) (x β y : K)
    (inj : Function.Injective (sectionChartEval φ x β y)) :
    ∃ f : RatFunc (FractionRing ℂ[X][X]) →+* K, f.comp sectionChartPolynomial = sectionChartEval φ x β y := by
  let R := ℂ[X][X]
  let k := FractionRing R
  let g := eval₂RingHom (eval₂RingHom φ x) β
  have gi : Function.Injective g := by
    intro p q h
    apply C_injective (R := R)
    apply inj
    simpa [sectionChartEval,g] using h
  let b : k →+* K := IsFractionRing.lift gi
  have comp : b.comp (algebraMap R k) = g := RingHom.ext (IsFractionRing.lift_algebraMap gi)
  let v := eval₂RingHom b y
  have ev (p : R[X]) : v (p.map (algebraMap R k)) = sectionChartEval φ x β y p := by
    change eval₂ b y (map _ p) = _
    rw [eval₂_map,comp]; rfl
  have vi : Function.Injective v := by
    apply (injective_iff_map_eq_zero v).mpr
    intro p hp
    apply (IsFractionRing.integerNormalization_eq_zero_iff (A := R)).mp
    apply (injective_iff_map_eq_zero _).mp inj
    rw [← ev]
    obtain ⟨d,_,hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    rw [hd,Algebra.smul_def,map_mul,hp,mul_zero]
  exact ⟨IsFractionRing.lift vi, RingHom.ext fun p =>
    (IsFractionRing.lift_algebraMap vi _).trans (ev p)⟩

/-- Two direction charts with the same x and β induce a transition fixing
every element of the shared rational function field. -/
theorem sectionChartTransition {K : Type*} [Field K] (φ : ℂ →+* K) (x β y y' : K)
    (f g : RatFunc (FractionRing ℂ[X][X]) ≃+* K)
    (hf : f.toRingHom.comp sectionChartPolynomial = sectionChartEval φ x β y)
    (hg : g.toRingHom.comp sectionChartPolynomial = sectionChartEval φ x β y') :
    let k := FractionRing ℂ[X][X]
    ∃ e : RatFunc k ≃ₐ[k] RatFunc k, ∀ a, f (e a) = g a := by
  intro k
  let scalar := algebraMap k (RatFunc k)
  have base : f.toRingHom.comp scalar = g.toRingHom.comp scalar := by
    apply IsFractionRing.ringHom_ext (A := ℂ[X][X])
    intro p
    have hc : sectionChartPolynomial (C p) = scalar (algebraMap ℂ[X][X] k p) := by
      simp [sectionChartPolynomial,scalar,k,RatFunc.algebraMap_eq_C]
    change f _ = g _
    rw [← hc]
    have he₁ := DFunLike.congr_fun hf (C p)
    have he₂ := DFunLike.congr_fun hg (C p)
    exact he₁.trans ((by simp [sectionChartEval] : sectionChartEval φ x β y (C p) =
      sectionChartEval φ x β y' (C p)).trans he₂.symm)
  let e : RatFunc k ≃ₐ[k] RatFunc k := AlgEquiv.ofCommutes (g.trans f.symm) fun c => f.injective (by
      change f (f.symm (g (scalar c))) = f (scalar c)
      rw [f.apply_symm_apply]
      exact (DFunLike.congr_fun base c).symm)
  exact ⟨e,fun a => f.apply_symm_apply _⟩

end
end SquareFreeQuintic
