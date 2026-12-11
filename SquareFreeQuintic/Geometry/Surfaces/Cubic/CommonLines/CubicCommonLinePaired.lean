/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineLocal
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonPencilOrder
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonResidualNonzero
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Tactic

/-! The actual paired charts at the five common lines. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing Module OAI.QuarticPowerFree
open scoped WithZero
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- Number the coordinates of the common line at position `p` from zero. -/
def cubicCommonRotation (e : Equiv.Perm (Fin 5)) (p : Fin 5) : Equiv.Perm (Fin 5) :=
  { toFun := fun k => e (p+k)
    invFun := fun k => e.symm k-p
    left_inv := fun k => by
      change e.symm (e (p+k))-p = k
      rw [Equiv.symm_apply_apply,add_comm,add_sub_cancel_right]
    right_inv := fun k => by
      change e (p+(e.symm k-p)) = k
      rw [add_comm,sub_add_cancel,Equiv.apply_symm_apply] }

set_option maxHeartbeats 1400000 in
/-- The chart at each common line uses a specified numbering shared with
the equations of the coordinate plane sections. -/
theorem cubicCommonLineChartsOfNumbering (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0 = 3) (gen : blockField D.a = ⊤)
    (c : Fin 5 → ℂ) (live : ∀ i,c i ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (e : Equiv.Perm (Fin 5))
    (curves : ∀ p : Fin 5, 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e p),X (e (p+1))}))
    (descents : ∀ t : Fin 5, ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)),
      (∀ p,π (e p) = e (p+t)) ∧ (∀ c,τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧
      τ D.n = D.n ∧ ∀ k,σ (D.θ k) = D.θ (π k) ∧
        τ (D.a k) = D.a (π k)/D.a (π 0) ∧ τ (D.b k) = D.b (π k)/D.b (π 0))
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2) :
    ∀ p, Nonempty (CubicCommonLineChart D (cubicCommonRotation e p)) := by
  intro p
  let r := cubicCommonRotation e p
  have rotated (k : Fin 5) : r k = e (p+k) := rfl
  have line (k : Fin 5) : 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (r k),X (r (k+1))}) := by
    simpa only [rotated,add_assoc] using curves (p+k)
  obtain ⟨F,hom,_,ker,A,B,_,bnz,formula⟩ :=
    cubicCommonPlaneResidualNonzero D full mixed three c live relation r line (fun t => by
      obtain ⟨σ,τ,π,step,coeff,time,action⟩ := descents t
      refine ⟨σ,τ,π,fun k => ?_,coeff,time,action⟩
      simpa only [rotated,add_assoc] using step (p+k)) rows
  exact cubicCommonLineLocalChart D gen r c live relation F hom ker A B bnz formula

set_option maxHeartbeats 1400000 in
/-- All five local rings use the same cyclic numbering of the actual
coordinates. The left projection has degree one on function fields. -/
theorem cubicCommonLineCharts (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2)
    (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    ∃ e : Equiv.Perm (Fin 5), ∀ p, Nonempty (CubicCommonLineChart D (cubicCommonRotation e p)) := by
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨_,_,_,cut,small⟩ := rows I
  obtain ⟨gen,_⟩ := cubicLeftProjectionImage D full mixed three I cut small
  obtain ⟨_,c,live,relation⟩ := cubicCommonPairSpan D full mixed three I cut small i j ne curve
  obtain ⟨e,curves,descents⟩ := cubicCommonLineOrbitDescents D i j ne curve
  exact ⟨e,cubicCommonLineChartsOfNumbering D full mixed three gen c live relation e curves descents rows⟩

/-- Among the five nonzero right coordinates, one of maximal valuation
normalizes all the right ratios into a DVR of the actual function field. -/
theorem cubicRightRatiosInDvr (D : Branch K) (R : Type)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] :
    ∃ (q : Fin 5) (y : Fin 5 → R), y q = 1 ∧
      ∀ i, algebraMap R K (y i) = D.b i / D.b q := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  obtain ⟨q,_,hq⟩ := exists_max_image univ (v ∘ D.b) univ_nonempty
  have bound (i : Fin 5) : v (D.b i / D.b q) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (show 0 < v (D.b q) from
      pos_iff_ne_zero.mpr (fun hz => (D.unitCoords q).2 ((map_eq_zero v).mp hz)))).mpr
      (hq i (mem_univ i))
  choose y hy using fun i => IsDiscreteValuationRing.exists_lift_of_le_one (bound i)
  refine ⟨q,y,IsFractionRing.injective R K ?_,hy⟩
  rw [hy,map_one,div_self (D.unitCoords q).2]

/-- Right ratios in the DVR at one of the five common lines. -/
theorem cubicCommonLineRightRatios (D : Branch K) {r : Equiv.Perm (Fin 5)}
    (C : CubicCommonLineChart D r) :
    ∃ (q : Fin 5) (y : Fin 5 → C.R), y q = 1 ∧
      ∀ i, algebraMap C.R K (y i) = D.b i / D.b q :=
  cubicRightRatiosInDvr D C.R

/-- The five products vanish to order at least two at every common line,
with either block normalized in the actual function field. -/
theorem cubicCommonLineProductSquare (D : Branch K) (time : Transcendental ℂ D.n)
    {r : Equiv.Perm (Fin 5)} (C : CubicCommonLineChart D r)
    (q : Fin 5) (y : Fin 5 → C.R)
    (right : ∀ i, algebraMap C.R K (y i) = D.b i / D.b q) (k : Fin 5) :
    (C.left k)^2*y k ∈ (maximalIdeal C.R)^2 := by
  let g : C.R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ C.R K
  obtain ⟨N,L,_,_,eqs⟩ := cubicCommonPairedPencil D time (r 4) q g
    (IsFractionRing.injective _ _) C.left y C.ratios right
  have square := (cubicCommonPencilFixedSquare D.θ C.left y N L eqs (r 0) (r 1)
    (D.distinct.ne (r.injective.ne (by decide)))).2 _
    ((C.support (r 0)).mpr (Or.inl rfl)) ((C.support (r 1)).mpr (Or.inr rfl))
  rw [←eqs]
  apply square
  exact (Ideal.span {N,L}).sub_mem (Ideal.subset_span (by simp))
    ((Ideal.span {N,L}).mul_mem_left _ (Ideal.subset_span (by simp)))

/-- Setting the two cone scales to the inverse pivots annihilates the
actual image ideal in every ring that contains the normalized ratios. -/
theorem coneScaleKernelLePairedEvaluation {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Branch K) (p q : Fin 5) (f : R →ₐ[ℂ] K) (inj : Function.Injective f)
    (x y : Fin 5 → R) (left : ∀ i,f (x i) = D.a i/D.a p)
    (right : ∀ i,f (y i) = D.b i/D.b q) :
    RingHom.ker (coneScaleEval D.a D.b) ≤ (RingHom.ker (aeval (Sum.elim x y)).toRingHom) := by
  let g := eval₂Hom (RingHom.id K) (fun j : Bool => if j then (D.b q)⁻¹ else (D.a p)⁻¹)
  have fac : f.toRingHom.comp (aeval (Sum.elim x y)).toRingHom = g.comp (coneScaleEval D.a D.b) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp [coneScaleEval,g]
    · rintro (i|i)
      · simpa [coneScaleEval,g,div_eq_mul_inv] using left i
      · simpa [coneScaleEval,g,div_eq_mul_inv] using right i
  intro P hz
  apply inj
  change f (aeval (Sum.elim x y) P) = f 0
  change (f.toRingHom.comp (aeval (Sum.elim x y)).toRingHom) P = _
  change coneScaleEval D.a D.b P = 0 at hz
  rw [fac,RingHom.comp_apply,hz,map_zero,map_zero]

end
end SquareFreeQuintic

