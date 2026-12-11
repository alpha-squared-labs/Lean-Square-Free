/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonRightMultiplicity
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonRightMultiplicity
import Mathlib.Tactic

/-! A ratio of two time sections on the actual cubic function field. -/

@[expose] public section
namespace SquareFreeQuintic

open IsLocalRing
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The ratio of two root-value members of the time pencil. -/
def cubicTimeRatio (D : Branch K) (i j : Fin 5) : K :=
  (D.n-algebraMap ℂ K (D.θ i))/(D.n-algebraMap ℂ K (D.θ j))

/-- Divisibility of the two products in a chart extends the actual time
ratio to that chart. The local representative is the product quotient. -/
theorem cubicTimeRatioOfDvd {R : Type} [CommRing R] [Algebra ℂ R]
    (D : Branch K) (time : Transcendental ℂ D.n) (p q : Fin 5)
    (g : R →ₐ[ℂ] K) (inj : Function.Injective g) (x y : Fin 5 → R)
    (left : ∀ i,g (x i) = D.a i/D.a p) (right : ∀ i,g (y i) = D.b i/D.b q)
    (i j : Fin 5) (dvd : (x j)^2*y j ∣ (x i)^2*y i) :
    ∃ z : R,g z = cubicTimeRatio D i j ∧ (x i)^2*y i = ((x j)^2*y j)*z := by
  obtain ⟨N,L,hL,hN,eqs⟩ := cubicCommonPairedPencil D time p q g inj x y left right
  have eval (k : Fin 5) : g ((x k)^2*y k) = (D.n-algebraMap ℂ K (D.θ k))*g L := by
    rw [←eqs,map_sub,map_mul,hN,AlgHom.commutes,sub_mul]
  have nz : D.n-algebraMap ℂ K (D.θ j) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    apply time
    rw [eq]
    exact isAlgebraic_algebraMap _
  obtain ⟨z,hz⟩ := dvd
  refine ⟨z,?_,hz⟩
  have h := congrArg g hz
  rw [map_mul g ((x j)^2*y j) z,eval i,eval j] at h
  apply mul_right_cancel₀ (mul_ne_zero nz hL)
  calc
    g z*((D.n-algebraMap ℂ K (D.θ j))*g L) =
        (D.n-algebraMap ℂ K (D.θ i))*g L := by rw [mul_comm,h]
    _ = cubicTimeRatio D i j*((D.n-algebraMap ℂ K (D.θ j))*g L) := by
      rw [←mul_assoc,cubicTimeRatio,div_mul_cancel₀ _ nz]

/-- At a common line with the given right orders, the square of the left coordinate times its
matching right coordinate generates `m^2` if the left coordinate is a unit or vanishes first. -/
theorem cubicCommonTimeProductIdeal (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (six : d 1 = 6)
    (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    (t p : Fin 5) (before : p ≠ t-1) (C : CubicCommonLineChart D (cubicCommonRotation e p))
    (q : Fin 5) (y : Fin 5 → C.R) (pivot : y q = 1)
    (ratios : ∀ i,algebraMap C.R K (y i) = D.b i/D.b q) :
    Ideal.span {((C.left (e t))^2*y (e t))} = (maximalIdeal C.R)^2 := by
  have right := cubicCommonRightCoordinateIdeal D full mixed six e known t p C q y pivot ratios
  by_cases eq : p = t
  · subst t
    have unit : IsUnit (y (e p)) := Ideal.span_singleton_eq_top.mp (by simpa using right)
    have uniform : Ideal.span {C.left (e p)} = maximalIdeal C.R := by
      simpa only [cubicCommonRotation,Equiv.coe_fn_mk,add_zero] using C.uniformizer
    rw [Ideal.span_singleton_mul_right_unit unit,←Ideal.span_singleton_pow,uniform]
  · have unit : IsUnit (C.left (e t)) := notMem_maximalIdeal.mp
      ((leftVanishingAt D e p t C).not.mpr (fun h => h.elim before eq))
    rw [Ideal.span_singleton_mul_left_unit (unit.pow 2),right,ite_eq_right (not_or.mpr ⟨before,eq⟩)]

/-- If the denominator has the known exact order on a common line, the
time ratio is regular there. When the numerator is the first coordinate,
its residue there is nonzero. -/
theorem cubicCommonTimeRatioAtSixOnLine (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (six : d 1 = 6)
    (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    (i j p : Fin 5) (before : p ≠ j-1) (C : CubicCommonLineChart D (cubicCommonRotation e p))
    (q : Fin 5) (y : Fin 5 → C.R) (pivot : y q = 1)
    (ratios : ∀ k,algebraMap C.R K (y k) = D.b k/D.b q) :
    ∃ z : C.R,algebraMap C.R K z = cubicTimeRatio D (e i) (e j) ∧ (i = p → IsUnit z) := by
  let A := (C.left (e i))^2*y (e i)
  let B := (C.left (e j))^2*y (e j)
  have den : Ideal.span {B} = (maximalIdeal C.R)^2 :=
    cubicCommonTimeProductIdeal D full mixed six e known j p before C q y pivot ratios
  have hm : A ∈ Ideal.span {B} := den.symm ▸
    cubicCommonLineProductSquare D full.2.2.2 C q y ratios (e i)
  let g : C.R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ C.R K
  obtain ⟨z,hz,hDiv⟩ := cubicTimeRatioOfDvd D full.2.2.2 ((cubicCommonRotation e p) 4) q g
    (IsFractionRing.injective _ _) C.left y C.ratios ratios (e i) (e j) (Ideal.mem_span_singleton.mp hm)
  refine ⟨z,hz,fun eq => ?_⟩
  have hp : p ≠ i-1 := by
    rw [eq]
    intro h
    have one := eq_sub_iff_add_eq.mp h
    exact (by decide : (0 : Fin 5) ≠ 1) (add_left_cancel (by simpa only [add_zero] using one.symm))
  have num : Ideal.span {A} = (maximalIdeal C.R)^2 :=
    cubicCommonTimeProductIdeal D full mixed six e known i p hp C q y pivot ratios
  have bnz : B ≠ 0 := by
    have coord (k : Fin 5) : C.left k ≠ 0 := by
      intro h
      have val := C.ratios k
      rw [h,map_zero] at val
      exact div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1 val.symm
    have right (k : Fin 5) : y k ≠ 0 := by
      intro h
      have val := ratios k
      rw [h,map_zero] at val
      exact div_ne_zero (D.unitCoords _).2 (D.unitCoords _).2 val.symm
    exact mul_ne_zero (pow_ne_zero 2 (coord _)) (right _)
  have mem : B ∈ Ideal.span {A} := (den.trans num.symm) ▸ Ideal.mem_span_singleton_self B
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp mem
  apply isUnit_iff_dvd_one.mpr
  refine ⟨v,mul_left_cancel₀ bnz ?_⟩
  change B*1 = B*(z*v)
  change A = B*z at hDiv
  rw [mul_one,←mul_assoc,←hDiv,←hv]

end
end SquareFreeQuintic
