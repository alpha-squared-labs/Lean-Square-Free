/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneNetChart
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneAffineNetDegree
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Submodule
noncomputable section
variable {k : Type*} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
private theorem idealSpanPower {R : Type*} [CommRing R] [Algebra k R] (W : Submodule k R) (s : ℕ) :
    Ideal.span ((W^s : Submodule k R) : Set R) = (Ideal.span (W : Set R))^s := by
  open scoped Pointwise in
  have powers (S : Set R) : (Ideal.span S)^s=Ideal.span (S^s) := by
    induction s with
    | zero => rw [pow_zero,pow_zero,Ideal.one_eq_top]; exact Ideal.span_singleton_one.symm
    | succ s ih => rw [pow_succ,pow_succ S,ih,Ideal.span_mul_span]
  rw [Submodule.pow_eq_span_pow_set,powers]
  exact Submodule.span_span_of_tower k R _

/-- A uniform degree bound for all powers of a plane net in a single chart.
The codimension is the dimension of the quotient by the ordinary affine
base-ideal power. Both section blocks keep their original degrees. -/
theorem planeNetPowerCodimension (a b : k) (V : Submodule k (MvPolynomial (Fin 3) k)) {h : ℕ}
    (degree : V ≤ homogeneousSubmodule (Fin 3) k h) (hp : 0<h)
    (F G : MvPolynomial (Fin 3) k) (fv : F∈V) (gv : G∈V)
    (avoid : ∀ z : Fin 3 → k, z≠0 → eval z F=0 → eval z G=0 → z 0+a*z 1+b*z 2≠0)
    (n s : ℕ) (sp : 0<s) (large : 2*(h*s)≤n) :
    let φ := planeBezoutChart a b
    let I := Ideal.span ((V.map φ.toLinearMap) : Set (MvPolynomial (Fin 2) k))
    Module.Finite k (MvPolynomial (Fin 2) k ⧸ I^s) ∧
    Module.finrank k (homogeneousSubmodule (Fin 3) k n*V^s : Submodule k _) +
      Module.finrank k (MvPolynomial (Fin 2) k ⧸ I^s) = (n+h*s+2).choose 2 := by
  intro φ I
  let W := V.map φ.toLinearMap
  let d := h*s
  have dp : 0<d := Nat.mul_pos hp sp
  let P := homogeneousSubmodule (Fin 3) k n*V^s
  have power : V^s ≤ homogeneousSubmodule (Fin 3) k d := by
    rw [←homogeneousSubmodule_one_pow (σ := Fin 3) (R := k) h] at degree
    rw [←homogeneousSubmodule_one_pow (σ := Fin 3) (R := k) d,show d=h*s from rfl,pow_mul]
    exact pow_le_pow_left' degree _
  have scaled : W^s ≤ restrictTotalDegree (Fin 2) k d := by
    rw [← (planeBezoutChartPiece a b d).1]
    change (V.map φ.toLinearMap)^s≤_
    rw [←Submodule.map_pow]
    exact Submodule.map_mono power
  have df : (F^s).IsHomogeneous d := power (V.pow_mem_pow fv s)
  have dg : (G^s).IsHomogeneous d := power (V.pow_mem_pow gv s)
  have noInf (z) (zn : z≠0) (fx : eval z (F^s)=0) (gx : eval z (G^s)=0) := avoid z zn
    (eq_zero_of_pow_eq_zero (map_pow (eval z) F s ▸ fx)) (eq_zero_of_pow_eq_zero (map_pow (eval z) G s ▸ gx))
  obtain ⟨du,dv,tops⟩ := planePairAtInfinity a b df dg dp dp noInf
  have fmem : φ (F^s)∈W^s := by rw [map_pow]; exact W.pow_mem_pow ⟨F,fv,rfl⟩ _
  have gmem : φ (G^s)∈W^s := by rw [map_pow]; exact W.pow_mem_pow ⟨G,gv,rfl⟩ _
  have fn : φ (F^s)≠0 := by intro zero; change (φ (F^s)).totalDegree=d at du; rw [zero,totalDegree_zero] at du; omega
  have codim := planeAffineNetCodimension (W^s) scaled _ _ fmem gmem fn du dv tops large
  rw [idealSpanPower W s] at codim
  obtain ⟨finite,affine⟩ := codim
  refine ⟨finite,?_⟩
  have psub : P≤homogeneousSubmodule (Fin 3) k (n+d) := (mul_le_mul_right power _).trans (homogeneousSubmodule_mul ..)
  let ev := φ.toLinearMap.comp P.subtype
  have inj : Function.Injective ev := fun x y e => Subtype.ext
    ((planeBezoutChartPiece a b (n+d)).2 (psub x.property) (psub y.property) e)
  have rank := LinearMap.finrank_range_of_inj inj
  rw [show ev.range=P.map φ.toLinearMap by dsimp only [ev]; rw [LinearMap.range_comp,Submodule.range_subtype]] at rank
  dsimp only [P] at rank
  rw [Submodule.map_mul,Submodule.map_pow,(planeBezoutChartPiece a b n).1] at rank
  rw [TauCeti.finrank_restrictTotalDegree,Fintype.card_fin] at affine
  change Module.finrank k P+_=(n+d+2).choose 2
  rw [←rank]; exact affine

end
end SquareFreeQuintic
