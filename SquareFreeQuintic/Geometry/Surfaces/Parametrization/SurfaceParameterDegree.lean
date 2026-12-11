/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterRay
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterChart
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterField
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceBirationalProducts
import all SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterProducts
import Mathlib.Tactic

/-! The Hilbert lower bound for the parametrized image of the diagonal surface. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial Submodule Filter
open scoped Pointwise Topology
noncomputable section
local notation "R₄" => MvPolynomial (Fin 4) ℂ
local notation "Box" => diagonalParameterBox ℂ

private theorem normalizedRayRatios {K : Type*} [Field K] [Algebra ℂ K]
    (a b : Fin 5 → K) (l s : ℕ) :
    let V := (span ℂ (Set.range a))^l*(span ℂ (Set.range b))^s
    let S := Set.range (segreRayCoordinates (fun i => a i/a 0) (fun i => b i/b 0) l s)
    ∀ x∈S,∃ n : ℕ,∃ z : K,z≠0 ∧ z∈V^n ∧ z*x∈V^n := by
  intro V S
  rintro _ ⟨t,rfl⟩
  let z := a 0^l*b 0^s
  have prodMem (v : Fin 5 → K) {n : ℕ} (u : Fin n → Fin 5) :
      (∏ i,v (u i))∈(span ℂ (Set.range v))^n := by
    rw [span_pow]
    exact subset_span (Set.mem_pow_iff_prod.mpr ⟨_,fun i => ⟨u i,rfl⟩,rfl⟩)
  have rep : segreRayCoordinates (fun i => a i/a 0) (fun i => b i/b 0) l s t =
      segreRayCoordinates a b l s t / z := by
    simp [segreRayCoordinates,z,prod_div_distrib,div_mul_div_comm]
  rw [rep]
  by_cases nz : z=0
  · refine ⟨0,1,one_ne_zero,?_,?_⟩
    · rw [pow_zero]; exact Submodule.one_le.mp le_rfl
    · simp [nz]
  · refine ⟨1,z,nz,?_,?_⟩
    · rw [pow_one]
      exact mul_mem_mul ((span ℂ (Set.range a)).pow_mem_pow (subset_span ⟨0,rfl⟩) l)
        ((span ℂ (Set.range b)).pow_mem_pow (subset_span ⟨0,rfl⟩) s)
    · rw [pow_one,←mul_div_assoc,mul_div_cancel_left₀ _ nz]
      exact mul_mem_mul (prodMem a t.1) (prodMem b t.2)

/-- For every fixed rectangular twist, birationality absorbs it into a bounded
shift of the original positive ray. Both dimensions refer to the genuine coordinates. -/
theorem diagonalParameterRemoveTwist (θ A B : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (det : ∀ i j,i≠j → A i*B j-A j*B i≠0) (l s : ℕ) (hl : 0<l) (hs : 0<s) (M : ℕ) :
    let V := diagonalParameterProducts θ A B l s
    let D := diagonalSurfaceSections θ A B
    ∃ c : ℕ,∀ k,Module.finrank ℂ (Box M M * V^k) ≤ biHilbert D.1 D.2 (l*(c+k)) (s*(c+k)) := by
  intro V D
  let R := ℂ[X][X]
  let K := FractionRing R
  let e := IsScalarTower.toAlgHom ℂ R K
  have ei : Function.Injective e := IsFractionRing.injective R K
  let f := diagonalParameterChart
  let a := e ∘ D.1
  let b := e ∘ D.2
  let U := (span ℂ (Set.range a))^l*(span ℂ (Set.range b))^s
  let W := ((Box M M).map f.toLinearMap).map e.toLinearMap
  have coords : (V.map f.toLinearMap).map e.toLinearMap=U := by
    change ((diagonalParameterProducts θ A B l s).map diagonalParameterChart.toLinearMap).map _=_
    rw [diagonalParameterChartProducts]
    simp only [U,a,b,D,Submodule.map_mul,Submodule.map_pow,map_span,←Set.range_comp]
    rfl
  let T := Set.range (segreRayCoordinates (fun i => a i/a 0) (fun i => b i/b 0) l s)
  have gen : IntermediateField.adjoin ℂ T=⊤ := diagonalSurfaceGenericDegreeOne θ A B distinct det l s hl hs
  have fg : U.FG := ((fg_span (Set.finite_range a)).pow l).mul ((fg_span (Set.finite_range b)).pow s)
  have wf : W.FG := ((Module.Finite.iff_fg.mp (diagonalParameterBoxFinite (k := ℂ) M M)).map _).map _
  obtain ⟨c,bound⟩ := birationalProductRank U W fg wf T gen (normalizedRayRatios a b l s)
  have Vpow (k : ℕ) : V^k=diagonalParameterProducts θ A B (l*k) (s*k) := by
    simp only [V,diagonalParameterProducts,mul_pow,←pow_mul]
  have twisted (k : ℕ) : Module.finrank ℂ (Box M M*V^k) = Module.finrank ℂ (W*U^k) := by
    let J := Box M M*V^k
    have deg : J≤Box (M+(l*k+4*(s*k))) (M+(4*(l*k)+2*(s*k))) := by
      dsimp only [J]
      rw [Vpow]
      exact (mul_le_mul_right (diagonalParameterProductsBox θ A B (l*k) (s*k)) _).trans (boxProduct ..)
    have ch := diagonalParameterChartRank _ _ J deg
    have fr := (equivMapOfInjective e.toLinearMap ei (J.map f.toLinearMap)).finrank_eq
    have rank := ch.trans fr
    have image : (J.map f.toLinearMap).map e.toLinearMap = W*U^k := by
      dsimp only [J,W]
      rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_mul,Submodule.map_pow,coords]
    exact rank.trans (congrArg (fun H : Submodule ℂ K => Module.finrank ℂ H) image)
  have ordinary (k : ℕ) : biHilbert D.1 D.2 (l*k) (s*k)=Module.finrank ℂ (U^k : Submodule ℂ K) := by
    rw [biHilbertScaledImage e ei D.1 D.2 a b 1 1 one_ne_zero one_ne_zero
      (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm),biHilbert,biMonomialSpanPowers]
    apply congrArg (fun H : Submodule ℂ K => Module.finrank ℂ H)
    dsimp only [U]
    rw [mul_pow,←pow_mul,←pow_mul]
  exact ⟨c,fun k => (twisted k).le.trans ((bound k).trans_eq (ordinary (c+k)).symm)⟩

/-- After a fixed shift along a positive ray, twice the actual Hilbert function
dominates its predicted quadratic term at every sufficiently large multiple. -/
theorem diagonalSurfaceShiftedDegree (θ A B : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (det : ∀ i j,i≠j → A i*B j-A j*B i≠0) (l s : ℕ) (hl : 0<l) (hs : 0<s) :
    let D := diagonalSurfaceSections θ A B
    ∃ c M : ℕ,∀ k≥M,(3*l^2+26*l*s+6*s^2)*k^2 ≤ 2*biHilbert D.1 D.2 (l*(c+k)) (s*(c+k)) := by
  intro D
  obtain ⟨M,estimate⟩ := diagonalParameterRayTwist θ A B distinct det l s
  obtain ⟨c,remove⟩ := diagonalParameterRemoveTwist θ A B distinct det l s hl hs M
  refine ⟨c,M,?_⟩
  intro k hk
  let p := (l+4*s)*k
  let q := (4*l+2*s)*k
  let N := ∑ i ∈ range (l*k+s*k),diagonalBaseThreshold (l*k) (s*k) i
  let H := biHilbert D.1 D.2 (l*(c+k)) (s*(c+k))
  have rect : (p+1)*(q+1)≤(p+M+1)*(q+M+1) := Nat.mul_le_mul (by omega) (by omega)
  have bound : (p+1)*(q+1)≤H+5*N := rect.trans ((estimate k hk).trans (Nat.add_le_add_right (remove k) _))
  have length : 2*N=(l*k+s*k)*(l*k+s*k+1)+(s*k)*(s*k+1) := diagonalBaseConditionCount _ _
  have balance : 2*((p+1)*(q+1))=10*N+(3*l^2+26*l*s+6*s^2)*k^2+(5*l+2*s)*k+2 := by
    dsimp only [p,q]
    nlinarith only [length]
  change _ ≤ 2*H
  omega

end
end SquareFreeQuintic
