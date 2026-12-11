/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.FiniteBlockHilbert
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceRightProjectionField
public import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! The right endpoint of a retained triple at fixed left degree. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Submodule Module
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem chooseRightLimit (a s : ℕ) :
    Tendsto (fun n : ℕ => 2*((a*n+s).choose 2:ℝ)/(n:ℝ)^2) atTop (𝓝 ((a:ℝ)^2)) := by
  apply (quadraticLimit ((a:ℝ)^2) ((2*(s:ℝ)-1)*a) ((s:ℝ)*((s:ℝ)-1))).congr
  intro n
  simp only [Nat.cast_choose_two,Nat.cast_add,Nat.cast_mul]
  ring

/-- At fixed left degree `l+2`, the paired image has right Hilbert
leading coefficient `2*l` after multiplying the Hilbert function by two.
This holds at any second degree of the actual bihomogeneous equation. -/
theorem pairedFixedRightHilbertLimit (D : Branch K) (I : Fin 3 ↪ Fin 5)
    {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s) :
    Tendsto (fun n : ℕ => 2*(biHilbert (D.a ∘ I) (D.b ∘ I) (l+2) n:ℝ)/(n:ℝ)^2)
      atTop (𝓝 (2*(l:ℝ))) := by
  let a := ((l+4).choose 2:ℝ)
  let b := ((l+2).choose 2:ℝ)
  have diff : a-b-5=2*(l:ℝ) := by
    simp only [a,b,Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat]
    ring
  apply (quadraticLimit (2*(l:ℝ)) (3*a-b-6*(3-2*s)+(1-2*s))
    (2*a-6*(2-s)*(1-s)+(1-s)*(-s))).congr'
  filter_upwards [eventually_ge_atTop (1+s:ℕ)] with n hn
  have h1 : 1 ≤ n := by omega
  have hs : s ≤ n := by omega
  have boxes : (biHilbert (D.a ∘ I) (D.b ∘ I) (l+2) n:ℝ)=
      a*((n+2).choose 2:ℝ)-b*((n+1).choose 2:ℝ)
        -6*((n-s+2).choose 2:ℝ)+((n-s+1).choose 2:ℝ) := by
    rw [pairedHilbertFunction D 2 l s (Or.inl rfl) I P hp]
    have hl : l ≤ l+2 := by omega
    have h2 : 2 ≤ l+2 := by omega
    have hls : 2+l ≤ l+2 := by omega
    norm_num [pairedCuts,coneCutDifference,coneBoxCount,h1,hs,hn,hl,h2,hls,
      show l+2-2+2=l+2 by omega,show l+2-l+2=4 by omega,
      show l+2-(2+l)+2=2 by omega,show n-1+2=n+1 by omega,
      show n-(1+s)+2=n-s+1 by omega,a,b,show Nat.choose 4 2=6 by decide]
    ring
  rw [boxes,←diff]
  simp only [Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hs]
  ring


set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The right endpoint of the paired equation, multiplied by the actual
degree of the paired projection, is bounded by the degree of the
retained right ratios on the original branch. -/
theorem pairedRightProjectionRank {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s) :
    let E := blockField D.b
    let b : Fin 3 → E := adjoinedCoordinate D.b ∘ I
    let F : IntermediateField ℂ E := surfaceRatioField b
    2*(finrank (pairedField D I) K*l) ≤ finrank F E * finrank E K := by
  classical
  intro E b F
  let C := pairedField D I
  obtain ⟨finE,finF,cone⟩ := surfaceRightProjectionFields D full I
  let _ : FiniteDimensional E K := finE
  let _ : FiniteDimensional F E := finF
  let _ : FiniteDimensional C K := pairedProjectionFinite D 2 I full.1 full.2.1
  let g := E.val.comp F.val
  have inc : F.map E.val ≤ C := by
    change (IntermediateField.adjoin ℂ (Set.range (fun i => b i/b 0))).map E.val ≤ C
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,0,rfl⟩)
  let f : F →ₐ[ℂ] C := g.codRestrict C.toSubalgebra (fun x => inc ⟨F.val x,x.property,rfl⟩)
  let _ : Algebra F K := g.toRingHom.toAlgebra
  let fc : Algebra F C := f.toRingHom.toAlgebra
  let _ : Algebra F C := fc
  let _ : Module F C := @Algebra.toModule F C _ _ fc
  let _ : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower F C K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower ℂ F C := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let _ : FiniteDimensional F K := FiniteDimensional.trans F E K
  let embed : C →ₗ[F] K := {
    toFun := C.val
    map_add' := map_add C.val
    map_smul' := fun r x => by
      change C.val (f r*x) = g r*C.val x
      rw [map_mul]
      rfl
  }
  let _ : FiniteDimensional F C := FiniteDimensional.of_injective embed C.val.injective
  let a (i : Fin 3) : C := ⟨D.a (I i)/D.a (I 0), IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,0,rfl⟩)⟩
  let y : Fin 3 → F := adjoinedCoordinate (fun i => b i/b 0)
  let U := span ℂ (Set.range a)
  let V := span ℂ (Set.range y)
  have yi : b 0 ≠ 0 := fun h => (D.unitCoords (I 0)).2 (congrArg Subtype.val h)
  have yOne : y 0 = 1 := Subtype.ext (div_self yi)
  obtain ⟨c,upper⟩ := @finiteBlockHilbertUpper F C _ _ _ _ _ _ _ 3
    (U^(l+2)) ((fg_span (Set.finite_range a)).pow _) y 0 yOne (adjoinedCoordinateGenerates _)
  have image (n : ℕ) : (V^n : Submodule ℂ F).map f.toLinearMap=(span ℂ (Set.range (f ∘ y)))^n := by
    rw [Submodule.map_pow,Submodule.map_span,←Set.range_comp]
    rfl
  have compare (n : ℕ) :
      biHilbert (D.a ∘ I) (D.b ∘ I) (l+2) n ≤ finrank F C*((c+n+2).choose 2) := by
    have h := upper n
    change finrank ℂ (U^(l+2)*(V^n : Submodule ℂ F).map f.toLinearMap : Submodule ℂ C) ≤
      finrank F C*finrank ℂ (V^(c+n) : Submodule ℂ F) at h
    rw [image,surfaceRatioHilbert b yi cone,←biMonomialSpanPowers] at h
    have scale := biHilbertScaledImage C.val C.val.injective a (f ∘ y) (D.a ∘ I) (D.b ∘ I)
      (D.a (I 0))⁻¹ (D.b (I 0))⁻¹ (inv_ne_zero (D.unitCoords _).1) (inv_ne_zero (D.unitCoords _).2)
      (fun j => div_eq_inv_mul (D.a (I j)) (D.a (I 0))) (fun j => div_eq_inv_mul (D.b (I j)) (D.b (I 0))) (l+2) n
    change biHilbert a (f ∘ y) (l+2) n ≤ _ at h
    rwa [scale] at h
  let e := finrank F C
  have lim : Tendsto (fun n : ℕ => 2*((e*((c+n+2).choose 2):ℕ):ℝ)/(n:ℝ)^2)
      atTop (𝓝 (e:ℝ)) := by
    have h := (chooseRightLimit 1 (c+2)).const_mul (e:ℝ)
    convert h using 1
    · funext n
      rw [one_mul,show c+n+2=n+(c+2) by omega]
      push_cast
      ring
    · simp
  have order := le_of_tendsto_of_tendsto (pairedFixedRightHilbertLimit D I hp) lim (by
    filter_upwards with n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast Nat.mul_le_mul_left 2 (compare n))
  have degree : 2*l ≤ e := by exact_mod_cast order
  calc
    2*(finrank C K*l) = (2*l)*finrank C K := by ring
    _ ≤ finrank F C * finrank C K := Nat.mul_le_mul_right _ degree
    _ = finrank F K := Module.finrank_mul_finrank F C K
    _ = _ := (Module.finrank_mul_finrank F E K).symm

end
end SquareFreeQuintic
