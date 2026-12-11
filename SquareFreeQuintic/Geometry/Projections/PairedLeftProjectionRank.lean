/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.FiniteBlockHilbert
public import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceRightProjectionField
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceRightProjectionField
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! The degree of the actual left triple. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Submodule Module
open scoped Topology
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- For each sufficiently large fixed right degree, the leading coefficient
of the normalized left Hilbert function of the paired image is `s`. -/
theorem pairedFixedLeftHilbertLimit (D : Branch K) (I : Fin 3 ↪ Fin 5)
    {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s) (b : ℕ) (hb : s+1 ≤ b) :
    Tendsto (fun m : ℕ => 2*(biHilbert (D.a ∘ I) (D.b ∘ I) m b:ℝ)/(m:ℝ)^2)
      atTop (𝓝 (s:ℝ)) := by
  let A := ((b+2).choose 2:ℝ)
  let B := ((b+1).choose 2:ℝ)
  let C := ((b-s+2).choose 2:ℝ)
  let E := ((b-s+1).choose 2:ℝ)
  have hs : s ≤ b := by omega
  have top : A-B-C+E=(s:ℝ) := by
    simp only [A,B,C,E,Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hs]
    ring
  apply (quadraticLimit (s:ℝ) (3*A+B-(3-2*l)*C-(2*l+1)*E)
    (2*A-(2-l)*(1-l)*C+l*(l+1)*E)).congr'
  filter_upwards [eventually_ge_atTop (l+2)] with m hm
  have hm2 : 2 ≤ m := by omega
  have hl : l ≤ m := by omega
  have boxes : (biHilbert (D.a ∘ I) (D.b ∘ I) m b:ℝ)=
      A*((m+2).choose 2:ℝ)-B*(m.choose 2:ℝ)
        -C*((m-l+2).choose 2:ℝ)+E*((m-l).choose 2:ℝ) := by
    rw [pairedHilbertFunction D 2 l s (Or.inl rfl) I P hp]
    simp [pairedCuts,coneCutDifference,coneBoxCount,A,B,C,E,hm2,hl,hs,
      show 2+l ≤ m by omega,show 1+s ≤ b by omega,
      show 1 ≤ b by omega,show m-2+2=m by omega, show b-1+2=b+1 by omega,
      show m-(2+l)+2=m-l by omega,show b-(1+s)+2=b-s+1 by omega]
    ring
  rw [boxes,←top]
  simp only [Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hl]
  ring

/-- The retained left ratios give a plane and the original branch is finite
over their function field. -/
theorem surfaceLeftTripleFinite (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) :
    FiniteDimensional (surfaceRatioField (D.a ∘ I)) K ∧
      AlgebraicIndependent ℂ (fun i => Polynomial.C (D.a (I i))*Polynomial.X) := by
  classical
  let F := surfaceRatioField (D.a ∘ I)
  let S := Finset.univ.map I
  let idx (i : Fin 3) : S := ⟨I i,Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have cone := ((branchCoordinates D D.a (Or.inl rfl) 2 full.2.1).1 S (by simp [S])).comp idx
    (fun _ _ eq => I.injective (congrArg Subtype.val eq))
  have ai := surfaceTripleRatioIndependent (D.a ∘ I) (D.unitCoords (I 0)).1 cone
  let a := adjoinedCoordinate (fun i => D.a (I i)/D.a (I 0))
  have independent : AlgebraicIndependent ℂ (fun i : Fin 2 => a i.succ) :=
    AlgebraicIndependent.of_comp F.val ai
  have dim : Algebra.trdeg ℂ F = 2 := by
    apply le_antisymm
    · exact (trdeg_le_of_injective F.val F.val.injective).trans full.1.le
    · change (2:Cardinal) ≤ Algebra.trdeg ℂ
        ↥(IntermediateField.adjoin ℂ (Set.range (fun i : Fin 3 => D.a (I i)/D.a (I 0))))
      simpa only [Cardinal.mk_fintype,Fintype.card_fin,Cardinal.lift_id,Nat.cast_ofNat] using
        independent.lift_cardinalMk_le_trdeg
  let _ : Algebra.EssFiniteType ℂ K := IntermediateField.fg_top_iff.mp (D.generated ▸
    IntermediateField.fg_adjoin_of_finite ((Set.finite_range D.a).union (Set.finite_range D.b)))
  exact ⟨finiteOfSameTrdeg 2 dim full.1,cone⟩

private theorem shiftedPlaneHilbertLimit (e c : ℕ) :
    Tendsto (fun m : ℕ => 2*((e*((c+m+2).choose 2):ℕ):ℝ)/(m:ℝ)^2) atTop (𝓝 (e:ℝ)) := by
  apply (quadraticLimit (e:ℝ) (e*(2*(c:ℝ)+3)) (e*((c:ℝ)+2)*((c:ℝ)+1))).congr
  intro m
  simp only [Nat.cast_mul,Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The degree `q_I` is the degree of the original surface function
field over the ratios of the three retained left coordinates. -/
theorem pairedLeftProjectionRank (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s) :
    finrank (surfaceRatioField (D.a ∘ I)) K = finrank (pairedField D I) K*s := by
  classical
  let F := surfaceRatioField (D.a ∘ I)
  let C := pairedField D I
  obtain ⟨finF,cone⟩ := surfaceLeftTripleFinite D full I
  let _ : FiniteDimensional F K := finF
  let _ : FiniteDimensional C K := pairedProjectionFinite D 2 I full.1 full.2.1
  have inc : F ≤ C := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,0,rfl⟩)
  let f := IntermediateField.inclusion inc
  let fc : Algebra F C := f.toRingHom.toAlgebra
  let _ : Algebra F C := fc
  let _ : Module F C := @Algebra.toModule F C _ _ fc
  let _ : IsScalarTower F C K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower ℂ F C := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let embed : C →ₗ[F] K := {
    toFun := C.val
    map_add' := map_add C.val
    map_smul' := fun r x => by
      change C.val (f r*x) = F.val r*C.val x
      rw [map_mul]
      rfl
  }
  let _ : FiniteDimensional F C := FiniteDimensional.of_injective embed C.val.injective
  let a : Fin 3 → F := adjoinedCoordinate (fun i => D.a (I i)/D.a (I 0))
  let b (i : Fin 3) : C := ⟨D.b (I i)/D.b (I 0),IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,0,rfl⟩)⟩
  let V := span ℂ (Set.range a)
  let U := span ℂ (Set.range b)
  have na := (D.unitCoords (I 0)).1
  have nb := (D.unitCoords (I 0)).2
  have aOne : a 0 = 1 := Subtype.ext (div_self na)
  have bOne : b 0 = 1 := Subtype.ext (div_self nb)
  have gen : IntermediateField.adjoin F (Set.range b) = ⊤ := by
    let T := IntermediateField.adjoin F (Set.range b)
    have contains : C ≤ (T.restrictScalars ℂ).map C.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
      · refine ⟨algebraMap F C (a i/a j),T.algebraMap_mem _,?_⟩
        change (D.a (I i)/D.a (I 0))/(D.a (I j)/D.a (I 0))=_
        exact div_div_div_cancel_right₀ na _ _
      · refine ⟨b i/b j,T.div_mem (IntermediateField.subset_adjoin F _ ⟨i,rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨j,rfl⟩),?_⟩
        change (D.b (I i)/D.b (I 0))/(D.b (I j)/D.b (I 0))=_
        exact div_div_div_cancel_right₀ nb _ _
    apply top_unique
    intro x _
    obtain ⟨z,hz,same⟩ := contains x.property
    exact (C.val.injective (show C.val z=C.val x from same)) ▸ hz
  let e := finrank F C
  let n := max (s+1) (e-1)
  obtain ⟨c,upper⟩ := @finiteBlockHilbertUpper F C _ _ _ _ _ _ _ 3
    (U^n) ((fg_span (Set.finite_range b)).pow n) a 0 aOne (adjoinedCoordinateGenerates _)
  have dimPlane (m : ℕ) : finrank ℂ (V^m : Submodule ℂ F)=(m+2).choose 2 :=
    surfaceRatioHilbert (D.a ∘ I) na cone m
  have dimProduct (m : ℕ) :
      finrank ℂ ((V^m : Submodule ℂ F).map f.toLinearMap * U^n : Submodule ℂ C) =
        biHilbert (D.a ∘ I) (D.b ∘ I) m n := by
    rw [Submodule.map_pow,Submodule.map_span,←Set.range_comp,←biMonomialSpanPowers]
    exact biHilbertScaledImage C.val C.val.injective (f ∘ a) b (D.a ∘ I) (D.b ∘ I)
      (D.a (I 0))⁻¹ (D.b (I 0))⁻¹ (inv_ne_zero na) (inv_ne_zero nb)
      (fun j => div_eq_inv_mul (D.a (I j)) (D.a (I 0)))
      (fun j => div_eq_inv_mul (D.b (I j)) (D.b (I 0))) m n
  have bounds (m : ℕ) : e*((m+2).choose 2) ≤ biHilbert (D.a ∘ I) (D.b ∘ I) m n ∧
      biHilbert (D.a ∘ I) (D.b ∘ I) m n ≤ e*((c+m+2).choose 2) := by
    let _ : Module.Finite ℂ (V^m : Submodule ℂ F) :=
      Module.Finite.of_fg ((fg_span (Set.finite_range a)).pow m)
    have lo := @finiteBlockHilbertLower F C _ _ _ _ _ _ _ 3 b 0 bOne gen (V^m) inferInstance n
      (le_max_right (s+1) (e-1))
    have hi := upper m
    change e*finrank ℂ (V^m : Submodule ℂ F) ≤
      finrank ℂ (U^n*(V^m : Submodule ℂ F).map f.toLinearMap : Submodule ℂ C) at lo
    change finrank ℂ (U^n*(V^m : Submodule ℂ F).map f.toLinearMap : Submodule ℂ C) ≤
      e*finrank ℂ (V^(c+m) : Submodule ℂ F) at hi
    rw [mul_comm (U^n) ((V^m : Submodule ℂ F).map f.toLinearMap),dimProduct,dimPlane] at lo hi
    exact ⟨lo,hi⟩
  have mid := pairedFixedLeftHilbertLimit D I hp n (le_max_left (s+1) (e-1))
  have lo := le_of_tendsto_of_tendsto (shiftedPlaneHilbertLimit e 0) mid (by
    filter_upwards with m
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simp only [zero_add]
    exact_mod_cast Nat.mul_le_mul_left 2 (bounds m).1)
  have hi := le_of_tendsto_of_tendsto mid (shiftedPlaneHilbertLimit e c) (by
    filter_upwards with m
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast Nat.mul_le_mul_left 2 (bounds m).2)
  have eq : e=s := by exact_mod_cast le_antisymm lo hi
  calc
    finrank F K = e*finrank C K := (Module.finrank_mul_finrank F C K).symm
    _ = _ := by rw [eq,mul_comm]

end
end SquareFreeQuintic
