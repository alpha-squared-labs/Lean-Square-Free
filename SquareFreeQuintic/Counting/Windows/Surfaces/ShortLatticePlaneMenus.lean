/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis
public import SquareFreeQuintic.Determinant.Plane.PlaneMenuCover

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Module
noncomputable section
universe u

/-- On plane branches of bounded Segre degree, finitely many lists suffice
for the horizontal row, including every pair of short basis changes. -/
theorem horizontalPlaneFiniteMenus (bound : ℕ) :
    ∃ S : Finset HorizontalSurfaceMenu, ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F),
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 → mixedVolume 2 d 1 1≤bound →
      ∀ p : PlaneBranchPencilModel D, 6≤p.l → ∀ U V : Matrix (Fin 5) (Fin 5) ℂ,
      IsUnit U.det → IsUnit V.det → ∃ E ∈ S, LinearIndependent ℂ (fun j =>
        aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns j))) := by
  classical
  let J := Option (Fin 5 ⊕ Fin 5)
  let Q (E : HorizontalSurfaceMenu) (j : Fin E.count) : MvPolynomial J ℂ :=
    filteredSectionValue (fun i => X (some (.inl i))) (fun i => X (some (.inr i))) (X none) (E.columns j)
  obtain ⟨S,cover⟩ := boundedPlaneColumnFiniteCover (bound+2) HorizontalSurfaceMenu.count Q
  refine ⟨S,fun F _ _ D full d mixed unit deg p high U V hu hv => ?_⟩
  let a := planeCoordinateForm p.chart
  let b := planeBranchNet p
  let h := (b 0).totalDegree
  obtain ⟨lin,net,_⟩ := planeUnitBranchPresentation D full p
  have dim := (planeUnitBranchMixedDegree D full mixed unit p).1
  have cap : h≤bound := by
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,unit] at deg
    change d 1=h at dim
    exact_mod_cast (show (h:ℝ)≤bound by rw [←dim]; linarith [Nat.cast_nonneg (α := ℝ) (d 1),Nat.cast_nonneg (α := ℝ) (d 2)])
  let φ := algebraMap ℂ (MvPolynomial (Fin 3) ℂ)
  let row (M : Matrix (Fin 5) (Fin 5) ℂ) (x : Fin 5 → MvPolynomial (Fin 3) ℂ) := (M.map φ).mulVec x
  have hom (M x) (n) (hn : ∀ i, (x i : MvPolynomial (Fin 3) ℂ).IsHomogeneous n) (i) :
      (row M x i).IsHomogeneous n := by
    apply IsHomogeneous.sum
    exact fun k _ => (hn k).C_mul _
  let z := a 1^2*b 1-a 0^2*b 0
  have prod (i : Fin 5) : (a i^2*b i).IsHomogeneous (2+h) := ((lin i).pow 2).mul (net i)
  have zhom : z.IsHomogeneous (2+h) := (prod 1).sub (prod 0)
  let coords : J → restrictTotalDegree (Fin 3) ℂ (bound+2) := fun j => match j with
    | none => ⟨z,homogeneousSubmodule_le_restrictTotalDegree _ _ (by omega : 2+h≤bound+2) zhom⟩
    | some (.inl i) => ⟨row U a i,homogeneousSubmodule_le_restrictTotalDegree _ _ (by omega : 1≤bound+2) (hom U a 1 lin i)⟩
    | some (.inr i) => ⟨row V b i,homogeneousSubmodule_le_restrictTotalDegree _ _ (by omega : h≤bound+2) (hom V b h net i)⟩
  have value (E : HorizontalSurfaceMenu) (j : Fin E.count) :
      aeval (fun i => (coords i).val) (Q E j) =
        aeval (Sum.elim a b) (shortFilteredPolynomial 1 1 U V (E.columns j)) := by
    rw [aeval_eq_eval₂Hom (f := Sum.elim a b)]
    change _=eval₂ φ _ _
    rw [shortFilteredPolynomialEval]
    simp [Q,coords,filteredSectionValue,row,z,φ,map_one,one_mulVec,RingHom.mapMatrix_apply,algebraMap_eq]
  have rank (E : HorizontalSurfaceMenu) :
      LinearIndependent ℂ (fun j => aeval (fun i => (coords i).val) (Q E j)) ↔
      LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns j))) := by
    simp only [value]
    exact planeUnitBranchColumnIndependence D full p _ (fun i => shortFilteredPolynomialDegree 1 1 U V _ (E.admissible i))
  have vol := ((planeUnitBranchWindowRows D full mixed unit p).2.2.2.2.2 high).1
  obtain ⟨m,atM⟩ := (horizontalSurfaceMenus D mixed vol).exists
  obtain ⟨E,_,ind⟩ := atM U V hu hv
  obtain ⟨T,ht,valid⟩ := cover coords ⟨E,(rank E).mpr ind⟩
  exact ⟨T,ht,(rank T).mp valid⟩

end
end SquareFreeQuintic
