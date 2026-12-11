/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.SurfaceBilinearWindow
public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis
public import SquareFreeQuintic.Determinant.Plane.PlaneMenuCover
import Mathlib.Tactic

/-! Uniform finite lists of horizontal columns for the bilinear surface. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix MvPolynomial Filter
noncomputable section
universe u

private def parameterBlocks {k : Type*} [CommRing k] (θ A B : Fin 5 → k) :
    (Fin 5 → MvPolynomial (Fin 2) k) × (Fin 5 → MvPolynomial (Fin 2) k) :=
  let q i := X 1-C (θ i)
  let u i := C (A i)+C (B i)*X 0
  (surfaceClearedRatios q u,surfaceClearedRatios (fun i => u i^2) q)

private def parameterColumn {k : Type*} [CommRing k] {l s : ℕ} (θ A B : Fin 5 → k)
    (U V : Matrix (Fin 5) (Fin 5) k) (j : FilteredSectionIndex 5 l s) : MvPolynomial (Fin 2) k :=
  let P := parameterBlocks θ A B
  let row (M : Matrix (Fin 5) (Fin 5) k) (a : Fin 5 → MvPolynomial (Fin 2) k) i := ∑ t,C (M i t)*a t
  filteredSectionValue (row U P.1) (row V P.2) (P.1 1^2*P.2 1-P.1 0^2*P.2 0) j

private theorem columnMap {k k' : Type*} [CommRing k] [CommRing k'] (f : k →+* k')
    (θ A B : Fin 5 → k) (U V : Matrix (Fin 5) (Fin 5) k) {l s : ℕ} (j : FilteredSectionIndex 5 l s) :
    map f (parameterColumn θ A B U V j)=parameterColumn (f ∘ θ) (f ∘ A) (f ∘ B) (U.map f) (V.map f) j := by
  simp [parameterColumn,parameterBlocks,surfaceClearedRatios,filteredSectionValue]

private theorem columnValue (θ A B : Fin 5 → ℂ) (U V : Matrix (Fin 5) (Fin 5) ℂ)
    {l s : ℕ} (j : FilteredSectionIndex 5 l s) :
    let P := parameterBlocks θ A B
    parameterColumn θ A B U V j=aeval (Sum.elim P.1 P.2) (shortFilteredPolynomial 1 1 U V j) := by
  intro P
  rw [aeval_eq_eval₂Hom]
  change _=eval₂ C _ _
  rw [shortFilteredPolynomialEval]
  simp only [map_one,one_mulVec]
  rfl

private theorem columnComparison {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (ι : Fin 3 ↪ Fin 5) (P : BiPoly 3) (sec : birationalSection D ι P 1 1) :
    ∃ A B : Fin 5 → ℂ,∀ (E : HorizontalSurfaceMenu) (U V : Matrix (Fin 5) (Fin 5) ℂ),
      LinearIndependent ℂ (fun j => parameterColumn D.θ A B U V (E.columns j)) ↔
      LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns j))) := by
  obtain ⟨v,A,B,c,d,cn,dn,tr,_,_,blocks⟩ := branchBilinearSurfaceParameters D full ι P sec
  obtain ⟨φ,fi,fn,fv⟩ := diagonalSurfaceEvaluation D.n v full.2.2.2 tr
  let e := (finSuccEquiv ℂ 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1)))
  let f := φ.comp e.toAlgHom
  have first : f (X 1)=D.n := by
    change φ (Polynomial.map _ ((finSuccEquiv ℂ 1) (X 1)))=D.n
    rw [show (1 : Fin 2)=(0 : Fin 1).succ by decide,finSuccEquiv_X_succ,Polynomial.map_C]
    simpa [uniqueAlgEquiv_apply] using fn
  have second : f (X 0)=v := by simpa [f,e,finSuccEquiv_X_zero,Polynomial.mapAlgEquiv] using fv
  let S := parameterBlocks D.θ A B
  have forms (i : Fin 5) : f (S.1 i)=c*D.a i ∧ f (S.2 i)=d*D.b i := by
    have cc (x : ℂ) : f (C x)=algebraMap ℂ K x := f.commutes x
    simpa only [S,parameterBlocks,surfaceClearedRatios,map_prod,map_mul,map_sub,map_add,map_pow,cc,first,second] using blocks i
  refine ⟨A,B,?_⟩
  intro E U V
  let Q j := shortFilteredPolynomial 1 1 U V (E.columns j)
  let z j := parameterColumn D.θ A B U V (E.columns j)
  let t j := aeval (Sum.elim D.a D.b) (Q j)
  let g := LinearMap.mulLeft ℂ (c^(E.degree*2)*d^E.degree)
  have eqn : f ∘ z=g ∘ t := by
    funext j
    change f (parameterColumn D.θ A B U V (E.columns j))=c^_*d^_*_
    rw [columnValue,comp_aeval_apply]
    have eqn : (fun i => f (Sum.elim S.1 S.2 i)) =
        Sum.elim (fun i => c*D.a i) (fun i => d*D.b i) := by
      funext i
      cases i with
      | inl i => exact (forms i).1
      | inr i => exact (forms i).2
    change aeval (fun i => f (Sum.elim S.1 S.2 i)) (Q j)=_
    rw [eqn]
    exact bidegreeEvalScale (Q j) (shortFilteredPolynomialDegree 1 1 U V _ (E.admissible j)) D.a D.b c d
  have gi : Function.Injective g := mul_right_injective₀ (mul_ne_zero (pow_ne_zero _ cn) (pow_ne_zero _ dn))
  change LinearIndependent ℂ z ↔ LinearIndependent ℂ t
  rw [←f.toLinearMap.linearIndependent_iff_of_injOn (fi.comp e.injective).injOn (v := z)]
  change LinearIndependent ℂ (f ∘ z) ↔ _
  rw [eqn]
  exact g.linearIndependent_iff_of_injOn gi.injOn

/-- One finite family of horizontal column lists works for every bilinear
surface, either orbit of projections, and all invertible short basis changes. -/
theorem bilinearSurfaceFiniteMenus :
    ∃ S : Finset HorizontalSurfaceMenu, ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K),
      fullProjections D 2 → ∀ (ι : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D ι P 1 1 →
      ∀ U V : Matrix (Fin 5) (Fin 5) ℂ, IsUnit U.det → IsUnit V.det →
      ∃ E∈S,LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns j))) := by
  classical
  let σ := (Fin 3 × Fin 5) ⊕ (Bool × Fin 5 × Fin 5)
  let family (i : Fin 3) (j : Fin 5) : MvPolynomial σ ℂ := X (.inl (i,j))
  let matrices (b : Bool) (i j : Fin 5) : MvPolynomial σ ℂ := X (.inr (b,i,j))
  let column (E : HorizontalSurfaceMenu) (j : Fin E.count) := parameterColumn (family 0) (family 1) (family 2)
    (matrices false) (matrices true) (E.columns j)
  obtain ⟨S,cover⟩ := polynomialColumnFiniteCover HorizontalSurfaceMenu.count column
  refine ⟨S,fun K _ _ D full ι P sec U V hu hv => ?_⟩
  obtain ⟨A,B,rank⟩ := columnComparison D full ι P sec
  let x : σ → ℂ := Sum.elim (fun i => ![D.θ,A,B] i.1 i.2) (fun i => if i.1 then V i.2.1 i.2.2 else U i.2.1 i.2.2)
  have spec (E : HorizontalSurfaceMenu) (j : Fin E.count) : map (eval x) (column E j)=parameterColumn D.θ A B U V (E.columns j) := by
    refine (columnMap (eval x) (family 0) (family 1) (family 2) (matrices false) (matrices true) (E.columns j)).trans ?_
    have coeff (i z) : eval x (family i z)=![D.θ,A,B] i z := by simp [x,family]
    have mat (b i j) : eval x (matrices b i j)=(if b then V else U) i j := by cases b <;> simp [matrices,x]
    simp [Function.comp_def,coeff,Matrix.map,mat]
    rfl
  obtain ⟨d,mixed,_⟩ := existsMixedDegrees D full.1
  have degree := (bilinearSurfaceHorizontalBudget D full ι P sec d mixed).1
  obtain ⟨m,atM⟩ := (horizontalSurfaceMenus D mixed (by rw [degree]; norm_num)).exists
  obtain ⟨E,_,ind⟩ := atM U V hu hv
  obtain ⟨T,ht,valid⟩ := cover x ⟨E,by simpa only [spec] using (rank E U V).mpr ind⟩
  exact ⟨T,ht,(rank T U V).mp (by simpa only [spec] using valid)⟩

end
end SquareFreeQuintic
