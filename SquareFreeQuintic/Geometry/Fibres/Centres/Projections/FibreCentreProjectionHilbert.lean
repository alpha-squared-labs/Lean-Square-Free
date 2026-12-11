/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreIntegralProjection
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The Hilbert comparison for a finite birational parallel projection. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Filter
open scoped Topology
noncomputable section
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- The degree-n space of a point tuple, in the homogeneous
coordinates used for the projective Hilbert function. -/
def fibreCentreCoordinateRank {K ι : Type} [Field K] [Algebra ℂ K] (x : ι → K) (n : ℕ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range x)^n : Submodule ℂ K)

private theorem adjoinContains {K : Type} [Field K] [Algebra ℂ K] (t : K) (u : Fin 3 → K) (c : Fin 3 → ℂ) :
    let b := fun j => u j-t*algebraMap ℂ K (c j)
    let A := fibreCentreParallelCone b
    let α := Polynomial.C t*Polynomial.X
    (fibreCentreRayMap (fibreCentrePointFrame t u)).range≤
      (Algebra.adjoin A ({α} : Set (Polynomial K))).restrictScalars ℂ := by
  intro b A α
  let S := Algebra.adjoin A ({α} : Set (Polynomial K))
  have memA (p : Polynomial K) (hp : p∈A) : p∈S := S.algebraMap_mem (⟨p,hp⟩ : A)
  have coordMem (i : Fin 4) : Polynomial.C ((Fin.cons 1 b : Fin 4 → K) i)*Polynomial.X∈A := ⟨X i,aeval_X _ _⟩
  have alpha : α∈S := Algebra.subset_adjoin (Set.mem_singleton _)
  have generators (i : Fin 5) : Polynomial.C (fibreCentrePointFrame t u i)*Polynomial.X∈S := by
    cases i using Fin.cases with
    | zero => exact memA _ (coordMem 0)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact alpha
      | succ j =>
        have h := S.add_mem (memA _ (coordMem j.succ)) (S.smul_mem alpha ((algebraMap ℂ A) (c j)))
        change Polynomial.C (b j)*Polynomial.X+algebraMap ℂ (Polynomial K) (c j)*α∈S at h
        change Polynomial.C (u j)*Polynomial.X∈S
        convert h using 1
        simp only [b,α,Polynomial.algebraMap_apply,map_sub,map_mul]
        ring
  change (aeval _).range≤_
  rw [←Algebra.adjoin_range_eq_range_aeval,Algebra.adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  exact generators i

/-- In both directions, the same degree-n pieces are compared. The
upper inequality uses a single conductor for every n. -/
theorem fibreCentreParallelHilbertShift {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (c : Fin 3 → ℂ) (F : A₅) (d : ℕ) (hom : F.IsHomogeneous d)
    (rel : aeval (fibreCentrePointFrame t u) F=0) (live : eval (fibreCentreSlopeFrame c) F≠0)
    (N D : A₃) :
    let b := fun j => u j-t*algebraMap ℂ K (c j)
    aeval b D≠0 → t=aeval b N/aeval b D → ∃ k≤(D.totalDegree+N.totalDegree)*d,∀ n,
      fibreCentreCoordinateRank (Fin.cons 1 b) n≤fibreCentreCoordinateRank (fibreCentrePointFrame t u) n ∧
      fibreCentreCoordinateRank (fibreCentrePointFrame t u) n≤fibreCentreCoordinateRank (Fin.cons 1 b) (n+k) := by
  intro b nz inverse
  let x := fibreCentrePointFrame t u
  let y : Fin 4 → K := Fin.cons 1 b
  let A := fibreCentreParallelCone b
  let α := Polynomial.C t*Polynomial.X
  obtain ⟨g,ng,bound,den,num⟩ := fibreCentreRayDenominatorBound b t N D nz inverse
  obtain ⟨P,monic,small,root⟩ := fibreCentreRayIntegralEquation t u c F d hom rel live
  let M := (minpoly A α).natDegree
  have limitM : M≤d := (Polynomial.natDegree_le_natDegree (minpoly.min A α monic root)).trans small
  have clear := fibreCentreConductorPower A α g den num ⟨P,monic,root⟩
  have shift := fibreCentreConductorDegreeShift x y (g^M) (pow_ne_zero _ ng)
    (fun p hp => clear p (adjoinContains t u c hp))
  have sub : Submodule.span ℂ (Set.range y)≤Submodule.span ℂ (Set.range x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Submodule.subset_span (Set.mem_range_self (0 : Fin 5))
    | succ j =>
      have ht : t∈Submodule.span ℂ (Set.range x) := Submodule.subset_span (Set.mem_range_self (1 : Fin 5))
      have hu : u j∈Submodule.span ℂ (Set.range x) := Submodule.subset_span (Set.mem_range_self j.succ.succ)
      change u j-t*algebraMap ℂ K (c j)∈_
      rw [mul_comm t,←Algebra.smul_def]
      exact Submodule.sub_mem _ hu (Submodule.smul_mem _ _ ht)
  refine ⟨(g^M).natDegree,?_,fun n => ⟨?_,shift n⟩⟩
  · rw [Polynomial.natDegree_pow]
    simpa only [Nat.mul_comm M] using Nat.mul_le_mul bound limitM
  let : Module.Finite ℂ (Submodule.span ℂ (Set.range x)^n : Submodule ℂ K) :=
    Module.Finite.of_fg ((Submodule.fg_span (Set.finite_range x)).pow n)
  exact Submodule.finrank_mono (pow_le_pow_left' sub n)

theorem fibreCentreParallelHilbertBounds {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (c : Fin 3 → ℂ) (F : A₅) (d : ℕ) (hom : F.IsHomogeneous d)
    (rel : aeval (fibreCentrePointFrame t u) F=0) (live : eval (fibreCentreSlopeFrame c) F≠0)
    (N D : A₃) :
    let b := fun j => u j-t*algebraMap ℂ K (c j)
    aeval b D≠0 → t=aeval b N/aeval b D → ∃ k,∀ n,
      fibreCentreCoordinateRank (Fin.cons 1 b) n≤fibreCentreCoordinateRank (fibreCentrePointFrame t u) n ∧
      fibreCentreCoordinateRank (fibreCentrePointFrame t u) n≤fibreCentreCoordinateRank (Fin.cons 1 b) (n+k) := by
  intro b nz inverse
  obtain ⟨k,_,bounds⟩ := fibreCentreParallelHilbertShift t u c F d hom rel live N D nz inverse
  exact ⟨k,bounds⟩

/-- The homogeneous pieces of (1,b) recover the usual affine Hilbert
function of the relation ideal of b. -/
theorem fibreCentreParallelImageHilbert {K : Type} [Field K] [Algebra ℂ K] {r : ℕ} (b : Fin r → K) (n : ℕ) :
    fibreCentreCoordinateRank (Fin.cons 1 b) n=fibreCentreHilbert (RingHom.ker (aeval (R := ℂ) b).toRingHom) n := by
  let f := aeval (R := ℂ) b
  let I := RingHom.ker f.toRingHom
  let q := Ideal.Quotient.mkₐ ℂ I
  let g : (MvPolynomial (Fin r) ℂ ⧸ I) →ₐ[ℂ] K := Ideal.kerLiftAlg f
  have space : Submodule.span ℂ (Set.range (Fin.cons 1 b))^n=(totalSpace n).map f.toLinearMap := by
    rw [←TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow]
    ext v
    constructor
    · rintro ⟨F,hF,rfl⟩
      refine ⟨TauCeti.dehomogenize 0 F,mem_totalSpace.mpr ((TauCeti.totalDegree_dehomogenize_le ..).trans
        ((mem_homogeneousSubmodule _ _).mp hF).totalDegree_le),?_⟩
      change aeval b (TauCeti.dehomogenize 0 F)=aeval (Fin.cons 1 b : Fin (r+1) → K) F
      rw [TauCeti.aeval_dehomogenize,Fin.insertNth_zero']
    · rintro ⟨P,hP,rfl⟩
      obtain ⟨F,hom,chart⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin (r+1)) (mem_totalSpace.mp hP)
      refine ⟨F,hom,?_⟩
      change aeval (Fin.cons 1 b : Fin (r+1) → K) F=aeval b P
      rw [←chart,TauCeti.aeval_dehomogenize,Fin.insertNth_zero']
  rw [fibreCentreCoordinateRank,space]
  let U : Submodule ℂ (MvPolynomial (Fin r) ℂ ⧸ I) := (totalSpace n).map q.toLinearMap
  have maps : (totalSpace n).map f.toLinearMap=U.map g.toLinearMap := by
    ext a
    constructor
    · rintro ⟨P,hP,rfl⟩
      exact ⟨q P,⟨P,hP,rfl⟩,rfl⟩
    · rintro ⟨_,⟨P,hP,rfl⟩,rfl⟩
      exact ⟨P,hP,rfl⟩
  rw [maps]
  change Module.finrank ℂ (U.map g.toLinearMap)=Module.finrank ℂ U
  exact (Submodule.equivMapOfInjective g.toLinearMap (Ideal.kerLiftAlg_injective f) U).finrank_eq.symm

end
end SquareFreeQuintic
