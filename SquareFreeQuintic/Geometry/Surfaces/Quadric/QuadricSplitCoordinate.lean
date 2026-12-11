/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricFixedLineCone
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftVertex
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic

/-! Splitting a coordinate conic at its actual fixed line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

/-- The original left coordinate restricted to the spanning three-space. -/
def quadricLeftLinearCoordinate (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (i : Fin 5) :
    W →ₗ[ℂ] ℂ where
  toFun w := cubicCommonSpaceLift e c w i
  map_add' u v := by
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j <;> simp [cubicCommonSpaceLift,Pi.add_apply]; ring
  map_smul' s u := by
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j <;> simp [cubicCommonSpaceLift,Pi.smul_apply,smul_eq_mul]; ring

theorem quadricLeftLinearCoordinateNonzero (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : ∀ i, c i ≠ 0) (i : Fin 5) : quadricLeftLinearCoordinate e c i ≠ 0 := by
  let U := cubicCommonPlaneCoordinates e
  let y := quadricLeftCentre c i (i+1)
  have nz : y i ≠ 0 := by
    change i ∈ Function.support y
    rw [quadricLeftCentreSupport c live i (i+1) (by simp)]
    simp
  have value : quadricLeftLinearCoordinate e c i (y ∘ U) = y i :=
    congrFun (cubicCommonSpaceLiftReconstruct e c (live _) y (by
      simpa using quadricLeftCentreRelation c live i (i+1))) i
  intro dead
  rw [dead,LinearMap.zero_apply] at value
  exact nz value.symm

private theorem polarNondegenerateOfIsotropicPlane (B : LinearMap.BilinForm ℂ W)
    (symm : B.IsSymm) (L : Submodule ℂ W) (dim : finrank ℂ L = 2)
    (isotropic : L ≤ B.orthogonal L) (separate : L ⊓ LinearMap.ker B = ⊥) :
    B.Nondegenerate ∧ B.orthogonal L = L := by
  have complementary := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) L
  rw [dim,separate,finrank_bot,add_zero,Module.finrank_fin_fun] at complementary
  have same : B.orthogonal L = L := (Submodule.eq_of_le_of_finrank_eq isotropic (by omega)).symm
  refine ⟨symm.isRefl.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr ?_),same⟩
  have within : LinearMap.ker B ≤ L := by
    intro w hw
    rw [← same]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun z _ => by
      have dead : B w = 0 := hw
      rw [symm.eq z w,dead,LinearMap.zero_apply]
  exact (inf_eq_right.mpr within).symm.trans separate

private theorem quadricSplitOnPlane (Q : QuadraticForm ℂ W) (ℓ : W →ₗ[ℂ] ℂ) (nonzero : ℓ ≠ 0)
    (u v : W) (ind : LinearIndependent ℂ (![u,v] : Fin 2 → W))
    (inU : ℓ u = 0) (inV : ℓ v = 0)
    (isotropic : ∀ s t : ℂ, Q (s • u + t • v) = 0)
    (separate : ∀ w, ℓ w = 0 → (∀ z, Q.polarBilin z w = 0) → w = 0) :
    Q.polarBilin.Nondegenerate ∧ ∃ w : W,
      LinearIndependent ℂ (![w,u,v] : Fin 3 → W) ∧
      Submodule.span ℂ (Set.range (![w,u,v] : Fin 3 → W)) = LinearMap.ker ℓ ∧
      ∃ a b d : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ s t r : ℂ, Q (s • u + t • v + r • w) = r * (a*s+b*t+d*r) := by
  let H := LinearMap.ker ℓ
  let x : Fin 2 → W := ![u,v]
  let L := Submodule.span ℂ (Set.range x)
  let B : LinearMap.BilinForm ℂ W := Q.polarBilin
  have symm : B.IsSymm := ⟨fun z w => by
    simp only [B,QuadraticMap.polarBilin_apply_apply]
    exact QuadraticMap.polar_comm Q z w⟩
  have range : Set.range x = {u,v} := Matrix.range_cons_cons_empty _ _ _
  have hL : L ≤ H := by
    change Submodule.span ℂ (Set.range x) ≤ LinearMap.ker ℓ
    rw [range]
    exact Submodule.span_le.mpr (by rintro z (rfl|rfl); exacts [inU,inV])
  have zeroOnL (z : W) (hz : z ∈ L) : Q z = 0 := by
    change z ∈ Submodule.span ℂ (Set.range x) at hz
    rw [range] at hz
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hz
    exact isotropic s t
  have orthogonal : L ≤ B.orthogonal L := by
    intro z hz
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    change Q.polarBilin y z = 0
    rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,
      zeroOnL _ (L.add_mem hy hz),zeroOnL _ hy,zeroOnL _ hz,sub_zero,sub_zero]
  have disjoint : L ⊓ LinearMap.ker B = ⊥ := by
    apply ((L ⊓ LinearMap.ker B).eq_bot_iff).mpr
    intro w hw
    apply separate w (hL hw.1)
    intro z
    have pole : B w = 0 := hw.2
    change B z w = 0
    rw [symm.eq z w,pole,LinearMap.zero_apply]
  have dimL : finrank ℂ L = 2 := by
    change finrank ℂ (Submodule.span ℂ (Set.range x)) = 2
    rw [finrank_span_eq_card ind,Fintype.card_fin]
  obtain ⟨nondeg,perp⟩ := polarNondegenerateOfIsotropicPlane B symm L dimL orthogonal disjoint
  have dimH : finrank ℂ H = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero nonzero),finrank_top,
      Module.finrank_self,Module.finrank_fin_fun] at h
    change finrank ℂ (LinearMap.ker ℓ) = 3
    omega
  have proper : L < H := lt_of_le_of_ne hL (fun eq => by rw [eq,dimH] at dimL; omega)
  obtain ⟨w,hwH,hwL⟩ := exists_mem_notMem_of_lt proper
  let y : Fin 3 → W := Fin.cons w x
  have ind' : LinearIndependent ℂ y := linearIndependent_finCons.mpr ⟨ind,hwL⟩
  have span : Submodule.span ℂ (Set.range y) = H := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Fin.cases hwH (fun k => hL (Submodule.subset_span (Set.mem_range_self k))) j
    · rw [finrank_span_eq_card ind',Fintype.card_fin,dimH]
  have atU : u ∈ L := Submodule.subset_span ⟨0,rfl⟩
  have atV : v ∈ L := Submodule.subset_span ⟨1,rfl⟩
  have distinct : B u w ≠ 0 ∨ B v w ≠ 0 := by
    by_contra! h
    apply hwL
    rw [←perp]
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro z hz
    change z ∈ Submodule.span ℂ (Set.range x) at hz
    rw [range] at hz
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hz
    rw [LinearMap.BilinForm.add_left,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_left,
      h.1,h.2,mul_zero,mul_zero,add_zero]
  refine ⟨nondeg,w,ind',span,B u w,B v w,Q w,distinct,fun s t r => ?_⟩
  rw [QuadraticMap.map_add Q,←QuadraticMap.polarBilin_apply_apply,isotropic,zero_add,Q.map_smul,
    LinearMap.BilinForm.smul_right,LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_left]
  change (r*r)*Q w+r*(s*B u w+t*B v w)=_
  ring

set_option maxHeartbeats 1300000 in
/-- A coordinate section containing an actual left line of a paired prime
splits into that line and a distinct residual line. The polar form of the
whole actual quadric is nondegenerate. -/
theorem quadricFixedPrimeSplitsCoordinate {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ i,c i • D.a i = 0)
    (F : MvPolynomial (Fin 4) ℂ) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (Q : QuadraticForm ℂ W) (form : ∀ z, Q z = aeval z F)
    (P : Ideal (BiPoly 5)) [P.IsPrime] (contains : RingHom.ker (coneScaleEval D.a D.b) ≤ P)
    (i : Fin 5) (hi : X (.inl i) ∈ P) :
    let E := FractionRing (BiPoly 5 ⧸ P)
    let ev : BiPoly 5 →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (BiPoly 5 ⧸ P) E).comp
      (Ideal.Quotient.mkₐ ℂ P)
    let x (k : Fin 5) := ev (X (.inl k))
    let U := cubicCommonPlaneCoordinates e
    finrank ℂ (Submodule.span ℂ (Set.range x)) = 2 →
    Q.polarBilin.Nondegenerate ∧ ∃ (j k : Fin 5) (u v : V) (w : W),
      (∀ l, x l = u l • x j + v l • x k) ∧
      (∀ G : MvPolynomial (Fin 5) ℂ, ∀ n, G.IsHomogeneous n →
        (aeval x G = 0 ↔ ∀ s t : ℂ, aeval (s • u + t • v) G = 0)) ∧
      let y : Fin 3 → W := ![w,u ∘ U,v ∘ U]
      LinearIndependent ℂ y ∧ Submodule.span ℂ (Set.range y) = (quadricLeftLinearCoordinate e c i).ker ∧
      ∃ a b d : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ s t r : ℂ,
        Q (s • (u ∘ U) + t • (v ∘ U) + r • w) = r * (a*s+b*t+d*r) := by
  intro E ev x U rank
  obtain ⟨j,k,u,v,_,uj,vj,uk,vk,coords,zero,equations,on⟩ := branchLeftLineAtPrime D P contains rank
  obtain ⟨ui,vi⟩ := (zero i).mp hi
  let ℓ := quadricLeftLinearCoordinate e c i
  have lin (s t : ℂ) : ∑ l,c l*(s • u+t • v) l = 0 := quadricLeftRelationAtPoint D c relation (on s t)
  have fullline (s t : ℂ) : cubicCommonSpaceLift e c ((s • u+t • v) ∘ U) = s • u + t • v :=
    cubicCommonSpaceLiftReconstruct e c (live _) _ (by simpa using lin s t)
  have ind : LinearIndependent ℂ (![u ∘ U,v ∘ U] : Fin 2 → W) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f sum m
    rw [Fin.sum_univ_two] at sum
    change ((f 0) • u+(f 1) • v) ∘ U = 0 at sum
    have h := fullline (f 0) (f 1)
    rw [sum] at h
    have liftZero (l : Fin 5) : cubicCommonSpaceLift e c (0 : W) l = 0 := by
      obtain ⟨a,rfl⟩ := e.surjective l
      fin_cases a <;> simp [cubicCommonSpaceLift]
    have one : f 0 = 0 := by
      have eq := congrFun h j
      simp [liftZero,uj,vj,smul_eq_mul] at eq
      exact eq.symm
    have two : f 1 = 0 := by
      have eq := congrFun h k
      simp [liftZero,uk,vk,smul_eq_mul] at eq
      exact eq.symm
    fin_cases m <;> first | exact one | exact two
  have projZero (s t : ℂ) : ℓ (((s • u+t • v) ∘ U)) = 0 := by
    change cubicCommonSpaceLift e c ((s • u+t • v) ∘ U) i = 0
    rw [fullline]
    simp [ui,vi]
  have inU : ℓ (u ∘ U) = 0 := by simpa using projZero 1 0
  have inV : ℓ (v ∘ U) = 0 := by simpa using projZero 0 1
  have iso (s t : ℂ) : Q (s • (u ∘ U) + t • (v ∘ U)) = 0 := by
    change Q ((s • u+t • v) ∘ U) = 0
    rw [form]
    exact (surfaceThreeSpaceChartEquation D e c (live _) relation F hom kernel _ (by
      simpa using lin s t)).mp (on s t)
  have separate (m : W) (hm : ℓ m = 0) (rad : ∀ z, Q.polarBilin z m = 0) : m = 0 := by
    let y := cubicCommonSpaceLift e c m
    have proj : y ∘ U = m := cubicCommonSpaceLiftProjection e c m
    have hy : y i = 0 := hm
    have yH : ∑ l,c l*y l = 0 := by simpa [y] using cubicCommonSpaceLiftRelation e c (live _) m
    have vertex : quadricLeftVertexDirection D y :=
      (quadricLeftVertexRadical D e c (live _) relation F hom irr kernel Q form y).mpr
        ⟨yH,fun z => by rw [proj]; exact rad z⟩
    by_contra nz
    have yn : y ≠ 0 := fun z => nz (proj.symm.trans (by rw [z]; rfl))
    exact (quadricLeftVertexCoordinates D full degree yn vertex i) hy
  obtain ⟨nd,w,ind',span,a,b,d,distinct,factor⟩ := quadricSplitOnPlane Q ℓ
    (quadricLeftLinearCoordinateNonzero e c live i) (u ∘ U) (v ∘ U) ind inU inV iso separate
  exact ⟨nd,j,k,u,v,w,coords,equations,ind',span,a,b,d,distinct,factor⟩

end
end SquareFreeQuintic
