/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
public import SquareFreeQuintic.Determinant.Taylor.Relations.PairedTaylorNonzero
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-! The time pencil on the three direction coordinates of a surface with H² = 1. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- At the unit endpoint, every triple projects
birationally, and its equation has right degree one. -/
theorem planeUnitIntersectionProjection (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (unit : d 0 = 1) (I : Fin 3 ↪ Fin 5) :
    ∃ (l : ℕ) (P : BiPoly 3), 0 < l ∧ birationalSection D I P l 1 := by
  obtain ⟨fin,l,s,P,hl,hs,hp⟩ := pairedSectionExists D (Or.inl rfl) full I
  let := fin
  let k := Module.finrank (pairedField D I) K
  have hk : 0 < k := Module.finrank_pos
  have bound : k*s ≤ 1 := unit ▸ (surfaceProjectionIntersectionBounds D I full mixed hp).1
  have sk : s ≤ k*s := by simpa using Nat.mul_le_mul_right s hk
  have ks : k ≤ k*s := by simpa using Nat.mul_le_mul_left k hs
  have : s=1 := by omega
  subst s
  exact ⟨l,P,hl,hp,IntermediateField.finrank_eq_one_iff_eq_top.mp (show k=1 by omega)⟩

/-- Clear the three inverse squares in a right-linear equation with weights w. -/
def planeSectionWeight (P : BiPoly 3) (w : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  aeval (Sum.elim (fun i => X i) (fun i => C (w i)*∏ j ∈ univ.erase i, X j^2)) P

private theorem weightDegree {P : BiPoly 3} {l : ℕ} (degree : bidegree P l 1) (w : Fin 3 → ℂ) :
    (planeSectionWeight P w).IsHomogeneous (l+4) := by
  classical
  let R (i : Fin 3) : MvPolynomial (Fin 3) ℂ := C (w i)*∏ j ∈ univ.erase i, X j^2
  have right (i : Fin 3) : (R i).IsHomogeneous 4 := by
    apply IsHomogeneous.C_mul
    convert IsHomogeneous.prod (univ.erase i) _ (fun _ => 2)
      (fun j _ => isHomogeneous_X_pow (R := ℂ) j 2) using 1
    simp
  change (aeval (Sum.elim (fun i => X i) R) P).IsHomogeneous _
  rw [P.as_sum,map_sum]
  apply IsHomogeneous.sum
  intro m hm
  simp only [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,algebraMap_eq]
  apply IsHomogeneous.C_mul
  have dl := IsHomogeneous.prod univ _ (fun i => m (.inl i))
    (fun i _ => isHomogeneous_X_pow (R := ℂ) i (m (.inl i)))
  have dr := IsHomogeneous.prod univ _ (fun i => 4*m (.inr i))
    (fun i _ => (right i).pow (m (.inr i)))
  simpa only [← Finset.mul_sum,(degree m hm).1,(degree m hm).2,mul_one] using dl.mul dr

private theorem weightValue {P : BiPoly 3} {l : ℕ} (degree : bidegree P l 1)
    (w : Fin 3 → ℂ) (x : Fin 3 → K) (nz : ∀ i, x i ≠ 0) :
    aeval x (planeSectionWeight P w) = (∏ i, x i^2) *
      aeval (Sum.elim x (fun i => algebraMap ℂ K (w i)/x i^2)) P := by
  rw [planeSectionWeight,comp_aeval_apply]
  let T := ∏ j, x j^2
  have eqn : (aeval x ∘ Sum.elim (fun i : Fin 3 => X i)
      (fun i => C (w i)*∏ j ∈ univ.erase i, X j^2)) =
      Sum.elim (fun i => 1*x i) (fun i => T*(algebraMap ℂ K (w i)/x i^2)) := by
    funext i
    cases i with
    | inl i => simp
    | inr i =>
      simp only [Function.comp_apply,Sum.elim_inr,map_mul,map_prod,map_pow,aeval_X,aeval_C]
      dsimp only [T]
      rw [← Finset.mul_prod_erase univ (fun j => x j^2) (mem_univ i)]
      field_simp [nz i]
  dsimp only [Function.comp_def] at eqn
  rw [eqn,bidegreeEvalScale P degree]
  simp [T]

/-- Restoring the cone scale makes the three coordinates of any retained
triple algebraically independent over the constants. -/
theorem planeBranchConeIndependent (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) :
    AlgebraicIndependent ℂ (fun i => Polynomial.C (D.a (I i))*Polynomial.X) := by
  let S := univ.map I
  let f (i : Fin 3) : S := ⟨I i,mem_map_of_mem _ (mem_univ i)⟩
  exact ((branchCoordinates D D.a (Or.inl rfl) 2 full.2.1).1 S (by simp [S])).comp f
    (fun _ _ eqn => I.injective (congrArg Subtype.val eqn))

/-- On a full surface projection every retained triple detects vanishing of
a homogeneous ternary form at the original normalized generic point. -/
theorem planeBranchHomogeneousFaithful (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    {p : MvPolynomial (Fin 3) ℂ} {m : ℕ} (degree : p.IsHomogeneous m)
    (vanish : aeval (D.a ∘ I) p = 0) : p=0 := by
  have ind := planeBranchConeIndependent D full I
  apply ind
  change aeval (fun i => Polynomial.C ((D.a ∘ I) i)*Polynomial.X) p = _
  rw [degree.aeval_C_mul_X (D.a ∘ I),vanish,map_zero,zero_mul,map_zero]

/-- The two specializations have the same homogeneous degree. Their ratio at
the actual generic point is time, with a denominator nonzero there. -/
theorem planeBranchRawPencil (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    {P : BiPoly 3} {l : ℕ} (hp : sectionEquation D I P l 1) :
    let N := planeSectionWeight P (D.θ ∘ I)
    let L := planeSectionWeight P (fun _ => 1)
    let x := D.a ∘ I
    N.IsHomogeneous (l+4) ∧ L.IsHomogeneous (l+4) ∧ aeval x L ≠ 0 ∧
      aeval x N = D.n * aeval x L := by
  intro N L x
  let θ := D.θ ∘ I
  let V (a : Fin 3 → K) (v : Fin 3 → K) := aeval (R := ℂ) (Sum.elim a v) P
  have nz i : x i ≠ 0 := (D.unitCoords _).1
  have interp : V x (fun i => algebraMap ℂ K (θ i)/x i^2) =
      D.n * V x (fun i => 1/x i^2) := by
    let c := algebraMap ℂ K (D.θ 0) - D.n
    have eqn (i : Fin 3) : algebraMap ℂ K (θ i)/x i^2 =
        c*D.b (I i) + D.n*(1/x i^2) := by
      field_simp [nz i]
      dsimp [θ,x,c]
      linear_combination (D.incidence (I i))
    simp_rw [eqn]
    unfold V
    rw [sectionEvalPencil P hp.1]
    have zero := bidegreeEvalScale P hp.1 x (D.b ∘ I) 1 c
    rw [sectionAtGenericPoint D I P hp,mul_zero] at zero
    simpa only [one_mul,zero_add,Function.comp_def] using congrArg
      (fun y => y + D.n * aeval (Sum.elim x (fun i => 1/x i^2)) P) zero
  have ratio : aeval x N = D.n * aeval x L := by
    rw [weightValue hp.1 θ x nz,weightValue hp.1 _ x nz]
    simp only [map_one]
    change _ * V x _ = D.n * (_ * V x _)
    rw [interp]; ring
  refine ⟨weightDegree hp.1 _,weightDegree hp.1 _,?_,ratio⟩
  intro bad
  have ln : L=0 := planeBranchHomogeneousFaithful D full I (weightDegree hp.1 _) bad
  have nn : N=0 := planeBranchHomogeneousFaithful D full I (weightDegree hp.1 _) (by rw [ratio,bad,mul_zero])
  obtain ⟨a,b,z,_,an,q,rel,nonzero⟩ := pairedAmbientOpenPoint (r := 2) D.θ I 1
    (fun h => (by decide : (1:Fin 3) ≠ 0) (I.injective (D.distinct h))) P hp.1 hp.2.1
  let evalW (w : Fin 3 → ℂ) := aeval (Sum.elim a (fun i => w i/a i^2)) P
  have zval (w : Fin 3 → ℂ) (h : planeSectionWeight P w = 0) : evalW w = 0 := by
    have eqn := weightValue hp.1 w a an
    rw [h,map_zero] at eqn
    exact (mul_eq_zero.mp eqn.symm).resolve_left (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (an i))
  have eqn i : (1:ℂ)/a i^2 + (-z)*(θ i/a i^2) = (1-D.θ (I 0)*z)*b i := by
    field_simp [an i]
    dsimp [θ]
    linear_combination -(rel i)
  have vanish := sectionEvalPencil P hp.1 a (fun i => 1/a i^2) (fun i => θ i/a i^2) (-z)
  simp_rw [eqn] at vanish
  change _ = evalW (fun _ => 1) + (-z)*evalW θ at vanish
  rw [zval _ ln,zval _ nn,mul_zero,add_zero] at vanish
  have scale := bidegreeEvalScale P hp.1 a b 1 (1-D.θ (I 0)*z)
  simp only [one_mul,one_pow,pow_one,vanish,aeval_eq_eval] at scale
  exact (mul_ne_zero q nonzero) scale.symm

end
end SquareFreeQuintic
