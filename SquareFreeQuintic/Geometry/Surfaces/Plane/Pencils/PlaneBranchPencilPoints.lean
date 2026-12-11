/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencilModel
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneBranchCoordinates

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The equation for time on the two-scale cone. It extends across the
base locus of the reduced pencil. -/
private theorem timeRelation (D : Branch K) (I : Fin 3 ↪ Fin 5)
    {g : ℕ} {N L : MvPolynomial (Fin 3) ℂ} (dn : N.IsHomogeneous g)
    (dl : L.IsHomogeneous g) (ratio : aeval (D.a ∘ I) N = D.n * aeval (D.a ∘ I) L) :
    let lift := rename (R := ℂ) (fun i : Fin 3 => (Sum.inl (I i) : Fin 5 ⊕ Fin 5))
    let U := productCoordinate (h := 5)
    lift N*(U 0-U 1) - lift L*(C (D.θ 1)*U 0-C (D.θ 0)*U 1) ∈
      imageIdeal D (Function.Embedding.refl _) := by
  intro lift U
  let S := MvPolynomial Bool K
  let x := D.a ∘ I
  let u (i : Fin 5) := D.a i^2*D.b i
  let coord : Fin 5 ⊕ Fin 5 → S := Sum.elim (fun i => C (D.a i)*X false) (fun i => C (D.b i)*X true)
  let ev := aeval (R := ℂ) coord
  let φ := algebraMap ℂ K
  let t : S := X false^2*X true
  have first (Q : MvPolynomial (Fin 3) ℂ) (dq : Q.IsHomogeneous g) :
      ev (lift Q) = (X false : S)^g * C (aeval x Q) := by
    rw [show ev (lift Q) = _ from aeval_rename _ coord Q]
    let y (i : Fin 3) := algebraMap K S (x i)
    have scaled : coord ∘ (fun i : Fin 3 => Sum.inl (I i)) = (X false : S) • y := by
      funext i
      change C (x i)*X false = X false*C (x i)
      ring
    rw [scaled,dq.aeval_smul_of_algebra,smul_eq_mul]
    exact congrArg _ (MvPolynomial.aeval_algebraMap_apply S x Q)
  have prod (i : Fin 5) : ev (U i) = C (u i)*t := by
    simp only [ev,U,productCoordinate,map_mul,map_pow,aeval_X,coord,Sum.elim_inl,Sum.elim_inr,
      u,t,map_mul,map_pow]
    ring
  have cval (z : ℂ) : ev (C z) = C (φ z) := by
    rw [show ev (C z) = _ from aeval_C coord z,IsScalarTower.algebraMap_apply ℂ K S]; rfl
  have normal : u 0=1 := by simp [u,D.normalized.1,D.normalized.2]
  have gen : D.n*(u 0-u 1) = φ (D.θ 1)*u 0-φ (D.θ 0)*u 1 := by
    rw [normal]
    dsimp only [φ,u]
    linear_combination -(D.incidence 1)
  change ev _ = 0
  simp only [map_sub,map_mul,first N dn,first L dl,prod,cval]
  have h := congrArg (C : K → MvPolynomial Bool K) gen
  simp only [map_mul,map_sub] at h
  rw [ratio,map_mul]
  linear_combination (X false^g * C (aeval x L) * t) * h

/-- Every balanced sample on the original branch satisfies L = z N in
the affine chart of the same triple, including points at which both vanish. -/
theorem planeBranchPencilSample (D : Branch K) (I : Fin 3 ↪ Fin 5)
    {g : ℕ} {N L : MvPolynomial (Fin 3) ℂ} (dn : N.IsHomogeneous g)
    (dl : L.IsHomogeneous g) (ratio : aeval (D.a ∘ I) N = D.n * aeval (D.a ∘ I) L)
    {U V : Matrix (Fin 5) (Fin 5) ℂ} {M : ℝ} (bound : 1 ≤ M)
    (p : PairedDirectionPoint U V D.θ M) :
    let a := U.mulVec (integralDirection p.left)
    let b := V.mulVec (integralDirection p.right)
    Sum.elim a b ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) →
      let x (i : Fin 3) := a (I i)/a (I 0)
      eval x L = (p.z : ℂ)*eval x N := by
  intro a b point x
  have pos : 0 < 1/M := by have := zero_lt_one.trans_le bound; positivity
  have an (i) : a i ≠ 0 := norm_pos_iff.mp (pos.trans_le (p.leftBalance.conjugate i).1)
  have bn (i) : b i ≠ 0 := norm_pos_iff.mp (pos.trans_le (p.rightBalance.conjugate i).1)
  obtain ⟨s,inc⟩ := p.incidence
  have sn : s ≠ 0 := by
    intro z
    exact (mul_ne_zero (pow_ne_zero 2 (an 0)) (bn 0)) (by simpa [z] using inc 0)
  have eqn := point _ (timeRelation D I dn dl ratio)
  let e := aeval (R := ℂ) (Sum.elim a b)
  have prod (i : Fin 5) : e (productCoordinate i) = s*(1-D.θ i*(p.z : ℂ)) := by
    simpa [e,productCoordinate] using inc i
  simp only [map_sub,map_mul,aeval_C,Algebra.algebraMap_self_apply,aeval_rename] at eqn
  change aeval (a ∘ I) N*(e (productCoordinate 0)-e (productCoordinate 1)) -
    aeval (a ∘ I) L*(D.θ 1*e (productCoordinate 0)-D.θ 0*e (productCoordinate 1)) = 0 at eqn
  rw [prod,prod] at eqn
  have nonzero := mul_ne_zero sn (sub_ne_zero.mpr (D.distinct.ne (by decide : (1:Fin 5) ≠ 0)))
  have raw : aeval (a ∘ I) L = (p.z : ℂ)*aeval (a ∘ I) N := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show s*(D.θ 1-D.θ 0)*(_-_) = 0 by linear_combination -eqn)).resolve_left nonzero
  have scaled (Q : MvPolynomial (Fin 3) ℂ) (dq : Q.IsHomogeneous g) :
      eval x Q = (a (I 0))⁻¹^g * aeval (a ∘ I) Q := by
    simpa only [x,Pi.smul_def,smul_eq_mul,div_eq_inv_mul,Function.comp_def,aeval_eq_eval] using
      dq.aeval_smul_of_algebra (a ∘ I) (a (I 0))⁻¹
  rw [scaled L dl,scaled N dn,raw]
  ring

end
end SquareFreeQuintic
