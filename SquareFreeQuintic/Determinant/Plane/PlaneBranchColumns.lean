/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneBranchMixedDegree
import SquareFreeQuintic.Determinant.Residues.IntegralDeterminant

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The coefficient rank of plane forms detects independence at the generic
point of the original branch for every list of sections of one bidegree. -/
theorem planeUnitBranchColumnIndependence (D : Branch K) (full : fullProjections D 2)
    (m : PlaneBranchPencilModel D) {ι : Type*} {A B : ℕ} (Q : ι → BiPoly 5)
    (deg : ∀ i,bidegree (Q i) A B) :
    LinearIndependent ℂ (fun i => aeval (Sum.elim (planeCoordinateForm m.chart) (planeBranchNet m)) (Q i)) ↔
      LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b) (Q i)) := by
  let a := planeCoordinateForm m.chart
  let b := planeBranchNet m
  let h := (b 0).totalDegree
  let x := D.a ∘ m.idx
  obtain ⟨linear,fixed,t,tn,rep⟩ := planeUnitBranchPresentation D full m
  let c := IsScalarTower.toAlgHom ℂ K (Polynomial K)
  let cone := aeval (R := ℂ) (fun i => Polynomial.C (x i)*Polynomial.X)
  let u := Polynomial.X (R := K)
  let v := Polynomial.C t*u^h
  have left (i) : cone (a i)=u*c (D.a i) := by
    rw [show cone (a i)=_ from (linear i).aeval_C_mul_X x,m.coordinates i,pow_one,mul_comm]
    rfl
  have right (i) : cone (b i)=v*c (D.b i) := by
    rw [show cone (b i)=_ from (fixed i).aeval_C_mul_X x,rep,map_mul]
    change _=(_*_)*Polynomial.C (D.b i)
    ring
  let g := LinearMap.mulLeft ℂ (u^A*v^B)
  have gi : Function.Injective g := mul_right_injective₀ (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (pow_ne_zero _ (mul_ne_zero (Polynomial.C_ne_zero.mpr tn) (pow_ne_zero _ Polynomial.X_ne_zero))))
  let plane (i) := aeval (Sum.elim a b) (Q i)
  let branch (i) := aeval (Sum.elim D.a D.b) (Q i)
  have equal : cone ∘ plane = g ∘ c ∘ branch := by
    funext i
    let q := map (algebraMap ℂ (Polynomial K)) (Q i)
    have support : ∀ n∈q.support,(∑ j,n (.inl j))=A ∧ (∑ j,n (.inr j))=B :=
      fun n hn => deg i n (support_map_subset _ _ hn)
    have scale := scaleGridSection q A B support (c ∘ D.a) (c ∘ D.b) u v
    simp only [q,eval_map] at scale
    change cone (aeval (Sum.elim a b) (Q i)) = (u^A*v^B)*c (aeval (Sum.elim D.a D.b) (Q i))
    rw [comp_aeval_apply,comp_aeval_apply]
    have L : (fun j => cone (Sum.elim a b j)) = Sum.elim (fun j => u*c (D.a j)) (fun j => v*c (D.b j)) := by
      funext j; cases j with | inl j => exact left j | inr j => exact right j
    have R : (fun j => c (Sum.elim D.a D.b j))=Sum.elim (c ∘ D.a) (c ∘ D.b) := by
      funext j; cases j <;> rfl
    rw [L,R]
    exact scale
  change LinearIndependent ℂ plane ↔ LinearIndependent ℂ branch
  have inj : Function.Injective cone := planeBranchConeIndependent D full m.idx
  rw [←cone.toLinearMap.linearIndependent_iff_of_injOn inj.injOn (v := plane)]
  change LinearIndependent ℂ (cone ∘ plane) ↔ _
  rw [equal]
  exact (g.comp c.toLinearMap).linearIndependent_iff_of_injOn (gi.comp c.injective).injOn

end
end SquareFreeQuintic
