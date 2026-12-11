/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSectionKernel
public import SquareFreeQuintic.Determinant.Grid.IntegralConjugateGrid
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Restricting a projective branch section to the original affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset OAI.QuarticPowerFree
noncomputable section

/-- The five conjugate linear forms in an original affine pivot chart.
The pivot-first order for the integral basis and the tree pivot may differ. -/
def gridChartForms (axis : Fin 5) (var : Fin 4 → Fin 8) (U : Matrix (Fin 5) (Fin 5) ℂ)
    (i : Fin 5) : MvPolynomial (Fin 8) ℂ :=
  ∑ k, C (U i k) * Fin.cases 1 (fun j => X (var j)) (Equiv.swap 0 axis k)

theorem gridChartFormDegree (o : Fin 5) (var : Fin 4 → Fin 8) (M : Matrix (Fin 5) (Fin 5) ℂ)
    (i : Fin 5) : (gridChartForms o var M i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro k _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  generalize Equiv.swap 0 o k = j
  cases j using Fin.cases <;> simp

/-- Pull back both conjugate blocks to the eight selected affine coordinates. -/
def gridChartBranchSection (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (Q : BiPoly 5) : MvPolynomial (Fin 8) ℂ :=
  aeval (Sum.elim (gridChartForms a (vars.symm ∘ Sum.inl) U) (gridChartForms b (vars.symm ∘ Sum.inr) V)) Q

theorem gridChartBranchDegree (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (Q : BiPoly 5) {A B : ℕ} (deg : bidegree Q A B) :
    (gridChartBranchSection vars a b U V Q).totalDegree ≤ A+B := by
  have dq : Q.totalDegree ≤ A+B := by
    apply Finset.sup_le
    intro m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_sum_type,(deg m hm).1,(deg m hm).2]
  exact (totalDegree_aeval_le Q (D := 1) (fun j _ => by cases j <;> apply gridChartFormDegree)).trans (by simpa using dq)

private theorem substituteChart {F : Type*} [Field F] [Algebra ℂ F] (w : Fin 8 → F)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (U V : Matrix (Fin 5) (Fin 5) ℂ)
    (x y : Fin 5 → F) (u v : F) (Q : BiPoly 5) {A B : ℕ} (deg : bidegree Q A B)
    (left : ∀ k, aeval w (gridChartForms a (vars.symm ∘ Sum.inl) U k)=u*x k)
    (right : ∀ k, aeval w (gridChartForms b (vars.symm ∘ Sum.inr) V k)=v*y k) :
    aeval w (gridChartBranchSection vars a b U V Q)=u^A*v^B*aeval (Sum.elim x y) Q := by
  rw [gridChartBranchSection,comp_aeval_apply,←bidegreeEvalScale Q deg]
  congr 2
  funext j
  cases j with
  | inl j => exact left j
  | inr j => exact right j

/-- At the generic point of the parent prime the two blocks may have independent
nonzero scalars. A section proper on the branch gives a proper affine cut. -/
theorem gridChartBranchProper {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (I : Ideal (MvPolynomial (Fin 8) ℂ)) (w : Fin 8 → F) (generic : I ≤ RingHom.ker (aeval w).toRingHom)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (U V : Matrix (Fin 5) (Fin 5) ℂ)
    (u v : F) (hu : u≠0) (hv : v≠0)
    (left : ∀ k, aeval w (gridChartForms a (vars.symm ∘ Sum.inl) U k)=u*D.a k)
    (right : ∀ k, aeval w (gridChartForms b (vars.symm ∘ Sum.inr) V k)=v*D.b k)
    (Q : BiPoly 5) {A B : ℕ} (deg : bidegree Q A B) (live : Q∉imageIdeal D (Function.Embedding.refl _)) :
    gridChartBranchSection vars a b U V Q∉I := by
  intro member
  have zero := generic member
  change aeval w _=0 at zero
  rw [substituteChart w vars a b U V D.a D.b u v Q deg left right] at zero
  have ev := (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))
  apply live
  change coneScaleEval D.a D.b Q=0
  let d : Bool →₀ ℕ := Finsupp.single false A + Finsupp.single true B
  rw [scale_homogeneous D.a D.b Q d (by simpa [d] using deg),ev,map_zero]

private theorem representativeForms (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (p : PrimitiveGridBlock × PrimitiveGridBlock) (ha : p.1.val a≠0) (hb : p.2.val b≠0)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) :
    let z := gridAffineRatios (F := ℂ) vars a b p
    (∀ i, eval z (gridChartForms a (vars.symm ∘ Sum.inl) U i) =
      (U.mulVec (fun k => (p.1.val k:ℂ)) i)/(p.1.val a:ℂ)) ∧
    (∀ i, eval z (gridChartForms b (vars.symm ∘ Sum.inr) V i) =
      (V.mulVec (fun k => (p.2.val k:ℂ)) i)/(p.2.val b:ℂ)) := by
  intro z
  constructor <;> intro i <;> simp only [gridChartForms,map_sum,map_mul,eval_C,mulVec,dotProduct,Finset.sum_div]
  · apply sum_congr rfl; intro k _
    obtain ⟨j,rfl⟩ := (Equiv.swap 0 a).surjective k
    cases j using Fin.cases <;> simp [z,gridAffineRatios,mul_div_assoc,ha]
  · apply sum_congr rfl; intro k _
    obtain ⟨j,rfl⟩ := (Equiv.swap 0 b).surjective k
    cases j using Fin.cases <;> simp [z,gridAffineRatios,mul_div_assoc,hb]

/-- On an actual primitive row, a section through its normalized conjugates
vanishes in the parent tree chart even if the two chart pivots differ. -/
theorem gridChartBranchZero (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (p : PrimitiveGridBlock × PrimitiveGridBlock) (ha : p.1.val a≠0) (hb : p.2.val b≠0)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (Q : BiPoly 5) {A B : ℕ} (deg : bidegree Q A B) :
    let x := U.mulVec (fun i => (p.1.val i:ℂ))
    let y := V.mulVec (fun i => (p.2.val i:ℂ))
    x 0≠0 → y 0≠0 → eval (Sum.elim (fun i => x i/x 0) (fun i => y i/y 0)) Q=0 →
    eval (gridAffineRatios vars a b p) (gridChartBranchSection vars a b U V Q)=0 := by
  intro x y nx ny zero
  obtain ⟨left,right⟩ := representativeForms vars a b p ha hb U V
  let z := gridAffineRatios (F := ℂ) vars a b p
  have l (i) : aeval z (gridChartForms a (vars.symm ∘ Sum.inl) U i)=(x 0/(p.1.val a:ℂ))*(x i/x 0) := by
    rw [aeval_eq_eval,left]; change x i/_=_; field_simp
  have r (i) : aeval z (gridChartForms b (vars.symm ∘ Sum.inr) V i)=(y 0/(p.2.val b:ℂ))*(y i/y 0) := by
    rw [aeval_eq_eval,right]; change y i/_=_; field_simp
  simpa only [aeval_eq_eval,zero,mul_zero] using substituteChart z vars a b U V _ _ _ _ Q deg l r

end
end SquareFreeQuintic
