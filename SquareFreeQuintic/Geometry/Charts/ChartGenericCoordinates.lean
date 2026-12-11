/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartIntegralBranchCut

/-! Reconstruction of the parent function field from the two normalized conjugate blocks. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset IntermediateField
noncomputable section

private theorem recoverChartBlock {F : Type*} [Field F] [Algebra ℂ F] (E : IntermediateField ℂ F)
    (o : Fin 5) (x : Fin 5 → F) (pivot : x o=1) (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det) :
    let φ := algebraMap ℂ F
    let y := (U.map φ).mulVec x
    y 0≠0 → (∀ i,y i/y 0∈E) → ∀ k,x k∈E := by
  intro φ y nz mem
  let v := fun j => y j/y 0
  let z := (U⁻¹.map φ).mulVec v
  have inside (k) : z k∈E := by
    change ∑ j, algebraMap ℂ F (U⁻¹ k j)*(y j/y 0) ∈ E
    exact E.sum_mem fun j _ => E.mul_mem (E.algebraMap_mem _) (mem j)
  have ident (k) : z k=x k/y 0 := by
    have cancel : U⁻¹.map φ * U.map φ = 1 := by
      change φ.mapMatrix U⁻¹ * φ.mapMatrix U = _
      rw [←map_mul,U.nonsing_inv_mul unit,map_one]
    have back : (U⁻¹.map φ).mulVec y=x := by dsimp only [y]; rw [mulVec_mulVec,cancel,one_mulVec]
    rw [←congrFun back k]
    change (∑ j,φ (U⁻¹ k j)*(y j/y 0)) = (∑ j,φ (U⁻¹ k j)*y j)/y 0
    simp only [Finset.sum_div,mul_div_assoc]
  intro k
  have h := E.div_mem (inside k) (inside o)
  rwa [ident,ident,pivot,div_div_div_cancel_right₀ nz,div_one] at h

/-- On the function field of a parent in the eight-variable affine chart,
taking both normalized conjugate blocks preserves the entire field.
The two integer basis pivots may be different from the tree pivots. -/
theorem gridChartConjugatesGenerate {F : Type*} [Field F] [Algebra ℂ F]
    (w : Fin 8 → F) (gen : adjoin ℂ (Set.range w)=⊤) (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4))
    (a b : Fin 5) (U V : Matrix (Fin 5) (Fin 5) ℂ) (hu : IsUnit U.det) (hv : IsUnit V.det) :
    let x := fun k => aeval w (gridChartForms a (vars.symm ∘ Sum.inl) U k)
    let y := fun k => aeval w (gridChartForms b (vars.symm ∘ Sum.inr) V k)
    x 0≠0 → y 0≠0 →
    adjoin ℂ (Set.range (fun i => x i/x 0) ∪ Set.range (fun i => y i/y 0))=⊤ := by
  intro x y nx ny
  let E := adjoin ℂ (Set.range (fun i => x i/x 0) ∪ Set.range (fun i => y i/y 0))
  let input (o : Fin 5) (v : Fin 4 → Fin 8) (k : Fin 5) : F := Fin.cases 1 (fun j => w (v j)) (Equiv.swap 0 o k)
  have ev (o v U k) : aeval w (gridChartForms o v U k) =
      ((U.map (algebraMap ℂ F)).mulVec (input o v)) k := by
    simp only [gridChartForms,map_sum,map_mul,aeval_C,mulVec,dotProduct,Matrix.map_apply]
    apply sum_congr rfl
    intro i _
    dsimp only [input]
    generalize Equiv.swap 0 o i=j
    cases j using Fin.cases <;> simp
  have get (o v M) (unit : IsUnit M.det) (z : Fin 5 → F)
      (eqn : z=fun i => aeval w (gridChartForms o v M i)) (live : z 0≠0) (inside : ∀ j,z j/z 0∈E) :
      ∀ j,w (v j)∈E := by
    have same : z=(M.map (algebraMap ℂ F)).mulVec (input o v) := eqn.trans (funext (ev o v M))
    rw [same] at live inside
    have block :=  recoverChartBlock E o (input o v) (by simp [input]) M unit live inside
    exact fun j => by simpa [input] using block (Equiv.swap 0 o j.succ)
  have left := get a (vars.symm ∘ Sum.inl) U hu x rfl nx (fun j => subset_adjoin ℂ _
    (Or.inl (Set.mem_range_self j)))
  have right := get b (vars.symm ∘ Sum.inr) V hv y rfl ny (fun j => subset_adjoin ℂ _
    (Or.inr (Set.mem_range_self j)))
  apply top_unique
  rw [←gen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := vars.symm.surjective i
  cases j with
  | inl j => exact left j
  | inr j => exact right j

end
end SquareFreeQuintic
