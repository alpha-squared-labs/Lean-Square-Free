/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeRatioChart
public import SquareFreeQuintic.Determinant.Columns.PairedFieldColumns
import Mathlib.Tactic

/-! Lifting sections and a function-field basis on a paired coordinate projection. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Finset Module
noncomputable section

def coneProjectionRename {m h : ℕ} (I : Fin m ↪ Fin h) : BiPoly m →ₐ[ℂ] BiPoly h :=
  rename (Sum.map I I)

theorem coneProjectionRenameDegree {m h : ℕ} (I : Fin m ↪ Fin h) {F : BiPoly m} {d : ℤ × ℤ}
    (grade : F ∈ coneDegreeSpace m d) : coneProjectionRename I F ∈ coneDegreeSpace h d := by
  intro e ne
  have injective := I.injective.sumMap I.injective
  have mem := MvPolynomial.mem_support_iff.mpr ne
  rw [coneProjectionRename,support_rename_of_injective injective] at mem
  obtain ⟨r,hr,rfl⟩ := mem_image.mp mem
  have weight : Finsupp.weight coneBlockWeight (r.mapDomain (Sum.map I I)) =
      Finsupp.weight coneBlockWeight r := by
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
      (h := fun (j : Fin h ⊕ Fin h) (n : ℕ) => n • coneBlockWeight j)
      (fun _ => zero_nsmul _) (fun _ a b => add_nsmul _ a b)]
    congr 1
    funext j n
    cases j <;> rfl
  rw [weight]
  exact grade (MvPolynomial.mem_support_iff.mp hr)

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem coneProjectionRenameEval {m h : ℕ} (I : Fin m ↪ Fin h)
    (x y : Fin h → K) (p q : Fin m) (F : BiPoly m) :
    coneRatioEval x y (I p) (I q) (coneProjectionRename I F) =
      coneRatioEval (x ∘ I) (y ∘ I) p q F := by
  suffices (coneRatioEval x y (I p) (I q)).comp (coneProjectionRename I) =
      coneRatioEval (x ∘ I) (y ∘ I) p q from DFunLike.congr_fun this F
  apply algHom_ext
  rintro (i|i) <;> simp [coneRatioEval,coneProjectionRename]

/-- One pivot in each retained block suffices to generate the paired
function field. This identifies the fraction field used on the charts. -/
theorem pairedFieldPivotRatios (D : Branch K) {h : ℕ} (I : Fin h ↪ Fin 5) (o : Fin h) :
    IntermediateField.adjoin ℂ (Set.range (Sum.elim
      (fun i => D.a (I i)/D.a (I o)) (fun i => D.b (I i)/D.b (I o)))) = pairedField D I := by
  let A := IntermediateField.adjoin ℂ (Set.range (Sum.elim
    (fun i => D.a (I i)/D.a (I o)) (fun i => D.b (I i)/D.b (I o))))
  have left (i : Fin h) : D.a (I i)/D.a (I o) ∈ A :=
    IntermediateField.subset_adjoin ℂ _ ⟨Sum.inl i,rfl⟩
  have right (i : Fin h) : D.b (I i)/D.b (I o) ∈ A :=
    IntermediateField.subset_adjoin ℂ _ ⟨Sum.inr i,rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i|i,rfl⟩
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,o,rfl⟩)
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,o,rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
    · change D.a (I i)/D.a (I j) ∈ A
      simpa only [div_div_div_cancel_right₀ (D.unitCoords (I o)).1] using A.div_mem (left i) (left j)
    · change D.b (I i)/D.b (I j) ∈ A
      simpa only [div_div_div_cancel_right₀ (D.unitCoords (I o)).2] using A.div_mem (right i) (right j)

set_option maxHeartbeats 800000 in
/-- Monomials of one bidegree, evaluated in the retained pivots,
provide a basis for the full field over the paired projection. -/
theorem pairedProjectionChartBasis (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) :
    let S := Set.range (Sum.elim
      (fun i => D.a (I i)/D.a (I 0)) (fun i => D.b (I i)/D.b (I 0)))
    let k := finrank (pairedField D I) K
    ∃ (F : Fin k → BiPoly 5) (basis : Basis (Fin k) (IntermediateField.adjoin ℂ S) K),
      (∀ i, F i ∈ coneDegreeSpace 5 ((k-1 : ℕ),(k-1 : ℕ))) ∧
      ∀ i, basis i = coneRatioEval D.a D.b (I 0) (I 0) (F i) := by
  classical
  intro S k
  let e := coneRatioEval D.a D.b (I 0) (I 0)
  let E := pairedField D I
  have fE : FiniteDimensional E K := pairedProjectionFinite D 2 I full.1 full.2.1
  let _ : FiniteDimensional E K := fE
  obtain ⟨u,v,ind⟩ := pairedFieldMonomials D I full.1 full.2.1 k le_rfl
  let F (j : Fin k) : BiPoly 5 := (∏ t, X (.inl (u j t))) * (∏ t, X (.inr (v j t)))
  have grade (j : Fin k) : F j ∈ coneDegreeSpace 5 ((k-1 : ℕ),(k-1 : ℕ)) := by
    have left := IsWeightedHomogeneous.prod univ (fun t => (X (.inl (u j t)) : BiPoly 5))
      (fun _ => ((1,0) : ℤ × ℤ)) (fun _ _ => isWeightedHomogeneous_X ℂ coneBlockWeight _)
    have right := IsWeightedHomogeneous.prod univ (fun t => (X (.inr (v j t)) : BiPoly 5))
      (fun _ => ((0,1) : ℤ × ℤ)) (fun _ _ => isWeightedHomogeneous_X ℂ coneBlockWeight _)
    simpa [F,Prod.fst_sum,Prod.snd_sum,Prod.ext_iff] using left.mul right
  let c := (D.a (I 0) ^ (k-1) * D.b (I 0) ^ (k-1))⁻¹
  have live : c ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero _ (D.unitCoords (I 0)).1)
    (pow_ne_zero _ (D.unitCoords (I 0)).2))
  let f := LinearMap.mulLeft E c
  have eval (j : Fin k) : e (F j) = f ((∏ t, D.a (u j t)) * (∏ t, D.b (v j t))) := by
    simp only [e,F,map_mul,map_prod,coneRatioEval,aeval_X,Sum.elim_inl,Sum.elim_inr,
      f,LinearMap.mulLeft_apply,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,c]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have independent : LinearIndependent E (e ∘ F) := by
    rw [show (e ∘ F) = f ∘ (fun j => (∏ t, D.a (u j t)) * (∏ t, D.b (v j t))) from funext eval]
    exact ind.map' f (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ live))
  have fieldEq : IntermediateField.adjoin ℂ S = E := pairedFieldPivotRatios D I 0
  let _ : FiniteDimensional (IntermediateField.adjoin ℂ S) K := by rwa [fieldEq]
  have ind' : LinearIndependent (IntermediateField.adjoin ℂ S) (e ∘ F) := by rwa [fieldEq]
  have card : Fintype.card (Fin k) = finrank (IntermediateField.adjoin ℂ S) K := by
    rw [fieldEq,Fintype.card_fin]
  refine ⟨F,basisOfLinearIndependentOfCardEqFinrank' (e ∘ F) ind' card,grade,fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

end
end SquareFreeQuintic
