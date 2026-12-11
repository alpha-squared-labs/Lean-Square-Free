/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveBlockDegrees
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLineRecovery
import all SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLinearField
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! Exclusion of a double cover of a line in the quadratic endpoint. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule IntermediateField TauCeti TauCeti.AlgebraicGeometry
noncomputable section

private theorem spanPair {K : Type} [Field K] [Algebra ℂ K] (a : Fin 5 → K) (one : a 0=1)
    (t : K) (tr : Transcendental ℂ t) (mem : t∈span ℂ (Set.range a)) :
    let V := span ℂ (Set.range ![t,(1:K)])
    V ≤ span ℂ (Set.range a) ∧ Module.finrank ℂ V=2 := by
  have li : LinearIndependent ℂ ![t,(1:K)] := by
    apply linearIndependent_fin2.mpr
    refine ⟨one_ne_zero,fun c h => ?_⟩
    have eqn : algebraMap ℂ K c=t := by simpa [Algebra.smul_def] using h
    exact tr (eqn ▸ isAlgebraic_algebraMap c)
  refine ⟨span_le.mpr ?_,by simp [finrank_span_eq_card li]⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact mem
  · exact one ▸ (subset_span (Set.mem_range_self 0) : a 0∈span ℂ (Set.range a))

/-- For an actual curve of degrees (2,2) or (2,3), the left coordinates
span a plane. In particular a degree-two map to a line is impossible.
The right linear relation comes from the mixed degree on the whole curve. -/
theorem curveQuadraticProjection {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) :
    Module.finrank ℂ (span ℂ (Set.range D.a))=3 ∧
      ∃ c : Fin 5 → ℂ,c≠0 ∧ ∑ i,c i • D.b i=0 := by
  classical
  have bounds := curveBlockSpanBound D rank d mixed
  have notind : ¬LinearIndependent ℂ D.b := by
    intro li
    have eqn := finrank_span_eq_card li
    rw [Fintype.card_fin] at eqn
    omega
  rw [Fintype.linearIndependent_iff] at notind
  push Not at notind
  obtain ⟨c,rel,i,nonzero⟩ := notind
  have nc : c≠0 := fun h => nonzero (congrFun h i)
  refine ⟨?_,c,nc,rel⟩
  let W := span ℂ (Set.range D.a)
  let : Module.Finite ℂ W := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨j,tr⟩ := varyingCoordinate D.a D.b D.normalized.1 D d mixed (Or.inl ⟨rfl,rfl,by omega⟩)
  obtain ⟨sub,dim⟩ := spanPair D.a D.normalized.1 (D.a j) tr (subset_span (Set.mem_range_self j))
  have atLeast : 2≤Module.finrank ℂ W := dim ▸ Submodule.finrank_mono sub
  by_contra bad
  have line : Module.finrank ℂ W=2 := by dsimp only [W] at *; omega
  let E := blockField D.a
  have curve : Algebra.trdeg ℂ E=1 := by
    apply le_antisymm ((trdeg_le_of_injective E.val E.val.injective).trans_eq rank)
    apply Cardinal.one_le_iff_ne_zero.mpr
    intro zero
    let x : E := ⟨D.a j,subset_adjoin ℂ _ (Set.mem_range_self j)⟩
    have alg : Algebra.IsAlgebraic ℂ E := trdeg_eq_zero_iff.mp zero
    exact tr ((alg.isAlgebraic x).algHom E.val)
  have gen := (curveLineRelationField D curve line c nc rel).2
  obtain ⟨hF,dega,_⟩ := curveBlockPoleDegrees D rank d mixed
  let v (i) := Units.mk0 (D.a i) (D.unitCoords i).1
  obtain ⟨t,ht,trans,poles⟩ := commonPolePencil hF v (Units.ext D.normalized.1) gen
  obtain ⟨sub,dim⟩ := spanPair D.a D.normalized.1 (t:K) trans ht
  have full := Submodule.eq_of_le_of_finrank_eq sub (dim.trans line.symm)
  let F := adjoin ℂ {(t:K)}
  have inc : span ℂ (Set.range ![(t:K),(1:K)])≤F.toSubalgebra.toSubmodule := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact subset_adjoin ℂ _ (Set.mem_singleton _)
    · exact F.one_mem
  have top : F=⊤ := by
    apply top_unique
    rw [←gen]
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact inc (full.symm ▸ (subset_span (Set.mem_range_self i) : D.a i∈W))
  have degree := Divisor.degree_poles hF t trans
  change Divisor.degree (Divisor.poles hF t)=(Module.finrank F K:ℤ) at degree
  rw [poles,dega,top,IntermediateField.finrank_top,two] at degree
  norm_num at degree

end
end SquareFreeQuintic
