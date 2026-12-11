/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartProjectionDegree
import all SquareFreeQuintic.Counting.Patches.PatchEquations

/-! Bounded integral equations on a single projected grid block. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

/-- The four rational coordinates with the original axis as denominator. -/
def gridBlockAffineRatios {F : Type*} [Field F] (axis : Fin 5) (p : PrimitiveGridBlock) (j : Fin 4) : F :=
  (p.val (Equiv.swap 0 axis j.succ) : F)/(p.val axis : F)

/-- On a single projected block the degree cap supplies either a proper
equation through the entire finite sample or an integral patch with a
generically nonzero Jacobian minor. -/
theorem gridBlockCutOrPatch {ι : Type*} [Fintype ι] (axis : Fin 5) (pt : ι → PrimitiveGridBlock)
    (axes : ∀ i,(pt i).val axis≠0) (H : ℝ) (hH : 1≤H)
    (height : ∀ i j, |((pt i).val j:ℝ)|≤H)
    (I : Ideal (MvPolynomial (Fin 4) ℂ)) [I.IsPrime] (e : ℕ) (deg : affineDegree I≤e)
    (onI : ∀ P ∈ I,∀ i,eval (gridBlockAffineRatios axis (pt i)) P=0) :
    (∃ P : MvPolynomial (Fin 4) ℂ,P.totalDegree≤e ∧ P∉I ∧
      ∀ i,eval (gridBlockAffineRatios axis (pt i)) P=0) ∨
    ∃ P : IntegerPatch 4,P.On I ∧ P.Bounded e H := by
  let t (i) := (pt i).val axis
  let y (i) (j : Fin 4) := (pt i).val (Equiv.swap 0 axis j.succ)
  have clear (i j) : (t i:ℂ)*gridBlockAffineRatios axis (pt i) j=(y i j:ℂ) := by
    change (t i:ℂ)*((y i j:ℂ)/(t i:ℂ))=y i j
    rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast axes i)]
  obtain ⟨G,dG,hG,zero,span⟩ := cleared_kernel (F := ℂ) (fun i => gridBlockAffineRatios axis (pt i)) t y
    axes clear H hH (fun i => height i axis) (fun i j => height i (Equiv.swap 0 axis j.succ)) e
  let P (j) := MvPolynomial.map (Int.castRingHom ℂ) (G j)
  by_cases inside : ∀ j,P j∈I
  · right
    obtain ⟨free,_,indep⟩ := affineDimension_independent_coordinates I Ideal.IsPrime.ne_top'
    obtain ⟨J,hJ,f,df,mem,minor⟩ := bounded_generic_jacobian I (coordinateHilbert I) le_rfl
      (coordinateHilbert_eventually I) deg free indep
    have nz : (Matrix.of (fun i j : ↥(Jᶜ) => aeval (genericPoint I) (pderiv j.val (f i)))).det ≠ 0 := by
      change Matrix.det (fun i j : ↥(Jᶜ) => aeval (genericPoint I) (pderiv j.val (f i))) ≠ 0
      rw [← aeval_jacobian_det]
      exact mt (aeval_genericPoint_eq_zero_iff I _).mp minor
    obtain ⟨idx,_,unit⟩ := exists_nonsingular_jacobian_of_span (genericPoint I) (fun j : ↥(Jᶜ) => j.val)
      P f (fun i => span (f i) (df i) (onI _ (mem i))) nz
    let Q : IntegerPatch 4 := ⟨J,fun i => G (idx i)⟩
    refine ⟨Q,⟨hJ,fun i => inside (idx i),?_⟩,⟨e,le_rfl,fun i => dG _,fun i m => ?_⟩⟩
    · rw [map_integer_minor]
      intro hm
      apply unit
      rw [← aeval_jacobian_det]
      exact (aeval_genericPoint_eq_zero_iff I _).mpr hm
    · simpa only [Q,Fintype.card_fin] using hG (idx i) m
  · obtain ⟨j,out⟩ := not_forall.mp inside
    refine Or.inl ⟨P j,?_,out,zero j⟩
    simpa only [P,totalDegree,support_map_of_injective (G j) (f := Int.castRingHom ℂ)
      (Int.cast_injective (α := ℂ))] using dG j

/-- Choose the projected patch from the original box points on the parent.
No residue class or choice of primes is used to select its equations. -/
theorem gridChartProjectedPatchChoice {ι : Type} {d : ℕ} (T : GridChartTree ι d)
    (C : GridChartPiece) [C.1.IsPrime] (s : Bool) (e : ℕ) :
    let v := T.vars.symm ∘ (if s then Sum.inr else Sum.inl)
    let I := chartProjectionIdeal C.1 v
    affineDegree I≤e →
    (∃ P : MvPolynomial (Fin 4) ℂ,P.totalDegree≤e ∧ P∉I ∧
      ∀ z : T.box,(∀ f ∈ C.1,eval (gridAffineRatios T.vars T.a T.b (T.dir z)) f=0) →
        eval (gridAffineRatios T.vars T.a T.b (T.dir z) ∘ v) P=0) ∨
    ∃ P : IntegerPatch 4,P.On I ∧ P.Bounded e T.H := by
  classical
  intro v I deg
  let S := {z : T.box // ∀ f ∈ C.1,eval (gridAffineRatios T.vars T.a T.b (T.dir z)) f=0}
  let axis := if s then T.b else T.a
  let p (z : S) := if s then (T.dir z.val).2 else (T.dir z.val).1
  have ratio (z : S) : gridBlockAffineRatios axis (p z) =
      (gridAffineRatios T.vars T.a T.b (T.dir z.val) ∘ v : Fin 4 → ℂ) := by
    funext j
    cases s <;> simp [gridBlockAffineRatios,gridAffineRatios,axis,p,v,Function.comp_def]
  have live (z : S) : (p z).val axis≠0 := by
    have h := T.axes z.val z.val.property
    cases s
    · exact h.1
    · exact h.2
  have height (z : S) (j) : |((p z).val j:ℝ)|≤T.H := by
    have h := T.height z.val z.val.property j
    cases s
    · exact h.1
    · exact h.2
  have rows (P : MvPolynomial (Fin 4) ℂ) (hp : P∈I) (z : S) :
      eval (gridBlockAffineRatios axis (p z)) P=0 := by
    have on := z.property (rename v P) (show rename v P ∈ C.1 from hp)
    rwa [eval_rename,← ratio z] at on
  rcases gridBlockCutOrPatch axis p live T.H T.one_le height I e deg rows with cut | smooth
  · obtain ⟨P,dP,out,zero⟩ := cut
    exact Or.inl ⟨P,dP,out,fun z hz => (by simpa only [ratio ⟨z,hz⟩] using zero ⟨z,hz⟩)⟩
  · exact Or.inr smooth

end
end SquareFreeQuintic
