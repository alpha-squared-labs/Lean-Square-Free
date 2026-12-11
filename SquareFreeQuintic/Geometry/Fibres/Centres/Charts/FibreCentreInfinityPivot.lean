/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreCommonPlane
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreCommonPlane
import Mathlib.Tactic

/-! Avoiding the projective boundary for a surface with a live pivot.
Other ambient coordinates may vanish identically on the surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem chartOpens {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (i : Fin 5) (pivot : x i≠0) (k : Fin 4) (h : Fin 3) (v : Fin 2)
    (dim : ∀ r,Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom)≤2) :
    let n := fun a => i.succAbove (k.succAbove a)
    let r := n (h.succAbove v)
    fibreCentreSlopeOpens fun d b => ∀ z, fibreCentreOnProjectedSurface x z → z r ≠ 0 → z i=0 →
      z (n h) = ∑ j,d j*z (n (h.succAbove j)) → z (i.succAbove k) ≠ ∑ j,b j*z (n j) := by
  intro n r
  by_cases dead : x r=0
  · refine ⟨1,one_ne_zero,fun _ _ => ⟨1,one_ne_zero,fun _ _ z lies nz => ?_⟩⟩
    exact (nz (by simpa using lies (X r) 1 (isHomogeneous_X ℂ r) (by simpa using dead))).elim
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  let C : Fin 5 → A₄ ⧸ I := r.insertNth 1 (fun j => Ideal.Quotient.mk I (X j))
  have ci : C i≠0 := by
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (show i≠r from (Fin.succAbove_ne i _).symm)
    rw [←hj] at pivot ⊢
    change r.insertNth (α := fun _ => A₄ ⧸ I) 1 (fun a => Ideal.Quotient.mk I (X a)) (r.succAbove j)≠0
    rw [Fin.insertNth_apply_succAbove,ne_eq,Ideal.Quotient.eq_zero_iff_mem]
    intro mem
    apply div_ne_zero pivot dead
    simpa [fibreBoundaryBaseEvaluation] using congrArg Subtype.val (show fibreBoundaryBaseEvaluation x r (X j)=0 from mem)
  obtain ⟨D,nD,f⟩ := fibreCentreInfinityChart (dim r) (C i) (C (i.succAbove k)) ci (C ∘ n) h v
    (by change C r=1; exact Fin.insertNth_apply_same ..)
  refine ⟨D,nD,fun d hd => ?_⟩
  obtain ⟨B,nB,g⟩ := f d hd
  refine ⟨B,nB,fun b hb z lies nz zero Y W => ?_⟩
  obtain ⟨φ,coords⟩ := fibreCentreChartPoint x z r dead nz lies
  change ∀ j, φ (C j)=z j/z r at coords
  apply g b hb φ
  · rw [coords,zero,zero_div]
  · simp only [Function.comp_apply,coords,←mul_div_assoc,←Finset.sum_div,Y]
  · simp only [Function.comp_apply,coords,←mul_div_assoc,←Finset.sum_div,W]

/-- The two hyperplanes can exclude every point of the surface at
infinity even when some other coordinate hyperplanes contain the surface. -/
theorem fibreCentreInfinityPivotOpen {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (i : Fin 5) (pivot : x i≠0) (k : Fin 4) (h : Fin 3)
    (dim : ∀ r,Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom)≤2) :
    fibreCentreSlopeOpens fun d b => fibreCentreNoInfinity x i k h d b := by
  let n := fun a => i.succAbove (k.succAbove a)
  obtain ⟨D,nD,first⟩ := pairOpens (chartOpens x i pivot k h 0 dim) (chartOpens x i pivot k h 1 dim)
  refine ⟨D,nD,fun d hd => ?_⟩
  obtain ⟨B,nB,second⟩ := first d hd
  refine ⟨B,nB,fun b hb z lies zero Y W => ?_⟩
  change z (n h)=∑ j,d j*z (n (h.succAbove j)) at Y
  change z (i.succAbove k)=∑ j,b j*z (n j) at W
  have free (v : Fin 2) : z (n (h.succAbove v))=0 := by
    by_contra nz
    fin_cases v
    · exact (second b hb).1 z lies nz zero Y W
    · exact (second b hb).2 z lies nz zero Y W
  have normal (j) : z (n j)=0 := by
    cases j using Fin.succAboveCases h with
    | x => simpa only [free,mul_zero,Finset.sum_const_zero] using Y
    | p j => exact free j
  funext j
  change z j=0
  cases j using Fin.succAboveCases i with
  | x => exact zero
  | p j =>
    cases j using Fin.succAboveCases k with
    | x => simpa only [normal,mul_zero,Finset.sum_const_zero] using W
    | p j => exact normal j

end
end SquareFreeQuintic
