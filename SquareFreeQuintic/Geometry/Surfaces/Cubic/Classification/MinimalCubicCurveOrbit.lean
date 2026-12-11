/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicConjugateCurve
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicPlaneCurve
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import Mathlib.Tactic

/-! Distinctness and equal degrees of the five conjugates of a common curve. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Fin.NatCast
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem noThird {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (side : x=D.a ∨ x=D.b) (ind : LinearIndependent ℂ x) (deg : projectedDegree x 2 3)
    (P : Ideal A₅) [P.IsPrime] (sub : fibreCentreSurfaceIdeal x≤P) (dim : affineDimension P=2)
    (i j k : Fin 5) (ij : i≠j) (ki : k≠i) (kj : k≠j) (hi : X i∈P) (hj : X j∈P) : X k∉P := by
  intro hk
  let S := Finset.univ \ ({i,j,k} : Finset (Fin 5))
  have card : S.card=2 := by
    rw [show S=Finset.univ \ {i,j,k} from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [ij,ki.symm,kj.symm]
  obtain ⟨e,he⟩ := enumerateAxes S card
  have outside (l : Fin 5) (out : l∉Set.range e) : X l∈P := by
    have notin : l∉S := (he l).not.mp out
    have eqn : l=i ∨ l=j ∨ l=k := by
      simp [S] at notin
      tauto
    rcases eqn with rfl|rfl|rfl <;> assumption
  apply minimalCubicBranchNoCoordinateLine D x side ind deg (e 0) (e 1) (e.injective.ne (by decide))
  intro s t F n hF van
  exact minimalCubicFullCoordinateLine P dim e outside s t F (sub ((fibreCentreSurfaceEquation x F hF).mpr van))

/-- If two coordinate hyperplanes contained a curve of the cubic image, each
of five conjugate pairs would contain a curve of the same Hilbert degree.
Only the two displayed coordinates vanish identically on each curve. -/
theorem minimalCubicCurveOrbit {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (side : x=D.a ∨ x=D.b) (ind : LinearIndependent ℂ x) (deg : projectedDegree x 2 3)
    (P : Ideal A₅) [P.IsPrime] (sub : fibreCentreSurfaceIdeal x≤P) (dim : affineDimension P=2)
    (i j : Fin 5) (apart : i≠j) (hi : X i∈P) (hj : X j∈P) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (d : Fin 5) (Q : Fin 5 → Ideal A₅),d≠0 ∧ ∀ s,
      (Q s).IsPrime ∧ fibreCentreSurfaceIdeal x≤Q s ∧ affineDimension (Q s)=2 ∧
      affineDegree (Q s)=affineDegree P ∧ ∀ l,X (ρ l)∈Q s ↔ l=s ∨ l=s+d := by
  obtain ⟨ρ,σ,τ,π,shift,coeff,_,action⟩ := branchFiveCycle D
  have nz : x (π 0)≠0 := side.elim (fun h => h ▸ (D.unitCoords _).1) (fun h => h ▸ (D.unitCoords _).2)
  have coord (k) : τ (x k)=x (π k)/x (π 0) :=
    side.elim (fun h => h ▸ (action k).2.1) (fun h => h ▸ (action k).2.2)
  let a := ρ.symm i
  let d := ρ.symm j-a
  have target : a+d=ρ.symm j := by simp [d]
  have dn : d≠0 := fun h => apart (ρ.symm.injective (by simpa only [h,add_zero] using target))
  let R : ℕ → Ideal A₅ := Nat.rec P fun _ U => minimalCubicConjugateIdeal σ.toRingEquiv π U
  have run (n : ℕ) : (R n).IsPrime ∧ fibreCentreSurfaceIdeal x≤R n ∧ affineDimension (R n)=2 ∧
      affineDegree (R n)=affineDegree P ∧ X (ρ (a+(n:Fin 5)))∈R n ∧ X (ρ (a+d+(n:Fin 5)))∈R n := by
    induction n with
    | zero => exact ⟨inferInstanceAs P.IsPrime,sub,dim,rfl,by simpa [a,R] using hi,by simpa [R,target] using hj⟩
    | succ n ih =>
      obtain ⟨pr,le,dm,dg,first,last⟩ := ih
      obtain ⟨p',l',m',g',move⟩ := @minimalCubicMoveCurve K _ _ x σ.toRingEquiv τ π coeff nz coord (R n) pr le
      refine ⟨p',l',m'.trans dm,g'.trans dg,?_,?_⟩
      · simpa only [shift,Nat.cast_succ,add_assoc] using move _ first
      · simpa only [shift,Nat.cast_succ,add_assoc] using move _ last
  let Q (s : Fin 5) := R (s-a).val
  refine ⟨ρ,d,Q,dn,fun s => ?_⟩
  obtain ⟨pr,le,dm,dg,first,last⟩ := run (s-a).val
  have fs : X (ρ s)∈Q s := by simpa [Fin.cast_val_eq_self,Q] using first
  have ls : X (ρ (s+d))∈Q s := by simpa [Fin.cast_val_eq_self,Q,add_right_comm a d (s-a)] using last
  refine ⟨pr,le,dm,dg,fun l => ⟨?_,fun h => h.elim (fun v => v ▸ fs) (fun v => v ▸ ls)⟩⟩
  intro hl
  by_contra! separate
  have ne : s≠s+d := fun h => dn (add_left_cancel (by simpa only [add_zero] using h.symm : s+d=s+0))
  exact @noThird K _ _ D x side ind deg (Q s) pr le dm (ρ s) (ρ (s+d)) (ρ l) (ρ.injective.ne ne)
    (ρ.injective.ne separate.1) (ρ.injective.ne separate.2) fs ls hl

end
end SquareFreeQuintic
