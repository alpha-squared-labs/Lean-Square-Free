/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilComponents
import all SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreLinePencil
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! Leading coefficient of the Chow form in the direction of the line at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- In every parallel pencil the coefficient in the surface degree is
the value of the Chow form at the line at infinity of the plane. -/
theorem fibreCentrePencilTopCoeff (P : Pl) (e : ℕ) (hom : P.IsHomogeneous e)
    (b : Fin 3 → Fin 5 → ℂ) (l : ℂ) :
    (fibreCentrePencilRestriction b l P).coeff e=eval (fibreCentrePlaneMinor b 1 2) P := by
  let off := fun s => -fibreCentrePlaneMinor b 0 2 s+l*fibreCentrePlaneMinor b 0 1 s
  let dir := fibreCentrePlaneMinor b 1 2
  have eqn : fibreCentrePencilRestriction b l = aeval (fun s => Polynomial.C (off s) + Polynomial.C (dir s)*Polynomial.X) := by
    apply algHom_ext
    intro j
    simp [fibreCentrePencilRestriction,fibreCentreLineRestriction,off,dir,smul_eq_C_mul,Polynomial.C_neg]
    ring
  rw [eqn]
  exact coeff_aeval_C_add_C_mul_X_of_isHomogeneous hom off dir

/-- Exclusion of points at infinity makes the top coefficient nonzero.
This applies to the entire pencil, including nonreduced finite sections. -/
theorem fibreCentreInfinityChowValue (I : Ideal A₅) [I.IsPrime] (P : Pl) (inc : fibreCentreLineIncidence I P)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (away : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b) :
    eval (fibreCentrePlaneMinor (fibreCentreSliceBasis i k h c b d) 1 2) P≠0 := by
  let E := fibreCentrePlaneEmbedding i k h c b d
  let v : Fin 3 → ℂ := Pi.single (1 : Fin 3) (1 : ℂ)
  let w : Fin 3 → ℂ := Pi.single (2 : Fin 3) (1 : ℂ)
  have rel (a β : ℂ) : E (a • v+β • w)=a • E v+β • E w := by simp
  have read (a β : ℂ) (zero : a • v+β • w=0) : a=0 ∧ β=0 :=
    ⟨by simpa [v,w,Pi.single_apply] using congrFun zero 1,by simpa [v,w,Pi.single_apply] using congrFun zero 2⟩
  have independent (a β : ℂ) (zero : a • E v+β • E w=0) := read a β
    (fibreCentrePlaneEmbeddingInjective i k h c b d ((rel a β).trans (zero.trans (map_zero E).symm)))
  intro zero
  obtain ⟨a,β,nz,hit⟩ := (inc (E v) (E w) independent).mp zero
  have lies : ∀ F∈I,aeval (E (a • v+β • w)) F=0 := by rw [rel]; exact hit
  have zero := noInfinitePoint I i k h c b d away _ (by simp [v,w]) lies
  exact nz.elim (fun na => na (read a β zero).1) (fun nb => nb (read a β zero).2)

/-- The univariate restriction has the full original degree in every
direction on the proper plane. Its leading coefficient is independent of λ. -/
theorem fibreCentrePencilFullDegree (I : Ideal A₅) [I.IsPrime] (P : Pl) (inc : fibreCentreLineIncidence I P)
    (e : ℕ) (hom : P.IsHomogeneous e) (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (away : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b) (l : ℂ) :
    let B := fibreCentreSliceBasis i k h c b d
    let F := fibreCentrePencilRestriction B l P
    F.natDegree=e ∧ F.leadingCoeff=eval (fibreCentrePlaneMinor B 1 2) P := by
  intro B F
  have top := fibreCentrePencilTopCoeff P e hom B l
  have ne := fibreCentreInfinityChowValue I P inc i k h c b d away
  have deg : F.natDegree=e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (fibreCentrePencilDegree B l P hom) (top ▸ ne)
  exact ⟨deg,by change F.coeff F.natDegree=_; rw [deg]; exact top⟩

end
end SquareFreeQuintic
