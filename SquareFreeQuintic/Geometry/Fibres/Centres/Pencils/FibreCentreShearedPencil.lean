/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreChartPencilRoots
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! Parallel pencils with freely chosen intercept direction in the normalized line chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

private def shear (s : Fin 2 → ℂ) : A₆ →ₐ[ℂ] A₆ :=
  aeval ![X 0,X 1,X 2,X 3,X 4+C (s 0)*X 0,X 5+C (s 1)*X 0]

private theorem undo (s : Fin 2 → ℂ) : (shear (-s)).comp (shear s)=AlgHom.id ℂ A₆ := by
  apply algHom_ext
  intro j
  fin_cases j <;> simp [shear]

/-- The affine change of chart parameters translating two intercepts by
multiples of the third one, with the three direction slopes fixed. -/
def fibreCentreInterceptShear (s : Fin 2 → ℂ) : A₆ ≃ₐ[ℂ] A₆ :=
  AlgEquiv.ofAlgHom
    (aeval ![X 0,X 1,X 2,X 3,X 4+C (s 0)*X 0,X 5+C (s 1)*X 0])
    (aeval ![X 0,X 1,X 2,X 3,X 4+C (-s 0)*X 0,X 5+C (-s 1)*X 0])
    (by simpa [shear] using undo (-s)) (by exact undo s)

/-- The moving base point in the affine pivot chart. -/
def fibreCentrePencilBase (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (b : ℂ) : Fin 5 → ℂ :=
  fibreCentrePointFrame 0 ![z 3+s 0*b,z 4+s 1*b,b]

/-- Direction of change in the base point of the parallel pencil. -/
def fibreCentreInterceptDirection (s : Fin 2 → ℂ) : Fin 5 → ℂ := ![0,0,s 0,s 1,1]

/-- The specialized polynomial for a freely tilted pencil of parallel lines. -/
def fibreCentreShearedPencil (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (H : Pl) : Polynomial ℂ :=
  fibreCentreInterceptPencil (fibreCentreInterceptShear s (fibreCentreAffinePluckerMap H)) z

/-- Evaluating the sheared pencil at a complex parameter gives the value
of the original global equation on the corresponding line. -/
theorem fibreCentreShearedPencilValue (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (H : Pl) (b : ℂ) :
    (fibreCentreShearedPencil s z H).eval b=
      eval (fibreCentreMinors (fibreCentrePencilBase s z b) (fibreCentreSlopeFrame ![z 2,z 1,z 0])) H := by
  rw [fibreCentreShearedPencil,fibreCentreInterceptPencilValue]
  change aeval (Fin.cons b z) (shear s (fibreCentreAffinePluckerMap H))=_
  unfold shear
  rw [comp_aeval_apply]
  let B : Fin 3 → ℂ := ![z 3+s 0*b,z 4+s 1*b,b]
  let c : Fin 3 → ℂ := ![z 2,z 1,z 0]
  convert fibreCentreChartAt B c H using 2
  · congr 1
    funext i
    fin_cases i <;> simp [B,c] <;> rfl
  · rfl

private theorem pencilFormula (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (H : Pl) :
    let w := fibreCentreSlopeFrame ![z 2,z 1,z 0]
    let a := fibreCentreMinors (fibreCentrePencilBase s z 0) w
    let d := fibreCentreMinors (fibreCentreInterceptDirection s) w
    fibreCentreShearedPencil s z H=aeval (fun j => Polynomial.C (a j)+Polynomial.C (d j)*Polynomial.X) H := by
  intro w a d
  apply Polynomial.funext
  intro b
  rw [fibreCentreShearedPencilValue]
  have val := eval_aeval_C_add_C_mul_X H a d b
  rw [val]
  apply congrArg (fun y : FibreCentrePluckerIndex → ℂ => eval y H)
  have linear (i : Fin 5) : fibreCentrePencilBase s z b i=
      fibreCentrePencilBase s z 0 i+b*fibreCentreInterceptDirection s i := by
    fin_cases i <;> simp [fibreCentrePencilBase,fibreCentreInterceptDirection,fibreCentrePointFrame] <;> ring
  funext j
  simp only [a,d,fibreCentreMinors,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [linear,linear]
  ring

/-- The top coefficient on this pencil is the value on its line at infinity. -/
theorem fibreCentreShearedTop (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (H : Pl) (h : ℕ) (hom : H.IsHomogeneous h) :
    (fibreCentreShearedPencil s z H).natDegree≤h ∧
    (fibreCentreShearedPencil s z H).coeff h=
      eval (fibreCentreMinors (fibreCentreInterceptDirection s) (fibreCentreSlopeFrame ![z 2,z 1,z 0])) H := by
  rw [pencilFormula]
  constructor
  · apply hom.natDegree_aeval_le
    intro j
    exact Polynomial.natDegree_add_le_of_degree_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le)
  · exact coeff_aeval_C_add_C_mul_X_of_isHomogeneous hom _ _

/-- Irreducibility of the chart equation supplies a nonempty open of simple
pencils for each fixed intercept direction. -/
theorem fibreCentreShearedSimple (s : Fin 2 → ℂ) (H : Pl) (irr : Irreducible (fibreCentreAffinePluckerMap H)) :
    ∃ Δ : A₅, Δ≠0 ∧ ∀ z : Fin 5 → ℂ, eval z Δ≠0 → (fibreCentreShearedPencil s z H).Separable := by
  have hi := (MulEquiv.irreducible_iff (fibreCentreInterceptShear s).toMulEquiv).mpr irr
  obtain ⟨Δ,nz,_,all⟩ := fibreCentreSimpleInterceptPencils _ hi
  exact ⟨Δ,nz,fun z hz => (all z hz).1⟩

end
end SquareFreeQuintic
