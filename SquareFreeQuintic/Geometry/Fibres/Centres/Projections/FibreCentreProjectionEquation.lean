/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreFullPencil
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectionInverse
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! The specialized equation of the parallel projection in three affine
coordinates, with its exact total degree and reducedness. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ

/-- Evaluate the global incidence equation on all lines of fixed slope,
leaving their three intercepts as independent polynomial variables. -/
def fibreCentreParallelEquation (c : Fin 3 → ℂ) (H : Pl) : A₃ :=
  fibreCentreParallelChart c (fibreCentreAffinePluckerMap H)

private theorem minorsFormula (c : Fin 3 → ℂ) (H : Pl) :
    fibreCentreParallelEquation c H=aeval (fibreCentreMinors (fibreCentrePointFrame 0 (X : Fin 3 → A₃))
      (fibreCentreSlopeFrame (C ∘ c))) H := fibreCentreChartAt X (C ∘ c) H

theorem fibreCentreParallelEquationAt (c v : Fin 3 → ℂ) (H : Pl) :
    eval v (fibreCentreParallelEquation c H)=
      eval (fibreCentreMinors (fibreCentrePointFrame 0 v) (fibreCentreSlopeFrame c)) H := by
  rw [minorsFormula]
  change aeval v (aeval _ H)=aeval _ H
  rw [comp_aeval_apply]
  apply congrArg (fun y : FibreCentrePluckerIndex → ℂ => aeval y H)
  have p (i : Fin 5) : eval v (fibreCentrePointFrame 0 (X : Fin 3 → A₃) i)=fibreCentrePointFrame 0 v i := by
    fin_cases i <;> first | exact map_one _ | exact map_zero _ | exact eval_X _
  have w (i : Fin 5) : eval v (fibreCentreSlopeFrame ((C : ℂ →+* A₃) ∘ c) i)=fibreCentreSlopeFrame c i := by
    fin_cases i <;> first | exact map_one _ | exact map_zero _ | exact eval_C _
  funext j
  simp [fibreCentreMinors,p,w]

theorem fibreCentreParallelDegreeBound (c : Fin 3 → ℂ) (H : Pl) (h : ℕ) (hom : H.IsHomogeneous h) :
    (fibreCentreParallelEquation c H).totalDegree≤h := by
  rw [minorsFormula]
  apply (totalDegree_aeval_le (D := 1) H _).trans (by simpa using hom.totalDegree_le)
  intro j _
  let v := fibreCentrePointFrame 0 (X : Fin 3 → A₃)
  let w := fibreCentreSlopeFrame ((C : ℂ →+* A₃) ∘ c)
  have dv (i : Fin 5) : (v i).totalDegree≤1 := by fin_cases i <;> first | exact (totalDegree_X _).le | change (1 : A₃).totalDegree≤1; simp | change (0 : A₃).totalDegree≤1; simp
  have dw (i : Fin 5) : (w i).totalDegree=0 := by fin_cases i <;> first | exact totalDegree_C _ | exact totalDegree_zero
  change (v j.val.1*w j.val.2-w j.val.1*v j.val.2).totalDegree≤1
  exact (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (by rw [dw,add_zero]; exact dv _))
    ((totalDegree_mul ..).trans (by rw [dw,zero_add]; exact dv _)))

private def restrictLine (a v : Fin 3 → ℂ) : A₃ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (a i)+Polynomial.C (v i)*Polynomial.X

private theorem restrictBound (a v : Fin 3 → ℂ) (P : A₃) :
    (restrictLine a v P).natDegree≤P.totalDegree := by
  simpa [restrictLine,aeval_def,Polynomial.algebraMap_eq] using
    P.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id ℂ) a v

private theorem lineAt (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (H : Pl) :
    restrictLine ![z 3,z 4,0] ![s 0,s 1,1] (fibreCentreParallelEquation ![z 2,z 1,z 0] H)=
      fibreCentreShearedPencil s z H := by
  apply Polynomial.funext
  intro b
  rw [restrictLine,eval_aeval_C_add_C_mul_X,fibreCentreParallelEquationAt,fibreCentreShearedPencilValue]
  congr 2
  apply congrArg (fun y => fibreCentreMinors (fibreCentrePointFrame 0 y) (fibreCentreSlopeFrame ![z 2,z 1,z 0]))
  funext j
  fin_cases j <;> simp [mul_comm]

private theorem reducedFromLine (a v : Fin 3 → ℂ) (P : A₃)
    (degree : (restrictLine a v P).natDegree=P.totalDegree) (simple : (restrictLine a v P).Separable) :
    Squarefree P := by
  let f := restrictLine a v
  have np : f P≠0 := simple.ne_zero
  intro F divides
  obtain ⟨G,eqn⟩ := divides
  have nn : f F≠0 ∧ f G≠0 := by
    rw [eqn,map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at np
    exact ⟨np.1.1,np.2⟩
  have nf : F≠0 := fun zero => nn.1 (zero ▸ map_zero _)
  have ng : G≠0 := fun zero => nn.2 (zero ▸ map_zero _)
  have unit : IsUnit (f F) := simple.squarefree (f F) ⟨f G,by rw [eqn,map_mul,map_mul]⟩
  change (f P).natDegree=P.totalDegree at degree
  rw [eqn,map_mul,map_mul,Polynomial.natDegree_mul (mul_ne_zero nn.1 nn.1) nn.2,
    Polynomial.natDegree_mul nn.1 nn.1,totalDegree_mul_of_isDomain (mul_ne_zero nf nf) ng,
    totalDegree_mul_of_isDomain nf nf,Polynomial.natDegree_eq_zero_of_isUnit unit] at degree
  apply (isUnit_iff_totalDegree_eq_zero nf).mpr
  have bound : (f G).natDegree≤G.totalDegree := restrictBound a v G
  omega

/-- On a simple pencil of full Plücker degree the equation of the image
in intercept space is squarefree and has that same total degree. -/
theorem fibreCentreReducedParallelEquation (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (H : Pl) (h : ℕ)
    (hom : H.IsHomogeneous h) (degree : (fibreCentreShearedPencil s z H).natDegree=h)
    (simple : (fibreCentreShearedPencil s z H).Separable) :
    let Q := fibreCentreParallelEquation ![z 2,z 1,z 0] H
    Q.totalDegree=h ∧ Squarefree Q := by
  intro Q
  have eqn := lineAt s z H
  have lower := restrictBound ![z 3,z 4,0] ![s 0,s 1,1] Q
  change (restrictLine _ _ (fibreCentreParallelEquation _ H)).natDegree≤_ at lower
  rw [eqn,degree] at lower
  have deg := le_antisymm (fibreCentreParallelDegreeBound _ _ _ hom) lower
  exact ⟨deg,reducedFromLine _ _ Q (eqn ▸ degree.trans deg.symm) (eqn ▸ simple)⟩

end
end SquareFreeQuintic
