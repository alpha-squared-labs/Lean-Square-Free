/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreChartHypersurface
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! Homogeneous equations on the Grassmannian from its normalized line chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ
local notation "M" => MvPolynomial (Fin 5 × Fin 2) ℂ

/-- The coordinate of the pivot minor of the normalized chart. -/
def fibreCentrePivot : Pl := X ⟨(0,1),by decide⟩

/-- Evaluate Plücker coordinates at the minors of a generic five-by-two matrix. -/
def fibreCentreBracketMap : Pl →ₐ[ℂ] M :=
  aeval (fibreCentreMinors (fun i => X (i,0)) (fun i => X (i,1)))

theorem fibreCentreChartPivot : fibreCentreAffinePluckerMap fibreCentrePivot=1 := by
  change aeval _ (X _ : Pl)=1
  rw [aeval_X]
  change (1:A₆)*1-0*0=1
  simp

/-- Specialize a six-coordinate chart at given intercepts and slopes. -/
theorem fibreCentreChartAt {K : Type} [CommRing K] [Algebra ℂ K]
    (b c : Fin 3 → K) (P : Pl) :
    aeval ![b 2,c 2,c 1,c 0,b 0,b 1] (fibreCentreAffinePluckerMap P) =
      aeval (fibreCentreMinors (fibreCentrePointFrame 0 b) (fibreCentreSlopeFrame c)) P := by
  let z := ![b 2,c 2,c 1,c 0,b 0,b 1]
  change aeval z (aeval _ P)=_
  rw [comp_aeval_apply]
  apply congrArg (fun y : FibreCentrePluckerIndex → K => aeval y P)
  have left (i : Fin 5) : aeval z (fibreCentrePointFrame (0 : A₆) ![X 4,X 5,X 0] i)=
      fibreCentrePointFrame 0 b i := by
    fin_cases i <;> first | exact map_one _ | exact map_zero _ | exact aeval_X _ _
  have right (i : Fin 5) : aeval z (fibreCentreSlopeFrame (![X 3,X 2,X 1] : Fin 3 → A₆) i)=
      fibreCentreSlopeFrame c i := by
    fin_cases i <;> first | exact map_one _ | exact map_zero _ | exact aeval_X _ _
  funext s
  simp only [fibreCentreMinors,map_sub,map_mul,left,right]

/-- Row reduction at a nonzero pivot, with the scale of every minor retained. -/
theorem fibreCentreNormalizeFrame {K : Type} [Field K] (v w : Fin 5 → K)
    (live : v 0*w 1-w 0*v 1≠0) :
    ∃ b c : Fin 3 → K, fibreCentreMinors v w =
      (v 0*w 1-w 0*v 1) • fibreCentreMinors (fibreCentrePointFrame 0 b) (fibreCentreSlopeFrame c) := by
  let D := v 0*w 1-w 0*v 1
  let S (i : Fin 5) := (v i*w 1-w i*v 1)/D
  let T (i : Fin 5) := (v 0*w i-w 0*v i)/D
  let b (i : Fin 3) := S i.succ.succ
  let c (i : Fin 3) := T i.succ.succ
  have hS : fibreCentrePointFrame 0 b=S := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
    · change 1=D/D
      exact (div_self live).symm
    · change 0=(v 1*w 1-w 1*v 1)/D
      simp [mul_comm]
  have hT : fibreCentreSlopeFrame c=T := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
    · change 0=(v 0*w 0-w 0*v 0)/D
      simp [mul_comm]
    · change 1=D/D
      exact (div_self live).symm
  refine ⟨b,c,?_⟩
  rw [hS,hT]
  funext s
  change v _*w _-w _*v _=D*(S _*T _-T _*S _)
  dsimp only [S,T]
  field_simp [show D≠0 from live]
  dsimp only [D]
  ring

/-- Specialization of the generic bracket substitution. -/
theorem fibreCentreBracketAt {K : Type} [CommRing K] [Algebra ℂ K]
    (z : Fin 5 × Fin 2 → K) (P : Pl) :
    aeval z (fibreCentreBracketMap P) = aeval (fibreCentreMinors (fun i => z (i,0)) (fun i => z (i,1))) P := by
  change aeval z (aeval _ P)=_
  rw [comp_aeval_apply]
  apply congrArg (fun y : FibreCentrePluckerIndex → K => aeval y P)
  funext s
  simp [fibreCentreMinors]

private def chartMatrix : Fin 5 × Fin 2 → A₆ := fun ij =>
  ![fibreCentrePointFrame 0 ![X 4,X 5,X 0] ij.1,fibreCentreSlopeFrame ![X 3,X 2,X 1] ij.1] ij.2

private theorem chartBracket (P : Pl) : aeval chartMatrix (fibreCentreBracketMap P)=fibreCentreAffinePluckerMap P :=
  fibreCentreBracketAt chartMatrix P

/-- Every identity of generic brackets specializes to the normalized chart. -/
theorem fibreCentreChartOfBracketEq {P Q : Pl} (eqn : fibreCentreBracketMap P=fibreCentreBracketMap Q) :
    fibreCentreAffinePluckerMap P=fibreCentreAffinePluckerMap Q := by
  rw [←chartBracket,←chartBracket,eqn]

theorem fibreCentreBracketPivotNe : fibreCentreBracketMap fibreCentrePivot≠0 := by
  intro zero
  exact one_ne_zero (show (1:A₆)=0 by rw [←fibreCentreChartPivot,←chartBracket,zero,map_zero])

/-- On a fixed homogeneous degree the normalized chart detects *identities*
of generic brackets. This includes all frames on the pivot divisor. -/
theorem fibreCentreChartFaithful (P Q : Pl) (n : ℕ) (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous n) :
    fibreCentreAffinePluckerMap P=fibreCentreAffinePluckerMap Q ↔ fibreCentreBracketMap P=fibreCentreBracketMap Q := by
  constructor
  · intro eqn
    let K := FractionRing M
    let ι := IsScalarTower.toAlgHom ℂ M K
    let z (ij : Fin 5 × Fin 2) := ι (X ij)
    have specialize : aeval (R := ℂ) z=ι := by
      apply algHom_ext
      intro i
      exact aeval_X _ _
    let v (i : Fin 5) := z (i,0)
    let w (i : Fin 5) := z (i,1)
    have live : v 0*w 1-w 0*v 1≠0 := by
      change ι (X (0,0))*ι (X (1,1))-ι (X (0,1))*ι (X (1,0))≠0
      rw [←map_mul,←map_mul,←map_sub]
      apply (map_ne_zero_iff ι (IsFractionRing.injective M K)).mpr
      simpa [fibreCentreBracketMap,fibreCentrePivot,fibreCentreMinors] using fibreCentreBracketPivotNe
    obtain ⟨b,c,norm⟩ := fibreCentreNormalizeFrame v w live
    apply IsFractionRing.injective M K
    change ι (fibreCentreBracketMap P)=ι (fibreCentreBracketMap Q)
    rw [←specialize,fibreCentreBracketAt,fibreCentreBracketAt]
    change aeval (fibreCentreMinors v w) P=aeval (fibreCentreMinors v w) Q
    rw [norm,hp.aeval_smul_of_algebra,hq.aeval_smul_of_algebra,←fibreCentreChartAt,←fibreCentreChartAt,eqn]
  · exact fibreCentreChartOfBracketEq

end
end SquareFreeQuintic
