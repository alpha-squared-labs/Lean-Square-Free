/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidenceCharts
import TauCeti.RingTheory.MvPolynomial.DirectionalOrder
import Mathlib.Tactic

/-! Finite homogeneous Plücker equations for set-theoretic line incidence. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- A polynomial test on all ten Plücker coordinates. The pivot factor
extends the chart test by zero to the complement of its chart. -/
def fibreCentreIncidenceResultant (i j : Fin 5) (m n : ℕ) (F G : A₅) : Pl :=
  fibreCentreOrientedMinor i j *
    (fibreCentrePluckerBinary i j F).binaryResultant (fibreCentrePluckerBinary i j G) m n

private theorem minorLinear (i j : Fin 5) : (fibreCentreOrientedMinor i j).IsHomogeneous 1 := by
  unfold fibreCentreOrientedMinor
  split_ifs
  · exact isHomogeneous_X ..
  · exact (isHomogeneous_X ..).neg
  · exact isHomogeneous_zero ..

private theorem scaleRestriction (v w : Fin 5 → ℂ) (a : ℂ) (F : A₅) {m : ℕ}
    (deg : F.IsHomogeneous m) :
    fibreCentreBinaryRestriction (a • v) (a • w) F = a^m • fibreCentreBinaryRestriction v w F := by
  unfold fibreCentreBinaryRestriction
  rw [←deg.aeval_smul]
  apply congrArg (fun y : Fin 5 → A₂ => aeval y F)
  funext k
  simp [Algebra.smul_def,MvPolynomial.algebraMap_eq,mul_add,mul_assoc]

/-- A chart test made from forms of degrees m and n is homogeneous of degree
1 + mn + nm in the Plücker coordinates. -/
theorem fibreCentreIncidenceResultantDegree (i j : Fin 5) (m n : ℕ) (F G : A₅)
    (degF : F.IsHomogeneous m) (degG : G.IsHomogeneous n) :
    (fibreCentreIncidenceResultant i j m n F G).IsHomogeneous (1+m*n+n*m) := by
  apply isHomogeneous_iff_forall_eval_smul.mpr
  intro a p
  have scale (k l : Fin 5) : eval (a • p) (fibreCentreOrientedMinor k l) =
      a * eval p (fibreCentreOrientedMinor k l) := by simpa using (minorLinear k l).eval_smul a p
  let V := fun k => eval p (fibreCentreOrientedMinor k j)
  let W := fun k => eval p (fibreCentreOrientedMinor i k)
  simp only [fibreCentreIncidenceResultant,map_mul,←binaryResultant_map,
    fibreCentrePluckerBinarySpecialize,scale,smul_eq_mul]
  change a * eval p (fibreCentreOrientedMinor i j) *
      (fibreCentreBinaryRestriction (a • V) (a • W) F).binaryResultant
        (fibreCentreBinaryRestriction (a • V) (a • W) G) m n = _
  rw [scaleRestriction V W a F degF,scaleRestriction V W a G degG,binaryResultant_smul_left,binaryResultant_smul_right]
  simp only [pow_add,pow_one,pow_mul]
  ring

/-- All the chart tests obtained directly from homogeneous equations of I. -/
def fibreCentreIncidenceTests (I : Ideal A₅) : Set Pl :=
  {P | ∃ (i j : Fin 5) (m n : ℕ), 0 < m ∧ 0 < n ∧ ∃ F∈I, F.IsHomogeneous m ∧ ∃ G∈I, G.IsHomogeneous n ∧
    P=fibreCentreIncidenceResultant i j m n F G}

private theorem value (v w : Fin 5 → ℂ) (i j : Fin 5) (m n : ℕ) (F G : A₅) :
    let V := fun k => v k*w j-w k*v j
    let W := fun k => v i*w k-w i*v k
    eval (fibreCentreMinors v w) (fibreCentreIncidenceResultant i j m n F G) =
      (v i*w j-w i*v j) * (fibreCentreBinaryRestriction V W F).binaryResultant
        (fibreCentreBinaryRestriction V W G) m n := by
  simp only [fibreCentreIncidenceResultant,map_mul,fibreCentreOrientedValue,←binaryResultant_map,
    fibreCentrePluckerBinaryValue]

private theorem chartTest (I : Ideal A₅) (hom : ∀ F∈I, ∀ d, homogeneousComponent d F∈I)
    (v w : Fin 5 → ℂ) (i j : Fin 5) (live : v i*w j-w i*v j ≠ 0) :
    (∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ ∀ F∈I, aeval (a • v+b • w) F=0) ↔
      ∀ m > 0, ∀ n > 0, ∀ F∈I, F.IsHomogeneous m → ∀ G∈I, G.IsHomogeneous n →
        eval (fibreCentreMinors v w) (fibreCentreIncidenceResultant i j m n F G)=0 := by
  let V := fun k => v k*w j-w k*v j
  let W := fun k => v i*w k-w i*v k
  have surj := fibreCentrePivotSurjective V W i j _ live rfl
    (by dsimp [W]; ring) (by dsimp [V]; ring) rfl
  refine (fibreCentrePivotIncidence I v w i j live).symm.trans ((fibreCentreBinaryIncidenceIff I hom V W surj).trans ?_)
  simp only [value,mul_eq_zero,or_iff_right live,V,W]

/-- The complete set of polynomial tests cuts out exactly the lines incident
to a homogeneous cone, including lines contained in it. -/
theorem fibreCentreIncidenceTestsIff (I : Ideal A₅) (hom : ∀ F∈I, ∀ d, homogeneousComponent d F∈I)
    (v w : Fin 5 → ℂ) (ind : ∀ a b : ℂ, a • v+b • w=0 → a=0 ∧ b=0) :
    (∀ P∈fibreCentreIncidenceTests I, eval (fibreCentreMinors v w) P=0) ↔
      ∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ ∀ F∈I, aeval (a • v+b • w) F=0 := by
  constructor
  · intro van
    obtain ⟨i,j,live⟩ := fibreCentreLiveMinor v w ind
    apply (chartTest I hom v w i j live).mpr
    intro m hm n hn F hF degF G hG degG
    exact van _ ⟨i,j,m,n,hm,hn,F,hF,degF,G,hG,degG,rfl⟩
  · rintro hit _ ⟨i,j,m,n,hm,hn,F,hF,degF,G,hG,degG,rfl⟩
    by_cases live : v i*w j-w i*v j=0
    · simp only [value,live,zero_mul]
    · exact (chartTest I hom v w i j live).mp hit m hm n hn F hF degF G hG degG

/-- A finite system of homogeneous equations in the ten Plücker coordinates
cuts out incidence for the actual projected surface on every line frame. -/
theorem fibreCentreSurfaceIncidenceEquations {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) :
    ∃ S : Finset Pl, (∀ P∈S, ∃ d > 0, P.IsHomogeneous d) ∧
      ∀ (v w : Fin 5 → ℂ), (∀ a b : ℂ, a • v+b • w=0 → a=0 ∧ b=0) →
        ((∀ P∈S, eval (fibreCentreMinors v w) P=0) ↔
          ∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ ∀ F∈fibreCentreSurfaceIdeal x, aeval (a • v+b • w) F=0) := by
  classical
  let I := fibreCentreSurfaceIdeal x
  let T := fibreCentreIncidenceTests I
  obtain ⟨S,sub,gen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Pl) T).mp
    (IsNoetherian.noetherian _)
  refine ⟨S,?_,?_⟩
  · intro P hP
    obtain ⟨i,j,m,n,hm,hn,F,hF,degF,G,hG,degG,rfl⟩ := sub hP
    exact ⟨_,by omega,fibreCentreIncidenceResultantDegree i j m n F G degF degG⟩
  · intro v w ind
    rw [←fibreCentreIncidenceTestsIff I (fibreCentreSurfaceHomogeneous x) v w ind]
    refine ⟨fun small => ?_,fun all P hp => all P (sub hp)⟩
    have inside : Submodule.span Pl T ≤ RingHom.ker (eval (fibreCentreMinors v w)) := by
      rw [gen,Submodule.span_le]
      exact small
    exact fun P hP => inside (Submodule.subset_span hP)

end
end SquareFreeQuintic
