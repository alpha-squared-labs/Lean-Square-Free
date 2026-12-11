/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreNormalizedLines
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! A single irreducible equation on the live chart and its homogeneous representative. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

private def chartPairs : Fin 7 → Fin 5 × Fin 5 :=
  ![(0,1),(4,1),(0,4),(0,3),(0,2),(2,1),(3,1)]

private def numerators (s : Fin 7) : Pl :=
  fibreCentreOrientedMinor (chartPairs s).1 (chartPairs s).2

private theorem chartMinor (i j : Fin 5) :
    let v := fibreCentrePointFrame (0 : A₆) ![X 4,X 5,X 0]
    let w := fibreCentreSlopeFrame (![X 3,X 2,X 1] : Fin 3 → A₆)
    fibreCentreAffinePluckerMap (fibreCentreOrientedMinor i j)=v i*w j-w i*v j := by
  intro v w
  rcases lt_trichotomy i j with lt | rfl | gt
  · simp [fibreCentreAffinePluckerMap,fibreCentreOrientedMinor,lt,fibreCentreMinors,v,w]
  · simp [fibreCentreOrientedMinor,mul_comm]
  · simp [fibreCentreAffinePluckerMap,fibreCentreOrientedMinor,gt,gt.not_gt,fibreCentreMinors,v,w]; ring

private theorem chartNumerators :
    fibreCentreAffinePluckerMap.comp (aeval (R := ℂ) numerators)=TauCeti.dehomogenize (R := ℂ) (0 : Fin 7) := by
  apply algHom_ext
  intro j
  rw [AlgHom.comp_apply,aeval_X,TauCeti.dehomogenize_X,Fin.insertNth_zero',numerators]
  have formula := chartMinor (chartPairs j).1 (chartPairs j).2
  dsimp only at formula
  rw [formula]
  fin_cases j
  · change (1 : A₆)*(1)-(0)*(0)=1
    simp
  · change (X 0 : A₆)*(1)-(X 1)*(0)=X 0
    simp
  · change (1 : A₆)*(X 1)-(0)*(X 0)=X 1
    simp
  · change (1 : A₆)*(X 2)-(0)*(X 5)=X 2
    simp
  · change (1 : A₆)*(X 3)-(0)*(X 4)=X 3
    simp
  · change (X 4 : A₆)*(1)-(X 3)*(0)=X 4
    simp
  · change (X 5 : A₆)*(1)-(X 2)*(0)=X 5
    simp

/-- Any chart polynomial lifts to a homogeneous polynomial in genuine
signed Plücker coordinates of the same degree. Its restriction is the
original polynomial identically on the whole normalized chart. -/
theorem fibreCentreHomogeneousChartLift (q : A₆) : ∃ H : Pl,
    H.IsHomogeneous q.totalDegree ∧ fibreCentreAffinePluckerMap H=q := by
  obtain ⟨Q,hQ,eqn⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin 7) (p := q) le_rfl
  have minor (i j : Fin 5) : (fibreCentreOrientedMinor i j).IsHomogeneous 1 := by
    unfold fibreCentreOrientedMinor
    split_ifs <;> first | exact isHomogeneous_X .. | exact (isHomogeneous_X ..).neg | exact isHomogeneous_zero ..
  have linear (j : Fin 7) : (numerators j).IsHomogeneous 1 := by
    exact minor (chartPairs j).1 (chartPairs j).2
  refine ⟨aeval numerators Q,?_,(DFunLike.congr_fun chartNumerators Q).trans eqn⟩
  simpa only [one_mul] using hQ.aeval numerators linear

private theorem chartValue (z : Fin 6 → ℂ) (P : Pl) :
    let v := fibreCentrePointFrame 0 ![z 4,z 5,z 0]
    let w := fibreCentreSlopeFrame ![z 3,z 2,z 1]
    eval z (fibreCentreAffinePluckerMap P) = eval (fibreCentreMinors v w) P := by
  intro v w
  change aeval z (aeval _ P) = aeval (fibreCentreMinors v w) P
  rw [comp_aeval_apply]
  apply congrArg (fun y : FibreCentrePluckerIndex → ℂ => aeval y P)
  have left (i : Fin 5) : aeval z (fibreCentrePointFrame (0 : A₆) ![X 4,X 5,X 0] i)=v i := by
    fin_cases i <;> first | exact map_one _ | exact map_zero _ | exact aeval_X _ _
  have right (i : Fin 5) : aeval z (fibreCentreSlopeFrame (![X 3,X 2,X 1] : Fin 3 → A₆) i)=w i := by
    fin_cases i <;> first | exact map_one _ | exact map_zero _ | exact aeval_X _ _
  funext s
  simp only [fibreCentreMinors,map_sub,map_mul,left,right]

/-- On the entire normalized Grassmann chart the irreducible equation detects
projective intersection, even when the only intersection lies on the surface's
hyperplane at infinity. Its homogeneous lift belongs to the global prime. -/
theorem fibreCentreChartHypersurface {K : Type} [Field K] [Algebra ℂ K]
    (rank : Algebra.trdeg ℂ K=2) (t : K) (u : Fin 3 → K) (ind : AlgebraicIndependent ℂ (u ∘ Fin.castSucc)) :
    let I := fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)
    ∃ (q : A₆) (H : Pl), Irreducible q ∧ q.degreeOf 0≠0 ∧ H.IsHomogeneous q.totalDegree ∧
      H∈fibreCentreIncidenceIdeal I ∧ fibreCentreAffinePluckerMap H=q ∧
      ∀ z : Fin 6 → ℂ,
        let v := fibreCentrePointFrame 0 ![z 4,z 5,z 0]
        let w := fibreCentreSlopeFrame ![z 3,z 2,z 1]
        (eval z q=0 ↔ ∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ ∀ F∈I, aeval (a • v+b • w) F=0) := by
  intro I
  obtain ⟨q,hq,pos,gen⟩ := fibreCentreChartDivisibility rank t u ind
  obtain ⟨H,hom,lift⟩ := fibreCentreHomogeneousChartLift q
  have mem : H∈fibreCentreIncidenceIdeal I := (gen H _ hom).mpr (lift ▸ dvd_rfl)
  refine ⟨q,H,hq,pos,hom,mem,lift,?_⟩
  intro z v w
  have frame := fibreCentreMinorIndependent v w 0 1 (by change (1:ℂ)*1-0*0≠0; norm_num)
  constructor
  · intro zero
    apply (fibreCentreIncidenceTestsIff I (fibreCentreSurfaceHomogeneous _) v w frame).mp
    intro P hP
    have member := fibreCentreIncidenceTestsInIdeal I (fibreCentreSurfaceHomogeneous _) hP
    obtain ⟨i,j,m,n,_,_,F,_,degF,G,_,degG,rfl⟩ := hP
    obtain ⟨B,eqn⟩ := (gen _ _ (fibreCentreIncidenceResultantDegree i j m n F G degF degG)).mp member
    rw [←chartValue z,eqn,map_mul,zero,zero_mul]
  · intro hit
    have on := (fibreCentreSurfaceIncidencePrimeLocus (fibreCentrePointFrame t u) v w frame).mpr hit H mem
    rw [←lift,chartValue]
    exact on

end
end SquareFreeQuintic
