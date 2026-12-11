/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreGenericIncidence
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreAffineSurfaceEquation
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! Recovering the global homogeneous incidence ideal from one normalized line chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

/-- Normalized surface point with affine coordinates (t,u). -/
def fibreCentrePointFrame {R : Type} [CommRing R] (t : R) (u : Fin 3 → R) : Fin 5 → R :=
  Fin.cons 1 (Fin.cons t u)

/-- Normalized direction for a line in the chart with pivot minor 01. -/
def fibreCentreSlopeFrame {R : Type} [CommRing R] (c : Fin 3 → R) : Fin 5 → R :=
  Fin.cons 0 (Fin.cons 1 c)

/-- Evaluate Plücker polynomials on the two normalized chart columns.
Variables 0,4,5 are intercepts and 1,2,3 are slopes in the chart order. -/
def fibreCentreAffinePluckerMap : Pl →ₐ[ℂ] A₆ :=
  aeval (fibreCentreMinors (fibreCentrePointFrame 0 ![X 4,X 5,X 0])
    (fibreCentreSlopeFrame ![X 3,X 2,X 1]))

private theorem normalizedValue {K : Type} [Field K] [Algebra ℂ K] (t : K)
    (u c : Fin 3 → K) (P : Pl) :
    eval c (aeval (fibreCentreAffineLineParameters t u) (fibreCentreAffinePluckerMap P)) =
      aeval (fibreCentreMinors (fibreCentrePointFrame t u) (fibreCentreSlopeFrame c)) P := by
  let f := (aeval (R := ℂ) (fun i => eval c (fibreCentreAffineLineParameters t u i))).comp fibreCentreAffinePluckerMap
  have specialize : ((aeval (R := K) c).restrictScalars ℂ).comp (aeval (R := ℂ) (fibreCentreAffineLineParameters t u)) =
      aeval (R := ℂ) (fun i => eval c (fibreCentreAffineLineParameters t u i)) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,AlgHom.restrictScalars_apply,aeval_eq_eval]
  have origin : ∀ i : Fin 5, aeval (R := ℂ) (fun i => eval c (fibreCentreAffineLineParameters t u i))
      (fibreCentrePointFrame (0 : A₆) ![X 4,X 5,X 0] i) =
      fibreCentrePointFrame t u i - t*fibreCentreSlopeFrame c i := by
    intro i
    fin_cases i
    · change aeval _ (1 : A₆) = 1-t*0
      simp
    · change aeval _ (0 : A₆) = t-t*1
      simp
    · change aeval _ (X 4 : A₆) = u 0-t*c 0
      rw [aeval_X]
      change eval c (C (u 0)-C t*X 0)=_
      simp
    · change aeval _ (X 5 : A₆) = u 1-t*c 1
      rw [aeval_X]
      change eval c (C (u 1)-C t*X 1)=_
      simp
    · change aeval _ (X 0 : A₆) = u 2-t*c 2
      rw [aeval_X]
      change eval c (C (u 2)-C t*X 2)=_
      simp
  have dir : ∀ i : Fin 5, aeval (R := ℂ) (fun i => eval c (fibreCentreAffineLineParameters t u i))
      (fibreCentreSlopeFrame (![X 3,X 2,X 1] : Fin 3 → A₆) i) = fibreCentreSlopeFrame c i := by
    intro i
    fin_cases i
    · exact map_zero _
    · exact map_one _
    · change aeval _ (X 3 : A₆) = c 0
      rw [aeval_X]
      exact eval_X _
    · change aeval _ (X 2 : A₆) = c 1
      rw [aeval_X]
      exact eval_X _
    · change aeval _ (X 1 : A₆) = c 2
      rw [aeval_X]
      exact eval_X _
  have eqn : f = aeval (R := ℂ) (fibreCentreMinors (fibreCentrePointFrame t u) (fibreCentreSlopeFrame c)) := by
    apply algHom_ext
    intro s
    simp only [f,fibreCentreAffinePluckerMap,AlgHom.comp_apply,aeval_X,fibreCentreMinors,map_sub,map_mul,origin,dir]
    ring
  change ((aeval (R := K) c).restrictScalars ℂ).comp (aeval (R := ℂ) (fibreCentreAffineLineParameters t u))
    (fibreCentreAffinePluckerMap P) = _
  rw [specialize]
  exact DFunLike.congr_fun eqn P

private theorem directionTest {K : Type} [Field K] [Algebra ℂ K] (t : K) (u : Fin 3 → K)
    (P : Pl) {n : ℕ} (hom : P.IsHomogeneous n)
    (van : ∀ c, aeval (fibreCentreMinors (fibreCentrePointFrame t u) (fibreCentreSlopeFrame c)) P=0) :
    ∀ w : Fin 5 → K, aeval (fibreCentreMinors (fibreCentrePointFrame t u) w) P=0 := by
  let _ : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
  let x := fibreCentrePointFrame t u
  let H : MvPolynomial (Fin 5) K := aeval (R := ℂ) (fibreCentreMinors (fun i => C (x i)) X) P
  let D : MvPolynomial (Fin 5) K := X 1-C t*X 0
  have val (w : Fin 5 → K) : eval w H = aeval (fibreCentreMinors x w) P := by
    change ((aeval (R := K) w).restrictScalars ℂ) (aeval _ P) = _
    rw [comp_aeval_apply]
    apply congrArg (fun y : FibreCentrePluckerIndex → K => aeval y P)
    funext s
    simp [fibreCentreMinors]
  have dval (w : Fin 5 → K) : eval w D=w 1-t*w 0 := by simp [D]
  have nz : D≠0 := by
    intro eqn
    have h := dval (fibreCentreSlopeFrame (0 : Fin 3 → K))
    simp [eqn,fibreCentreSlopeFrame] at h
  have zero : D*H=0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul,map_zero,dval,val]
    by_cases div : w 1-t*w 0=0
    · rw [div,zero_mul]
    · let δ := w 1-t*w 0
      let c (j : Fin 3) := (w j.succ.succ-w 0*u j)/δ
      let z := fibreCentreSlopeFrame c
      have coordinates (i : Fin 5) : w i=w 0*x i+δ*z i := by
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [x,z,fibreCentrePointFrame,fibreCentreSlopeFrame]
        · refine Fin.cases ?_ (fun j => ?_) k
          · simp [x,z,δ,fibreCentrePointFrame,fibreCentreSlopeFrame]; ring
          · simp only [x,z,fibreCentrePointFrame,fibreCentreSlopeFrame,Fin.cons_succ]
            dsimp only [c]
            field_simp [show δ≠0 from div]
            ring
      have wedge : fibreCentreMinors x w=δ • fibreCentreMinors x z := by
        funext s
        simp only [fibreCentreMinors,Pi.smul_apply,smul_eq_mul]
        rw [coordinates s.val.2,coordinates s.val.1]
        ring
      rw [wedge,hom.aeval_smul_of_algebra,van c,smul_zero,mul_zero]
  have hp := (mul_eq_zero.mp zero).resolve_left nz
  exact fun w => (val w).symm.trans (hp ▸ map_zero _)

/-- For a homogeneous ambient form its restriction to the normalized
six-coordinate chart vanishes at the generic line precisely when the form
belongs to the global incidence prime, including at directions outside the chart. -/
theorem fibreCentreChartDetectsIncidence {K : Type} [Field K] [Algebra ℂ K] (t : K) (u : Fin 3 → K)
    (P : Pl) {n : ℕ} (hom : P.IsHomogeneous n) :
    P∈fibreCentreIncidenceIdeal (fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)) ↔
      aeval (fibreCentreAffineLineParameters t u) (fibreCentreAffinePluckerMap P)=0 := by
  let _ : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
  rw [fibreCentreGenericIncidenceIff]
  constructor
  · intro all
    apply MvPolynomial.funext
    intro c
    rw [normalizedValue,map_zero,all]
  · intro van
    apply directionTest t u P hom
    intro c
    rw [←normalizedValue,van,map_zero]

/-- In adapted coordinates one irreducible chart polynomial tests membership
of every homogeneous ambient equation in the global incidence prime. -/
theorem fibreCentreChartDivisibility {K : Type} [Field K] [Algebra ℂ K]
    (rank : Algebra.trdeg ℂ K=2) (t : K) (u : Fin 3 → K)
    (ind : AlgebraicIndependent ℂ (u ∘ Fin.castSucc)) :
    ∃ q : A₆, Irreducible q ∧ q.degreeOf 0≠0 ∧ ∀ (P : Pl) (n : ℕ), P.IsHomogeneous n →
      (P∈fibreCentreIncidenceIdeal (fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)) ↔
        q ∣ fibreCentreAffinePluckerMap P) := by
  obtain ⟨q,hq,pos,gen⟩ := fibreCentreAffineLinePrincipal rank t u ind
  exact ⟨q,hq,pos,fun P _ hP => (fibreCentreChartDetectsIncidence t u P hP).trans (gen _)⟩

end
end SquareFreeQuintic
