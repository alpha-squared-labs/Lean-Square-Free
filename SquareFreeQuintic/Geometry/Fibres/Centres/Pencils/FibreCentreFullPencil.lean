/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreShearedPencil
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreInfinityPivot
import Mathlib.Tactic

/-! A common pencil on which the primitive incidence equation has its full
Plücker degree and only simple roots. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem livePoint {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (nz : P≠0) :
    ∃ z,eval z P≠0 := by
  by_contra! bad
  exact nz (MvPolynomial.funext fun z => by rw [bad,map_zero])

/-- A line at infinity disjoint from the surface, in the coordinates of
the sheared chart. Its two pivots are the last and the second coordinate. -/
theorem fibreCentreDisjointPencilDirection {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (pivot : x 0≠0)
    (dim : ∀ r,Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom)≤2)
    (H : Pl) (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal x) H) :
    ∃ (s : Fin 2 → ℂ) (c : Fin 3 → ℂ),
      eval (fibreCentreMinors (fibreCentreInterceptDirection s) (fibreCentreSlopeFrame c)) H≠0 := by
  obtain ⟨D,nD,first⟩ := fibreCentreInfinityPivotOpen x 0 pivot 1 1 dim
  obtain ⟨d,hd⟩ := livePoint D nD
  obtain ⟨B,nB,second⟩ := first d hd
  obtain ⟨b,hb⟩ := livePoint B nB
  have away := second b hb
  let s : Fin 2 → ℂ := ![b 1*d 1+b 2,d 1]
  let c : Fin 3 → ℂ := ![b 0+b 1*d 0,d 0,0]
  let v := fibreCentreInterceptDirection s
  let w := fibreCentreSlopeFrame c
  have frame := fibreCentreMinorIndependent v w 4 1 (by change (1:ℂ)*1-0*0≠0; norm_num)
  refine ⟨s,c,fun hit => ?_⟩
  obtain ⟨a,f,nontriv,lies⟩ := (inc v w frame).mp hit
  let z := a • v+f • w
  have onS : fibreCentreOnProjectedSurface x z := fun P n hn hz =>
    lies P ((fibreCentreSurfaceEquation x P hn).mpr hz)
  have zero : z=0 := by
    apply away z onS
    · change a*0+f*0=0
      ring
    · rw [Fin.sum_univ_two]
      change a*d 1+f*d 0=d 0*(a*0+f*1)+d 1*(a*1+f*0)
      ring
    · rw [Fin.sum_univ_three]
      change a*(b 1*d 1+b 2)+f*(b 0+b 1*d 0)=
        b 0*(a*0+f*1)+b 1*(a*d 1+f*d 0)+b 2*(a*1+f*0)
      ring
  exact nontriv.elim (fun na => na (frame a f zero).1) (fun nf => nf (frame a f zero).2)

/-- The value on the line at infinity is polynomial in the five fixed
pencil parameters. It is independent of the two base intercepts. -/
def fibreCentreInfinityValue (s : Fin 2 → ℂ) : Pl →ₐ[ℂ] A₅ :=
  aeval (fibreCentreMinors (fun i => C (fibreCentreInterceptDirection s i))
    (fibreCentreSlopeFrame (![X 2,X 1,X 0] : Fin 3 → A₅)))

theorem fibreCentreInfinityValueAt (s : Fin 2 → ℂ) (z : Fin 5 → ℂ) (H : Pl) :
    eval z (fibreCentreInfinityValue s H)=
      eval (fibreCentreMinors (fibreCentreInterceptDirection s) (fibreCentreSlopeFrame ![z 2,z 1,z 0])) H := by
  change aeval z (aeval _ H)=aeval _ H
  rw [comp_aeval_apply]
  apply congrArg (fun y : FibreCentrePluckerIndex → ℂ => aeval y H)
  have slope (i : Fin 5) : eval z (fibreCentreSlopeFrame (![X 2,X 1,X 0] : Fin 3 → A₅) i)=
      fibreCentreSlopeFrame ![z 2,z 1,z 0] i := by
    fin_cases i <;> first | exact map_one _ | exact map_zero _ | exact aeval_X _ _
  funext j
  simp [fibreCentreMinors,slope]

/-- For a suitable fixed shear there is a nonempty open on which the
pencil has exactly h distinct incident lines. Its top coefficient also
excludes the line at infinity of the swept plane. -/
theorem fibreCentreFullPencilOpen {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (pivot : x 0≠0)
    (dim : ∀ r,Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom)≤2)
    (H : Pl) (h : ℕ) (hom : H.IsHomogeneous h)
    (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal x) H)
    (irr : Irreducible (fibreCentreAffinePluckerMap H)) :
    ∃ (s : Fin 2 → ℂ) (E : A₅), E≠0 ∧ ∀ z,eval z E≠0 →
      let p := fibreCentreShearedPencil s z H
      let w := fibreCentreSlopeFrame ![z 2,z 1,z 0]
      eval (fibreCentreMinors (fibreCentreInterceptDirection s) w) H≠0 ∧
      p.Separable ∧ p.natDegree=h ∧ Fintype.card (p.rootSet ℂ)=h ∧
      ∀ b : ℂ,p.eval b=0 ↔ ∃ a f : ℂ,(a≠0 ∨ f≠0) ∧
        ∀ F∈fibreCentreSurfaceIdeal x,aeval (a • fibreCentrePencilBase s z b+f • w) F=0 := by
  obtain ⟨s,c,live⟩ := fibreCentreDisjointPencilDirection x pivot dim H inc
  have nz : fibreCentreInfinityValue s H≠0 := by
    intro zero
    let z : Fin 5 → ℂ := ![c 2,c 1,c 0,0,0]
    have atZ := fibreCentreInfinityValueAt s z H
    rw [zero,map_zero] at atZ
    have eqn : (![z 2,z 1,z 0] : Fin 3 → ℂ)=c := by funext i; fin_cases i <;> rfl
    exact live (eqn ▸ atZ.symm)
  obtain ⟨Δ,nΔ,simple⟩ := fibreCentreShearedSimple s H irr
  refine ⟨s,_,mul_ne_zero nz nΔ,?_⟩
  intro z hz p w
  rw [map_mul,mul_ne_zero_iff,fibreCentreInfinityValueAt] at hz
  obtain ⟨bound,coeff⟩ := fibreCentreShearedTop s z H h hom
  have deg : p.natDegree=h := le_antisymm bound (Polynomial.le_natDegree_of_ne_zero (coeff ▸ hz.1))
  have sep := simple z hz.2
  refine ⟨hz.1,sep,deg,(Polynomial.card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)).trans deg,?_⟩
  intro b
  rw [show p.eval b=_ from fibreCentreShearedPencilValue s z H b]
  exact inc _ _ (fibreCentreMinorIndependent _ _ 0 1 (by change (1:ℂ)*1-0*0≠0; norm_num))

end
end SquareFreeQuintic
