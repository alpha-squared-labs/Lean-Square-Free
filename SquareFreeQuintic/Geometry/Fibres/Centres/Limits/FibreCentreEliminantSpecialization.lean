/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePrimitivePencil
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! Evaluation of the universal annihilating projective equation on the marked plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Specializing at any two intercepts gives the corresponding
Plücker restriction in the actual oriented plane basis. -/
theorem fibreCentreEliminantAt (P : Pl) (B : Fin 3 → Fin 5 → ℂ) (G : Fin 5 → A₂) (v w : Fin 5 → ℂ)
    (u : Fin 2 → ℂ) (offset : ∀ j,eval u (G j)=B 0 j) (first : ∀ j,B 1 j= -v j) (second : ∀ j,B 2 j= -w j) (l : ℂ) :
    (fibreCentreChowEliminant P G v w l).map (eval u)=fibreCentrePencilRestriction B l P := by
  let E := Polynomial.mapRingHom (eval u)
  change E (eval₂Hom _ _ P)=_
  rw [map_eval₂Hom]
  have constant : E.comp (Polynomial.C.comp (C : ℂ →+* A₂))=Polynomial.C := by ext c; simp [E]
  rw [constant]
  change (eval₂Hom Polynomial.C _) P=(fibreCentrePencilRestriction B l).toRingHom P
  apply congrArg (fun k : Pl →+* Polynomial ℂ => k P)
  apply MvPolynomial.ringHom_ext
  · intro c; simp [fibreCentrePencilRestriction]
  · intro s
    simp [E,fibreCentrePencilRestriction,fibreCentreLineRestriction,fibreCentrePlaneMinor,fibreCentreMinors,
      offset,first,second,smul_eq_C_mul,Polynomial.C_sub,Polynomial.C_mul,Pi.smul_apply]
    ring

/-- Specializing the intercepts to zero gives exactly the original
Plücker restriction in the actual oriented plane basis. -/
theorem fibreCentreEliminantOrigin (P : Pl) (B : Fin 3 → Fin 5 → ℂ) (G : Fin 5 → A₂) (v w : Fin 5 → ℂ)
    (origin : ∀ j,eval (0 : Fin 2 → ℂ) (G j)=B 0 j) (first : ∀ j,B 1 j= -v j) (second : ∀ j,B 2 j= -w j) (l : ℂ) :
    (fibreCentreChowEliminant P G v w l).map (eval (0 : Fin 2 → ℂ))=fibreCentrePencilRestriction B l P :=
  fibreCentreEliminantAt P B G v w 0 origin first second l

/-- For the original prime chart the eliminant is an actual annihilator,
and its special value is the original pencil polynomial, simultaneously for
every slope. The same intercept map is used by the finite free family. -/
theorem fibreCentreProjectedAnnihilator (I : Ideal A₅) (P : Pl) (inc : fibreCentreLineIncidence I P)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) :
    let J := I.map (TauCeti.dehomogenize i).toRingHom
    let π := fibreCentreInterceptMap k h c b d
    let q := Ideal.Quotient.mk J
    let Z (r : Fin 2) : A₄ := X (k.succAbove (h.succAbove r))
    J.IsRadical → ∀ l : ℂ,∃ F : Polynomial A₂,
      F.eval₂ (q.comp π.toRingHom) (q (Z 0+C l*Z 1))=0 ∧
      F.map (eval (0 : Fin 2 → ℂ))=fibreCentrePencilRestriction (fibreCentreSliceBasis i k h c b d) l P := by
  intro J π q Z radical l
  obtain ⟨G,v,w,chart,vi,wi,ind,_,origin,first,second⟩ := fibreCentreParallelCoordinates i k h c b d
  refine ⟨fibreCentreChowEliminant P G v w l,?_,fibreCentreEliminantOrigin P _ G v w origin first second l⟩
  rw [←Polynomial.hom_eval₂]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [←radical.radical]
  exact fibreCentreChowEliminantVanishes I J P inc π G (i.insertNth 1 X) (Z 0) (Z 1) v w chart
    Ideal.le_comap_map i (by simp) vi wi ind l

end
end SquareFreeQuintic
