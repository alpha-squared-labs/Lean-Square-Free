/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilInfinity
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! A monic equation for each free coordinate of a parallel family of
surface sections, obtained from the projective incidence equation. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The two-by-two minors of an ordered pair of ambient vectors. -/
def fibreCentreMinors {R : Type} [CommRing R] (v w : Fin 5 → R) (s : FibreCentrePluckerIndex) : R :=
  v s.val.1*w s.val.2-w s.val.1*v s.val.2

private theorem normalizedRelation (P : Pl) (e : ℕ) (hom : P.IsHomogeneous e)
    (a : FibreCentrePluckerIndex → A₂) (v : FibreCentrePluckerIndex → ℂ) (live : eval v P≠0) :
    let p := eval₂Hom (Polynomial.C.comp (C : ℂ →+* A₂)) (fun s => Polynomial.C (a s) + Polynomial.C (C (v s))*Polynomial.X) P
    (Polynomial.C (C (eval v P)⁻¹)*p).Monic := by
  intro p
  have degree : p.natDegree ≤ e := (P.natDegree_eval₂_C_add_C_mul_X_le _ a _).trans hom.totalDegree_le
  have top : p.coeff e=C (eval v P) := by
    rw [show p.coeff e=_ from P.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le _ a _ hom.totalDegree_le,
      homogeneousComponent_eq_self hom]
    exact (eval₂_comp C v P).symm
  have exactDeg : p.natDegree=e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero degree (by simpa [top] using live)
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [Polynomial.leadingCoeff,exactDeg,top,←map_mul,inv_mul_cancel₀ live,map_one]

/-- The original Chow equation in the line parameter, with polynomial
coefficients in the two translating intercepts. -/
def fibreCentreChowEliminant (P : Pl) (G : Fin 5 → A₂) (v w : Fin 5 → ℂ) (l : ℂ) : Polynomial A₂ :=
  let a := fibreCentreMinors G (fun j => C ((w-l • v) j))
  let D := fibreCentreMinors v w
  eval₂Hom (Polynomial.C.comp (C : ℂ →+* A₂)) (fun s => Polynomial.C (a s)+Polynomial.C (C (D s))*Polynomial.X) P

/-- The unnormalized projective Chow eliminant annihilates the coordinate
label on the entire reduced chart, before specializing either intercept. -/
theorem fibreCentreChowEliminantVanishes (I : Ideal A₅) (J : Ideal A₄) (P : Pl)
    (inc : fibreCentreLineIncidence I P)
    (π : A₂ →ₐ[ℂ] A₄) (G : Fin 5 → A₂) (Y : Fin 5 → A₄) (Z W : A₄) (v w : Fin 5 → ℂ)
    (chart : ∀ j,Y j=π (G j)+Z*C (v j)+W*C (w j))
    (lies : I ≤ J.comap (aeval Y).toRingHom)
    (i : Fin 5) (axis : Y i=1) (vi : v i=0) (wi : w i=0)
    (ind : ∀ l : ℂ,w-l • v≠0) (l : ℂ) :
    (fibreCentreChowEliminant P G v w l).eval₂ π.toRingHom (Z+C l*W)∈J.radical := by
  let u := w-l • v
  let a := fibreCentreMinors G (fun j => C (u j))
  let D := fibreCentreMinors v w
  let z := Z+C l*W
  let p := eval₂Hom (Polynomial.C.comp (C : ℂ →+* A₂))
    (fun s => Polynomial.C (a s)+Polynomial.C (C (D s))*Polynomial.X) P
  let ev := Polynomial.eval₂RingHom π.toRingHom z
  change ev p∈J.radical
  rw [←vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro y hy
  let y' := fun j => eval y (Y j)
  have axis' : y' i=1 := by simp [y',axis]
  have ui : u i=0 := by simp [u,vi,wi]
  have independent (α β : ℂ) (eqn : α • y'+β • u=0) : α=0 ∧ β=0 := by
    have zero : α=0 := by simpa [axis',ui] using congrFun eqn i
    rw [zero,zero_smul,zero_add] at eqn
    exact ⟨zero,(smul_eq_zero.mp eqn).resolve_right (ind l)⟩
  have incident : eval (fibreCentreMinors y' u) P=0 := by
    apply (inc y' u independent).mpr
    refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    simp only [one_smul,zero_smul,add_zero]
    intro F hF
    have h := hy _ (lies hF)
    change (aeval y) (aeval Y F)=0 at h
    rw [comp_aeval_apply] at h
    exact h
  have dval (s : FibreCentrePluckerIndex) :
      eval y (π (a s))+eval y (π (C (D s)))*eval y z=fibreCentreMinors y' u s := by
    simp only [a,D,z,fibreCentreMinors,y',chart,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      map_add,map_sub,map_mul,algHom_C,MvPolynomial.algebraMap_eq,eval_C]
    ring
  have ep : eval y (ev p)=eval (fibreCentreMinors y' u) P := by
    let E := (eval y).comp ev
    change E (eval₂Hom _ _ P)=_
    rw [map_eval₂Hom]
    have constants : E.comp (Polynomial.C.comp (C : ℂ →+* A₂))=RingHom.id ℂ := by
      ext c
      simp [E,ev,Polynomial.coe_eval₂RingHom]
    rw [constants]
    change eval₂Hom (RingHom.id ℂ) _ P=eval₂Hom (RingHom.id ℂ) _ P
    apply congrArg (fun k : FibreCentrePluckerIndex → ℂ => eval₂Hom (RingHom.id ℂ) k P)
    funext s
    simpa [E,ev,Polynomial.coe_eval₂RingHom] using dval s
  exact ep.trans incident

/-- Given a polynomial offset depending on the two intercepts, every
parallel coordinate label satisfies a monic equation over their ring.
The proof uses actual incident lines and the Nullstellensatz, so the
quotient by the section-family ideal may retain nilpotents. -/
theorem fibreCentreChowProjectionIntegral (I : Ideal A₅) (J : Ideal A₄) (P : Pl)
    (inc : fibreCentreLineIncidence I P) (e : ℕ) (hom : P.IsHomogeneous e)
    (π : A₂ →ₐ[ℂ] A₄) (G : Fin 5 → A₂) (Y : Fin 5 → A₄) (Z W : A₄) (v w : Fin 5 → ℂ)
    (chart : ∀ j,Y j=π (G j)+Z*C (v j)+W*C (w j))
    (lies : I ≤ J.comap (aeval Y).toRingHom)
    (i : Fin 5) (axis : Y i=1) (vi : v i=0) (wi : w i=0)
    (ind : ∀ l : ℂ,w-l • v≠0) (live : eval (fibreCentreMinors v w) P≠0) (l : ℂ) :
    ((Ideal.Quotient.mk J).comp π.toRingHom).IsIntegralElem (Ideal.Quotient.mk J (Z+C l*W)) := by
  let u := w-l • v
  let a := fibreCentreMinors G (fun j => C (u j))
  let D := fibreCentreMinors v w
  let z := Z+C l*W
  let p := eval₂Hom (Polynomial.C.comp (C : ℂ →+* A₂))
    (fun s => Polynomial.C (a s)+Polynomial.C (C (D s))*Polynomial.X) P
  let g := Polynomial.C (C (eval D P)⁻¹)*p
  have monic : g.Monic := normalizedRelation P e hom a D live
  let ev := Polynomial.eval₂RingHom π.toRingHom z
  have rel : ev g∈J.radical := by
    change ev (Polynomial.C _ * p) ∈ J.radical
    rw [map_mul]
    apply Ideal.mul_mem_left
    exact fibreCentreChowEliminantVanishes I J P inc π G Y Z W v w chart lies i axis vi wi ind l
  obtain ⟨n,hn⟩ := rel
  refine ⟨g^n,monic.pow n,?_⟩
  have dead := (Ideal.Quotient.eq_zero_iff_mem).mpr hn
  change (g^n).eval₂ ((Ideal.Quotient.mk J).comp π.toRingHom) (Ideal.Quotient.mk J z)=0
  rw [←Polynomial.hom_eval₂]
  exact (by simpa [ev,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_pow] using dead : Ideal.Quotient.mk J ((g^n).eval₂ π.toRingHom z)=0)

end
end SquareFreeQuintic
