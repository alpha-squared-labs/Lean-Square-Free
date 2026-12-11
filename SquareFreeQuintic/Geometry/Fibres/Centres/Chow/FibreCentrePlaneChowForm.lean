/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilComponents
import Mathlib.Tactic

/-! The actual Grassmannian Chow equation of the marked plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Plücker coordinate with the sign of the ordered pair. -/
def fibreCentreOrientedMinor (j k : Fin 5) : Pl :=
  if h : j<k then X ⟨(j,k),h⟩ else if h : k<j then -X ⟨(k,j),h⟩ else 0

private theorem orientedValue (v w : Fin 5 → ℂ) (j k : Fin 5) :
    eval (fun s : FibreCentrePluckerIndex => v s.val.1 * w s.val.2-w s.val.1*v s.val.2) (fibreCentreOrientedMinor j k) =
      v j*w k - w j*v k := by
  rcases lt_trichotomy j k with lt | rfl | gt
  · simp [fibreCentreOrientedMinor,lt]
  · simp [fibreCentreOrientedMinor,mul_comm]
  · simp [fibreCentreOrientedMinor,gt,gt.not_gt]; ring

/-- The two-by-two determinant of the plane's two normal equations,
expanded in the ten original oriented Plücker coordinates. -/
def fibreCentrePlaneChowForm (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3) : Pl :=
  let n := fun a => i.succAbove (k.succAbove a)
  let v := n (h.succAbove 0)
  let w := n (h.succAbove 1)
  fibreCentreOrientedMinor v w - C (o w / o (n h)) * fibreCentreOrientedMinor v (n h) - C (o v / o (n h)) * fibreCentreOrientedMinor (n h) w

/-- The marked plane equation is homogeneous of degree one. -/
theorem fibreCentrePlaneChowDegree (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3) :
    (fibreCentrePlaneChowForm o i k h).IsHomogeneous 1 := by
  have linear (j k) : (fibreCentreOrientedMinor j k).IsHomogeneous 1 := by
    unfold fibreCentreOrientedMinor
    split_ifs <;> first | exact isHomogeneous_X ℂ _ | exact (isHomogeneous_X ℂ _).neg | exact isHomogeneous_zero _ ℂ 1
  exact ((linear ..).sub ((linear ..).C_mul _)).sub ((linear ..).C_mul _)

private def normalForm (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3) (r : Fin 2) : A₅ :=
  let n := fun a => i.succAbove (k.succAbove a)
  X (n (h.succAbove r)) - C (o (n (h.succAbove r)) / o (n h)) * X (n h)

private theorem planeSupport (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (unit : o (i.succAbove (k.succAbove h)) ≠ 0) (z : Fin 5 → ℂ) :
    (∀ F∈RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom,aeval z F=0) ↔
      ∀ r,aeval z (normalForm o i k h r)=0 := by
  let n := fun a => i.succAbove (k.succAbove a)
  let π := fibreCentrePlaneParam o i (i.succAbove k)
  have evalN (a) : π (X (n a))=C (o (n a))*X 0 := by simp [π,fibreCentrePlaneParam,n]
  have den : o (n h)≠0 := unit
  constructor
  · intro all r
    apply all
    change π (X (n (h.succAbove r)) - C _ * X (n h))=0
    rw [map_sub,map_mul,evalN,evalN,show ∀ a,π (C a)=C a from π.commutes]
    rw [←mul_assoc,←C_mul,div_mul_cancel₀ _ den,sub_self]
  · intro equations
    let t := z (n h)/o (n h)
    let y : Fin 3 → ℂ := ![t,z i-o i*t,z (i.succAbove k)-o (i.succAbove k)*t]
    have proportional (a : Fin 3) : o (n a)*t=z (n a) := by
      cases a using Fin.succAboveCases h with
      | x => dsimp [t]; field_simp
      | p r =>
        have eqn := equations r
        change (aeval z) (X (n (h.succAbove r)) - C _ * X (n h)) = 0 at eqn
        simp only [map_sub,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero] at eqn
        rw [eqn]
        dsimp [t]; ring
    have eqn : (aeval y).comp π=aeval z := by
      apply algHom_ext
      intro j
      cases j using Fin.succAboveCases i with
      | x => simp [π,fibreCentrePlaneParam,y,Ne.symm (i.succAbove_ne k)]
      | p j =>
        cases j using Fin.succAboveCases k with
        | x => simp [π,fibreCentrePlaneParam,y]
        | p a => simpa [π,fibreCentrePlaneParam,y,n] using proportional a
    intro F mem
    have zero : π F=0 := mem
    rw [←eqn,AlgHom.comp_apply,zero,map_zero]

/-- The explicit linear polynomial vanishes on a line precisely when
that line contains a projective point of the original component plane. -/
theorem fibreCentrePlaneChowIncidence (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (unit : o (i.succAbove (k.succAbove h)) ≠ 0) :
    fibreCentreLineIncidence (RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom)
      (fibreCentrePlaneChowForm o i k h) := by
  intro v w _
  let n := fun a => i.succAbove (k.succAbove a)
  let f (r : Fin 2) (x : Fin 5 → ℂ) := aeval x (normalForm o i k h r)
  have val (r x) : f r x=x (n (h.succAbove r))-(o (n (h.succAbove r))/o (n h))*x (n h) := by
    simp [f,normalForm,n]
  have lin (a b : ℂ) (r) : f r (a • v+b • w) = a*f r v+b*f r w := by
    simp only [val,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have det : eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2)
      (fibreCentrePlaneChowForm o i k h)=f 0 v*f 1 w - f 0 w*f 1 v := by
    simp only [fibreCentrePlaneChowForm,map_sub,map_mul,eval_C,orientedValue,val,n]
    ring
  rw [det]
  constructor
  · intro zero
    have solution : ∃ a b : ℂ,(a≠0 ∨ b≠0) ∧ ∀ r,a*f r v+b*f r w=0 := by
      by_cases n0 : f 0 w≠0 ∨ f 0 v≠0
      · refine ⟨f 0 w,-f 0 v,n0.imp_right neg_ne_zero.mpr,fun r => ?_⟩
        fin_cases r
        · change f 0 w * f 0 v + -f 0 v * f 0 w = 0
          ring
        · change f 0 w * f 1 v + -f 0 v * f 1 w = 0
          linear_combination -zero
      push Not at n0
      by_cases n1 : f 1 w≠0 ∨ f 1 v≠0
      · refine ⟨f 1 w,-f 1 v,n1.imp_right neg_ne_zero.mpr,fun r => ?_⟩
        fin_cases r
        · simp [n0]
        · change f 1 w * f 1 v + -f 1 v * f 1 w = 0
          ring
      push Not at n1
      exact ⟨1,0,Or.inl one_ne_zero,fun r => by fin_cases r <;> simp [n0,n1]⟩
    obtain ⟨a,b,nz,sol⟩ := solution
    exact ⟨a,b,nz,(planeSupport o i k h unit _).mpr fun r => (lin a b r).trans (sol r)⟩
  · rintro ⟨a,b,nz,hit⟩
    have eqn (r) := (lin a b r).symm.trans ((planeSupport o i k h unit _).mp hit r)
    rcases nz with na | nb
    · apply (mul_eq_zero.mp (show a*(f 0 v*f 1 w-f 0 w*f 1 v)=0 by
        linear_combination f 1 w * eqn 0 - f 0 w * eqn 1)).resolve_left na
    · apply (mul_eq_zero.mp (show b*(f 0 v*f 1 w-f 0 w*f 1 v)=0 by
        linear_combination f 0 v * eqn 1 - f 1 v * eqn 0)).resolve_left nb

end
end SquareFreeQuintic
