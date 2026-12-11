/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicProjectiveDegree
import Mathlib.Tactic

/-! Summing the local lengths over the complete coordinate conic. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

/-- Use `some t` for the finite parameter and `none` for the omitted point. -/
def quadricTangentProjectiveParameter (i : Fin 5) : Option ℂ → V
  | some t => quadricTangentConicParameter false i (1/2:ℂ) t
  | none => quadricTangentConicParameter true i (1/2:ℂ) 0

private theorem parameterOn (i : Fin 5) (t : Option ℂ) :
    let v := quadricTangentProjectiveParameter i t
    (∑ j,v j)=0 ∧ quadricTangentNormalizedForm v=0 ∧ v i=0 := by
  cases t
  · exact conicParameterOn true i (1/2:ℂ) 0
  · exact conicParameterOn false i (1/2:ℂ) _

private theorem parameterCovers (i : Fin 5) (v : V) (vn : v≠0)
    (sum : (∑ j,v j)=0) (form : quadricTangentNormalizedForm v=0) (on : v i=0) :
    ∃ (t : Option ℂ) (s : ℂ), s≠0 ∧ v=s • quadricTangentProjectiveParameter i t := by
  obtain ⟨r,u,w,eq⟩ := quadricTangentConicCovers i v sum form on
  have rn : r≠0 := by
    intro z
    exact vn (by simpa only [z,zero_smul] using eq)
  let l := u+2*w
  by_cases ln : l=0
  · have un : u≠0 := by
      intro uz
      have wz : w=0 := by dsimp only [l] at ln; linear_combination ln/2-uz/2
      apply vn
      rw [eq,uz,wz]
      funext j
      change r*quadricTangentConicBase (0:ℂ) 0 (j+(3-i))=0
      generalize j+(3-i)=k
      fin_cases k <;> simp [quadricTangentConicBase]
    have uw : u*((0-1)*(1/2))=w := by
      dsimp only [l] at ln
      linear_combination -ln/2
    refine ⟨none,r*u^2,mul_ne_zero rn (pow_ne_zero _ un),?_⟩
    rw [eq,show quadricTangentProjectiveParameter i none =
      quadricTangentConicVector i 1 ((0-1)*(1/2)) from rfl,mul_smul,← conicParameterScale,
      mul_one,uw]
  · let t := u/l
    have lu : l*t=u := mul_div_cancel₀ _ ln
    have lw : l*((1-t)*(1/2))=w := by
      calc
        _ = (l-u)/2 := by linear_combination -lu/2
        _ = w := by dsimp only [l]; ring
    refine ⟨some t,r*l^2,mul_ne_zero rn (pow_ne_zero _ ln),?_⟩
    rw [eq,show quadricTangentProjectiveParameter i (some t) =
      quadricTangentConicVector i t ((1-t)*(1/2)) from rfl,mul_smul,← conicParameterScale,lu,lw]

/-- The homogeneous coordinate vector in the chosen split Segre chart. -/
def quadricTangentProjectiveSegre (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (i : Fin 5) (t : Option ℂ) : W :=
  E (quadricTangentLeftVector ρ c (quadricTangentProjectiveParameter i t))

private def segreAffineCoordinates (z : W) : Fin 2 → ℂ := ![z 1/z 3,z 2/z 3]

private theorem parameterDenValue (i : Fin 5) (t : Option ℂ) :
    conicParameterDen false (fun j => quadricTangentProjectiveParameter i t (j+(i-3))) =
      if t.isSome then 1 else 0 := by
  cases t with
  | none =>
    have cancel (j : Fin 5) : j+(i-3)+(3-i)=j := by abel
    change -4*quadricTangentConicBase 1 ((0-1)*(1/2):ℂ) (0+(i-3)+(3-i)) -
      quadricTangentConicBase 1 ((0-1)*(1/2):ℂ) (2+(i-3)+(3-i)) -
      3*quadricTangentConicBase 1 ((0-1)*(1/2):ℂ) (4+(i-3)+(3-i))=0
    simp only [cancel]
    norm_num [quadricTangentConicBase]
  | some t => exact (conicParameterRecover false i (1/2:ℂ) t (by norm_num)).1

private theorem parameterInjectiveUpToScale (i : Fin 5) {s t : Option ℂ} {b d : ℂ}
    (bn : b≠0) (dn : d≠0)
    (eq : b • quadricTangentProjectiveParameter i s=d • quadricTangentProjectiveParameter i t) : s=t := by
  let x (p : Option ℂ) (j : Fin 5) := quadricTangentProjectiveParameter i p (j+(i-3))
  have den := congrArg (fun y : V => conicParameterDen false (fun j => y (j+(i-3)))) eq
  have denEq : b * conicParameterDen false (x s)=d * conicParameterDen false (x t) := by
    simp only [x,conicParameterDen,Pi.smul_apply,smul_eq_mul,Bool.false_eq_true,ite_false] at den ⊢
    linear_combination den
  rw [show conicParameterDen false (x s)=_ from parameterDenValue i s,
    show conicParameterDen false (x t)=_ from parameterDenValue i t] at denEq
  cases s with
  | none =>
    cases t
    · rfl
    · exact (dn (by simpa using denEq.symm)).elim
  | some s =>
    cases t with
    | none => exact (bn (by simpa using denEq)).elim
    | some t =>
      have bd : b=d := by simpa using denEq
      have num := congrArg (fun y : V => conicParameterNum (fun j => y (j+(i-3)))) eq
      have numEq : b*conicParameterNum (x (some s))=d*conicParameterNum (x (some t)) := by
        dsimp only [x,conicParameterNum,Pi.smul_apply,smul_eq_mul] at num ⊢
        linear_combination num
      rw [show conicParameterNum (x (some s))=s from (conicParameterRecover false i (1/2:ℂ) s (by norm_num)).2,
        show conicParameterNum (x (some t))=t from (conicParameterRecover false i (1/2:ℂ) t (by norm_num)).2,
        ← bd] at numEq
      exact congrArg some ((mul_right_inj' bn).mp numEq)

variable (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))

local notation "z" => quadricTangentProjectiveSegre ρ c E
local notation "a" => quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E

include live model in
private theorem parameterSegreAffine (i : Fin 5) (t : Option ℂ) (pivot : z i t 3≠0) :
    quadricTangentProjectiveParameter i t =
      z i t 3 • quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint (segreAffineCoordinates (z i t)))) := by
  let v := quadricTangentProjectiveParameter i t
  have on := parameterOn i t
  have norm := conicSegreNormalize ρ c live E v on.1
  change quadricTangentNormalize ρ c (E.symm (z i t))=v at norm
  have det : z i t 0*z i t 3=z i t 1*z i t 2 := by
    cases t
    · exact conicSegreDet ρ c live E d model true i 0
    · exact conicSegreDet ρ c live E d model false i _
  have scale := conicSegreAffine (z i t) det pivot
  change z i t=z i t 3 • quadricAffineSegrePoint (segreAffineCoordinates (z i t)) at scale
  conv_lhs at norm => rw [scale]
  rw [map_smul,normalizedScale] at norm
  exact norm.symm

include live model in
private theorem parameterAffineInj (i : Fin 5) {s t : Option ℂ} (hs : z i s 3≠0) (ht : z i t 3≠0)
    (eq : segreAffineCoordinates (z i s)=segreAffineCoordinates (z i t)) : s=t := by
  have h := parameterSegreAffine ρ c live E d model i s hs
  have h' := parameterSegreAffine ρ c live E d model i t ht
  apply parameterInjectiveUpToScale i ht hs
  rw [h,h',eq,smul_smul,smul_smul,mul_comm (z i t 3)]

include live model in
private theorem parameterAffineCovers (dn : d≠0) (i : Fin 5) (q : Fin 2 → ℂ)
    (on : eval q (a (ρ i))=0) :
    ∃ t : Option ℂ, z i t 3≠0 ∧ segreAffineCoordinates (z i t)=q := by
  let y := quadricAffineSegrePoint q
  let w := E.symm y
  let v := quadricTangentNormalize ρ c w
  have recover : E (quadricTangentLeftVector ρ c v)=y := by
    rw [show v=quadricTangentNormalize ρ c w from rfl,quadricTangentLeftVectorNormalize ρ c live w]
    exact E.apply_symm_apply _
  have vn : v≠0 := by
    intro zero
    rw [zero,map_zero,map_zero] at recover
    exact one_ne_zero ((congrFun recover 3).symm)
  have form : quadricTangentNormalizedForm v=0 := by
    have h := model w
    rw [show E w=y from E.apply_symm_apply y] at h
    have zero : y 0*y 3-y 1*y 2=0 := by simp [y,quadricAffineSegrePoint]
    exact (mul_eq_zero.mp (h.symm.trans zero)).resolve_left dn
  have hit : v i=0 := by
    have eq := quadricChartCoordinateValue 1 (quadricTangentCoordinateFrame ρ) c E (ρ i) q
    change aeval q (a (ρ i))=cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w (ρ i) at eq
    change c (ρ i)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w (ρ i)=0
    rw [←eq,aeval_eq_eval,on,mul_zero]
  obtain ⟨t,s,sn,eq⟩ := parameterCovers i v vn (quadricTangentNormalizeSum ρ c live w) form hit
  rw [eq,map_smul,map_smul] at recover
  change s • z i t=y at recover
  have scl : s*z i t 3=1 := congrFun recover 3
  have pivot : z i t 3≠0 := fun zero => (one_ne_zero : (1:ℂ)≠0) (by simpa [zero] using scl.symm)
  refine ⟨t,pivot,?_⟩
  have equal : segreAffineCoordinates (s • z i t)=segreAffineCoordinates (z i t) := by
    funext j
    fin_cases j <;> exact mul_div_mul_left _ _ sn
  rw [←equal,recover]
  funext j
  fin_cases j <;> simp [segreAffineCoordinates,y,quadricAffineSegrePoint]

/-- The order of a section at the finite or omitted parameter value. -/
def quadricTangentProjectiveOrder (i : Fin 5) (F : B) : Option ℂ → ℕ
  | some t => (quadricTangentConicRestriction i F).rootMultiplicity t
  | none => (quadricTangentConicReciprocalRestriction i F).rootMultiplicity 0

private def parameterRoots (i : Fin 5) (F : B) : Finset (Option ℂ) :=
  let p := (quadricTangentConicRestriction i F).roots.toFinset.map ⟨some,Option.some_injective ℂ⟩
  if quadricTangentProjectiveOrder i F none=0 then p else insert none p

private theorem memParameterRoots (i : Fin 5) (F : B)
    (nz : quadricTangentConicRestriction i F≠0) (t : Option ℂ) :
    t∈parameterRoots i F ↔ 0<quadricTangentProjectiveOrder i F t := by
  classical
  unfold parameterRoots
  split_ifs with hi
  · cases t with
    | none => simp [hi]
    | some t =>
      rw [show quadricTangentProjectiveOrder i F (some t)=(quadricTangentConicRestriction i F).rootMultiplicity t
        from rfl,Polynomial.rootMultiplicity_pos nz]
      simp [Polynomial.mem_roots nz]
  · cases t with
    | none => simp [Nat.pos_iff_ne_zero,hi]
    | some t =>
      rw [show quadricTangentProjectiveOrder i F (some t)=(quadricTangentConicRestriction i F).rootMultiplicity t
        from rfl,Polynomial.rootMultiplicity_pos nz]
      simp [Polynomial.mem_roots nz]

private theorem parameterRootSum (i : Fin 5) {F : B} {k : ℕ} (hom : F.IsHomogeneous k)
    (nz : quadricTangentConicRestriction i F≠0) :
    ∑ t ∈ parameterRoots i F, quadricTangentProjectiveOrder i F t=2*k := by
  classical
  let P := quadricTangentConicRestriction i F
  let S := P.roots.toFinset.map (⟨some,Option.some_injective ℂ⟩ : ℂ ↪ Option ℂ)
  have finite : (∑ t ∈ S,quadricTangentProjectiveOrder i F t)=P.roots.card := by
    rw [Finset.sum_map]
    change (∑ t ∈ P.roots.toFinset, P.rootMultiplicity t)=P.roots.card
    simpa only [←Polynomial.count_roots] using
      Multiset.sum_count_eq_card (s := P.roots.toFinset) (m := P.roots) (fun _ h => Multiset.mem_toFinset.mpr h)
  have h := quadricTangentConicProjectiveDegree i hom nz
  change P.roots.card + quadricTangentProjectiveOrder i F none=2*k at h
  change ∑ t ∈ (if quadricTangentProjectiveOrder i F none=0 then S else insert none S), _ = _
  by_cases zero : quadricTangentProjectiveOrder i F none=0
  · rw [ite_eq_left zero,finite]
    simpa only [zero,add_zero] using h
  · rw [ite_eq_right zero,sum_insert (by simp [S]),finite,add_comm]
    exact h

set_option maxHeartbeats 1800000 in
include live model in
/-- If the chosen Segre pivot contains the support of the section on the
conic, the affine local lengths sum to its full projective degree. -/
theorem quadricTangentConicAffineLengthSum (dn : d≠0) (i : Fin 5) (L : A) (F : B) {k : ℕ}
    (hom : F.IsHomogeneous k) (cap : ∀ j, L.degreeOf j≤k)
    (same : ∀ p : Fin 2 → ℂ,
      aeval (quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint p))) F=aeval p L)
    (nz : quadricTangentConicRestriction i F≠0)
    (inside : ∀ t, 0<quadricTangentProjectiveOrder i F t → z i t 3≠0) :
    ∃ S : Finset (Fin 2 → ℂ),
      (∀ p, p∈S ↔ eval p (a (ρ i))=0 ∧ eval p L=0) ∧
      (∑ p ∈ S,planeAffinePointLength p (a (ρ i)) L)=(2*k:ℕ) := by
  classical
  let T := parameterRoots i F
  let p (t : Option ℂ) := segreAffineCoordinates (z i t)
  have pivot (t : Option ℂ) (ht : t∈T) : z i t 3≠0 := inside t ((memParameterRoots i F nz t).mp ht)
  have shape (t : Option ℂ) (ht : z i t 3≠0) :
      quadricTangentProjectiveParameter i t =
        z i t 3 • quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint (p t))) :=
    parameterSegreAffine ρ c live E d model i t ht
  have onConic (t : Option ℂ) (ht : z i t 3≠0) : eval (p t) (a (ρ i))=0 := by
    have h := congrFun (shape t ht) i
    rw [(parameterOn i t).2.2] at h
    have q := quadricChartCoordinateValue 1 (quadricTangentCoordinateFrame ρ) c E (ρ i) (p t)
    change aeval (p t) (a (ρ i))=cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c
      (E.symm (quadricAffineSegrePoint (p t))) (ρ i) at q
    change 0=z i t 3*(c (ρ i)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c
      (E.symm (quadricAffineSegrePoint (p t))) (ρ i)) at h
    rw [← q,aeval_eq_eval] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left ht)).resolve_left (live _)
  have evalZero (t : Option ℂ) (ht : z i t 3≠0) :
      eval (p t) L=0 ↔ 0<quadricTangentProjectiveOrder i F t := by
    let x := quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint (p t)))
    have h : aeval (quadricTangentProjectiveParameter i t) F=(z i t 3)^k*eval (p t) L := by
      rw [shape t ht,hom.aeval_smul_of_algebra,smul_eq_mul,same,aeval_eq_eval]
    have zero : eval (p t) L=0 ↔ aeval (quadricTangentProjectiveParameter i t) F=0 := by
      rw [h,mul_eq_zero,or_iff_right (pow_ne_zero _ ht)]
    rw [zero]
    cases t with
    | none =>
      have nonzero : quadricTangentConicReciprocalRestriction i F≠0 := by
        rw [conicReciprocalReflect i hom]; exact Polynomial.reflect_eq_zero_iff.not.mpr nz
      change aeval (quadricTangentConicVector i (1:ℂ) ((0-1)*(1/2))) F=0 ↔
        0<(quadricTangentConicReciprocalRestriction i F).rootMultiplicity 0
      rw [← reciprocalRestrictionValue i F 0,Polynomial.rootMultiplicity_pos nonzero,Polynomial.IsRoot.def]
    | some s =>
      change aeval (quadricTangentConicAffine i (1/2:ℂ) s) F=0 ↔
        0<(quadricTangentConicRestriction i F).rootMultiplicity s
      rw [← quadricTangentConicRestrictionValue i F s,Polynomial.rootMultiplicity_pos nz,Polynomial.IsRoot.def]
  have length (t : Option ℂ) (ht : t∈T) :
      planeAffinePointLength (p t) (a (ρ i)) L=(quadricTangentProjectiveOrder i F t:ℕ∞) := by
    have hp := pivot t ht
    cases t with
    | none =>
      have nonzero : quadricTangentConicReciprocalRestriction i F≠0 := by
        rw [conicReciprocalReflect i hom]; exact Polynomial.reflect_eq_zero_iff.not.mpr nz
      exact quadricTangentConicLocalLength ρ c live E d dn model true i 0 L F hom cap same nonzero hp
    | some s =>
      exact quadricTangentConicLocalLength ρ c live E d dn model false i s L F hom cap same nz hp
  refine ⟨T.image p,?_,?_⟩
  · intro q
    rw [mem_image]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨onConic t (pivot t ht),(evalZero t (pivot t ht)).mpr ((memParameterRoots i F nz t).mp ht)⟩
    · rintro ⟨on,zero⟩
      obtain ⟨t,ht,eq⟩ := parameterAffineCovers ρ c live E d model dn i q on
      have equal : p t=q := eq
      have atRoot : eval (p t) L=0 := by rw [equal]; exact zero
      exact ⟨t,(memParameterRoots i F nz t).mpr ((evalZero t ht).mp atRoot),equal⟩
  · rw [sum_image (fun s hs t ht eq => parameterAffineInj ρ c live E d model i (pivot s hs) (pivot t ht) eq)]
    rw [sum_congr rfl length,←Nat.cast_sum,parameterRootSum i hom nz]

end
end SquareFreeQuintic
