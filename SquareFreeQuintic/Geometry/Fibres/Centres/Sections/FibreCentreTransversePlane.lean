/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentrePlaneCycle
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreComponent
import all SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowerSum
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentrePlaneCycle
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
import Mathlib.Tactic

/-! Transverse intersection with the actual plane component spanned
by the centre and the fixed coordinate line in the maximal case. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- Equation for the normal coordinate eliminated by the second cut. -/
def fibreCentreLinearNormal (d : Fin 2 → ℂ) : A₂ := ∑ j, C (d j)*X j

/-- Dehomogenize at the original pivot, then impose both slicing
equations in the same coordinates as the finite section algebra. -/
def fibreCentreProjectiveSection (i : Fin 5) (k : Fin 4) (h : Fin 3) (B : A₃) (d : Fin 2 → ℂ) :
    A₅ →ₐ[ℂ] A₂ :=
  (fibreCentrePlaneChart k h B (fibreCentreLinearNormal d)).comp (aeval (i.insertNth 1 X))

private abbrev normalIndex (i : Fin 5) (k : Fin 4) (a : Fin 3) := i.succAbove (k.succAbove a)

private theorem section_axis (i : Fin 5) (k : Fin 4) (h : Fin 3) (B : A₃) (d : Fin 2 → ℂ) :
    let Φ := fibreCentreProjectiveSection i k h B d
    Φ (X i)=1 ∧ Φ (X (i.succAbove k))=fibreCentrePivotSection h (fibreCentreLinearNormal d) B ∧
      ∀ a : Fin 3, Φ (X (normalIndex i k a))=fibreCentrePivotSection h (fibreCentreLinearNormal d) (X a) := by
  simp [fibreCentreProjectiveSection,fibreCentrePlaneChart,section_free,section_normal,normalIndex]

private theorem planeNormal (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (a : Fin 3) :
    fibreCentrePlaneParam o i (i.succAbove k) (X (normalIndex i k a)) =
      C (o (normalIndex i k a))*X 0 := by
  simp [fibreCentrePlaneParam,normalIndex,Fin.succAbove_ne]

/-- If the second cutting hyperplane does not contain the centre,
the scheme-theoretic restriction of the component plane is the single
reduced origin of the two free coordinates. -/
theorem fibreCentreTransversePlaneIdeal (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (B : A₃) (d : Fin 2 → ℂ)
    (transverse : o (i.succAbove (k.succAbove h)) ≠ ∑ j, d j*o (i.succAbove (k.succAbove (h.succAbove j)))) :
    (RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom).map
      (fibreCentreProjectiveSection i k h B d).toRingHom = fibreCentreOrigin 2 ℂ := by
  classical
  let n := normalIndex i k
  let a := i.succAbove k
  let φ := fibreCentreProjectiveSection i k h B d
  let π := fibreCentrePlaneParam o i a
  let D := fibreCentreLinearNormal d
  let c := eval (0 : Fin 2 → ℂ) (fibreCentrePivotSection h D B)
  have axis := section_axis i k h B d
  have pivot : φ (X i) = 1 := axis.1
  have line : φ (X a) = fibreCentrePivotSection h D B := axis.2.1
  have n_h : φ (X (n h)) = D := (axis.2.2 h).trans (section_free ..)
  have n_j (j : Fin 2) : φ (X (n (h.succAbove j))) = X j := (axis.2.2 _).trans (section_normal ..)
  let u : Fin 3 → ℂ := ![0,1,c]
  have atPoint : (aeval (R := ℂ) (0 : Fin 2 → ℂ)).comp φ = (aeval u).comp π := by
    apply algHom_ext
    intro s
    cases s using Fin.succAboveCases i with
    | x =>
      simp [AlgHom.comp_apply,pivot,π,a,fibreCentrePlaneParam,u,Ne.symm (i.succAbove_ne k)]
    | p b =>
      cases b using Fin.succAboveCases k with
      | x =>
        change aeval (0 : Fin 2 → ℂ) (φ (X a))=aeval u (π (X a))
        rw [line]; simp [π,a,fibreCentrePlaneParam,u,c,Fin.succAbove_ne,aeval_def]
      | p v =>
        change aeval (0 : Fin 2 → ℂ) (φ (X (n v)))=aeval u (π (X (n v)))
        rw [show π (X (n v))=_ from planeNormal o i k v]
        cases v using Fin.succAboveCases h with
        | x => rw [n_h]; simp [D,fibreCentreLinearNormal,u]
        | p j => rw [n_j]; simp [u]
  let J := (RingHom.ker π.toRingHom).map φ.toRingHom
  change J = _
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro f mem
    have eqn := DFunLike.congr_fun atPoint f
    change aeval (0 : Fin 2 → ℂ) (φ f) = aeval u (π f) at eqn
    rw [show π f=0 from mem,map_zero] at eqn
    change φ f ∈ fibreCentreOrigin 2 ℂ
    change φ f ∈ (fibreCentreOriginPoint 2 ℂ).asIdeal
    rw [origin_vanishing]
    exact (mem_vanishingIdeal_singleton_iff _ _).mpr eqn
  · let Δ := o (n h) - ∑ j, d j * o (n (h.succAbove j))
    have nz : Δ≠0 := sub_ne_zero.mpr transverse
    let T : A₅ := X (n h) - ∑ j,C (d j)*X (n (h.succAbove j))
    have pion (v) : π (X (n v))=C (o (n v))*X 0 := planeNormal o i k v
    have piT : π T=C Δ*X 0 := by
      simp only [T,Δ,map_sub,map_sum,map_mul,pion,show ∀ c : ℂ, π (C c)=C c from π.commutes]
      simp only [sub_mul,Finset.sum_mul,mul_assoc]
    have cut : φ T=0 := by
      simp [T,n_h,n_j,show ∀ c : ℂ,φ (C c)=C c from φ.commutes,D,fibreCentreLinearNormal]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let b := n (h.succAbove j)
    let F : A₅ := C Δ*X b - C (o b)*T
    have van : F ∈ RingHom.ker π.toRingHom := by
      change π F=0
      simp only [F,map_sub,map_mul,pion,piT,show ∀ c : ℂ, π (C c)=C c from π.commutes,b]
      ring
    have hit := Ideal.mem_map_of_mem φ.toRingHom van
    have image : φ F=C Δ*X j := by
      simp [F,b,cut,n_j,show ∀ c : ℂ,φ (C c)=C c from φ.commutes]
    change φ F∈J at hit
    rw [image] at hit
    have scaled := J.mul_mem_left (C Δ⁻¹) hit
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ nz,map_one,one_mul] at scaled

/-- A transverse slice through the component plane contributes exactly
one at the distinguished point of its plane chart. -/
theorem fibreCentreTransversePlaneLength (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (B : A₃) (d : Fin 2 → ℂ)
    (transverse : o (i.succAbove (k.succAbove h)) ≠ ∑ j, d j*o (i.succAbove (k.succAbove (h.succAbove j)))) :
    planePointIdealLength 0 ((RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom).map
      (fibreCentreProjectiveSection i k h B d).toRingHom)=1 := by
  rw [fibreCentreTransversePlaneIdeal o i k h B d transverse,←pointLengthAtOrigin]
  let p := fibreCentreOriginPoint 2 ℂ
  let S := Localization.AtPrime p.asIdeal
  have eqn := IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S
  change Module.length S (S ⧸ p.asIdeal.map (algebraMap A₂ S))=1
  rw [eqn]
  exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal S).out)

/-- The coefficient at the slicing point is the sum of the weights of
the component planes equal to the marked plane, including zero when it
is absent. The other components only need to miss the chosen point. -/
theorem fibreCentreLimitPlaneWeight {ι : Type} [Fintype ι] (planes : Finset ι) (weight : ι → ℕ)
    (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3) (B : A₃) (d : Fin 2 → ℂ)
    (transverse : o (i.succAbove (k.succAbove h)) ≠ ∑ v, d v*o (i.succAbove (k.succAbove (h.succAbove v))))
    (ideals : ι → Ideal A₅) (component : ∀ a∈planes, ideals a=RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom)
    (away : ∀ a, a∉planes → ¬ (ideals a).map (fibreCentreProjectiveSection i k h B d).toRingHom ≤ vanishingIdeal ℂ {(0 : Fin 2 → ℂ)})
    (w : ι → (Fin 2 → ℂ) →₀ ℕ) (lengths : ∀ a, (w a 0:ℕ∞) =
      planePointIdealLength 0 ((ideals a).map (fibreCentreProjectiveSection i k h B d).toRingHom)) :
    (∑ a, weight a • w a) (0 : Fin 2 → ℂ) = ∑ a∈planes,weight a := by
  classical
  have zero (a) (absent : a∉planes) : w a 0=0 := by
    exact_mod_cast (lengths a).trans (offSupport _ (away a absent))
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [←sum_subset (subset_univ planes) (fun a _ absent => by rw [zero a absent,mul_zero])]
  apply sum_congr rfl
  intro a ha
  have one := (lengths a).trans (component a ha ▸ fibreCentreTransversePlaneLength o i k h B d transverse)
  rw [show w a 0=1 by exact_mod_cast one,mul_one]

end
end SquareFreeQuintic
