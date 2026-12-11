/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricCoordinateEuler
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricCoordinateEuler
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointCone
import Mathlib.Tactic

/-! The diagonal coordinate-pair cuts on the actual quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "A" => MvPolynomial (Fin 5) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

set_option maxHeartbeats 1000000 in
open Classical in
/-- If the actual coordinate-pair cut is supported at one projective point,
its local Euler number there is two. The cover is by its affine point cone. -/
theorem quadricCoordinatePairSinglePoint (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (i j : Fin 5) (apart : i ≠ j)
    (w : V) (wn : w ≠ 0) (won : fibreCentreOnProjectedSurface D.a w)
    (wi : w i = 0) (wj : w j = 0)
    (cover : ∀ v : V, fibreCentreOnProjectedSurface D.a v → v i = 0 → v j = 0 →
      ∃ t : ℂ, v = t • w) :
    conePairLocalEuler (fibreCentreSurfaceIdeal D.a) (X i) (X j)
      ⟨fibreCentreSurfaceIdeal w,inferInstance⟩ = 2 := by
  let J := fibreCentreSurfaceIdeal D.a
  let N := J ⊔ Ideal.span {X i,X j}
  let p : PrimeSpectrum A := ⟨fibreCentreSurfaceIdeal w,inferInstance⟩
  have hom : ∀ F ∈ N, ∀ n, homogeneousComponent n F ∈ N := by
    simp only [N, Ideal.span_insert, ←sup_assoc]
    exact fibreCentreLinearCutHomogeneous _
      (fibreCentreLinearCutHomogeneous J (fibreCentreSurfaceHomogeneous D.a) (X i)
        (isHomogeneous_X ℂ i)) (X j) (isHomogeneous_X ℂ j)
  have included := (quadricPointInCoordinateCut D w wn won i j wi wj).1
  have atW : w ∈ zeroLocus ℂ N := (fibreCentreConePointIdeal N hom w).mp included
  have all (v : V) (hv : v ∈ zeroLocus ℂ N) : ∃ z ∈ ({w} : Finset V), ∃ t : ℂ, v = t • z := by
    have on := (surfaceConePoints D.a v).mp (zeroLocus_anti_mono le_sup_left hv)
    have zero (k : Fin 5) (hk : X k ∈ ({X i,X j} : Set A)) : v k = 0 :=
      (aeval_X _ _).symm.trans (hv (X k) ((le_sup_right : Ideal.span {X i,X j} ≤ N) (Ideal.subset_span hk)))
    exact ⟨w,mem_singleton_self w,cover v on (zero i (by simp)) (zero j (by simp))⟩
  obtain ⟨_,top⟩ := fibreCentreSectionPointCones N hom {w} (singleton_nonempty w)
    (by simpa using And.intro wn atW) all
  obtain ⟨_,T,inT,_,sum⟩ := quadricLeftCoordinatePairDegree D full degree i j apart
  have eq : T = {p} := by
    ext q
    rw [inT, top]
    simp only [mem_singleton, exists_eq_left]
    exact ⟨fun h => PrimeSpectrum.ext (show q.asIdeal = p.asIdeal from h),
      fun h => congrArg PrimeSpectrum.asIdeal h⟩
  rw [eq,sum_singleton,show affineDegree p.asIdeal = 1 from (fibreCentrePointConeDegree w wn).2,
    mul_one] at sum
  exact_mod_cast sum

/-- Three remaining axes in the spanning hyperplane give a two-dimensional
space with the indicated centre vectors as a basis. -/
private theorem quadricCutVector (ρ : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : ∀ i, c i ≠ 0) (i : Fin 5) (v : V) (relation : ∑ k, c k * v k = 0)
    (a : v (ρ (i+2)) = 0) (b : v (ρ (i+4)) = 0) :
    v = (c (ρ i) * v (ρ i)) • quadricLeftCentre c (ρ i) (ρ (i+1)) +
      (-(c (ρ (i+3)) * v (ρ (i+3)))) • quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) := by
  let e := (Equiv.addLeft i).trans ρ
  have eApply (k : Fin 5) : e k = ρ (i+k) := rfl
  have h₀ : e 0 = ρ i := by simp [eApply]
  rw [← Equiv.sum_comp e (fun k => c k*v k), Fin.sum_univ_five, eApply 2, eApply 4,
    a,b,mul_zero,mul_zero,add_zero,add_zero] at relation
  rw [← h₀, ← eApply 1, ← eApply 3]
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  have distinct {j k : Fin 5} (apart : j ≠ k) : e j ≠ e k := e.injective.ne apart
  have first := leftCentreAt c (distinct (by decide : (0 : Fin 5) ≠ 1))
  have second := leftCentreAt c (distinct (by decide : (1 : Fin 5) ≠ 3))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases (show ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) j with rfl|rfl|rfl|rfl|rfl
  · rw [first.1,leftCentreOff c (distinct (by decide)) (distinct (by decide)),mul_zero,add_zero,
      mul_right_comm,mul_inv_cancel₀ (live _),one_mul]
  · rw [first.2,second.1]
    symm
    calc
      _ = (-(c (e 0)*v (e 0)) - c (e 3)*v (e 3)) * (c (e 1))⁻¹ := by ring
      _ = (c (e 1)*v (e 1)) * (c (e 1))⁻¹ := by congr 1; linear_combination -relation
      _ = v (e 1) := by rw [mul_right_comm,mul_inv_cancel₀ (live _),one_mul]
  · rw [leftCentreOff c (distinct (by decide)) (distinct (by decide)),
      leftCentreOff c (distinct (by decide)) (distinct (by decide)),mul_zero,mul_zero,add_zero]
    exact a
  · rw [leftCentreOff c (distinct (by decide)) (distinct (by decide)),second.2,mul_zero,zero_add,
      neg_mul_neg,mul_right_comm,mul_inv_cancel₀ (live _),one_mul]
  · rw [leftCentreOff c (distinct (by decide)) (distinct (by decide)),
      leftCentreOff c (distinct (by decide)) (distinct (by decide)),mul_zero,mul_zero,add_zero]
    exact b

set_option maxHeartbeats 1000000 in
open Classical in
/-- For the occupied centre supported on `i,i+1`, the diagonal pair has
double contact precisely when its polar derivative vanishes. Otherwise
the second point has a live third coordinate and the two local orders are one. -/
theorem quadricDiagonalCoordinateCentreOrders (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) (ρ e : Equiv.Perm (Fin 5))
    (on : ∀ i j, i ≠ j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔
        j = i+1 ∨ i = j+1))
    (Q : QuadraticForm ℂ W)
    (model : ∀ v : V, (∑ k,c k*v k = 0) →
      (fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates e) = 0))
    (i : Fin 5) :
    let U := cubicCommonPlaneCoordinates e
    let p := quadricLeftCentre c (ρ i) (ρ (i+1))
    let q := quadricLeftCentre c (ρ (i+1)) (ρ (i+3))
    let a := ρ (i+2)
    let b := ρ (i+4)
    let J := fibreCentreSurfaceIdeal D.a
    let B := Q.polarBilin (p ∘ U) (q ∘ U)
    (B = 0 →
      (∀ v : V, fibreCentreOnProjectedSurface D.a v → v a = 0 → v b = 0 → ∃ t : ℂ, v = t • p) ∧
      conePairLocalEuler J (X a) (X b) ⟨fibreCentreSurfaceIdeal p,inferInstance⟩ = 2) ∧
    (B ≠ 0 → ∃ v : V, fibreCentreOnProjectedSurface D.a v ∧ v a = 0 ∧ v b = 0 ∧ v (ρ (i+3)) ≠ 0 ∧
      conePairLocalEuler J (X a) (X b) ⟨fibreCentreSurfaceIdeal p,inferInstance⟩ = 1 ∧
      conePairLocalEuler J (X a) (X b) ⟨fibreCentreSurfaceIdeal v,inferInstance⟩ = 1) := by
  intro U p q a b J B
  have apart (j k : Fin 5) (h : j ≠ k) : ρ (i+j) ≠ ρ (i+k) :=
    ρ.injective.ne (fun eq => h (add_left_cancel eq))
  have first {j : Fin 5} (h : j ≠ 0) : ρ (i+j) ≠ ρ i := by simpa only [add_zero] using apart j 0 h
  have hp : fibreCentreOnProjectedSurface D.a p := (on i (i+1) (by simp)).mpr (Or.inl rfl)
  have hnq : ¬ fibreCentreOnProjectedSurface D.a q := by
    have h : ∀ i : Fin 5, i+1 ≠ i+3 ∧ ¬(i+3=i+1+1 ∨ i+1=i+3+1) := by decide
    exact fun hq => (h i).2 ((on _ _ (h i).1).mp hq)
  have atP : Q (p ∘ U) = 0 := (model p (quadricLeftCentreRelation c live _ _)).mp hp
  have atQ : Q (q ∘ U) ≠ 0 := fun z => hnq ((model q (quadricLeftCentreRelation c live _ _)).mpr z)
  have Bexpand (s t : ℂ) : Q ((s • p + t • q) ∘ U) = s*t*B + t^2*Q (q ∘ U) := by
    change Q (s • (p ∘ U) + t • (q ∘ U)) = _
    rw [QuadraticMap.map_add Q,← QuadraticMap.polarBilin_apply_apply,
      Q.map_smul,Q.map_smul,atP,smul_zero,zero_add]
    change (t*t)*Q (q ∘ U) + Q.polarBilin (s • (p ∘ U)) (t • (q ∘ U)) = _
    rw [Q.polarBilin.map_smul,LinearMap.smul_apply,map_smul]
    change (t*t)*Q (q ∘ U) + s*(t*B) = _
    ring
  have pa : p a = 0 := leftCentreOff c (first (by decide)) (apart 2 1 (by decide))
  have pb : p b = 0 := leftCentreOff c (first (by decide)) (apart 4 1 (by decide))
  have pr : p (ρ (i+3)) = 0 := leftCentreOff c (first (by decide)) (apart 3 1 (by decide))
  have qa : q a = 0 := leftCentreOff c (apart 2 1 (by decide)) (apart 2 3 (by decide))
  have qb : q b = 0 := leftCentreOff c (apart 4 1 (by decide)) (apart 4 3 (by decide))
  have pn : p ≠ 0 := by
    intro zero
    have h := congrFun zero (ρ i)
    change quadricLeftCentre c (ρ i) (ρ (i+1)) (ρ i) = 0 at h
    rw [(leftCentreAt c (first (j := 1) (by decide)).symm).1] at h
    exact inv_ne_zero (live _) h
  have ab : a ≠ b := apart 2 4 (by decide)
  constructor
  · intro tangent
    have cover (v : V) (hv : fibreCentreOnProjectedSurface D.a v) (va : v a = 0) (vb : v b = 0) :
        ∃ s : ℂ, v = s • p := by
      have rel := quadricLeftRelationAtPoint D c relation hv
      let s := c (ρ i)*v (ρ i)
      let t := -(c (ρ (i+3))*v (ρ (i+3)))
      have eq : v = s • p + t • q := quadricCutVector ρ c live i v rel va vb
      have z := (model v rel).mp hv
      rw [eq, Bexpand, tangent, mul_zero, zero_add] at z
      have ht : t = 0 := (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp z).resolve_right atQ)
      exact ⟨s,by simpa only [ht,zero_smul,add_zero] using eq⟩
    exact ⟨cover,quadricCoordinatePairSinglePoint D full degree a b ab p pn hp pa pb cover⟩
  · intro transverse
    let s := -(Q (q ∘ U)) / B
    let v := s • p + q
    have va : v a = 0 := by simp [v,pa,qa]
    have vb : v b = 0 := by simp [v,pb,qb]
    have vr : v (ρ (i+3)) ≠ 0 := by
      rw [show v (ρ (i+3)) = s*p (ρ (i+3)) + q (ρ (i+3)) from rfl,
        pr,mul_zero,zero_add,show q (ρ (i+3)) = -(c (ρ (i+3)))⁻¹ from
          (leftCentreAt c (apart 1 3 (by decide))).2]
      exact neg_ne_zero.mpr (inv_ne_zero (live _))
    have rel : ∑ k,c k*v k = 0 := by
      simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
        mul_left_comm (c _) s,← mul_sum,show ∑ k,c k*p k = 0 from quadricLeftCentreRelation c live _ _,
        show ∑ k,c k*q k = 0 from quadricLeftCentreRelation c live _ _,mul_zero,add_zero]
    have hv : fibreCentreOnProjectedSurface D.a v := by
      apply (model v rel).mpr
      rw [show v = s • p + (1 : ℂ) • q by simp [v], Bexpand,mul_one,one_pow,one_mul,
        show s * B = -(Q (q ∘ U)) from div_mul_cancel₀ _ transverse,neg_add_cancel]
    have distinct : fibreCentreSurfaceIdeal p ≠ fibreCentreSurfaceIdeal v := by
      intro eq
      let j := ρ (i+3)
      have mem : X j ∈ fibreCentreSurfaceIdeal p :=
        (fibreCentreSurfaceEquation p _ (isHomogeneous_X ℂ j)).mpr ((aeval_X _ _).trans pr)
      rw [eq, fibreCentreSurfaceEquation v _ (isHomogeneous_X ℂ j), aeval_X] at mem
      exact vr mem
    exact ⟨v,hv,va,vb,vr,quadricCoordinatePairTwoPoints D full degree a b ab p v pn
      (fun zero => vr (congrFun zero _)) distinct hp hv pa pb va vb⟩

end
end SquareFreeQuintic
