/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricCoordinateEuler
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricCoordinateEuler
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Choosing the polynomial chart away from the coordinate-pair intersections. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

private theorem samePointConeRay (v w : V) (nz : w ≠ 0)
    (same : fibreCentreSurfaceIdeal v = fibreCentreSurfaceIdeal w) :
    ∃ t : ℂ, v = t • w := by
  obtain ⟨j,hj⟩ : ∃ i,w i ≠ 0 := by
    by_contra! all
    exact nz (funext all)
  refine ⟨v j/w j,funext (fun i => ?_)⟩
  let F : B := C (w j)*X i-C (w i)*X j
  have hom : F.IsHomogeneous 1 := by
    apply IsHomogeneous.sub <;> exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  have zero : aeval w F = 0 := by
    simp only [F,map_sub,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply]
    ring
  have mem := (fibreCentreSurfaceEquation w F hom).mpr zero
  rw [← same,fibreCentreSurfaceEquation _ _ hom] at mem
  change v i = (v j/w j)*w i
  have eval : w j*v i-w i*v j = 0 := by
    simpa only [F,map_sub,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply] using mem
  have eq : v i = (v j*w i)/w j := (eq_div_iff hj).mpr (by linear_combination eval)
  rw [eq]
  ring

set_option maxHeartbeats 1000000 in
/-- The support of a proper coordinate-pair section lies in finitely many
point cones of the original left image. -/
theorem quadricCoordinatePairFiniteRays {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (i j : Fin 5) (apart : i ≠ j) :
    ∃ S : Finset V,
      (∀ v ∈ S, v ≠ 0 ∧ fibreCentreOnProjectedSurface D.a v ∧ v i = 0 ∧ v j = 0) ∧
      ∀ v : V, v ≠ 0 → fibreCentreOnProjectedSurface D.a v → v i = 0 → v j = 0 →
        ∃ w ∈ S, ∃ t : ℂ, v = t • w := by
  classical
  obtain ⟨_,T,inc,_,_⟩ := quadricLeftCoordinatePairDegree D full degree i j apart
  let good (v : V) := v ≠ 0 ∧ fibreCentreOnProjectedSurface D.a v ∧ v i = 0 ∧ v j = 0
  let T' := T.filter (fun p => ∃ v, good v ∧ p.asIdeal = fibreCentreSurfaceIdeal v)
  have existsV (p : {q // q ∈ T'}) : ∃ v, good v ∧ p.val.asIdeal = fibreCentreSurfaceIdeal v :=
    (mem_filter.mp p.property).2
  choose w hw using existsV
  let S := T'.attach.image w
  refine ⟨S,?_,?_⟩
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact (hw p).1
  · intro v nv ov vi vj
    let p : PrimeSpectrum B := ⟨fibreCentreSurfaceIdeal v,inferInstance⟩
    have hp : p ∈ T := (inc p).mpr
      ⟨(quadricPointInCoordinateCut D v nv ov i j vi vj).1,(fibreCentrePointConeDegree v nv).1⟩
    let q : {q // q ∈ T'} := ⟨p,mem_filter.mpr ⟨hp,v,⟨nv,ov,vi,vj⟩,rfl⟩⟩
    exact ⟨w q,mem_image_of_mem w (mem_attach T' q),
      samePointConeRay v (w q) (hw q).1.1 (hw q).2⟩

private def segreShift (a b : ℂ) : W ≃ₗ[ℂ] W where
  toFun w := ![w 0,w 1+a*w 0,w 2+b*w 0,w 3+b*w 1+a*w 2+a*b*w 0]
  invFun w := ![w 0,w 1-a*w 0,w 2-b*w 0,w 3-b*w 1-a*w 2+a*b*w 0]
  left_inv w := by funext i; fin_cases i <;> simp; ring
  right_inv w := by funext i; fin_cases i <;> simp; ring
  map_add' x y := by funext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' c w := by funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

private def coneShift (t : ℂ) : W ≃ₗ[ℂ] W where
  toFun w := ![w 0,w 1+t*w 0,w 2,w 3+2*t*w 1+t^2*w 0]
  invFun w := ![w 0,w 1-t*w 0,w 2,w 3-2*t*w 1+t^2*w 0]
  left_inv w := by funext i; fin_cases i <;> simp; ring
  right_inv w := by funext i; fin_cases i <;> simp; ring
  map_add' x y := by funext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' c w := by funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

private def quadricChartShift (h : Fin 2) (t : ℂ) : W ≃ₗ[ℂ] W :=
  if h = 0 then coneShift t else segreShift t (t^2)

private theorem quadricShiftPreserves (h : Fin 2) (t : ℂ) (w : W) :
    quadricChartForm h (quadricChartShift h t w) = quadricChartForm h w := by
  fin_cases h
  · simp [quadricChartShift,quadricChartForm_apply,coneShift]
    ring
  · simp [quadricChartShift,quadricChartForm_apply,segreShift]
    ring

private theorem quadricShiftExceptions (h : Fin 2) (w : W)
    (live : w ≠ 0) (offVertex : h = 0 → w 0 = 0 → w 1 = 0 → w 3 ≠ 0) :
    Set.Finite {t : ℂ | quadricChartShift h t w 3 = 0} := by
  let p : Polynomial ℂ := Polynomial.monomial 0 (w 3) +
    if h = 0 then Polynomial.monomial 1 (2*w 1)+Polynomial.monomial 2 (w 0)
    else Polynomial.monomial 1 (w 2)+Polynomial.monomial 2 (w 1)+Polynomial.monomial 3 (w 0)
  have value (t : ℂ) : p.eval t = quadricChartShift h t w 3 := by
    fin_cases h
    · simp [p,quadricChartShift,coneShift,Polynomial.eval_monomial]
      ring
    · simp [p,quadricChartShift,segreShift,Polynomial.eval_monomial]
      ring
  have nz : p ≠ 0 := by
    intro dead
    have coeff (n : ℕ) : p.coeff n = 0 := by rw [dead,Polynomial.coeff_zero]
    fin_cases h
    · have h0 : w 0 = 0 := by simpa [p,Polynomial.coeff_monomial] using coeff 2
      have h1 : 2*w 1 = 0 := by simpa [p,Polynomial.coeff_monomial] using coeff 1
      have h3 : w 3 = 0 := by simpa [p,Polynomial.coeff_monomial] using coeff 0
      exact offVertex (by decide) h0 ((mul_eq_zero.mp h1).resolve_left (by norm_num)) h3
    · apply live
      funext i
      fin_cases i
      · simpa [p,Polynomial.coeff_monomial] using coeff 3
      · simpa [p,Polynomial.coeff_monomial] using coeff 2
      · simpa [p,Polynomial.coeff_monomial] using coeff 1
      · simpa [p,Polynomial.coeff_monomial] using coeff 0
  simpa only [Polynomial.IsRoot.def,value] using Polynomial.finite_setOfPred_isRoot nz

set_option maxHeartbeats 1600000 in
/-- A single affine polynomial chart contains the support of all ten
coordinate-pair intersections. On the cone only the vertex can be missed
by every chart in this family, and it is on none of the coordinate sections. -/
theorem quadricChartAvoidCoordinatePairs {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (e : Equiv.Perm (Fin 5)) (c : V) (live : c (e 3) ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (F : P) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (Q : QuadraticForm ℂ W) (form : ∀ w, Q w = aeval w F)
    (h : Fin 2) (E : W ≃ₗ[ℂ] W) (model : ∀ w, quadricChartForm h (E w) = Q w) :
    ∃ E' : W ≃ₗ[ℂ] W, (∀ w, quadricChartForm h (E' w) = Q w) ∧
      ∀ i j : Fin 5, i ≠ j → ∀ v : V, v ≠ 0 → fibreCentreOnProjectedSurface D.a v →
        v i = 0 → v j = 0 → E' (v ∘ cubicCommonPlaneCoordinates e) 3 ≠ 0 := by
  classical
  let U := cubicCommonPlaneCoordinates e
  let pairs := {p : Fin 5 × Fin 5 // p.1 ≠ p.2}
  choose S good cover using fun p : pairs => quadricCoordinatePairFiniteRays D full degree p.val.1 p.val.2 p.property
  have recovers {v : V} (on : fibreCentreOnProjectedSurface D.a v) :
      cubicCommonSpaceLift e c (v ∘ U) = v :=
    cubicCommonSpaceLiftReconstruct e c live _ (by
      simpa only [Algebra.algebraMap_self_apply] using quadricLeftRelationAtPoint D c relation on)
  have finite (p : pairs) (v : V) (hv : v ∈ S p) :
      Set.Finite {t : ℂ | quadricChartShift h t (E (v ∘ U)) 3 = 0} := by
    obtain ⟨vn,von,vi,_⟩ := good p v hv
    have nv : E (v ∘ U) ≠ 0 := by
      intro zero
      have zero' : v ∘ U = 0 := E.injective (by rw [map_zero,zero])
      apply vn
      rw [← recovers von,zero']
      have entries : (![0,0,0,0,0] : V) = 0 := by funext k; fin_cases k <;> rfl
      simp [cubicCommonSpaceLift,entries,Function.comp_def]; rfl
    apply quadricShiftExceptions h _ nv
    intro hh h0 h1 h3
    let w := E (v ∘ U)
    have vertex : w = w 2 • (Pi.basisFun ℂ (Fin 4) 2 : W) := by
      funext i
      fin_cases i <;> simp [Pi.basisFun_apply,Pi.smul_apply,smul_eq_mul,show w 0=0 from h0,
        show w 1=0 from h1,show w 3=0 from h3]
    have scale : w 2 ≠ 0 := by
      intro dead
      apply nv
      change w = 0
      rw [vertex,dead,zero_smul]
    have hm (x : W) : quadricChartForm 0 (E x) = Q x := hh ▸ model x
    have nonzero := coneChartVertexCoefficient D full degree e c live relation F hom irr kernel Q form E hm p.val.1
    have vec : v = w 2 • cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) 2)) := by
      rw [← recovers von]
      conv_lhs => rw [show v ∘ U = E.symm w from (E.symm_apply_apply _).symm,vertex,map_smul]
      funext k
      change (quadricLeftLinearCoordinate e c k) (w 2 • E.symm (Pi.basisFun ℂ (Fin 4) 2)) =
        (w 2 • cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) 2))) k
      rw [map_smul]
      rfl
    exact mul_ne_zero scale nonzero ((congrFun vec p.val.1).symm.trans vi)
  let bad (p : pairs) := ⋃ v ∈ (↑(S p) : Set V), {t : ℂ | quadricChartShift h t (E (v ∘ U)) 3 = 0}
  have all : (⋃ p, bad p).Finite :=
    Set.finite_iUnion fun p => (S p).finite_toSet.biUnion (fun v hv => finite p v hv)
  obtain ⟨t,ht⟩ := all.exists_notMem
  let E' := E.trans (quadricChartShift h t)
  refine ⟨E',fun w => (quadricShiftPreserves h t (E w)).trans (model w),?_⟩
  intro i j apart v nv on vi vj
  let p : pairs := ⟨(i,j),apart⟩
  obtain ⟨w,hw,s,eq⟩ := cover p v nv on vi vj
  have sn : s ≠ 0 := fun dead => nv (by rw [eq,dead,zero_smul])
  have nonzero : E' (w ∘ U) 3 ≠ 0 := fun dead =>
    ht (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,dead⟩⟩⟩)
  have comp : v ∘ U = s • (w ∘ U) := by rw [eq]; rfl
  change E' (v ∘ U) 3 ≠ 0
  rw [comp,map_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero sn nonzero

end
end SquareFreeQuintic
