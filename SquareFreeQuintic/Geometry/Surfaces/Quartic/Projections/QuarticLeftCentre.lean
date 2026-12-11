/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticRightCentre
public import SquareFreeQuintic.Geometry.Fibres.ProjectiveGraphFibre
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
import Mathlib.Tactic

/-! Support restrictions on the actual left image. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem rightPointOfChart (D : Branch K) {z w : Fin 5 → ℂ} {p q : Fin 5}
    (lift : ∀ P : BiPoly 5,
      aeval (Sum.elim (fun i => D.a i / D.a p) (fun i => D.b i / D.b q)) P = 0 →
      aeval (Sum.elim z w) P = 0) : fibreCentreOnProjectedSurface D.b w := by
  intro P n hom vanish
  have normalized : (fun i => D.b i / D.b q) = (D.b q)⁻¹ • D.b := by
    funext i
    exact div_eq_inv_mul _ _
  have zero : aeval (fun i => D.b i / D.b q) P = 0 := by
    rw [normalized,hom.aeval_smul_of_algebra,vanish,smul_zero]
  have eq := lift (rename Sum.inr P) (by rw [aeval_rename]; exact zero)
  rwa [aeval_rename] at eq

private theorem zeroProductsOfChart (D : Branch K) {z w : Fin 5 → ℂ} {p q : Fin 5}
    (lift : ∀ P : BiPoly 5,
      aeval (Sum.elim (fun i => D.a i / D.a p) (fun i => D.b i / D.b q)) P = 0 →
      aeval (Sum.elim z w) P = 0)
    {i j : Fin 5} (ne : i ≠ j) (zi : z i = 0) (zj : z j = 0) :
    ∀ k, z k ^ 2 * w k = 0 := by
  intro k
  let U (r : Fin 5) := productCoordinate r
  let R := C (D.θ j - D.θ k) * U i + C (D.θ k - D.θ i) * U j + C (D.θ i - D.θ j) * U k
  let t := D.n - algebraMap ℂ K (D.θ 0)
  let s := (D.a p)^2 * D.b q
  have tn : t ≠ 0 := by
    intro h
    have a := D.incidence 1
    have b := sub_eq_zero.mp h
    rw [show D.n - algebraMap ℂ K (D.θ 0) = 0 from h,zero_mul,zero_mul,b] at a
    exact D.distinct.ne (by decide : (0:Fin 5) ≠ 1) ((algebraMap ℂ K).injective (sub_eq_zero.mp a.symm))
  have value (r : Fin 5) : (D.a r/D.a p)^2 * (D.b r/D.b q) =
      (D.n-algebraMap ℂ K (D.θ r))/(t*s) := by
    rw [←D.incidence r]
    dsimp only [t,s]
    field_simp [(D.unitCoords p).1,(D.unitCoords q).2,show D.n - algebraMap ℂ K (D.θ 0) ≠ 0 from tn]
  have relation : aeval (Sum.elim (fun r => D.a r / D.a p) (fun r => D.b r / D.b q)) R = 0 := by
    simp only [R,U,productCoordinate,map_add,map_mul,map_pow,aeval_C,aeval_X,
      Sum.elim_inl,Sum.elim_inr,value,map_sub]
    simp only [div_eq_mul_inv]
    ring
  have specialized := lift R relation
  simp only [R,U,productCoordinate,map_add,map_mul,map_pow,aeval_C,aeval_X,
    Sum.elim_inl,Sum.elim_inr,Algebra.algebraMap_self_apply,zi,zj,zero_pow (by decide : 2 ≠ 0),
    zero_mul,mul_zero,add_zero,zero_add] at specialized
  exact (mul_eq_zero.mp specialized).resolve_left (sub_ne_zero.mpr (D.distinct.ne ne))

private theorem quarticRightThreeCoordinatesZero (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (rightFour : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (w : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface D.b w)
    {i j q : Fin 5} (ij : i ≠ j) (iq : i ≠ q) (jq : j ≠ q)
    (wi : w i = 0) (wj : w j = 0) (wq : w q = 0) : w = 0 := by
  classical
  let T : Finset (Fin 5) := {i,j,q}
  obtain ⟨I,inT⟩ := enumerateAxes (n := 3) T (by simp [T,ij,iq,jq])
  apply quarticRightCentreEmpty D full mixed rightFour rows w point I
  intro k
  have hm : I k ∈ T := (inT _).mp ⟨k,rfl⟩
  simp only [T,mem_insert,mem_singleton] at hm
  exact hm.elim (fun e => e.symm ▸ wi) (fun h => h.elim (fun e => e.symm ▸ wj) (fun e => e.symm ▸ wq))

/-- If every right triple has empty centre, any left image point having
two specified zero coordinates has a third zero coordinate. -/
theorem surfaceLeftPairZerosOfRightCentres (D : Branch K)
    (rightEmpty : ∀ (I : Fin 3 ↪ Fin 5) (w : Fin 5 → ℂ),
      fibreCentreOnProjectedSurface D.b w → (∀ i,w (I i)=0) → w=0)
    (z : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface D.a z)
    {i j : Fin 5} (ne : i ≠ j) (zi : z i = 0) (zj : z j = 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ z k = 0 := by
  classical
  let S := ((univ : Finset (Fin 5)).erase i).erase j
  have hj : j ∈ (univ : Finset (Fin 5)).erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have card : S.card = 3 := by
    simp only [S,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  obtain ⟨I,range⟩ := enumerateAxes S card
  have indices (r : Fin 3) : I r ≠ i ∧ I r ≠ j := by
    have h := (range (I r)).mp ⟨r,rfl⟩
    exact ⟨(mem_erase.mp (mem_erase.mp h).2).1,(mem_erase.mp h).1⟩
  by_contra! none
  have live (r : Fin 3) : z (I r) ≠ 0 := none (I r) (indices r).1 (indices r).2
  let p := I 0
  let z' (k : Fin 5) := z k/z p
  obtain ⟨q,w,hq,lift⟩ := projectiveGraphFibre D.a D.b (fun k => (D.unitCoords k).2) z p
    (D.unitCoords p).1 (live 0) point
  have zeros := zeroProductsOfChart D lift ne (show z' i = 0 by simp [z',zi])
    (show z' j = 0 by simp [z',zj])
  have wz (r : Fin 3) : w (I r) = 0 :=
    (mul_eq_zero.mp (zeros (I r))).resolve_left (pow_ne_zero _ (div_ne_zero (live r) (live 0)))
  have dead := rightEmpty I w (rightPointOfChart D lift) wz
  exact one_ne_zero (hq.symm.trans (congrFun dead q))

/-- In the quartic double orbit, any left point with two zero
coordinates has a third zero coordinate. -/
theorem quarticLeftPairZeros (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (rightFour : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (z : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface D.a z)
    {i j : Fin 5} (ne : i ≠ j) (zi : z i = 0) (zj : z j = 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ z k = 0 :=
  surfaceLeftPairZerosOfRightCentres D
    (fun I w on zero => quarticRightCentreEmpty D full mixed rightFour rows w on I zero) z point ne zi zj

/-- For the cubic common-line case, an actual left point with
exactly two zero coordinates forces `J² ≥ 5` when every row has
`k_I*l_I = 2`. The argument also covers projection degree two. -/
theorem surfaceRightDegreeOfLeftPair (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K * l = 2)
    (z : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface D.a z)
    {i j : Fin 5} (ne : i ≠ j) (zi : z i = 0) (zj : z j = 0)
    (live : ∀ k, k ≠ i → k ≠ j → z k ≠ 0) :
    5 ≤ d 2 := by
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨l,s,P,hP,rank⟩ := rows I
  have lower := (surfaceProjectionIntersectionBounds D I full mixed hP).2.1
  rw [rank] at lower
  by_contra! small
  have four : d 2 = 4 := by omega
  have noCentre (J : Fin 3 ↪ Fin 5) (w : Fin 5 → ℂ)
      (on : fibreCentreOnProjectedSurface D.b w) (zero : ∀ a,w (J a)=0) : w=0 := by
    obtain ⟨l,s,Q,hQ,u⟩ := rows J
    exact surfaceRightCentreEmptyOfEqualEndpoint D full mixed J hQ (by rw [u,four]) w on zero
  obtain ⟨k,ki,kj,hk⟩ := surfaceLeftPairZerosOfRightCentres D noCentre z point ne zi zj
  exact live k ki kj hk

/-- At a left point of support two, a right denominator outside the left
support stays live in every lift. For a normal left local subring of the
common function field the entire right chart descends to that ring. -/
theorem quarticLeftCentreLocalCofactors (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (rightFour : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (R : LocalSubring K) [IsIntegrallyClosedIn R.toSubring K]
    [Algebra ℂ R.toSubring] [IsScalarTower ℂ R.toSubring K]
    (x : Fin 5 → R.toSubring) (z : Fin 5 → ℂ) {i j s t p : Fin 5}
    (coords : ∀ k, (x k : K) = D.a k / D.a i)
    (point : ∀ k, x k - algebraMap ℂ R.toSubring (z k) ∈ IsLocalRing.maximalIdeal R.toSubring)
    (ij : i ≠ j) (st : s ≠ t) (ip : i ≠ p) (jp : j ≠ p)
    (zi : z i ≠ 0) (zj : z j ≠ 0) (zs : z s = 0) (zt : z t = 0) :
    ∀ k, D.b k / D.b p ∈ R.toSubring := by
  apply projectiveGraphLocalCoordinates R x z point D.b (fun k => (D.unitCoords k).2) p
  intro q w wq lift bad
  simp_rw [coords] at lift
  have zeros := zeroProductsOfChart D lift st zs zt
  have wi := (mul_eq_zero.mp (zeros i)).resolve_left (pow_ne_zero _ zi)
  have wj := (mul_eq_zero.mp (zeros j)).resolve_left (pow_ne_zero _ zj)
  have dead := quarticRightThreeCoordinatesZero D full mixed rightFour rows w
    (rightPointOfChart D lift) ij ip jp wi wj bad
  exact one_ne_zero (wq.symm.trans (congrFun dead q))

/-- In the double orbit, each retained left triple is birational on the
actual surface. Consequently the degree of the complete left image is
its left mixed endpoint. -/
theorem doubleOrbitLeftProjection (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) :
    (∀ I : Fin 3 ↪ Fin 5,
      IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => D.a (I j.succ)/D.a (I 0)))=⊤) ∧
      projectedDegree D.a 2 (d 0) := by
  have field (I : Fin 3 ↪ Fin 5) :
      IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => D.a (I j.succ)/D.a (I 0)))=⊤ ∧
        blockField D.a = ⊤ := by
    obtain ⟨P,hP⟩ := rows I
    apply cubicSpanTripleField D full I hP.1
    rw [mul_one]
    exact IntermediateField.finrank_eq_one_iff_eq_top.mpr hP.2
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  exact ⟨fun J => (field J).1,cubicSpanBirationalDegree D full mixed (field I).2⟩

end
end SquareFreeQuintic
