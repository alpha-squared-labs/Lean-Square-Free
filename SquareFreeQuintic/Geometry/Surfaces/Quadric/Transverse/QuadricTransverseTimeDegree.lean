/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseChartPoints
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTriplePencilOrder
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricLocalJetColumns
import Mathlib.Tactic

/-! The three triple points and two residual points on a transverse coordinate section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "P" => Fin 2 → ℂ
local notation "B" => MvPolynomial (Fin 4) ℂ
local notation "Points" => Fin 5 ⊕ Fin 5

private def sectionPoints (k : Fin 5) : Fin 5 → Points :=
  ![.inl (k+1),.inl (k+2),.inl (k+3),.inr (k+1),.inr (k+3)]

private def sectionPointOrder : Points → ℕ
  | .inl _ => 3
  | .inr _ => 2

set_option maxHeartbeats 1200000 in
/-- At the actual occupied centres the two generators have order at least
three, and at the residual points they have order at least two. -/
theorem quadricTransversePencilOrders {h : Fin 2} {e ρ : Equiv.Perm (Fin 5)} {c : V} {E : W ≃ₗ[ℂ] W}
    (θ : V) (distinct : Function.Injective θ) (x : Points → P) (inj : Function.Injective x)
    (N L : A)
    (root : ∀ j, (quadricChartCoordinate h e c E j)^2 ∣ N-C (θ j)*L)
    (cop : ∀ i j, i≠j → IsRelPrime (quadricChartCoordinate h e c E i) (quadricChartCoordinate h e c E j))
    (zero : ∀ p j, eval (x p) (quadricChartCoordinate h e c E (ρ j))=0 ↔ quadricTransverseCoordinateZero p j) :
    (∀ i : Fin 5, (3:ℕ∞) ≤ N.orderAt (x (.inl i)) ∧ (3:ℕ∞) ≤ L.orderAt (x (.inl i))) ∧
    (∀ i : Fin 5, (2:ℕ∞) ≤ N.orderAt (x (.inr i)) ∧ (2:ℕ∞) ≤ L.orderAt (x (.inr i))) := by
  constructor
  · intro i
    let f : Fin 3 ↪ Fin 5 := (Fin.castLEEmb (by decide : (3:ℕ)≤5)).trans ((Equiv.addLeft (i+2)).toEmbedding)
    let j (k : Fin 3) := ρ (f k)
    have hit (k : Fin 3) : quadricTransverseCoordinateZero (.inl i) (f k) := by
      have arithmetic : ∀ (i : Fin 5) (k : Fin 3),
          quadricTransverseCoordinateZero (.inl i) ((i+2)+Fin.castLE (by decide) k) := by decide
      exact arithmetic i k
    exact quadricPencilTripleOrderThree (θ ∘ j) (distinct.comp (ρ.injective.comp f.injective))
      (quadricChartCoordinate h e c E ∘ j) N L (fun k => root (j k)) (x (.inl i))
      (fun k => (zero _ _).mpr (hit k)) (fun k l ne =>
        quadricTransverseChartPairDet x inj cop zero (.inl i) (f k) (f l) (f.injective.ne ne) (hit k) (hit l))
  · intro i
    have sep : ∀ i : Fin 5, i+2≠i+4 := by decide
    exact quadricPencilPairOrderTwo N L _ _ _ _ (distinct.ne (ρ.injective.ne (sep i)))
      (root (ρ (i+2))) (root (ρ (i+4))) (x (.inr i))
      ((zero _ _).mpr (Or.inl rfl)) ((zero _ _).mpr (Or.inr rfl))

set_option maxHeartbeats 1850000 in
/-- For a transverse chart the five local contributions can be imposed
simultaneously on the same original paired time section. -/
theorem quadricAffineTransverseTimeDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (h : Fin 2) (e ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K) (N L : A)
    (prim : IsRelPrime N L) (ratio : aeval p N=D.n*aeval p L)
    (x : Points → P) (inj : Function.Injective x) :
    let a := quadricChartCoordinate h e c E
    (∀ j, aeval p (a j)=s*D.a j) →
    (∀ j, (a j)^2 ∣ N-C (D.θ j)*L) →
    (∀ i j, i≠j → IsRelPrime (a i) (a j)) →
    (∀ t j, eval (x t) (a (ρ j))=0 ↔ quadricTransverseCoordinateZero t j) →
    (h=0 → ∀ t j, eval (x t) (pderiv 1 (a j))≠0) →
    13 ≤ 2*d 0+1*d 1 ∧
      (2*d 0+1*d 1 < 14 → ∀ i : Fin 5, ¬((4:ℕ∞) ≤ N.orderAt (x (.inl i)) ∧
        (4:ℕ∞) ≤ L.orderAt (x (.inl i)))) := by
  intro a actual root cop zero cone
  have one : (1:A) ∈ Submodule.span ℂ (Set.range a) := quadricChartCoordinateSpan h e c E 3
  have axes (k : Fin 2) : (X k : A) ∈ Submodule.span ℂ (Set.range a) := by
    fin_cases k
    · exact quadricChartCoordinateSpan h e c E 1
    · exact quadricChartCoordinateSpan h e c E 2
  obtain ⟨z,hz⟩ := (Set.finite_range D.θ).exists_notMem
  have nz (j : Fin 5) : z≠D.θ j := fun eq => hz ⟨j,eq.symm⟩
  let G := N-C z*L
  have individual (t : Points) (j : Fin 5) (hz : quadricTransverseCoordinateZero t j) :
      ∃ k : Fin 2, eval (x t) (pderiv k (a (ρ j)))≠0 := by
    have other : ∀ (p : Points) j, quadricTransverseCoordinateZero p j →
        ∃ k, j≠k ∧ quadricTransverseCoordinateZero p k := by decide
    obtain ⟨k,ne,hk⟩ := other t j hz
    have det := quadricTransverseChartPairDet x inj cop zero t j k ne hz hk
    by_contra! all
    exact det (by rw [all 0,all 1,zero_mul,zero_mul,sub_self])
  have calculate (j : Fin 5) (n : Fin 5 → ℕ)
      (orders : ∀ k, (n k:ℕ∞) ≤ N.orderAt (x (sectionPoints j k)) ∧
        (n k:ℕ∞) ≤ L.orderAt (x (sectionPoints j k))) : (∑ k,n k) ≤ 2*d 0+1*d 1 := by
    let f := sectionPoints j
    have unique : Function.Injective f := (by decide : ∀ j, Function.Injective (sectionPoints j)) j
    have hit : ∀ k : Fin 5, quadricTransverseCoordinateZero (f k) j :=
      (by decide : ∀ j k : Fin 5, quadricTransverseCoordinateZero (sectionPoints j k) j) j
    have each (k : Fin 5) : ∃ ψ : A →ₐ[ℂ] quadricJetRing (n k), Function.Surjective ψ ∧
        ψ (a (ρ j))=0 ∧ ψ G=0 ∧
        (vanishingIdeal ℂ ({x (f k)}:Set P))^(n k) ≤ RingHom.ker ψ.toRingHom := by
      obtain ⟨ψ,surj,van,ideal,powers⟩ :=
        quadricChartPointJets h e c E (ρ j) (x (f k)) (n k)
          ((zero _ _).mpr (hit k)) (individual (f k) j (hit k)) (fun hh => cone hh (f k) (ρ j))
      have ng : ψ N=0 := powers N (orders k).1
      have lg : ψ L=0 := powers L (orders k).2
      refine ⟨ψ,surj,van,?_,ideal⟩
      change ψ (N-C z*L)=0
      rw [map_sub,map_mul,ng,lg,mul_zero,sub_zero]
    obtain ⟨v,independent⟩ := quadricCoordinateMemberJetColumns (x ∘ f) (inj.comp unique) n (a (ρ j)) G each
    exact quadricAffineTimeMemberColumnsDegree D full mixed p ind s a actual N L prim ratio root
      one axes z nz (ρ j) (∑ k,n k) v independent
  obtain ⟨baseCentre,baseResidual⟩ := quadricTransversePencilOrders D.θ D.distinct x inj N L root cop zero
  have base (t : Points) : (sectionPointOrder t:ℕ∞) ≤ N.orderAt (x t) ∧
      (sectionPointOrder t:ℕ∞) ≤ L.orderAt (x t) := by
    cases t with
    | inl k => exact baseCentre k
    | inr k => exact baseResidual k
  refine ⟨?_,fun small i h₄ => ?_⟩
  · have lower := calculate 0 (sectionPointOrder ∘ sectionPoints 0) (fun k => base (sectionPoints 0 k))
    exact (show 13 ≤ ∑ k, sectionPointOrder (sectionPoints 0 k) by decide).trans lower
  · let n (k : Fin 5) := if sectionPoints (i-1) k = .inl i then 4 else sectionPointOrder (sectionPoints (i-1) k)
    have orders (k : Fin 5) : (n k:ℕ∞) ≤ N.orderAt (x (sectionPoints (i-1) k)) ∧
        (n k:ℕ∞) ≤ L.orderAt (x (sectionPoints (i-1) k)) := by
      by_cases eq : sectionPoints (i-1) k = .inl i
      · simpa only [n,ite_eq_left eq,eq,Nat.cast_ofNat] using h₄
      · simpa only [n,ite_eq_right eq] using base (sectionPoints (i-1) k)
    have numbers : ∀ i : Fin 5, 14 ≤ ∑ k,
        (if sectionPoints (i-1) k = .inl i then 4 else sectionPointOrder (sectionPoints (i-1) k)) := by decide
    exact (not_le_of_gt small) ((numbers i).trans (calculate (i-1) n orders))

set_option maxHeartbeats 1800000 in
/-- A single affine chart carries the transverse points, the primitive
time pencil, and the original left coordinates. -/
theorem quadricZeroFixedTransverseChart {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a=⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (z : ℂ) (zero : ∀ j, branchTimeCoordinateLeft D z j=0)
    (e ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i, c i≠0) (relation : ∑ i,c i • D.a i=0)
    (F : B) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F∣G)
    (Q : QuadraticForm ℂ W) (form : ∀ w, Q w=aeval w F)
    (adjacent : ∀ i j, i≠j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔ j=i+1 ∨ i=j+1))
    (cross : ∀ i : Fin 5, Q.polarBilin
      (quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ cubicCommonPlaneCoordinates e)
      (quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) ∘ cubicCommonPlaneCoordinates e)≠0) :
    ∃ (h : Fin 2) (E : W ≃ₗ[ℂ] W) (x : Points → P)
      (p : Fin 2 → K) (s : K) (N L : A),
      let a := quadricChartCoordinate h e c E
      Function.Injective x ∧ AlgebraicIndependent ℂ p ∧ L ≠ 0 ∧
      IsRelPrime N L ∧ aeval p N=D.n*aeval p L ∧
      (∀ j, aeval p (a j)=s*D.a j) ∧ (∀ j, (a j)^2 ∣ N-C (D.θ j)*L) ∧
      (∀ i j, i≠j → IsRelPrime (a i) (a j)) ∧
      (∀ t j, eval (x t) (a (ρ j))=0 ↔ quadricTransverseCoordinateZero t j) ∧
      (h=0 → ∀ t j, eval (x t) (pderiv 1 (a j))≠0) := by
  obtain ⟨h,E,chart⟩ := quadricIntegralChartForm F irr Q form
  obtain ⟨E',chart',inside⟩ := quadricChartAvoidCoordinatePairs D full degree e c (live _) relation
    F hom irr kernel Q form h E chart
  have model (v : V) (rel : ∑ k,c k*v k=0) :
      fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates e)=0 := by
    rw [form]
    exact surfaceThreeSpaceChartEquation D e c (live _) relation F hom kernel v (by simpa using rel)
  obtain ⟨x,inj,incidence⟩ := quadricTransverseChartPoints D full degree h e ρ c live relation E' Q
    chart' model adjacent cross inside
  obtain ⟨p,s,N,L,ind,_,_,lLive,prim,ratio,value,_,cop,root⟩ :=
    quadricZeroFixedPencilOnChart D full degree bir mixed z zero h e c live relation F hom irr kernel Q form E' chart'
  have cone (hh : h=0) (t : Points) (j : Fin 5) :
      eval (x t) (pderiv 1 (quadricChartCoordinate h e c E' j))≠0 := by
    subst h
    exact quadricConeCoordinatePartial D full degree e c (live _) relation F hom irr kernel Q form E' chart' j (x t)
  exact ⟨h,E',x,p,s,N,L,inj,ind,lLive,prim,ratio,value,root,cop,incidence,cone⟩

end
end SquareFreeQuintic
