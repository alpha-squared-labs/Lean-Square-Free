/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentParameters
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricSectionPowers
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentParameters
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricSingleFixedModel
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricAffineCofactorPencil
import Mathlib.Tactic

/-! Equality of the two degrees of the primitive time pencil on the tangent quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

private def rulingPolynomialExchange (σ : ℂ ≃ₐ[ℚ] ℂ) : A ≃+* A :=
  (mapEquiv (Fin 2) σ.toRingEquiv).trans (renameEquiv ℂ rulingSwap).toRingEquiv

private theorem degreeOfMutualDivisibility (F G : A) (fg : F∣G) (gf : G∣F) (i : Fin 2) :
    F.degreeOf i=G.degreeOf i := by
  by_cases zero : F=0
  · have zero' : G=0 := zero_dvd_iff.mp (zero ▸ fg)
    simp [zero,zero']
  · have zero' : G≠0 := fun h => zero (zero_dvd_iff.mp (h ▸ gf))
    have bound {P Q : A} (p : P≠0) (q : Q≠0) (div : P∣Q) : P.degreeOf i≤Q.degreeOf i := by
      obtain ⟨R,eq⟩ := div
      have r : R≠0 := fun h => q (by rw [eq,h,mul_zero])
      rw [eq,degreeOf_mul_eq p r]
      exact Nat.le_add_right ..
    exact le_antisymm (bound zero zero' fg) (bound zero' zero gf)

set_option maxHeartbeats 1300000 in
/-- If descent swaps the two affine parameters and fixes the time function,
each term of its primitive polynomial fraction has the same degree in both axes. -/
theorem quadricPrimitiveTimeAxisDegrees {K : Type} [Field K] [Algebra ℂ K]
    (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (k : K) (timeFixed : τ k=k)
    (coefficient : ∀ w, τ (algebraMap ℂ K w)=algebraMap ℂ K (σ w))
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (first : τ (p 0)=p 1) (second : τ (p 1)=p 0)
    (N L : A) (prim : IsRelPrime N L) (ratio : aeval p N=k*aeval p L) :
    N.degreeOf 0=N.degreeOf 1 ∧ L.degreeOf 0=L.degreeOf 1 := by
  let φ := rulingPolynomialExchange σ
  have exchange (G : A) : φ G=rename rulingSwap (G.map σ.toRingHom) := rfl
  have swaps (j : Fin 2) : τ (p j)=p (rulingSwap j) := by fin_cases j <;> assumption
  have equiv (G : A) : aeval p (φ G)=τ (aeval p G) := by
    rw [exchange,aeval_rename,← show (fun j => τ (p j)) = p ∘ rulingSwap from funext swaps]
    exact (map_aeval_eq_aeval_map σ.toRingHom τ.toRingHom (RingHom.ext fun j => (coefficient j).symm) G p).symm
  have cross : φ N*L=φ L*N := by
    apply ind
    have time : aeval p (φ N)=k*aeval p (φ L) := by rw [equiv,ratio,map_mul,timeFixed,← equiv]
    rw [map_mul,map_mul,time,ratio]
    ring
  have φprim : IsRelPrime (φ N) (φ L) := by
    intro D hn hl
    have a : φ.symm D∣N := by simpa only [RingEquiv.symm_apply_apply] using map_dvd φ.symm hn
    have b : φ.symm D∣L := by simpa only [RingEquiv.symm_apply_apply] using map_dvd φ.symm hl
    simpa only [RingEquiv.apply_symm_apply] using (prim a b).map φ
  have n₁ : N∣φ N := prim.dvd_of_dvd_mul_right (cross.symm ▸ dvd_mul_left N (φ L))
  have n₂ : φ N∣N := φprim.dvd_of_dvd_mul_right (by rw [mul_comm N,← cross]; exact dvd_mul_right _ _)
  have l₁ : L∣φ L := prim.symm.dvd_of_dvd_mul_right (by rw [← cross]; exact dvd_mul_left _ _)
  have l₂ : φ L∣L := φprim.symm.dvd_of_dvd_mul_right (by rw [mul_comm L,cross]; exact dvd_mul_right _ _)
  have axis (G : A) : (φ G).degreeOf 0=G.degreeOf 1 := by
    rw [exchange,← show rulingSwap 1=0 from rfl,degreeOf_rename_of_injective rulingSwap.injective]
    unfold MvPolynomial.degreeOf
    rw [degrees_map_of_injective _ σ.injective]
  exact ⟨(degreeOfMutualDivisibility N (φ N) n₁ n₂ 0).trans (axis N),
    (degreeOfMutualDivisibility L (φ L) l₁ l₂ 0).trans (axis L)⟩

private theorem generalPencilAxisDegree (N L : A) (live : L≠0) (i : Fin 2) :
    ∃ w : ℂ, ∀ z, z≠w → N-C z*L≠0 ∧
      (N-C z*L).degreeOf i=max (N.degreeOf i) (L.degreeOf i) := by
  obtain ⟨w,regular⟩ := memberPreservesDenominatorDegree N L live i
  refine ⟨w,fun z hz => ?_⟩
  obtain ⟨nonzero,below⟩ := regular z hz
  let G := N-C z*L
  have term : (C z*L).degreeOf i≤L.degreeOf i := degreeOf_C_mul_le L i z
  have up : G.degreeOf i ≤ max (N.degreeOf i) (L.degreeOf i) := by
    rw [show G=N+(-(C z*L)) from sub_eq_add_neg ..]
    exact (degreeOf_add_le i _ _).trans (max_le_max le_rfl ((degreeOf_neg ..).le.trans term))
  have n : N.degreeOf i≤G.degreeOf i := by
    have add : N=G+C z*L := by dsimp only [G]; ring
    calc
      N.degreeOf i = (G+C z*L).degreeOf i := congrArg (degreeOf i) add
      _ ≤ max (G.degreeOf i) ((C z*L).degreeOf i) := degreeOf_add_le ..
      _ = G.degreeOf i := max_eq_left (term.trans below)
  exact ⟨nonzero,le_antisymm up (max_le n below)⟩

set_option maxHeartbeats 1750000 in
/-- In a Segre chart the sum of the two separate degrees of a general
primitive time member is paid by the original mixed coefficient `HG`. -/
theorem quadricZeroFixedAffinePencilDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (e : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K)
    (N L : A) (Ln : L≠0) (prim : IsRelPrime N L) (ratio : aeval p N=D.n*aeval p L) :
    let a := quadricChartCoordinate 1 e c E
    (∀ j, aeval p (a j)=s*D.a j) → (∀ j, (a j)^2∣N-C (D.θ j)*L) →
    max (N.degreeOf 0) (L.degreeOf 0)+max (N.degreeOf 1) (L.degreeOf 1) ≤ 2*d 0+1*d 1 := by
  intro a actual root
  choose w general using generalPencilAxisDegree N L Ln
  obtain ⟨z,hz⟩ := ((Set.finite_range w).union (Set.finite_range D.θ)).exists_notMem
  have diff (j : Fin 2) : z≠w j := fun eq => hz (Or.inl ⟨j,eq.symm⟩)
  have notRoot (j : Fin 5) : z≠D.θ j := fun eq => hz (Or.inr ⟨j,eq.symm⟩)
  let G := N-C z*L
  let b := quadricAffineRightForm N L D.θ a
  let φ : BiPoly 5 →ₐ[ℂ] A := aeval (Sum.elim a b)
  let f := branchTimeSection D.θ z
  let J := branchTimeSectionIdeal D z
  obtain ⟨paired,_,member⟩ := quadricAffinePencilEvaluation D p ind s a actual N L ratio
  have cut : J ≤ (Ideal.span {G}).comap φ.toRingHom := by
    apply sup_le (paired.trans (Ideal.comap_mono bot_le))
    apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change φ f ∈ Ideal.span {G}
    rw [member z,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have copA (j : Fin 5) : IsRelPrime G (a j) := by
    intro P hP hA
    exact primitiveMembers N L prim (notRoot j) hP (hA.trans ((dvd_pow_self _ two_ne_zero).trans (root j)))
  have right : IsRelPrime G (b 0) := (primitiveMembers N L prim (notRoot 0)).mul_right
    (IsRelPrime.prod_right fun j _ => (copA j).pow_right)
  have span (j : Fin 4) : quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))) := by
    change quadricChartPoint 1 (X : Fin 2 → A) j ∈ _
    simpa only [φ,aeval_X,Sum.elim_inl,a] using quadricChartCoordinateSpan 1 e c E j
  have linear := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 f
    (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z)
  have rightValue : φ (X (.inr (0:Fin 5)))=b 0 := aeval_X ..
  have bound := quadricAffineSectionLeftDegree linear φ G (general 0 z (diff 0)).1 span 0 cut
    (fun m => by rw [rightValue]; exact quotientTimesPowerInjective G (b 0) right m)
  rwa [(general 0 z (diff 0)).2,(general 1 z (diff 1)).2] at bound

end
end SquareFreeQuintic
