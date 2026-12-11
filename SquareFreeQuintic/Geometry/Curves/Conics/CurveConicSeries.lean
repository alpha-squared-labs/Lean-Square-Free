/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.QuadraticProjections.CurveQuadraticBlocks
public import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveParameterHilbert

/-! The complete quadratic linear system and its three coordinate rows on the conic. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Submodule Finset
noncomputable section

/-- Values of the primitive polynomials at the generic parameter give the actual
coordinates of the branch, up to one common scalar. -/
theorem curvePrimitiveGeneric {K : Type} [Field K] [Algebra ℂ K] (e : RatFunc ℂ ≃ₐ[ℂ] K)
    (v : Fin 5 → K) (h : ℕ) (p : Fin 5 → ℂ[X]) (model : CurvePrimitiveBlock e v h p) :
    ∃ c : K,c≠0 ∧ ∀ i,aeval (e RatFunc.X) (p i)=c*v i := by
  obtain ⟨g,rep⟩ := model.1
  have evaluation (q : ℂ[X]) : e (algebraMap ℂ[X] (RatFunc ℂ) q)=aeval (e RatFunc.X) q := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,hf,hg]
    | monomial n a =>
      simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,
        show e (RatFunc.C a)=algebraMap ℂ K a from e.commutes _,aeval_C,aeval_X]
  refine ⟨e g,(map_ne_zero e).mpr g.ne_zero,fun i => ?_⟩
  simpa only [evaluation,map_mul,AlgEquiv.apply_symm_apply] using congrArg e (rep i)

/-- Every polynomial of degree at most two is a linear combination of the five
left parameter forms. Thus the map is the complete quadratic Veronese system
inside the plane spanned by the original left directions. -/
theorem curveConicCompleteSeries {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) (e : RatFunc ℂ ≃ₐ[ℂ] K) (p : Fin 5 → ℂ[X])
    (model : CurvePrimitiveBlock e D.a 2 p) :
    span ℂ (Set.range p)=degreeLE ℂ ((2:ℕ):WithBot ℕ) := by
  obtain ⟨c,nz,rep⟩ := curvePrimitiveGeneric e _ _ _ model
  have tr : Transcendental ℂ (e RatFunc.X) :=
    fun alg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp alg)
  have hilb := biHilbertScaledImage _ (transcendental_iff_injective.mp tr) p p D.a D.a c c nz nz rep rep 1 0
  have single {R : Type} [CommSemiring R] [Algebra ℂ R] (v : Fin 5 → R) :
      biHilbert v v 1 0=Module.finrank ℂ (span ℂ (Set.range v)) := by
    rw [biHilbert,biMonomialSpanPowers v v 1 0,pow_one,pow_zero,mul_one]
  rw [single,single] at hilb
  have degree : Module.finrank ℂ (degreeLE ℂ ((2:ℕ):WithBot ℕ))=3 := by
    rw [←degreeLT_succ_eq_degreeLE (n := 2)]
    simpa only [Module.finrank_fin_fun] using (degreeLTEquiv ℂ 3).finrank_eq
  have : Module.Finite ℂ (degreeLE ℂ ((2:ℕ):WithBot ℕ)) := by
    rw [←degreeLT_succ_eq_degreeLE (n := 2)]
    exact Module.Finite.equiv (degreeLTEquiv ℂ 3).symm
  refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)) ?_
  · exact mem_degreeLE.mpr (degree_le_of_natDegree_le (model.2.1 i))
  · exact hilb.trans ((curveQuadraticProjection D rank d mixed two small).1.trans degree.symm)

/-- The change between the five quadratic coordinates and the three Veronese
coordinates holds as a polynomial identity in both directions. -/
theorem curveConicCoordinateRows (p : Fin 5 → ℂ[X]) (full : span ℂ (Set.range p)=degreeLE ℂ ((2:ℕ):WithBot ℕ)) :
    ∃ (U : Matrix (Fin 5) (Fin 5) ℂ) (V : Matrix (Fin 5) (Fin 3) ℂ),
      (∀ j : Fin 3,∑ i,U (j.castLE (by decide : 3≤5)) i • p i=X^j.val) ∧
      (∀ i,∑ j : Fin 3,V i j • (X:ℂ[X])^j.val=p i) := by
  classical
  have mono (j : Fin 3) : (X:ℂ[X])^j.val∈span ℂ (Set.range p) := by
    rw [full,mem_degreeLE]
    exact degree_le_of_natDegree_le (by rw [natDegree_X_pow]; omega : ((X:ℂ[X])^j.val).natDegree≤2)
  choose c hc using fun j => (mem_span_range_iff_exists_fun ℂ).mp (mono j)
  let U (k i : Fin 5) : ℂ := if h : k.val<3 then c ⟨k.val,h⟩ i else 0
  have all : degreeLE ℂ ((2:ℕ):WithBot ℕ)=span ℂ (Set.range (fun j : Fin 3 => (X:ℂ[X])^j.val)) := by
    rw [degreeLE_eq_span_X_pow (n := 2)]
    congr 1
    ext f
    simp only [mem_coe,mem_image,mem_range,Set.mem_range]
    exact ⟨fun ⟨k,h,hk⟩ => ⟨⟨k,h⟩,hk⟩,fun ⟨k,hk⟩ => ⟨k.val,k.isLt,hk⟩⟩
  have each (i) : p i∈span ℂ (Set.range (fun j : Fin 3 => (X:ℂ[X])^j.val)) :=
    (full.trans all) ▸ (subset_span (Set.mem_range_self i))
  choose V hV using fun i => (mem_span_range_iff_exists_fun ℂ).mp (each i)
  exact ⟨U,V,fun j => by simpa [U,j.isLt] using hc j,hV⟩

end
end SquareFreeQuintic
