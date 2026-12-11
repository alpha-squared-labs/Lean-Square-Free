/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticPencil
public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticIncidence
public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticRows

/-! The affine chart required of the original single-pole (1,4) curve. -/

@[expose] public section
namespace SquareFreeQuintic
open OAI.QuarticPowerFree Matrix
open scoped NumberField
noncomputable section

variable {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]

/-- Choose an affine chart for the `(1,4)` branch with unique infinity.
Each original integral pair supplies a rational parameter and a scalar giving
the identity `left(t)^2 * right(t) = l * (n - θ)` in each embedding. -/
theorem curveSinglePoleAffineChart (T : IntegralEmbeddingChart L 5) (D : Branch K)
    (θ : 𝓞 L) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i z,T.σ i z=σ i z)
    (roots : D.θ=fun i => T.σ i (θ:L)) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (linear : d 0=1) (quartic : d 1=4) (pole : uniqueInfinity D) (model : RootModel D.f θ) :
    ∃ F : CurveSexticAffineChart D.θ,∀ (μ m : ℕ),0<μ → ∀ (A C X P : ℝ) (n p : ℕ),
      (n,p)∈curvePairs D σ θ μ m A C X P → ∃ (t : ℚ) (l : ℂ),
        ∀ k,((F.left k).eval (t:ℂ))^2*(F.right k).eval (t:ℂ)=l*((n:ℂ)-D.θ k) := by
  obtain ⟨G⟩ := curveSexticProjectiveChart T D d mixed linear quartic
  obtain ⟨r,time⟩ := curveRationalInputFunction T D θ roots model G.i G.j G.equiv G.parameter
  obtain ⟨x,y,pt,bd,un⟩ := (show uniqueInfinity D from pole)
  obtain ⟨⟨a,l,na,nl,la⟩,b,v,nb,nv,rb⟩ := curveSingleInfinityRationalDirections T D θ roots model pole x y pt bd
  obtain ⟨M,det,axis⟩ := curveSexticPoleMatrix T D G x y pt a l la
  obtain ⟨E,R,s,u,rt,ns,nu,rows⟩ := curveSexticGenericChange T D G M det r time
  let t := E RatFunc.X
  have tr : Transcendental ℂ t := fun alg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff E.toAlgHom E.injective).mp alg)
  have nx (k) : x k≠0 := (la k).trans_ne (mul_ne_zero nl ((_root_.map_ne_zero _).mpr na))
  have ny (k) : y k≠0 := (rb k).trans_ne (mul_ne_zero nv ((_root_.map_ne_zero _).mpr nb))
  obtain ⟨da,db,finite⟩ := curveSexticBoundaryPullback T D G M det x y pt nx ny un l axis t tr s u rows
  obtain ⟨N,H,inc,rat⟩ := curveSexticGenericPencil D E R rt _ _ s u ns nu rows
  let F : CurveSexticAffineChart D.θ := {
    left := fun k => curveSexticPullback M (G.left k)
    right := fun k => curveSexticPullback M (G.right k)
    left_degree := da
    right_degree := db
    numerator := N
    denominator := H
    incidence := inc
    finite_points := finite
    input := R
    rational := rat }
  exact ⟨F,fun μ m hμ A C X P n p pair =>
    curveSexticOriginalRow T D G θ σ ord roots M det x y pt bd l nl axis μ m hμ A C X P n p pair⟩

/-- From the original branch to a rational sextic with the five prescribed
critical values, including curves with only one sampled rational point. -/
theorem curveExceptionalCriticalInput (f : IntPoly) (θ : 𝓞 L) (hθ : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (D : Branch K) (d : ℕ → ℕ) (poly : D.f=f)
    (roots : D.θ=fun i => σ i (θ:L)) (mixed : MixedDegrees D 1 d) (linear : d 0=1)
    (quartic : d 1=4) (pole : uniqueInfinity D) (μ m : ℕ) (hμ : 0<μ)
    (A C X P : ℝ) (n p : ℕ) (pair : (n,p)∈curvePairs D σ θ μ m A C X P) :
    sexticCriticalInput (fun i => σ i (θ:L)) n := by
  obtain ⟨T,_,_,ord,_⟩ := curveOriginalGraph σ
  have root : D.θ=fun i => T.σ i (θ:L) := roots.trans (funext fun i => (ord i _).symm)
  have model : RootModel D.f θ := poly ▸ hθ
  obtain ⟨F,cover⟩ := curveSinglePoleAffineChart T D θ σ ord root d mixed linear quartic pole model
  obtain ⟨t,l,row⟩ := cover μ m hμ A C X P n p pair
  exact roots ▸ curveSexticPencilInput D.θ D.distinct F n t l row

end
end SquareFreeQuintic
