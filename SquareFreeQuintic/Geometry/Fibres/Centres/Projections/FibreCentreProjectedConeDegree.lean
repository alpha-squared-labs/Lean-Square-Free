/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreSurfaceEquation
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySurfaceProduct
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! Matching the actual projected Hilbert degree to the dimension and degree of its cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The homogeneous piece of the cone over the projected point is the
space whose dimension is used in the single-block Hilbert limit. -/
theorem fibreCentreConeBlockHilbert {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (n : ℕ) :
    let q := Ideal.Quotient.mkₐ ℂ (fibreCentreSurfaceIdeal x)
    Module.finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ n).map q.toLinearMap)=biHilbert x (fun _ => 1) n 0 := by
  intro q
  let I := fibreCentreSurfaceIdeal x
  let ev := aeval (R := ℂ) x
  have contains (P : A₅) (hp : P∈I) : ev P=0 := by
    conv_lhs => rw [←sum_homogeneousComponent P,map_sum]
    exact sum_eq_zero fun j _ => (componentCriterion x P).mp hp j
  let f := Ideal.Quotient.liftₐ I ev contains
  let V := homogeneousSubmodule (Fin 5) ℂ n
  let U := V.map q.toLinearMap
  have inj : Function.Injective (f.toLinearMap.domRestrict U) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨_,⟨P,hP,rfl⟩⟩ hz
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ((fibreCentreSurfaceEquation x P hP).mpr hz))
  have ranges : (f.toLinearMap.domRestrict U).range=V.map ev.toLinearMap := by
    ext z
    constructor
    · rintro ⟨⟨_,⟨P,hP,rfl⟩⟩,rfl⟩
      exact ⟨P,hP,rfl⟩
    · rintro ⟨P,hP,rfl⟩
      exact ⟨⟨q P,⟨P,hP,rfl⟩⟩,rfl⟩
  have ranks := (LinearEquiv.ofInjective _ inj).finrank_eq
  rw [ranges,show V.map ev.toLinearMap=_ from TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow x n] at ranks
  rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
  exact ranks

private theorem cubicOfQuadraticStep (p : Polynomial ℝ) (a b c : ℝ) (pos : a≠0)
    (step : ∀ᶠ n : ℕ in atTop, p.eval ((n:ℝ)+1)-p.eval (n:ℝ) = a*((n:ℝ)+1)^2+b*((n:ℝ)+1)+c) :
    p.natDegree=3 ∧ p.coeff 3=a/3 := by
  let s : Polynomial ℝ := Polynomial.C (a/3)*Polynomial.X^3+
    Polynomial.C ((a+b)/2)*Polynomial.X^2+Polynomial.C (a/6+b/2+c)*Polynomial.X
  have inc (z : ℝ) : s.eval (z+1)-s.eval z=a*(z+1)^2+b*(z+1)+c := by simp [s]; ring
  obtain ⟨N,after⟩ := eventually_atTop.mp step
  let d := p.eval (N:ℝ)-s.eval (N:ℝ)
  have constant (k : ℕ) : p.eval ((N+k:ℕ):ℝ)=s.eval ((N+k:ℕ):ℝ)+d := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      have shift := after (N+k) (by omega)
      have shift' := inc ((N+k:ℕ):ℝ)
      rw [←Nat.add_assoc,Nat.cast_add_one]
      linarith
  have eqn : p=s+Polynomial.C d := by
    apply Polynomial.eq_of_infinite_eval_eq
    let v (k : ℕ) : ℝ := ((N+k:ℕ):ℝ)
    have injective : Function.Injective v := by
      intro k l h
      change ((N+k:ℕ):ℝ)=((N+l:ℕ):ℝ) at h
      exact Nat.add_left_cancel (by exact_mod_cast h : N+k=N+l)
    apply (Set.infinite_range_of_injective injective).mono
    rintro _ ⟨k,rfl⟩
    simpa [v] using constant k
  have coeff : p.coeff 3=a/3 := by
    rw [eqn]
    simp [s]
  refine ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (coeff ▸ div_ne_zero pos (by norm_num)),coeff⟩
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have k0 : k≠0 := by omega
  have k1 : k≠1 := by omega
  have k2 : k≠2 := by omega
  have k3 : k≠3 := by omega
  rw [eqn]
  simp only [s,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
  simp [k0,k1,k2,k3]

/-- The positive projected degree in the is exactly the affine degree
of the homogeneous cone, whose Hilbert polynomial has degree three. -/
theorem fibreCentreProjectedConeDegree {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (one : x 0=1)
    (e : ℕ) (positive : 0<e) (surf : projectedDegree x 2 e) :
    affineDimension (fibreCentreSurfaceIdeal x)=3 ∧ affineDegree (fibreCentreSurfaceIdeal x)=(e:ℚ) := by
  let I := fibreCentreSurfaceIdeal x
  let p := coordinateHilbert I
  let r := p.map (algebraMap ℚ ℝ)
  have val (n : ℕ) : r.eval (n:ℝ)=((p.eval (n:ℚ):ℚ):ℝ) := by
    change (p.map (algebraMap ℚ ℝ)).eval (n:ℝ)=(algebraMap ℚ ℝ) (p.eval (n:ℚ))
    simpa only [map_natCast] using Polynomial.eval_map_apply (p := p) (algebraMap ℚ ℝ) (n:ℚ)
  obtain ⟨b,c,quad⟩ := fibreBoundaryBaseHilbertQuadratic x one e surf
  have vals : ∀ᶠ n : ℕ in atTop, (fibreCentreHilbert I n:ℝ)=r.eval (n:ℝ) := by
    filter_upwards [coordinateHilbert_eventually I] with n hn
    rw [val]
    exact_mod_cast hn
  have later : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have step : ∀ᶠ n : ℕ in atTop, r.eval ((n:ℝ)+1)-r.eval (n:ℝ)=(e:ℝ)/2*((n:ℝ)+1)^2+b*((n:ℝ)+1)+c := by
    filter_upwards [vals,later.eventually vals,later.eventually quad] with n now next quadratic
    have inc := fibreCentreGradedIncrement I (fibreCentreSurfaceHomogeneous x) n
    dsimp only at inc
    rw [fibreCentreConeBlockHilbert x (n+1)] at inc
    have realInc : (fibreCentreHilbert I n:ℝ)+biHilbert x (fun _ => 1) (n+1) 0=fibreCentreHilbert I (n+1) := by exact_mod_cast inc
    change (fibreCentreHilbert I (n+1):ℝ)=_ at next
    change (biHilbert x (fun _ => 1) (n+1) 0:ℝ)=_ at quadratic
    rw [now,next,quadratic] at realInc
    push_cast at realInc
    linarith
  obtain ⟨degree,coeff⟩ := cubicOfQuadraticStep r ((e:ℝ)/2) b c (by positivity) step
  have dim : affineDimension I=3 := (Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective p).symm.trans degree
  have scaled : 6*(p.coeff 3:ℝ)=e := by
    change (p.map (algebraMap ℚ ℝ)).coeff 3=_ at coeff
    rw [Polynomial.coeff_map] at coeff
    change (p.coeff 3:ℝ)=_ at coeff
    linarith
  refine ⟨dim,?_⟩
  change affineDegree I=(e:ℚ)
  rw [affineDegree,dim]
  norm_num [Nat.factorial]
  exact_mod_cast scaled

/-- Global incidence equation for the normalized
projected surface with positive Hilbert degree. -/
theorem fibreCentreProjectedGlobalEquation {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) (e : ℕ) (positive : 0<e) (surf : projectedDegree x 2 e) :
    ∃ (H : Pl) (h : ℕ), H.IsHomogeneous h ∧ fibreCentreBracketMap H≠0 ∧
      fibreCentreLineIncidence (fibreCentreSurfaceIdeal x) H ∧
      ∀ P, P∈fibreCentreIncidenceIdeal (fibreCentreSurfaceIdeal x) ↔
        ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) :=
  fibreCentreSurfaceEquationGlobal _ (fibreCentreProjectedConeDegree x one e positive surf).1 (fibreCentreSurfaceHomogeneous x)

end
end SquareFreeQuintic
