/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryPencilRank
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryPencilLocal
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutDegree
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Summing the local hyperplane lengths of the lines dominating a common pencil. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Submodule
open scoped Topology
noncomputable section

/-- The local lengths of distinct components on which the pencil is dominant
sum to at most the stated bound. The generic points lie on the section ring H. -/
def fibreBoundaryPencilLengthBound {H : Type} [CommRing H] [Algebra ℂ H] (w : H) (e : ℕ) : Prop :=
  ∀ pts : Finset (PrimeSpectrum H), (∀ p ∈ pts, ∀ U : Polynomial ℂ, U ≠ 0 → Polynomial.aeval w U ∉ p.asIdeal) →
    (∑ p ∈ pts, Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) ≤ (e : ℕ∞)

private theorem pencilSectionSum {A H : Type} [CommRing A] [CommRing H] [Algebra ℂ A] [Algebra ℂ H]
    (V : Submodule ℂ A) (fg : V.FG) (one : 1 ∈ V) (e : ℕ)
    (surface : Tendsto (fun n : ℕ => 2*(Module.finrank ℂ (V^n : Submodule ℂ A):ℝ)/(n:ℝ)^2) atTop (𝓝 (e:ℝ)))
    (q : A →ₐ[ℂ] H) (x : A) (hx : x ∈ V) (rx : Function.Injective (x*·)) (zero : q x = 0)
    (t : H) (ht : t ∈ V.map q.toLinearMap) (known : ∀ a : H, ∃ m : ℕ, a ∈ (V.map q.toLinearMap)^m)
    (pts : Finset (PrimeSpectrum H)) (live : ∀ p ∈ pts, ∀ U : Polynomial ℂ, U ≠ 0 → Polynomial.aeval t U ∉ p.asIdeal) :
    (∑ p ∈ pts, Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) ≤ (e : ℕ∞) := by
  let P := Polynomial ℂ
  let ev := Polynomial.aeval (R := ℂ) t
  let : Algebra P H := ev.toRingHom.toAlgebra
  have : IsScalarTower ℂ P H := IsScalarTower.of_algebraMap_eq fun r => (ev.commutes r).symm
  let F := FractionRing P
  let M := Algebra.algebraMapSubmonoid H (nonZeroDivisors P)
  let G := Localization M
  have : IsScalarTower ℂ P G := IsScalarTower.to₁₂₄ ℂ P H G
  have : IsScalarTower ℂ F G := IsScalarTower.to₁₃₄ ℂ P F G
  let f := Algebra.algHom ℂ H G
  let T := algebraMap P F Polynomial.X
  have tr : Transcendental ℂ T := (transcendental_algebraMap_iff (IsFractionRing.injective P F)).mpr (Polynomial.transcendental_X ℂ)
  have square (u : P) : algebraMap F G (algebraMap P F u) = f (ev u) :=
    (IsScalarTower.algebraMap_apply P F G u).symm.trans (IsScalarTower.algebraMap_apply P H G u)
  have compat : f t = algebraMap F G T := (by rw [show t = ev Polynomial.X from (Polynomial.aeval_X t).symm]; exact (square _).symm)
  have cover (z : G) : ∃ a : H, ∃ s : Fˣ, f a = s • z := by
    obtain ⟨⟨a,m⟩,clear⟩ := IsLocalization.surj M z
    obtain ⟨u,good,eqn⟩ := m.property
    have nz : algebraMap P F u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (nonZeroDivisors.ne_zero good)
    refine ⟨a,Units.mk0 _ nz,?_⟩
    change f a = (algebraMap P F u) • z
    rw [Algebra.smul_def,square,mul_comm]
    change z * f (m.val) = f a at clear
    exact clear.symm.trans (congrArg (fun h : H => z*f h) eqn.symm)
  obtain ⟨finite,degree⟩ := fibreBoundaryPencilRank V fg one e surface q x hx rx zero f t T tr compat cover ht known
  have disj (p : PrimeSpectrum H) (hp : p ∈ pts) : Disjoint (M : Set H) (p.asIdeal : Set H) := by
    apply Set.disjoint_left.mpr
    rintro a ⟨u,good,rfl⟩
    exact live p hp u (nonZeroDivisors.ne_zero good)
  exact (fibreBoundaryPencilLocalSum M F pts disj).trans (Nat.cast_le.mpr degree)

/-- On a degree-e projected surface, the hyperplane-section lengths
at any distinct generic points where a degree-one pencil is nonconstant
have sum at most e, including nonreduced components. -/
theorem fibreBoundarySurfaceLineSum {K H : Type} [Field K] [Algebra ℂ K] [CommRing H] [Algebra ℂ H]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := MvPolynomial.aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let A := MvPolynomial (Fin 5) ℂ ⧸ I
    let z (i : Fin 5) := Ideal.Quotient.mk I (MvPolynomial.X i)
    let V := Submodule.span ℂ (Set.range z)
    ∀ (q : A →ₐ[ℂ] H), Function.Surjective q →
      ∀ (x t : A), x ∈ V → t ∈ V → x ≠ 0 → q x = 0 → fibreBoundaryPencilLengthBound (q t) e := by
  intro scale ev I A z V q surj x t hx ht nx zero pts live
  have prime : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨_,fg,one,growth⟩ := weightedChartFiltration v e surface c nonzero
  have w1 : (1:H) ∈ V.map q.toLinearMap := ⟨1,one,map_one q⟩
  have known := chartPowerExhausts I q surj w1
  exact pencilSectionSum V fg one e growth q x hx (mul_right_injective₀ nx) zero (q t) ⟨t,ht,rfl⟩ known pts live

end
end SquareFreeQuintic
