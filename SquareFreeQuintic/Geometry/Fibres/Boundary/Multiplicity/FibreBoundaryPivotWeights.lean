/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryPivotComparison
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryWeightedLine
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryWeightedLine
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryPivotComparison

/-! Identifying the weights with the base multiplicities in the local parameter computation. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter
open scoped Topology
noncomputable section

/-- Factorial-normalized local length limit in dimension r. -/
def fibreBoundaryLocalSamuelWeight (S : Type) [CommRing S] [IsLocalRing S] (r μ : ℕ) : Prop :=
  Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ)^r)
    atTop (𝓝 ((μ:ℝ)/r.factorial))

/-- The weight read by the pivot equations on the actual projected base.
The absent stratum has zero weight. A contained stratum has the
factorial-normalized Hilbert–Samuel leading coefficient in dimension r. -/
def fibreBoundaryPivotWeight {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (s : Set (Fin 4)) (r μ : ℕ) : Prop :=
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let J := Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)
  (∀ h : I ≤ J,
    let P := J.map (Ideal.Quotient.mk I)
    letI : P.IsPrime := (fibreBoundaryChartStratum I s h).1
    fibreBoundaryLocalSamuelWeight (Localization.AtPrime P) r μ) ∧ (¬ I ≤ J → μ = 0)

private theorem transferToPivot {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (y : Fin 5 → E) (c : Fin 5 → ℂ) (p : Fin 5)
    (xp : x p ≠ 0) (yp : y p ≠ 0) (scale : ∑ i, algebraMap ℂ K (c i)*x i ≠ 0)
    (norm : ∑ i, algebraMap ℂ E (c i)*y i = 1) (s : Set (Fin 4))
    (zero : ∀ i ∈ s, y (p.succAbove i)/y p = 0)
    (ind : AlgebraicIndependent ℂ (fun i : {j : Fin 4 // j ∉ s} => y (p.succAbove i.val)/y p))
    (r μ : ℕ) :
    let z (i : Fin 5) := x i / ∑ j, algebraMap ℂ K (c j)*x j
    let C := RingHom.ker (aeval (R := ℂ) z).toRingHom ≤ RingHom.ker (aeval (R := ℂ) y).toRingHom
    (∀ h : C, fibreBoundaryLocalSamuelWeight (Localization.AtPrime (fibreBoundaryChartPointAt z y h).asIdeal) r μ) →
      (¬ C → μ = 0) → fibreBoundaryPivotWeight x p s r μ := by
  intro z C weight absent
  obtain ⟨contains,identify⟩ := fibreBoundaryPivotLocalComparison x y c p xp yp scale norm s zero ind
  refine ⟨fun h => ?_,fun missing => absent (missing ∘ contains.mp)⟩
  let live := contains.mpr h
  obtain ⟨f⟩ := identify live h
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let P := (Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)).map (Ideal.Quotient.mk I)
  have : P.IsPrime := (fibreBoundaryChartStratum I s h).1
  let S := Localization.AtPrime (fibreBoundaryChartPointAt z y live).asIdeal
  let L := Localization.AtPrime P
  let E : S ≃+* L := f
  have lengths (l : ℕ) := localIsoPowerLength (S := S) (L := L) E l
  have old : fibreBoundaryLocalSamuelWeight S r μ := weight live
  change fibreBoundaryLocalSamuelWeight L r μ
  unfold fibreBoundaryLocalSamuelWeight at old ⊢
  simpa only [←lengths] using old

private theorem vertexLimit {A : Type} [CommRing A] (p : PrimeSpectrum A) (μ : ℕ) (lim : fibreBoundarySurfacePointLimit p μ) :
    fibreBoundaryLocalSamuelWeight (Localization.AtPrime p.asIdeal) 2 μ := by
  simpa only [fibreBoundarySurfacePointLimit,fibreBoundaryLocalSamuelWeight,Module.length_quotient,Nat.factorial_two,Nat.cast_ofNat] using lim

private theorem lineLimit {A : Type} [CommRing A] (p : PrimeSpectrum A) (μ : ℕ) (lim : fibreBoundaryLinePointLimit p μ) :
    fibreBoundaryLocalSamuelWeight (Localization.AtPrime p.asIdeal) 1 μ := by
  simpa only [fibreBoundaryLinePointLimit,fibreBoundaryLocalSamuelWeight,Module.length_quotient,pow_one,Nat.factorial_one,Nat.cast_one,div_one] using lim

/-- The vertex weight in the common chart used to prove is the
multiplicity on the original pivot chart of the parameter equations. -/
theorem fibreBoundaryVertexPivotWeight {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (c : Fin 5 → ℂ) (p : Fin 5) (xp : x p ≠ 0)
    (cp : c p ≠ 0) (scale : ∑ i, algebraMap ℂ K (c i)*x i ≠ 0) (μ : ℕ)
    (weight : fibreBoundaryVertexWeight (fun i => x i / ∑ j, algebraMap ℂ K (c j)*x j) c p μ) :
    fibreBoundaryPivotWeight x p Set.univ 2 μ := by
  classical
  let y : Fin 5 → ℂ := Pi.single p (c p)⁻¹
  have yp : y p ≠ 0 := by simp [y,cp]
  have norm : ∑ i, algebraMap ℂ ℂ (c i)*y i = 1 := by
    rw [Finset.sum_eq_single p]
    · simp [y,cp]
    · intro j _ nej; simp [y,Pi.single_eq_of_ne nej]
    · simp
  have zero (i : Fin 4) (_ : i ∈ (Set.univ : Set (Fin 4))) : y (p.succAbove i)/y p = 0 := by
    simp [y]
  have empty : IsEmpty {j : Fin 4 // j ∉ (Set.univ : Set (Fin 4))} := ⟨fun j => j.property (Set.mem_univ _)⟩
  refine transferToPivot x y c p xp yp scale norm Set.univ zero algebraicIndependent_empty_type 2 μ (fun h => ?_) weight.2
  exact vertexLimit _ μ (weight.1 h)

private theorem mappedChartPoint {K B E σ : Type} [Field K] [CommRing B] [IsDomain B] [Field E]
    [Algebra ℂ K] [Algebra ℂ B] [Algebra ℂ E] (z : σ → K) (w : σ → B)
    (f : B →ₐ[ℂ] E) (inj : Function.Injective f) :
    let I := RingHom.ker (aeval (R := ℂ) z).toRingHom
    let J := RingHom.ker (aeval (R := ℂ) w).toRingHom
    let J' := RingHom.ker (aeval (R := ℂ) (f ∘ w)).toRingHom
    J = J' ∧ ∀ (h : I ≤ J) (h' : I ≤ J'), fibreBoundaryChartPointAt z w h = fibreBoundaryChartPointAt z (f ∘ w) h' := by
  intro I J J'
  have comp : f.comp (aeval w) = aeval (f ∘ w) := by apply algHom_ext; intro i; simp
  have eqn : J = J' := by
    ext P
    change aeval w P = 0 ↔ aeval (f ∘ w) P = 0
    rw [←comp]
    exact (inj.eq_iff' (map_zero f)).symm
  refine ⟨eqn,fun h h' => PrimeSpectrum.ext ?_⟩
  rw [chartPointIdeal z w h,chartPointIdeal z (f ∘ w) h']
  exact congrArg (Ideal.map (Ideal.Quotient.mk I)) eqn

private theorem genericLinePivotData (c : Fin 5 → ℂ) (units : ∀ k, c k ≠ 0) (p j : Fin 5) (ne : p ≠ j) :
    let P := Polynomial ℂ
    let F := FractionRing P
    let w := fibreBoundaryLineCoordinates c p j
    let y := (Algebra.algHom ℂ P F) ∘ w
    let s := {i : Fin 4 | p.succAbove i ≠ j}
    y p ≠ 0 ∧ (∑ i, algebraMap ℂ F (c i)*y i) = 1 ∧
    (∀ i ∈ s, y (p.succAbove i)/y p = 0) ∧
    AlgebraicIndependent ℂ (fun i : {k : Fin 4 // k ∉ s} => y (p.succAbove i.val)/y p) := by
  intro P F w y s
  let f := Algebra.algHom ℂ P F
  let T : F := f Polynomial.X
  have inject : Function.Injective f := IsFractionRing.injective P F
  have tr : Transcendental ℂ T := (transcendental_algebraMap_iff inject).mpr (Polynomial.transcendental_X ℂ)
  have tn : T ≠ 0 := (map_ne_zero_iff f inject).mpr Polynomial.X_ne_zero
  have const (u : ℂ) : f (Polynomial.C u) = algebraMap ℂ F u := f.commutes u
  have yi : y p = algebraMap ℂ F ((c p)⁻¹)*T := by simp [y,w,fibreBoundaryLineCoordinates,←const,T,f]
  have yj : y j = algebraMap ℂ F ((c j)⁻¹)*(1-T) := by simp [y,w,fibreBoundaryLineCoordinates,ne.symm,←const,T,f]
  have unit (i) : algebraMap ℂ F (c i) ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr (units i)
  have norm : ∑ i, Polynomial.C (c i) * w i = 1 := by
    have form := linePencilValue c (fun _ => 1) units p j ne
    simpa [w,Polynomial.algebraMap_eq] using form
  have full : (∑ i, algebraMap ℂ F (c i)*y i) = 1 := by
    simpa only [map_sum,map_mul,const,map_one,y,Function.comp_apply] using congrArg f norm
  refine ⟨by rw [yi,map_inv₀]; exact mul_ne_zero (inv_ne_zero (unit p)) tn,full,?_,?_⟩
  · intro i hi
    have nj : p.succAbove i ≠ j := hi
    simp [y,w,fibreBoundaryLineCoordinates,Fin.succAbove_ne,nj]
  · let r := y j/y p
    let b := algebraMap ℂ F (c j/c p)
    have independent : Transcendental ℂ r := by
      intro alg
      let B := algebraicClosure ℂ F
      have mem : r ∈ B := mem_algebraicClosure_iff.mpr alg
      have known : (1+b*r)⁻¹ ∈ B := B.inv_mem (B.add_mem B.one_mem (B.mul_mem (B.algebraMap_mem _) mem))
      have eqn : T*(1+b*r) = 1 := by
        dsimp only [b,r]
        rw [yj,yi,map_div₀,map_inv₀,map_inv₀]
        field_simp [unit j,unit p,tn]; ring
      have id := (mul_eq_one_iff_inv_eq₀ tn).mp eqn
      rw [←id,inv_inv] at known
      exact tr (mem_algebraicClosure_iff.mp known)
    obtain ⟨o,ho⟩ := Fin.exists_succAbove_eq ne.symm
    have surviving (i : {k : Fin 4 // k ∉ s}) : p.succAbove i.val = j := Classical.byContradiction i.property
    have : Subsingleton {k : Fin 4 // k ∉ s} := ⟨fun i h => Subtype.ext
      (p.succAbove_right_injective ((surviving i).trans (surviving h).symm))⟩
    let a : {k : Fin 4 // k ∉ s} := ⟨o,fun h => h ho⟩
    exact (algebraicIndependent_singleton_iff a).mpr (by simpa only [surviving] using independent)

/-- The coordinate line with ordered endpoints p,j has precisely the
weight read on its p-pivot chart. Its one surviving ratio is a fractional
linear function of the common chart parameter and is transcendental. -/
theorem fibreBoundaryLinePivotWeight {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (c : Fin 5 → ℂ) (units : ∀ i, c i ≠ 0) (p j : Fin 5) (ne : p ≠ j) (xp : x p ≠ 0)
    (scale : ∑ i, algebraMap ℂ K (c i)*x i ≠ 0) (μ : ℕ)
    (weight : fibreBoundaryLineWeight (fun i => x i / ∑ t, algebraMap ℂ K (c t)*x t) c p j μ) :
    fibreBoundaryPivotWeight x p {i : Fin 4 | p.succAbove i ≠ j} 1 μ := by
  let P := Polynomial ℂ
  let F := FractionRing P
  let f := Algebra.algHom ℂ P F
  let w := fibreBoundaryLineCoordinates c p j
  let z (i : Fin 5) := x i / ∑ t, algebraMap ℂ K (c t)*x t
  obtain ⟨yp,norm,zero,ind⟩ := genericLinePivotData c units p j ne
  obtain ⟨ker,centres⟩ := mappedChartPoint z w f (IsFractionRing.injective P F)
  refine transferToPivot x (f ∘ w) c p xp yp scale norm _ zero ind 1 μ (fun h => ?_) (fun no => weight.2 (fun yes => no (yes.trans ker.le)))
  let old := h.trans ker.symm.le
  rw [←centres old h]
  exact lineLimit _ μ (weight.1 old)


end
end SquareFreeQuintic
