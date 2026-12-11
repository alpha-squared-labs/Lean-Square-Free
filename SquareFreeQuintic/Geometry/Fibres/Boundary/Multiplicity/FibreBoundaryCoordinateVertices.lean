/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryVertexBudget

/-! The four actual coordinate vertices in a hyperplane of the base surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter
open scoped Topology
noncomputable section

/-- A coordinate vertex in an affine chart, evaluated in its actual
surface coordinate ring. Containment means every chart equation vanishes. -/
def fibreBoundaryCoordinatePoint (I : Ideal (MvPolynomial (Fin 5) ℂ)) (i : Fin 5) (b : ℂ)
    (contained : I ≤ RingHom.ker (aeval (R := ℂ) (Pi.single i b)).toRingHom) :
    PrimeSpectrum (MvPolynomial (Fin 5) ℂ ⧸ I) :=
  let f := Ideal.Quotient.liftₐ I (aeval (Pi.single i b)) contained
  ⟨RingHom.ker f.toRingHom,RingHom.ker_isPrime _⟩

/-- The exponent-two normalization of surface multiplicity, specified
intrinsically on the local ring at a point of the chart. -/
def fibreBoundarySurfacePointLimit {A : Type} [CommRing A] (p : PrimeSpectrum A) (m : ℕ) : Prop :=
  let S := Localization.AtPrime p.asIdeal
  Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ)^2)
    atTop (𝓝 ((m:ℝ)/2))

private theorem liftVertexCentres {A ι : Type} [CommRing A] (x : A) (p : ι ↪ PrimeSpectrum A)
    (vanish : ∀ i, x ∈ (p i).asIdeal) :
    ∃ g : ι ↪ PrimeSpectrum (A ⧸ Ideal.span {x}), ∀ i,
      PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {x})) (g i) = p i := by
  let F := Ideal.span {x}
  let E := F.primeSpectrumQuotientOrderIsoZeroLocus
  let z (i : ι) : PrimeSpectrum.zeroLocus (R := A) F := ⟨p i,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (vanish i))⟩
  let g (i : ι) := E.symm (z i)
  have point (i) : PrimeSpectrum.comap (Ideal.Quotient.mk F) (g i) = p i :=
    congrArg Subtype.val (E.apply_symm_apply (z i))
  refine ⟨⟨g,fun i j eqn => p.injective ?_⟩,point⟩
  rw [←point i,←point j,eqn]

/-- For four contained coordinate vertices of the hyperplane X_a=0,
their actual surface multiplicities have sum at most 2e. For a
common multiplicity m this proves m ≤ floor(e/2), the vertex bound. -/
theorem fibreBoundaryFourVertexBound {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) (a : Fin 5) (va : v a ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let b (i : Fin 4) := (c (a.succAbove i))⁻¹
    ∀ (_live : ∀ i, b i ≠ 0)
      (contained : ∀ i, I ≤ RingHom.ker (aeval (R := ℂ) (Pi.single (a.succAbove i) (b i))).toRingHom)
      (m : Fin 4 → ℕ), (∀ i, fibreBoundarySurfacePointLimit
        (fibreBoundaryCoordinatePoint I (a.succAbove i) (b i) (contained i)) (m i)) →
      (∑ i, m i) ≤ 2*e ∧ ∀ s : ℕ, (∀ i, m i = s) → s ≤ e/2 := by
  classical
  intro scale ev I b live contained m limits
  let A := MvPolynomial (Fin 5) ℂ ⧸ I
  let q := Ideal.Quotient.mk I
  let x := q (X a)
  let V := Submodule.span ℂ (Set.range (fun i : Fin 5 => q (X i)))
  have hx : x ∈ V := Submodule.subset_span (Set.mem_range_self a)
  have nx : x ≠ 0 := by
    intro hz
    have zero : ev (X a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact div_ne_zero va nonzero (by simpa [ev] using zero)
  let F := Ideal.span {x}
  let π := Ideal.Quotient.mk F
  let p (i : Fin 4) := fibreBoundaryCoordinatePoint I (a.succAbove i) (b i) (contained i)
  have mem (i : Fin 4) (P : MvPolynomial (Fin 5) ℂ) :
      q P ∈ (p i).asIdeal ↔ eval (Pi.single (a.succAbove i) (b i)) P = 0 := by
    change aeval (R := ℂ) (Pi.single (a.succAbove i) (b i)) P = 0 ↔ _
    rw [aeval_eq_eval]
  have inj : Function.Injective p := by
    intro i j eqn
    by_contra ne
    have diff := a.succAbove_right_injective.ne ne
    have hz : q (X (a.succAbove i)) ∈ (p j).asIdeal := (mem j _).mpr (by simp [Pi.single_eq_of_ne diff])
    rw [←eqn] at hz
    exact live i (by simpa using (mem i _).mp hz)
  have inPlane (i : Fin 4) : x ∈ (p i).asIdeal := (mem i _).mpr
    (by simp)
  obtain ⟨g,centres⟩ := liftVertexCentres x ⟨p,inj⟩ inPlane
  obtain ⟨Q,_,vanish,_,budget⟩ := fibreBoundaryWeightedVertexBudget v e surface c nonzero x hx nx
  let pts := Finset.univ.map g
  have hit (r) (hr : r ∈ pts) : π (q Q) ∈ r.asIdeal := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    have yes := (mem i Q).mpr (vanish _ _)
    change q Q ∈ (PrimeSpectrum.comap π (g i)).asIdeal
    rwa [centres]
  obtain ⟨μ,data,total⟩ := budget pts hit
  have agree (i) : μ (g i) = m i := by
    have loc := data (g i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have first : fibreBoundarySurfacePointLimit (PrimeSpectrum.comap π (g i)) (μ (g i)) := loc.2.2.2
    rw [centres] at first
    have eqn := tendsto_nhds_unique first (limits i)
    exact_mod_cast (show ((μ (g i)):ℝ) = m i by linarith)
  have sum : ∑ i, m i ≤ 2*e := by
    simpa only [pts,Finset.sum_map,Function.comp_apply,agree] using total
  refine ⟨sum,fun s same => ?_⟩
  simp only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  omega

end
end SquareFreeQuintic
