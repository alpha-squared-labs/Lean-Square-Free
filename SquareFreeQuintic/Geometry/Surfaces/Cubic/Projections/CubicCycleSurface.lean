/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicThreeSpaceProjection
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCycleCoordinates
import Mathlib.Tactic

/-! A single degree-one projection of a cubic in the three-space
would force its equation to be linear along a five-cycle. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial Fin.NatCast
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem fiveMultiplicationInjective (d : Fin 5) (nonzero : d ≠ 0) :
    Function.Injective (fun i : Fin 5 => i*d) := by
  revert d
  decide

private theorem fiveStepNe (i : Fin 5) : i ≠ i+1 := by
  revert i
  decide

private def cubicCycleWithOmitted (I : Fin 3 ↪ Fin 5) (p : Fin 5) (miss : p ∉ Set.range I) :
    Fin 4 ↪ Fin 5 where
  toFun := Fin.cases p I
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun t => ?_) i <;> refine Fin.cases ?_ (fun u => ?_) j
    · intro _
      rfl
    · intro h
      exact (miss ⟨u, h.symm⟩).elim
    · intro h
      exact (miss ⟨t, h⟩).elim
    · intro h
      exact congrArg Fin.succ (I.injective h)

private theorem cubicCycleTwoOmitted (I : Fin 3 ↪ Fin 5) :
    ∃ i j : Fin 5, i ≠ j ∧ i ∉ Set.range I ∧ j ∉ Set.range I := by
  classical
  let S := (univ : Finset (Fin 5)) \ univ.image I
  have card : S.card = 2 := by
    rw [show S = univ \ univ.image I from rfl, card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ I.injective]
    decide
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp card
  have off (k : Fin 5) (hk : k ∈ S) : k ∉ Set.range I := by
    rintro ⟨u,rfl⟩
    exact (mem_sdiff.mp hk).2 (mem_image_of_mem _ (mem_univ u))
  exact ⟨i,j,ne,off i (by simp [eq]),off j (by simp [eq])⟩

set_option maxHeartbeats 500000 in
private theorem cubicCycleConeMap (D : Branch K) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (ρ : Equiv.Perm (Fin 5)) (a : Fin 5 → K)
    (coords : ∀ i, a i = algebraMap ℂ K (c (ρ i)) * D.a (ρ i))
    (sum : (∑ i, a i) = 0) (e : Fin 4 ↪ Fin 5) :
    (fibreCentreRayMap (cubicCyclePrefix a)).comp (aeval (cubicCycleChart (c ∘ ρ) e)) =
      fibreCentreRayMap (D.a ∘ ρ ∘ e) := by
  let y := cubicCyclePrefix a
  let R := fibreCentreRayMap y
  have atX : R ∘ (X : Fin 4 → P₄) = fun i => Polynomial.C (y i)*Polynomial.X := by
    funext i
    exact aeval_X (fun j : Fin 4 => Polynomial.C (y j)*Polynomial.X) i
  have atConst (z : ℂ) : R (C z) = Polynomial.C (algebraMap ℂ K z) := by
    change aeval (fun j : Fin 4 => Polynomial.C (y j)*Polynomial.X) (C z) = _
    rw [aeval_C,Polynomial.algebraMap_apply]
  have diff (j : Fin 5) : cubicCycleDiff (fun i => Polynomial.C (y i)*Polynomial.X) j =
      Polynomial.C (cubicCycleDiff y j)*Polynomial.X := by
    fin_cases j <;> simp [cubicCycleDiff, sub_mul]
  apply algHom_ext
  intro j
  change R (aeval (cubicCycleChart (c ∘ ρ) e) (X j)) = _
  rw [aeval_X, cubicCycleChart, map_mul, atConst,
    mapCubicCycleDiff, atX, diff]
  change Polynomial.C (algebraMap ℂ K ((c (ρ (e j)))⁻¹)) *
    (Polynomial.C (cubicCycleDiff (cubicCyclePrefix a) (e j))*Polynomial.X) =
      (fibreCentreRayMap (D.a ∘ ρ ∘ e)) (X j)
  have rhs : fibreCentreRayMap (D.a ∘ ρ ∘ e) (X j) =
      Polynomial.C (D.a (ρ (e j)))*Polynomial.X :=
    aeval_X (fun i : Fin 4 => Polynomial.C (D.a (ρ (e i)))*Polynomial.X) j
  rw [cubicCycleDiffPrefix a sum, coords, rhs, ←mul_assoc, ←map_mul]
  have cancel (k : Fin 5) : algebraMap ℂ K (c k)⁻¹ * (algebraMap ℂ K (c k) * D.a k) = D.a k := by
    rw [←mul_assoc, ←map_mul, inv_mul_cancel₀ (live k), map_one, one_mul]
  rw [cancel]

set_option maxHeartbeats 1000000 in
/-- A cubic left image that spans a three-space with a relation supported
on all five coordinates cannot have an actual degree-one left triple. -/
theorem cubicThreeSpaceNoUnitProjection (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 3) (rank : finrank ℂ (Submodule.span ℂ (Set.range D.a)) = 4)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (relation : ∑ i, c i • D.a i = 0)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s) :
    finrank (pairedField D I) K * s ≠ 1 := by
  classical
  intro unit
  obtain ⟨ρ,σ,τ,π,step,hc,_,action⟩ := branchFiveCycle D
  obtain ⟨i,j,ij,hi,hj⟩ := cubicCycleTwoOmitted I
  let x := ρ.symm i
  let d := ρ.symm j - x
  have toJ : x+d = ρ.symm j := by simp [d]
  have dn : d ≠ 0 := by
    intro zero
    have same : ρ.symm i = ρ.symm j := by simpa only [x,zero,add_zero] using toJ
    exact ij (ρ.symm.injective same)
  let e₀ : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun p => ρ (x+p*d))
    ((Finite.injective_iff_bijective).mp
      (ρ.injective.comp ((add_right_injective x).comp (fiveMultiplicationInjective d dn))))
  have next (p : Fin 5) : e₀ (p+1) = ρ (ρ.symm j+p*d) := by
    change ρ (x+(p+1)*d) = _
    rw [add_mul, one_mul, ← add_assoc, add_right_comm x (p*d) d, toJ]
  let a (p : Fin 5) := algebraMap ℂ K (c (e₀ p)) * D.a (e₀ p)
  have sum : (∑ p, a p) = 0 := by
    simpa only [a, Algebra.smul_def] using
      (Equiv.sum_comp e₀ (fun i => c i • D.a i)).trans relation
  let y := cubicCyclePrefix a
  let orbit : ℕ → (Fin 3 ↪ Fin 5) := Nat.rec I fun _ J => J.trans π.toEmbedding
  have missOrbit (w : Fin 5) (hw : ρ w ∉ Set.range I) (n : ℕ) :
      ρ (w+(n : Fin 5)) ∉ Set.range (orbit n) := by
    induction n with
    | zero => simpa [orbit] using hw
    | succ n ih =>
      rintro ⟨u,eq⟩
      have moved : π (orbit n u) = ρ ((w+(n : Fin 5))+1) := by
        simpa [orbit,Nat.cast_succ,add_assoc] using eq
      exact ih ⟨u,π.injective (moved.trans (step _).symm)⟩
  have orbitUnit (n : ℕ) : ∃ Q : BiPoly 3, birationalSection D (orbit n) Q l 1 := by
    induction n with
    | zero =>
      have hs : s = 1 := Nat.eq_one_of_mul_eq_one_left unit
      have hk : finrank (pairedField D I) K = 1 := by simpa [hs] using unit
      exact ⟨P,hs ▸ cut,IntermediateField.finrank_eq_one_iff_eq_top.mp hk⟩
    | succ n ih =>
      obtain ⟨Q,hQ⟩ := ih
      exact ⟨_,conjugateBirationalSection D (orbit n) Q hQ π (Equiv.refl _) σ τ hc
        (fun i => (action i).1) (fun i => (action i).2.1) (fun i => (action i).2.2)⟩
  have generators (p : Fin 5) :
      ∃ G : P₄, G ≠ 0 ∧ G.IsHomogeneous 3 ∧
        (∀ Q : P₄, fibreCentreRayMap y Q = 0 ↔ G ∣ Q) ∧
        ∀ z : Fin 4 → ℂ, (aeval (fun i => Polynomial.C (z i) +
          Polynomial.C (cubicCycleDirection p i)*Polynomial.X) G).natDegree ≤ 1 := by
    let n := (p*d).val
    let J := orbit n
    have first : e₀ p ∉ Set.range J := by
      change ρ (x+p*d) ∉ Set.range J
      simpa only [J,n,Fin.cast_val_eq_self] using missOrbit x (by simpa [x] using hi) n
    have second : e₀ (p+1) ∉ Set.range J := by
      rw [next]
      simpa only [J,n,Fin.cast_val_eq_self] using missOrbit (ρ.symm j) (by simpa using hj) n
    let U := cubicCycleWithOmitted J (e₀ p) first
    let e := U.trans e₀.symm.toEmbedding
    have away (k : Fin 3) : e k.succ ≠ p ∧ e k.succ ≠ p+1 := by
      change e₀.symm (J k) ≠ p ∧ e₀.symm (J k) ≠ p+1
      exact ⟨fun eq => first ⟨k,e₀.symm_apply_eq.mp eq⟩,
        fun eq => second ⟨k,e₀.symm_apply_eq.mp eq⟩⟩
    have missed : p+1 ∉ Set.range e := by
      rintro ⟨k,hk⟩
      refine Fin.cases ?_ (fun t => ?_) k hk
      · intro eq
        exact fiveStepNe p ((e₀.symm_apply_apply p).symm.trans eq)
      · exact (away t).2
    obtain ⟨R,hm,irred,ker⟩ := cubicThreeSpaceEquation D full degree rank U
    obtain ⟨Q,bir⟩ := orbitUnit n
    have one : finrank (pairedField D J) K * 1 = 1 := by
      rw [mul_one]
      exact IntermediateField.finrank_eq_one_iff_eq_top.mpr bir.2
    have cases : D.a ∘ U = (fun i : Fin 4 => Fin.cases (D.a (e₀ p)) (D.a ∘ J) i) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have linear : R.degreeOf 0 ≤ 1 :=
      cubicThreeSpaceUnitProjectionDegree D full J (e₀ p) bir.1 one R (by
        simpa only [← cases] using ker)
    let A : P₄ →ₐ[ℂ] P₄ := aeval (cubicCycleChart (c ∘ e₀) e)
    obtain ⟨inj,surj⟩ := cubicCycleChartBijective (c ∘ e₀) (fun i => live _) e (p+1) missed
    have changed := cubicCycleConeMap D c live e₀ a (fun _ => rfl) sum e
    have coord : D.a ∘ e₀ ∘ e = D.a ∘ U := by
      funext i
      simp [e,Function.comp_def]
    rw [coord] at changed
    refine ⟨A R,(map_ne_zero_iff A inj).mpr irred.ne_zero,
      hm.aeval _ (cubicCycleChartHomogeneous _ _),?_,cubicCycleChartLine _ _ _ away R linear⟩
    intro W
    obtain ⟨W,rfl⟩ := surj W
    change ((fibreCentreRayMap y).comp A) W = 0 ↔ A R ∣ A W
    rw [changed,ker]
    constructor
    · exact fun dvd => map_dvd A dvd
    · rintro ⟨q,eq⟩
      obtain ⟨q,rfl⟩ := surj q
      exact ⟨q,inj (eq.trans (map_mul A R q).symm)⟩
  obtain ⟨F,nz,hom,kernel,_⟩ := generators 0
  have line (p : Fin 5) (z : Fin 4 → ℂ) :
      (aeval (fun i => Polynomial.C (z i) +
        Polynomial.C (cubicCycleDirection p i)*Polynomial.X) F).natDegree ≤ 1 := by
    obtain ⟨G,gn,gh,ker,gl⟩ := generators p
    obtain ⟨D',eq⟩ := (ker F).mp ((kernel F).mpr dvd_rfl)
    have nzD : D' ≠ 0 := fun zero => nz (by rw [eq,zero,mul_zero])
    have deg := congrArg totalDegree eq
    rw [hom.totalDegree nz,totalDegree_mul_of_isDomain gn nzD,gh.totalDegree gn] at deg
    have hb := totalDegree_eq_zero_iff_eq_C.mp (show D'.totalDegree = 0 by omega)
    rw [eq,hb,map_mul,aeval_C,Polynomial.algebraMap_apply]
    exact Polynomial.natDegree_mul_le.trans (by simpa using gl z)
  exact nz (cubicFiveCycleCoefficients F hom
    (fun i z => by
      have h : cubicCycleDirection i.castSucc = (Pi.single i (1 : ℂ) : Fin 4 → ℂ) :=
        Fin.lastCases_castSucc i
      simpa only [h] using line i.castSucc z)
    (fun z => by
      have h : cubicCycleDirection (Fin.last 4) = (fun _ => (-1 : ℂ)) := Fin.lastCases_last
      simpa only [h] using line (Fin.last 4) z))

/-- In the common-coordinate-curve case, every small triple has
degree exactly two once the left weight is three. -/
theorem cubicLeftAllQuadraticOfCommonCurve (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (i j : Fin 5) (ij : i ≠ j)
    (curve : 1 < OAI.QuarticPowerFree.affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}))
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s)
    (small : finrank (pairedField D I) K * s ≤ 2) :
    finrank (pairedField D I) K * s = 2 := by
  obtain ⟨rank,c,live,relation⟩ := cubicCommonPairSpan D full mixed three I cut small i j ij curve
  have degree := (cubicLeftProjectionImage D full mixed three I cut small).2
  have ne := cubicThreeSpaceNoUnitProjection D full degree rank c live relation I cut
  let _ : FiniteDimensional (surfaceRatioField (D.a ∘ I)) K :=
    (surfaceLeftTripleFinite D full I).1
  have positive : 0 < finrank (pairedField D I) K*s := by
    rw [← pairedLeftProjectionRank D full I cut]
    exact Module.finrank_pos
  omega

end
end SquareFreeQuintic
