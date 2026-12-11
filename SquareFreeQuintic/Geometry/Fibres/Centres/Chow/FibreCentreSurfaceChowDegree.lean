/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreUniformProjection
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreSurfaceEquation
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreEffectiveCycle
import Mathlib.Tactic

/-! The reduced surface Chow form in the original projective coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Filter
open scoped Topology
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

private theorem chartRank (J : Ideal A₄) [J.IsPrime] (dim : affineDimension J=2) :
    Algebra.trdeg ℂ (FractionRing (A₄ ⧸ J))=2 := by
  let A := A₄ ⧸ J
  let K := FractionRing A
  have rank : Algebra.trdeg ℂ A=2 := by
    rw [←hilbert_natDegree_eq_trdeg J _ (coordinateHilbert_eventually J)]
    exact_mod_cast dim
  have alg : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  change Algebra.trdeg ℂ K=2
  rw [←trdeg_add_eq ℂ A (A := K),trdeg_eq_zero_iff.mpr alg,add_zero,rank]

/-- Every integral projective surface in five coordinates has a primitive
line-incidence equation whose Plücker degree equals its actual Hilbert
degree. The ideal equality is in the bracket algebra of the Grassmannian. -/
theorem fibreCentreSurfaceChowBounds (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I=3)
    (hom : ∀ F∈I, ∀ n, homogeneousComponent n F∈I) :
    ∃ (H : Pl) (h : ℕ), (h:ℚ)=affineDegree I ∧ H.IsHomogeneous h ∧ fibreCentreBracketMap H≠0 ∧
      fibreCentreLineIncidence I H ∧ (∀ P, P∈fibreCentreIncidenceIdeal I ↔
        ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (H*B)) ∧
      (0<h → ∀ n,h≤n →
        let r := Module.finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap)
        (hypersurfaceHilbertPolynomial 2 h).eval (n:ℚ)≤r ∧
        (r:ℚ)≤(hypersurfaceHilbertPolynomial 2 h).eval ((n+4*h^2:ℕ):ℚ)) := by
  obtain ⟨i,live⟩ := liveCoordinate I dim
  let J := fibreCentreCentredIdeal I 0 i
  let _ : J.IsPrime := RingHom.ker_isPrime _
  let K := FractionRing (A₄ ⧸ J)
  let y : Fin 5 → K := i.insertNth 1 (genericPoint J)
  have recovers : fibreCentreSurfaceIdeal y=I := fibreCentreSurfaceChartModel I hom i live
  obtain ⟨σ,q,irr,pos,kernel⟩ := fibreCentreConeChartEquation I dim hom i live
  let ρ := surfaceLabels i σ
  let t := genericPoint J (σ 3)
  let u (j : Fin 3) := genericPoint J (σ j.castSucc)
  let x := fibreCentrePointFrame t u
  let S := fibreCentreSurfaceIdeal x
  have order : y ∘ ρ=x := frameOrder i σ _
  have locus (z : Fin 5 → ℂ) : z∈zeroLocus ℂ I ↔ z ∘ ρ∈zeroLocus ℂ S := by
    rw [←recovers]
    change _ ↔ z ∘ ρ∈zeroLocus ℂ (fibreCentreSurfaceIdeal x)
    rw [←order]
    exact fibreCentreSurfaceRelabelLocus y ρ z
  obtain ⟨G,h,hG,lift,_,inc,gen⟩ := fibreCentreGlobalFromChart t u q irr kernel
  have chart := fibreCentreCentredDegree I dim hom 0 i live
  have dims (r : Fin 5) : Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom)≤2 :=
    (trdeg_le_of_injective (Ideal.kerLiftAlg _) (Ideal.kerLiftAlg_injective (fibreBoundaryBaseEvaluation x r))).trans
      ((trdeg_le_of_injective (blockField x).val (blockField x).val.injective).trans (chartRank J chart.1).le)
  have range : Set.range x=Set.range (Fin.cons 1 (genericPoint J) : Fin 5 → K) := by
    rw [←order,EquivLike.range_comp,Fin.range_cons]
    exact Fin.range_insertNth ..
  have ker : RingHom.ker (aeval (R := ℂ) (genericPoint J)).toRingHom=J := by
    ext F
    exact aeval_genericPoint_eq_zero_iff J F
  have values (n : ℕ) : fibreCentreCoordinateRank x n=fibreCentreHilbert J n := by
    rw [show fibreCentreCoordinateRank x n=fibreCentreCoordinateRank (Fin.cons 1 (genericPoint J)) n by
      exact congrArg (fun U : Set K => Module.finrank ℂ (Submodule.span ℂ U^n : Submodule ℂ K)) range,fibreCentreParallelImageHilbert,ker]
  have trueDegree : affineDegree J=affineDegree I := chart.2
  have limit : Tendsto (fun n : ℕ => (2:ℝ)*fibreCentreCoordinateRank x n/(n:ℝ)^2) atTop (𝓝 (affineDegree I:ℝ)) := by
    simpa only [values,Nat.add_zero,trueDegree] using fibreCentreShiftedHilbertLimit J chart.1 0
  have degree := fibreCentreAdaptedChowDegree t u (affineDegree I:ℝ) limit dims q irr pos kernel G h hG lift inc
  obtain ⟨hit,principal⟩ := fibreCentreRelabelHypersurface I S ρ locus G inc gen
  have bounds (positive : 0<h) (n : ℕ) (hn : h≤n) := fibreCentreUniformProjection t u dims q irr pos kernel G h positive hG lift inc n hn
  refine ⟨fibreCentreRelabel ρ G,h,by exact_mod_cast degree,fibreCentreRelabelDegree ρ G hG,?_,hit,principal,?_⟩
  swap
  · intro positive n hn
    dsimp only
    rw [fibreCentreCentredHilbert I hom 0 i live n,←values n]
    exact bounds positive n hn
  intro zero
  have all := (fibreCentreBracketFrameEq _ 0).mp (zero.trans (map_zero _).symm)
  have plain : fibreCentreBracketMap G=fibreCentreBracketMap 0 := by
    apply (fibreCentreBracketFrameEq ..).mpr
    intro v w
    have back (f : Fin 5 → ℂ) : (f ∘ ρ.symm) ∘ ρ=f := funext fun j => congrArg f (ρ.symm_apply_apply j)
    simpa only [fibreCentreRelabelValue,back,map_zero] using all (v ∘ ρ.symm) (w ∘ ρ.symm)
  exact irr.ne_zero (lift.symm.trans ((fibreCentreChartOfBracketEq plain).trans (map_zero _)))

/-- The primitive incidence equation has the exact Hilbert degree. -/
theorem fibreCentreSurfaceChowDegree (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I=3)
    (hom : ∀ F∈I, ∀ n, homogeneousComponent n F∈I) :
    ∃ (H : Pl) (h : ℕ), (h:ℚ)=affineDegree I ∧ H.IsHomogeneous h ∧ fibreCentreBracketMap H≠0 ∧
      fibreCentreLineIncidence I H ∧ ∀ P, P∈fibreCentreIncidenceIdeal I ↔
        ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) := by
  obtain ⟨H,h,degree,hH,nz,inc,principal,_⟩ := fibreCentreSurfaceChowBounds I dim hom
  exact ⟨H,h,degree,hH,nz,inc,principal⟩

/-- For the normalized field point of a moving surface, the projected
degree is exactly the degree of its reduced global Chow form. -/
theorem fibreCentreProjectedChowForm {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) (e : ℕ) (positive : 0<e) (surf : projectedDegree x 2 e) :
    ∃ H : Pl,H.IsHomogeneous e ∧ fibreCentreBracketMap H≠0 ∧ fibreCentreLineIncidence (fibreCentreSurfaceIdeal x) H ∧
      ∀ P, P∈fibreCentreIncidenceIdeal (fibreCentreSurfaceIdeal x) ↔
        ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) := by
  obtain ⟨dim,degree⟩ := fibreCentreProjectedConeDegree x one e positive surf
  obtain ⟨H,h,eqn,hom,nz,inc,gen⟩ := fibreCentreSurfaceChowDegree _ dim (fibreCentreSurfaceHomogeneous x)
  have he : h=e := by exact_mod_cast eqn.trans degree
  exact ⟨H,he ▸ hom,nz,inc,gen⟩

end
end SquareFreeQuintic
