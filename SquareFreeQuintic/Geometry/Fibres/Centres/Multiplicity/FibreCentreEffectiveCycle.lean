/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreComponentJets
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreMovingMultiplicityDrop
import Mathlib.Tactic

/-! Construct the centre multiplicity from the actual surface component ideals. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree Fin.NatCast
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem liveCoordinate (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I=3) :
    ∃ i,genericPoint I i≠0 := by
  by_contra! allZero
  let g := aeval (R := ℂ) (0 : Fin 5 → ℂ)
  let K := FractionRing (A₅ ⧸ I)
  have ev : (Algebra.ofId ℂ K).comp g=aeval (genericPoint I) := by
    apply algHom_ext
    intro j
    simp [g,allZero]
  have ideal : I=RingHom.ker g.toRingHom := by
    ext F
    rw [←aeval_genericPoint_eq_zero_iff I F,←ev]
    change algebraMap ℂ K (g F)=0 ↔ g F=0
    exact map_eq_zero_iff _ (algebraMap ℂ K).injective
  have onto : Function.Surjective g := fun c => ⟨C c,by simp [g]⟩
  let _ : (RingHom.ker g.toRingHom).IsPrime := RingHom.ker_isPrime _
  have dim0 : affineDimension (RingHom.ker g.toRingHom)=0 := by
    let E := Ideal.quotientKerAlgEquivOfSurjective onto
    have h := (hilbert_natDegree_eq_trdeg _ _ (coordinateHilbert_eventually (RingHom.ker g.toRingHom))).trans E.trdeg_eq
    rw [trdeg_eq_zero (R := ℂ) (A := ℂ)] at h
    exact_mod_cast h
  rw [ideal,dim0] at dim
  contradiction

/-- For an effective surface cycle whose form degrees are the Hilbert
degrees of its components, its centred chart multiplicity exists as a
natural number, computed by the actual truncated local algebras. -/
theorem fibreCentreEffectiveMultiplicity {κ : Type} [Fintype κ] {Q : MvPolynomial FibreCentrePluckerIndex ℂ}
    (Z : FibreCentreSurfaceCycle κ Q) (positive : ∀ a,0<Z.weight a)
    (degree : ∀ a,affineDegree (Z.ideal a)=(Z.degree a:ℚ)) (o : Fin 5 → ℂ) :
    ∃ mo : ℕ,fibreCentreCycleMultiplicity Z o mo := by
  let _ : ∀ a,(Z.ideal a).IsPrime := Z.prime
  choose i live using fun a => liveCoordinate (Z.ideal a) (Z.dimension a)
  let J (a : κ) := fibreCentreCentredIdeal (Z.ideal a) o (i a)
  have charts (a) := fibreCentreCentredDegree (Z.ideal a) (Z.dimension a) (Z.homogeneous a) o (i a) (live a)
  let _ : ∀ a,(J a).IsPrime := fun _ => RingHom.ker_isPrime _
  choose μ jets using fun a => fibreCentreComponentJets (J a) (charts a).1
  refine ⟨∑ a,Z.weight a*μ a,i,fun a => (μ a:ℝ),positive,live,fun a => ⟨(charts a).1,(charts a).2.trans (degree a),jets a⟩,?_⟩
  push_cast
  rfl

/-- For a prescribed nonzero limit of homogeneous incidence forms,
a positive decomposition with the true component degrees supplies the
local multiplicity and bounds every value computed by the component jets. -/
theorem fibreCentreEffectiveLimitBound {κ : Type} [Fintype κ]
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)] (x : ∀ n,Fin 5 → K n)
    (unit : ∀ n j,x n j≠0) (e : ℕ) (surf : ∀ n,projectedDegree (x n) 2 e)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (deg : ∀ n,(P n).val.IsHomogeneous e) (inc : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x n)) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (degree : Q.val.IsHomogeneous e) (live : ∃ v w : Fin 5 → ℂ,
      eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) Q.val≠0)
    (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
    (pivot : ∀ i j, 0 < m i j → ∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) (ρ i)
      {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j))
    (Z : FibreCentreSurfaceCycle κ Q.val) (positive : ∀ a,0<Z.weight a)
    (trueDegree : ∀ a,affineDegree (Z.ideal a)=(Z.degree a:ℚ)) (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0) :
    (∃ mo,fibreCentreCycleMultiplicity Z o mo) ∧
      ∀ mo,fibreCentreCycleMultiplicity Z o mo → mo≤e ∧ (e < ∑ j,∑ i,m i j → mo<e) :=
  ⟨fibreCentreEffectiveMultiplicity Z positive trueDegree o,
    fibreCentreLimitMultiplicityDrop K x unit e surf P Q deg inc conv degree live ρ m pivot Z o ou⟩

end
end SquareFreeQuintic
