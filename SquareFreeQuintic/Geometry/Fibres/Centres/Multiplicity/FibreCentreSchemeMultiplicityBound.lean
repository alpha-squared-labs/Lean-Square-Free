/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreLimitSchemeCycle
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreMovingHilbertIdeal
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import Mathlib.Tactic

/-! The strict centre estimate on the fundamental cycle of the flat limit. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree Fin.NatCast
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The actual top primes and generic multiplicities of the limit scheme
give a cycle of degree e. At every centre with nonzero coordinates, its
multiplicity exists and is strictly less than e when the ten weights are heavy. -/
def fibreCentreSchemeCentreBound (J : Ideal A) (Q : Pl) (e : ℕ) (m : Fin 5 → Fin 2 → ℕ) : Prop :=
  ∃ (T : Finset (PrimeSpectrum A)) (Z : FibreCentreSurfaceCycle T Q),
    (∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
    (∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
      0<Z.weight p ∧ (Z.degree p:ℚ)=affineDegree p.val.asIdeal) ∧
    (∑ p,Z.weight p*Z.degree p)=e ∧
    ∀ o : Fin 5 → ℂ,(∀ j,o j≠0) → (∃ mo,fibreCentreCycleMultiplicity Z o mo) ∧
      ∀ mo,fibreCentreCycleMultiplicity Z o mo → mo≤e ∧ (e<∑ j,∑ i,m i j → mo≤e-1)

/-- The estimate for any prescribed full-degree limit and persistent weight
profile, with its original ideals and nonreduced multiplicities. -/
theorem fibreCentrePrescribedCentreBound (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0<e) (surf : ∀ n,projectedDegree (D n).a 2 e)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (forms : ∀ n,(P n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (fibreCentreSurfaceIdeal (D n).a) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (hq : Q.val.IsHomogeneous e) (live : ∃ v w : Fin 5 → ℂ,eval (fibreCentreMinors v w) Q.val≠0)
    (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ) (pivot : ∀ i j, 0 < m i j → ∀ᶠ n in atTop,
      fibreBoundaryPivotWeight (D n).a (ρ i) {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) :
    let J := fibreCentreCoefficientIdeal (fun n => fibreCentreSurfaceIdeal (D n).a)
    affineDimension J=3 → affineDegree J=(e:ℚ) → fibreCentreSchemeCentreBound J Q.val e m := by
  classical
  intro J dimJ degJ
  let I (n) := fibreCentreSurfaceIdeal (D n).a
  let _ : ∀ n,(I n).IsPrime := fun _ => RingHom.ker_isPrime _
  have dims (n) := fibreCentreProjectedConeDegree (D n).a (D n).normalized.1 e he (surf n)
  obtain ⟨T,Z,top,data⟩ := fibreCentreLimitSchemeCycle I (fun n => fibreCentreSurfaceHomogeneous _) (fun n => (dims n).1)
    e (fun n => (dims n).2) P Q (fun n => (forms n).1) (fun n => (forms n).2) conv hq live dimJ degJ
  have pos (p : T) : 0<Z.weight p := by
    have h := localPositive p.val ((top _).mp p.property).1
    rw [←(data p).2.1] at h
    exact_mod_cast h
  refine ⟨T,Z,top,fun p => ⟨(data p).1,(data p).2.1,pos p,(data p).2.2⟩,
    fibreCentreCycleProductDegree _ e hq Z live,?_⟩
  intro o ou
  obtain ⟨existsMo,bounds⟩ := fibreCentreEffectiveLimitBound K (fun n => (D n).a) (fun n j => ((D n).unitCoords j).1)
    e surf P Q (fun n => (forms n).1) (fun n => (forms n).2) conv hq live ρ m pivot Z pos
    (fun p => (data p).1 ▸ (data p).2.2.symm) o ou
  refine ⟨existsMo,fun mo hm => ⟨(bounds mo hm).1,fun heavy => ?_⟩⟩
  have drop := (bounds mo hm).2 heavy
  omega

/-- From just the prime-side surface branches of fixed positive degree:
choose one subsequence with fixed line weights, a full Hilbert limit, and
the strict centre estimate on its actual fundamental cycle. -/
theorem fibreCentreMovingCentreBound (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0<e) (surf : ∀ n,projectedDegree (D n).a 2 e) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
      (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      let I := fun n => fibreCentreSurfaceIdeal (D (k n)).a
      let J := fibreCentreCoefficientIdeal I
      StrictMono k ∧ (∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ n,(P n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (I n) (P n).val) ∧
      (∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      Q.val.IsHomogeneous e ∧ (∃ v w : Fin 5 → ℂ,eval (fibreCentreMinors v w) Q.val≠0) ∧
      (∀ b,∀ᶠ n in atTop,fibreCentreHilbert (I n) b=fibreCentreHilbert J b) ∧
      affineDimension J=3 ∧ affineDegree J=(e:ℚ) ∧ fibreCentreSchemeCentreBound J Q.val e m := by
  obtain ⟨k,ρ,m,P,Q,incr,pivot,forms,conv,hq,live,_,hilb,dim,deg,_,_⟩ := fibreCentreMovingHilbertIdeal K D e he surf
  refine ⟨k,ρ,m,P,Q,incr,pivot,forms,conv,hq,live,hilb,dim,deg,?_⟩
  exact fibreCentrePrescribedCentreBound (fun n => K (k n)) (fun n => D (k n)) e he (fun n => surf (k n))
    P Q forms conv hq live ρ m (fun i j _ => Filter.Eventually.of_forall (fun n => pivot n i j)) dim deg

end
end SquareFreeQuintic
