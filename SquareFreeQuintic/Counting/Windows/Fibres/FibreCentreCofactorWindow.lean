/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.FibreCentreMovingWindow
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import Mathlib.Tactic

/-! The half-slope cofactor row with the actual centre bound supplied by the limit scheme. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ

/-- On a sequence of actual cofactor surfaces, choose the common Hilbert and
Chow limit. Its cycle bounds the multiplicity by e at every all-nonzero
centre, giving the half-slope threshold on every member at positive multiplicity. -/
theorem fibreCentreCofactorMovingWindow (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0<e) (surf : ∀ n,projectedDegree (D n).b 2 e)
    (d : ℕ → ℕ → ℕ) (dim : ∀ n,Algebra.trdeg ℂ (K n)=3) (mixed : ∀ n,MixedDegrees (D n) 3 (d n)) :
    ∃ (k : ℕ → ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
      (T : Finset (PrimeSpectrum A)) (Z : FibreCentreSurfaceCycle T Q.val),
      let I := fun n => fibreCentreSurfaceIdeal (D (k n)).b
      let J := fibreCentreCoefficientIdeal I
      StrictMono k ∧ (∀ n,(P n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (I n) (P n).val) ∧
      (∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      (∀ b,∀ᶠ n in atTop,fibreCentreHilbert (I n) b=fibreCentreHilbert J b) ∧
      (∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      (∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
        0<Z.weight p ∧ (Z.degree p:ℚ)=affineDegree p.val.asIdeal) ∧
      (∑ p,Z.weight p*Z.degree p)=e ∧
      ∀ o : Fin 5 → ℂ,(∀ j,o j≠0) → (∃ mo,fibreCentreCycleMultiplicity Z o mo) ∧
        ∀ mo,fibreCentreCycleMultiplicity Z o mo → mo≤e ∧ (0 < mo → ∀ n,
          (2/3:ℝ)/(mixedVolume 3 (d (k n)) 1 (1/2))^(1/3:ℝ)-(0.15605^2/mo)^(1/3:ℝ)<0.0652) := by
  classical
  choose R hR _ inc _ using fun n => fibreCentreProjectedChowForm (D n).b (D n).normalized.2 e he (surf n)
  obtain ⟨a,P,Q,ma,forms,conv,hq,live⟩ := fibreCentreSurfaceChowSubsequence K (fun n => (D n).b)
    (fun n j => ((D n).unitCoords j).2) e surf R hR inc
  let H (n) := fibreCentreSurfaceIdeal (D (a n)).b
  obtain ⟨b,mb,_,hilb⟩ := fibreCentreHilbertLimit H (fun n => fibreCentreSurfaceHomogeneous _)
  let k := a ∘ b
  let I := H ∘ b
  let J := fibreCentreCoefficientIdeal I
  let _ : ∀ n,(I n).IsPrime := fun _ => RingHom.ker_isPrime _
  have hom (n) : ∀ f∈I n,∀ j,homogeneousComponent j f∈I n := fibreCentreSurfaceHomogeneous _
  have geo (n) := fibreCentreProjectedConeDegree (D (k n)).b (D (k n)).normalized.2 e he (surf _)
  have geoJ := fibreCentreHilbertDegreeLimit I hom e he (fun n => (geo n).1) (fun n => (geo n).2) J hilb
  have limit (s) := (conv s).comp mb.tendsto_atTop
  obtain ⟨T,Z,top,data⟩ := fibreCentreLimitSchemeCycle I hom (fun n => (geo n).1) e (fun n => (geo n).2)
    (P ∘ b) Q (fun n => (forms (b n)).1) (fun n => (forms (b n)).2) limit hq live geoJ.1 geoJ.2
  have pos (p : T) : 0<Z.weight p := by
    have h := localPositive p.val ((top _).mp p.property).1
    rw [←(data p).2.1] at h
    exact_mod_cast h
  have total := fibreCentreCycleProductDegree _ e hq Z live
  refine ⟨k,P ∘ b,Q,T,Z,ma.comp mb,fun n => forms (b n),limit,hilb,top,
    fun p => ⟨(data p).1,(data p).2.1,pos p,(data p).2.2⟩,total,?_⟩
  intro o ou
  refine ⟨fibreCentreEffectiveMultiplicity Z pos (fun p => (data p).1 ▸ (data p).2.2.symm) o,?_⟩
  intro mo hm
  have le := (fibreCentreCycleJetBound Z o ou mo e 0 total hm (fun _ => Nat.zero_le _)).1
  exact ⟨le,fun liveMo n => cofactorBranchFibreWindow (D (k n)) e (d (k n)) (dim _) (mixed _) (surf _) he
    mo (by exact_mod_cast liveMo) (by exact_mod_cast le)⟩

/-- The cofactor subsequence supplies the dimension and scheme bound
used by the Taylor estimate, on the same limit as the numerical window row. -/
theorem fibreCentreCofactorTaylorInput (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0 < e) (surf : ∀ n,projectedDegree (D n).b 2 e)
    (d : ℕ → ℕ → ℕ) (dim : ∀ n,Algebra.trdeg ℂ (K n) = 3) (mixed : ∀ n,MixedDegrees (D n) 3 (d n)) :
    ∃ (k : ℕ → ℕ) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      let I := fun n => fibreCentreSurfaceIdeal (D (k n)).b
      let J := fibreCentreCoefficientIdeal I
      StrictMono k ∧ affineDimension J = 3 ∧ affineDegree J = (e:ℚ) ∧
        (∀ b, ∀ᶠ n in atTop, fibreCentreHilbert (I n) b = fibreCentreHilbert J b) ∧
        fibreCentreSchemeCentreBound J Q.val e (fun _ _ => 0) := by
  obtain ⟨k,_,Q,T,Z,hk,_,_,hilb,top,data,total,centre⟩ := fibreCentreCofactorMovingWindow K D e he surf d dim mixed
  let I (n : ℕ) := fibreCentreSurfaceIdeal (D (k n)).b
  let J := fibreCentreCoefficientIdeal I
  let _ : ∀ n,(I n).IsPrime := fun _ => RingHom.ker_isPrime _
  have hom (n) : ∀ p ∈ I n, ∀ j, homogeneousComponent j p ∈ I n := fibreCentreSurfaceHomogeneous _
  have geo (n) := fibreCentreProjectedConeDegree (D (k n)).b (D (k n)).normalized.2 e he (surf (k n))
  have limit := fibreCentreHilbertDegreeLimit I hom e he (fun n => (geo n).1) (fun n => (geo n).2) J hilb
  refine ⟨k,Q,hk,limit.1,limit.2,hilb,⟨T,Z,top,data,total,?_⟩⟩
  intro o unit
  obtain ⟨existsMo,bounds⟩ := centre o unit
  exact ⟨existsMo,fun mo hm => ⟨(bounds mo hm).1,by simp⟩⟩

end
end SquareFreeQuintic
