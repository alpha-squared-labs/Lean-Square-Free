/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeAffinePrimes
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

/-! Restoring two pivot scales and localizing at the generic prime of an affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
local notation "A₈" => MvPolynomial (Fin 8) ℂ
local notation "S₂" => MvPolynomial Bool A₈

/-- The cone variables are the normalized chart coordinates times the two scale variables. -/
def coneAffineScale (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) : BiPoly 5 →+* S₂ :=
  coneScaleEval (fibreBoundaryAffineBlock p (idx ∘ Sum.inl)) (fibreBoundaryAffineBlock q (idx ∘ Sum.inr))

private theorem chartMonomial (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    {F : BiPoly 5} {a b : ℕ} (deg : bidegree F a b) :
    coneAffineScale p q idx F=C (coneAffineDehom p q idx F)*X false^a*X true^b := by
  let d := Finsupp.single false a + Finsupp.single true b
  rw [coneAffineScale,scale_homogeneous _ _ _ d (by simpa [d] using deg)]
  rw [show d=Finsupp.single false a + Finsupp.single true b from rfl,monomial_add_single,←C_mul_X_pow_eq_monomial]
  rfl

/-- The affine prime extended to the polynomial ring in both scales
contracts to its bihomogeneous closure. This equality holds for every ideal. -/
theorem coneAffineScaleComap (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) :
    (Q.map (C : A₈ →+* S₂)).comap (coneAffineScale p q idx)=coneAffineClosure p q idx Q := by
  let π := Ideal.Quotient.mk Q
  have ker : Q.map (C : A₈ →+* S₂)=RingHom.ker (MvPolynomial.map (σ := Bool) π) := by rw [MvPolynomial.ker_map,Ideal.mk_ker]
  rw [ker,RingHom.comap_ker]
  apply congrArg RingHom.ker
  apply ringHom_ext
  · intro c
    simp [coneAffineScale,coneScaleEval,π,IsScalarTower.algebraMap_apply ℂ A₈ (A₈ ⧸ Q)]
  · rintro (i|i) <;> simp [coneAffineScale,coneScaleEval,π]

private theorem clearScales (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (H : S₂) :
    let f := coneAffineScale p q idx
    let w := (X (.inl p)*X (.inr q) : BiPoly 5)
    ∃ (n : ℕ) (r : BiPoly 5), f r=f w^n*H := by
  intro f w
  let v : Bool → BiPoly 5 := fun b => if b then X (.inr q) else X (.inl p)
  have fv (b : Bool) : f (v b)=X b := by cases b <;> simp [v,f,coneAffineScale,coneScaleEval,fibreBoundaryAffineBlock]
  have fw : f w=X false*X true := by change f (v false*v true)=_; rw [map_mul,fv,fv]
  induction H using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨n,F,deg,val⟩ := coneAffineHomogeneousLift p q idx c
    exact ⟨n,F,by rw [show f F=_ from chartMonomial p q idx deg,val,fw,mul_pow]; ring⟩
  | add H G ih jh =>
    obtain ⟨n,r,er⟩ := ih
    obtain ⟨m,s,es⟩ := jh
    exact ⟨n+m,w^m*r+w^n*s,by rw [map_add,map_mul,map_mul,map_pow,map_pow,er,es,pow_add]; ring⟩
  | mul_X H b ih =>
    obtain ⟨n,r,er⟩ := ih
    exact ⟨n,r*v b,by rw [map_mul,er,fv,mul_assoc]⟩

private theorem localBijective {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (inject : Function.Injective f) (Q : Ideal S) [Q.IsPrime] (w : R)
    (nw : f w∉Q) (clear : ∀ z : S, ∃ (n : ℕ) (r : R), f r=f w^n*z) :
    let P := Q.comap f
    Function.Bijective (Localization.localRingHom P Q f rfl) := by
  intro P
  let U := Localization.AtPrime P
  let V := Localization.AtPrime Q
  refine ⟨IsLocalization.map_injective_of_injective' (S := S) (M := P.primeCompl) (Rₘ := U) (Sₘ := V) (N := Q.primeCompl) (f := f) (fun _ h => h) (show (0:S)∉Q.primeCompl from fun h => h Q.zero_mem) inject,?_⟩
  intro z
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl z
  obtain ⟨n,b,eb⟩ := clear a
  obtain ⟨m,c,ec⟩ := clear s.val
  have good (i : ℕ) : f w^i∉Q := Q.primeCompl.pow_mem nw _
  have denom : c*w^n∈P.primeCompl := by
    change f (c*w^n)∉Q
    rw [map_mul,map_pow,ec]
    exact Ideal.IsPrime.mul_notMem inferInstance (Ideal.IsPrime.mul_notMem inferInstance (good _) s.property) (good _)
  refine ⟨IsLocalization.mk' U (b*w^m) ⟨_,denom⟩,?_⟩
  rw [Localization.localRingHom_mk',IsLocalization.mk'_eq_iff_eq']
  apply congrArg (algebraMap S V)
  change f (b*w^m)*s.val=a*f (c*w^n)
  rw [map_mul,map_mul,map_pow,map_pow,eb,ec]; ring

theorem coneAffineScalePrime (Q : Ideal A₈) [Q.IsPrime] : (Q.map (C : A₈ →+* S₂)).IsPrime := by
  have e : Q.map (C : A₈ →+* S₂)=RingHom.ker (MvPolynomial.map (σ := Bool) (Ideal.Quotient.mk Q)) := by
    rw [MvPolynomial.ker_map,Ideal.mk_ker]
  rw [e]
  exact RingHom.ker_isPrime _

/-- On the generic prime over a chart prime the two-scale substitution
induces an isomorphism of local rings. A single pivot product clears every denominator. -/
theorem coneAffineLocalBijective (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) [Q.IsPrime] :
    let f := coneAffineScale p q idx
    let T := Q.map (C : A₈ →+* S₂)
    letI : T.IsPrime := coneAffineScalePrime Q
    Function.Bijective (Localization.localRingHom (T.comap f) T f rfl) := by
  intro f T
  let _ : T.IsPrime := coneAffineScalePrime Q
  let w := (X (.inl p)*X (.inr q) : BiPoly 5)
  have hom : (⊥ : Ideal (BiPoly 5)).IsHomogeneous (coneDegreeSpace 5) := Ideal.IsHomogeneous.bot _
  have recov := (coneAffinePrimeRecovery ⊥ hom p q idx (by simp)
    (by simp) ).2
  rw [Ideal.map_bot] at recov
  have k := coneAffineScaleComap p q idx ⊥
  rw [Ideal.map_bot,←RingHom.ker_eq_comap_bot,recov] at k
  apply localBijective f ((RingHom.injective_iff_ker_eq_bot f).mpr k) T w _ (clearScales p q idx)
  change f w∉Q.map C
  rw [←Ideal.mk_ker (I := Q),←MvPolynomial.ker_map]
  change MvPolynomial.map (Ideal.Quotient.mk Q) (f w)≠0
  simp [w,f,coneAffineScale,coneScaleEval,fibreBoundaryAffineBlock,MvPolynomial.X_ne_zero]

end
end SquareFreeQuintic
