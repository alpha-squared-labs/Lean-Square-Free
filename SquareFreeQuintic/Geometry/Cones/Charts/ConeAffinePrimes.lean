/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import Mathlib.Tactic

/-! Prime components on the double affine charts of the incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
local notation "A₈" => MvPolynomial (Fin 8) ℂ

theorem coneAffineClosurePrime (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) [Q.IsPrime] :
    (coneAffineClosure p q idx Q).IsPrime := by
  unfold coneAffineClosure
  exact RingHom.ker_isPrime _

private theorem chartValues {K : Type*} [Field K] [Algebra ℂ K] (x y : Fin 5 → K) (p q : Fin 5)
    (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (xp : x p≠0) (yq : y q≠0) :
    let e := aeval (R := ℂ) (Sum.elim (fun i => x (p.succAbove i)/x p) (fun j => y (q.succAbove j)/y q) ∘ idx.symm)
    (∀ i, x i=x p*e (fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i)) ∧
    (∀ i, y i=y q*e (fibreBoundaryAffineBlock q (idx ∘ Sum.inr) i)) := by
  intro e
  constructor
  · intro i; rcases p.eq_self_or_eq_succAbove i with rfl|⟨k,rfl⟩ <;> simp [e,fibreBoundaryAffineBlock,mul_div_cancel₀ _ xp]
  · intro i; rcases q.eq_self_or_eq_succAbove i with rfl|⟨k,rfl⟩ <;> simp [e,fibreBoundaryAffineBlock,mul_div_cancel₀ _ yq]

/-- Restoring the scales to a field-valued chart point recovers its full
bihomogeneous evaluation kernel. Both blocks may be scaled independently. -/
theorem coneAffineScaledPoint {K : Type*} [Field K] [Algebra ℂ K]
    (x y : Fin 5 → K) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (e : A₈ →ₐ[ℂ] K) (u v : K) (nu : u≠0) (nv : v≠0)
    (left : ∀ i,x i=u*e (fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i))
    (right : ∀ i,y i=v*e (fibreBoundaryAffineBlock q (idx ∘ Sum.inr) i)) :
    coneAffineClosure p q idx (RingHom.ker e.toRingHom)=RingHom.ker (coneScaleEval x y) := by
  let Q := RingHom.ker e.toRingHom
  let P := coneAffineClosure p q idx Q
  have gen {a b : ℕ} {F : BiPoly 5} (deg : bidegree F a b) :
      F∈P ↔ F∈RingHom.ker (coneScaleEval x y) := by
    rw [show P=coneAffineClosure p q idx Q from rfl,closureDegreeMem _ _ _ _ deg,scaleDegreeMem _ _ deg]
    change e (coneAffineDehom p q idx F)=0 ↔ _
    rw [dehomEval,funext left,funext right,bidegreeEvalScale F deg]
    simp [nu,nv,Function.comp_def]
  exact le_antisymm (homogeneousLe (coneScaleKernelHomogeneous _ _) fun _ _ _ d => (gen d).mp)
    (homogeneousLe (coneScaleKernelHomogeneous _ _) fun _ _ _ d => (gen d).mpr)

/-- A homogeneous prime avoiding both pivots dehomogenizes to a prime. Its
closure is the original prime, so the affine ratios lose no homogeneous equations. -/
theorem coneAffinePrimeRecovery (P : Ideal (BiPoly 5)) [P.IsPrime] (hom : P.IsHomogeneous (coneDegreeSpace 5))
    (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (lp : X (.inl p)∉P) (rq : X (.inr q)∉P) :
    let Q := P.map (coneAffineDehom p q idx).toRingHom
    Q.IsPrime ∧ coneAffineClosure p q idx Q=P := by
  intro Q
  let S := BiPoly 5 ⧸ P
  let K := FractionRing S
  let ev := (IsScalarTower.toAlgHom ℂ S K).comp (Ideal.Quotient.mkₐ ℂ P)
  let x (i : Fin 5) := ev (X (.inl i))
  let y (i : Fin 5) := ev (X (.inr i))
  have vanish (F : BiPoly 5) : ev F=0 ↔ F∈P := by
    change algebraMap S K (Ideal.Quotient.mk P F)=0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective S K),Ideal.Quotient.eq_zero_iff_mem]
  have same : (aeval (R := ℂ) (Sum.elim x y))=ev := by apply algHom_ext; rintro (i|i) <;> simp [x,y]
  have test {F : BiPoly 5} {a b : ℕ} (deg : bidegree F a b) : F ∈ RingHom.ker (coneScaleEval x y) ↔ F∈P := by
    rw [scaleDegreeMem _ _ deg,same]; exact vanish _
  have eqn : RingHom.ker (coneScaleEval x y)=P := le_antisymm
    (homogeneousLe (coneScaleKernelHomogeneous _ _) fun _ _ _ d => (test d).mp)
    (homogeneousLe hom fun _ _ _ d => (test d).mpr)
  have xp : x p≠0 := mt (vanish _).mp lp
  have yq : y q≠0 := mt (vanish _).mp rq
  let e := aeval (R := ℂ) (Sum.elim (fun i => x (p.succAbove i)/x p) (fun j => y (q.succAbove j)/y q) ∘ idx.symm)
  obtain ⟨left,right⟩ := chartValues x y p q idx xp yq
  have recov := (coneAffineScaledPoint x y p q idx e _ _ xp yq left right).trans eqn
  have dehom := (coneAffineClosureCorrespondence p q idx (RingHom.ker e.toRingHom)).2.1
  rw [recov] at dehom
  change Q=RingHom.ker e.toRingHom at dehom
  rw [dehom]
  exact ⟨RingHom.ker_isPrime _,recov⟩

/-- Minimal primes of any homogeneous ideal meeting the chart correspond
in both directions. No equidimensionality or reducedness is assumed. -/
theorem coneAffineMinimalPrimes (I : Ideal (BiPoly 5)) (hi : I.IsHomogeneous (coneDegreeSpace 5))
    (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) :
    let δ := (coneAffineDehom p q idx).toRingHom
    (∀ P ∈ I.minimalPrimes, X (.inl p)∉P → X (.inr q)∉P → P.map δ∈(I.map δ).minimalPrimes) ∧
    (∀ Q ∈ (I.map δ).minimalPrimes, coneAffineClosure p q idx Q∈I.minimalPrimes) := by
  intro δ
  let c := coneAffineClosure p q idx
  have prop (Q : Ideal A₈) := coneAffineClosureCorrespondence p q idx Q
  have prime (Q : Ideal A₈) [Q.IsPrime] : (c Q).IsPrime := RingHom.ker_isPrime _
  have mono {Q T : Ideal A₈} (h : Q≤T) : c Q≤c T := ((prop T).2.2 _ (prop Q).1).mpr ((prop Q).2.1.le.trans h)
  constructor
  · intro P minP lp rq
    let _ := minP.isPrime
    have ⟨pr,recov⟩ := coneAffinePrimeRecovery P (minimalHomogeneous hi minP) p q idx lp rq
    refine ⟨⟨pr,Ideal.map_mono minP.le⟩,?_⟩
    rintro Q ⟨prQ,IQ⟩ sub
    let _ := prQ
    have incl : c Q ≤ P := recov ▸ mono sub
    have back := minP.2 ⟨prime Q,((prop Q).2.2 I hi).mpr IQ⟩ incl
    exact ((prop Q).2.1 ▸ Ideal.map_mono (f := δ) back)
  · intro Q minQ
    let _ := minQ.isPrime
    have inside := ((prop Q).2.2 I hi).mpr minQ.le
    let _ := prime Q
    obtain ⟨P,minP,sub⟩ := Ideal.exists_minimalPrimes_le inside
    let _ := minP.isPrime
    have pivot {z : BiPoly 5} (unit : δ z=1) : z∉P := by
      intro hz
      have mem := Ideal.mem_map_of_mem δ (sub hz)
      rw [(prop Q).2.1,unit] at mem
      exact (Ideal.ne_top_iff_one Q).mp minQ.isPrime.ne_top mem
    have ⟨pr,recov⟩ := coneAffinePrimeRecovery P (minimalHomogeneous hi minP) p q idx
      (pivot (by simp [δ,coneAffineDehom,fibreBoundaryAffineBlock])) (pivot (by simp [δ,coneAffineDehom,fibreBoundaryAffineBlock]))
    have le : P.map δ ≤ Q := (prop Q).2.1 ▸ Ideal.map_mono sub
    have eqn := le_antisymm le (minQ.2 ⟨pr,Ideal.map_mono minP.le⟩ le)
    change c Q∈I.minimalPrimes
    rwa [show c Q=P from eqn ▸ recov]

end
end SquareFreeQuintic
