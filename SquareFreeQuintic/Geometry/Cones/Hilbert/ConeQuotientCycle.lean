/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic

/-! The leading Hilbert contribution of a bihomogeneous quotient along a ray. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem minimalHomogeneous {h : ℕ} {I P : Ideal (BiPoly h)}
    (hom : I.IsHomogeneous (coneDegreeSpace h)) (minimal : P ∈ I.minimalPrimes) :
    P.IsHomogeneous (coneDegreeSpace h) := by
  let A : (ℤ ×ₗ ℤ) → Submodule ℂ (BiPoly h) := fun d => coneDegreeSpace h (ofLex d)
  let _ : GradedAlgebra A := MvPolynomial.weightedGradedAlgebra (R := ℂ) coneBlockWeight
  have hi : I.IsHomogeneous A := hom
  have below : I ≤ (P.homogeneousCore A).toIdeal := by
    calc I = (I.homogeneousCore A).toIdeal := hi.toIdeal_homogeneousCore_eq_self.symm
         _ ≤ _ := Ideal.homogeneousCore_mono A minimal.le
  have eqn := le_antisymm (P.toIdeal_homogeneousCore_le A)
    (minimal.2 ⟨minimal.isPrime.homogeneousCore,below⟩ (P.toIdeal_homogeneousCore_le A))
  exact (Ideal.IsHomogeneous.iff_eq A P).mpr eqn

private theorem dimensionAntitone {h : ℕ} {P Q : Ideal (BiPoly h)} (le : P ≤ Q) (d : ℤ × ℤ) :
    conePieceDimension Q d ≤ conePieceDimension P d := by
  let f := (Ideal.Quotient.factorₐ ℂ le).toLinearMap
  have space : (coneQuotientPiece P d).map f = coneQuotientPiece Q d := by
    rw [coneQuotientPiece,← Submodule.map_comp]
    rfl
  unfold conePieceDimension
  exact_mod_cast space ▸ Submodule.finrank_map_le f (coneQuotientPiece P d)

private theorem properFactorLimit {h : ℕ} {P Q : Ideal (BiPoly h)} (lt : P < Q)
    (prime : P.IsPrime) (hp : P.IsHomogeneous (coneDegreeSpace h)) (hq : Q.IsHomogeneous (coneDegreeSpace h))
    (d : ℕ → ℤ × ℤ) (w : ℕ → ℝ) (pos : ∀ n, 0 ≤ w n) (v : ℝ)
    (piece : ∀ s, Tendsto (fun n => w n * conePieceDimension P (d n-s)) atTop (𝓝 v)) (s : ℤ × ℤ) :
    Tendsto (fun n => w n * conePieceDimension Q (d n-s)) atTop (𝓝 0) := by
  classical
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_lt lt
  obtain ⟨u,nu⟩ := not_forall.mp (mt (hp.mem_iff _).mpr nx)
  let f := (DirectSum.decompose (coneDegreeSpace h) x u : BiPoly h)
  have cut : P ⊔ Ideal.span {f} ≤ Q := sup_le lt.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hq u hx)))
  have decay := (piece s).sub (piece (s+u))
  rw [sub_self] at decay
  apply squeeze_zero (fun n => mul_nonneg (pos n) (Nat.cast_nonneg _)) _ decay
  intro n
  rw [←mul_sub,←sub_sub,←conePieceCut P prime hp (DirectSum.decompose (coneDegreeSpace h) x u).property nu]
  exact mul_le_mul_of_nonneg_left (dimensionAntitone cut _) (pos n)

private theorem weightedListLimit {α : Type*} (w : ℕ → ℝ) (f : α → ℕ → ℝ)
    (v : α → ℝ) (L : List α) (parts : ∀ t ∈ L, Tendsto (fun n => w n*f t n) atTop (𝓝 (v t))) :
    Tendsto (fun n => w n*(L.map (fun t => f t n)).sum) atTop (𝓝 (L.map v).sum) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simpa only [List.map_cons,List.sum_cons,mul_add] using
      (parts t List.mem_cons_self).add (ih (fun a ha => parts a (List.mem_cons_of_mem _ ha)))

private theorem sumWeights {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (L : List (α × γ)) (T : Finset β) (ideal : β → α) (v : β → ℝ) :
    (L.map (fun t => ∑ p ∈ T, if t.1=ideal p then v p else 0)).sum =
      ∑ p ∈ T, ((L.map Prod.fst).count (ideal p) : ℝ)*v p := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons,List.sum_cons,ih,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases same : t.1=ideal p <;> simp [same,add_mul,add_comm]

open Classical in
private theorem factorListCycleLimit {h : ℕ} (I : Ideal (BiPoly h)) (hom : I.IsHomogeneous (coneDegreeSpace h))
    (L : List (Ideal (BiPoly h) × (ℤ × ℤ))) (H : ℤ × ℤ → ℝ) (length : PrimeSpectrum (BiPoly h) → ℕ∞)
    (pr : ∀ t ∈ L, I ≤ t.1 ∧ t.1.IsPrime ∧ t.1.IsHomogeneous (coneDegreeSpace h))
    (dims : ∀ d, H d=(L.map (fun t => conePieceDimension t.1 (d-t.2))).sum)
    (lens : ∀ p : PrimeSpectrum (BiPoly h), p.asIdeal∈I.minimalPrimes →
      length p=((L.map Prod.fst).count p.asIdeal : ℕ))
    (T : Finset (PrimeSpectrum (BiPoly h))) (components : ∀ p, p∈T ↔ p.asIdeal∈I.minimalPrimes)
    (d : ℕ → ℤ × ℤ) (w : ℕ → ℝ) (pos : ∀ n, 0≤w n) (v : PrimeSpectrum (BiPoly h) → ℝ)
    (piece : ∀ p ∈ T, ∀ s, Tendsto (fun n => w n*conePieceDimension p.asIdeal (d n-s)) atTop (𝓝 (v p)))
    (s : ℤ × ℤ) :
    Tendsto (fun n => w n*H (d n-s)) atTop
      (𝓝 (∑ p ∈ T, ((length p).toNat : ℝ)*v p)) := by
  classical
  let weight (t : Ideal (BiPoly h) × (ℤ × ℤ)) := ∑ p ∈ T, if t.1=p.asIdeal then v p else 0
  have parts (t) (ht : t∈L) : Tendsto (fun n => w n*conePieceDimension t.1 (d n-s-t.2)) atTop (𝓝 (weight t)) := by
    let q : PrimeSpectrum (BiPoly h) := ⟨t.1,(pr t ht).2.1⟩
    by_cases member : q ∈ T
    · have val : weight t = v q := by
        unfold weight
        rw [Finset.sum_eq_single q]
        · simp [q]
        · intro p _ ne
          exact ite_eq_right (fun eqn => ne (PrimeSpectrum.ext eqn.symm))
        · exact fun missing => (missing member).elim
      simpa only [sub_sub,val] using (piece q member (s+t.2))
    · have val : weight t = 0 := Finset.sum_eq_zero fun p hp =>
        ite_eq_right (fun eqn => member (PrimeSpectrum.ext (show q.asIdeal=p.asIdeal from eqn) ▸ hp))
      let _ : t.1.IsPrime := (pr t ht).2.1
      obtain ⟨P,minimal,le⟩ := Ideal.exists_minimalPrimes_le (pr t ht).1
      let p : PrimeSpectrum (BiPoly h) := ⟨P,minimal.isPrime⟩
      have incl : p∈T := (components p).mpr minimal
      have lt : P<t.1 := lt_of_le_of_ne le (fun eqn => member (PrimeSpectrum.ext (show p.asIdeal=q.asIdeal from eqn) ▸ incl))
      simpa only [val,sub_sub] using properFactorLimit lt minimal.isPrime (minimalHomogeneous hom minimal) (pr t ht).2.2
        d w pos (v p) (piece p incl) (s+t.2)
  simp_rw [dims]
  have weights := sumWeights L T PrimeSpectrum.asIdeal v
  have lensNat (p) (hp : p∈T) : (length p).toNat=(L.map Prod.fst).count p.asIdeal := by
    rw [lens p ((components p).mp hp),ENat.toNat_natCast]
  rw [Finset.sum_congr rfl (fun p hp => congrArg (fun a : ℕ => (a:ℝ)*v p) (lensNat p hp)),←weights]
  exact weightedListLimit w _ weight L parts

/-- Associativity of the leading Hilbert term for a bihomogeneous quotient.
It suffices to know the limits of the shifted pieces of its minimal components.
Every strictly larger prime has zero limit; the coefficient of a minimal
component is its local length in the quotient. -/
theorem coneQuotientCycleLimit {h : ℕ} (I : Ideal (BiPoly h)) (hom : I.IsHomogeneous (coneDegreeSpace h))
    (T : Finset (PrimeSpectrum (BiPoly h))) (components : ∀ p, p∈T ↔ p.asIdeal∈I.minimalPrimes)
    (d : ℕ → ℤ × ℤ) (w : ℕ → ℝ) (pos : ∀ n, 0≤w n) (v : PrimeSpectrum (BiPoly h) → ℝ)
    (piece : ∀ p ∈ T, ∀ s, Tendsto (fun n => w n*conePieceDimension p.asIdeal (d n-s)) atTop (𝓝 (v p)))
    (s : ℤ × ℤ) :
    Tendsto (fun n => w n*conePieceDimension I (d n-s)) atTop
      (𝓝 (∑ p ∈ T, ((coneLocalQuotientLength I p).toNat : ℝ)*v p)) := by
  classical
  obtain ⟨L,pr,dims,lens⟩ := coneMinimalPrimeFactors I hom
  exact factorListCycleLimit I hom L _ _ pr dims lens T components d w pos v piece s

end
end SquareFreeQuintic
