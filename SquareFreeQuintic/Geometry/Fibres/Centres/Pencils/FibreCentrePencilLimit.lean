/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentrePlaneChowForm
import Mathlib.Tactic

/-! Order of the weighted limit Chow form on the pencil through the marked point. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Equality of the cycle form with the product of its component forms,
up to one fixed nonzero scalar, on the decomposable Plücker coordinates. -/
def fibreCentreChowProduct {κ : Type} [Fintype κ] (Q : Pl) (F : κ → Pl) (weight : κ → ℕ) : Prop :=
  ∃ c : ℂ,c≠0 ∧ ∀ v w : Fin 5 → ℂ,
    let p := fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2
    eval p Q=c*∏ a,(eval p (F a))^(weight a)

/-- Pull the cycle product back along the actual lines of a fixed pencil. -/
theorem fibreCentrePencilProduct {κ : Type} [Fintype κ] (Q : Pl) (F : κ → Pl) (weight : κ → ℕ)
    (product : fibreCentreChowProduct Q F weight)
    (E : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)) (l : ℂ) :
    let r := fibreCentrePencilRestriction (fun j => E (Pi.single j 1)) l
    ∃ c : ℂ,c≠0 ∧ r Q=Polynomial.C c*∏ a,(r (F a))^(weight a) := by
  intro r
  obtain ⟨c,nz,eqn⟩ := product
  refine ⟨c,nz,Polynomial.funext fun t => ?_⟩
  simpa only [r,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_pow,
    fibreCentrePencilValue] using eqn (E ![1,-t,0]) (E ![0,l,-1])

/-- On one common pencil the order of the limit form at the origin is
exactly the sum of the marked component weights. For every other component
only its line incidence is needed, including nonreduced plane sections. -/
theorem fibreCentrePencilLimitOrder {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (K : ι → Type) [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (I : κ → Ideal A₅) [∀ a,(I a).IsPrime] (hom : ∀ a P,P∈I a → ∀ n,homogeneousComponent n P∈I a)
    (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (excluded : Set ℂ) (L : FibreCentreProperSection K x I o i k h excluded)
    (planes : Finset κ) (weight : κ → ℕ) (avoid : Set ℂ) (sparse : avoid.Countable)
    (component : ∀ a,a∈planes ↔ I a=RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom)
    (Q : Pl) (forms : κ → Pl) (inc : ∀ a,fibreCentreLineIncidence (I a) (forms a))
    (linear : ∀ a∈planes,(forms a).IsHomogeneous 1)
    (product : fibreCentreChowProduct Q forms weight) :
    ∃ (l : ℂ) (R : Polynomial ℂ),l∉avoid ∧ R.eval 0≠0 ∧
      fibreCentrePencilRestriction (fibreCentreSliceBasis i k h L.c L.b L.d) l Q =
        Polynomial.X^(∑ a∈planes,weight a)*R := by
  let G := fibreCentreProjectiveSection i k h (fibreCentreAffineCut L.c L.b) L.d
  let J (a : κ) := (I a).map G.toRingHom
  obtain ⟨l,outside,sep⟩ := fibreCentreSeparateSections J L.limitFinite avoid sparse
  let r := fibreCentrePencilRestriction (fibreCentreSliceBasis i k h L.c L.b L.d) l
  let power := fun a => if a∈planes then 1 else 0
  have factor (a : κ) : ∃ R : Polynomial ℂ,R.eval 0≠0 ∧ r (forms a)=Polynomial.X^(power a)*R := by
    by_cases ha : a∈planes
    · have idI := (component a).mp ha
      have point : J a=fibreCentreOrigin 2 ℂ := by
        dsimp [J,G]; rw [idI]; exact fibreCentreTransversePlaneIdeal o i k h _ L.d L.transverse
      obtain ⟨c,nc,eqn⟩ := fibreCentreMarkedPencil (I a) (hom a) _ (inc a) (linear a ha)
        i k h L.c L.b L.d (L.limitInfinity a) point l
      exact ⟨Polynomial.C c,by simpa using nc,by simpa [r,power,ha] using eqn⟩
    · refine ⟨r (forms a),?_,by simp [power,ha]⟩
      intro zero
      obtain ⟨z,mem,label⟩ := (fibreCentrePencilIncidence (I a) (hom a) _ (inc a)
        i k h L.c L.b L.d (L.limitInfinity a) l 0).mp zero
      have z0 : z=0 := sep (Set.mem_insert_of_mem _ ⟨a,mem⟩) (Set.mem_insert _ _) (by simpa using label)
      exact L.away a (fun eqn => ha ((component a).mpr eqn)) (z0 ▸ mem)
  choose U nz factors using factor
  obtain ⟨c,nc,eqn⟩ := fibreCentrePencilProduct Q forms weight product (fibreCentrePlaneEmbedding i k h L.c L.b L.d) l
  change r Q=Polynomial.C c*∏ a,(r (forms a))^(weight a) at eqn
  refine ⟨l,Polynomial.C c*∏ a,U a^(weight a),outside,?_,?_⟩
  · simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_pow]
    exact mul_ne_zero nc (prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (nz a))
  · rw [eqn]
    simp only [factors,mul_pow,prod_mul_distrib,←pow_mul,Finset.prod_pow_eq_pow_sum]
    have exps : ∑ a,power a*weight a=∑ a∈planes,weight a := by
      simp [power,ite_mul,Finset.sum_ite_mem]
    rw [exps]
    ring

end
end SquareFreeQuintic
