/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryAffinePrimes
public import SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! Independent scales and dehomogenization on an arbitrary double affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
local notation "A₈" => MvPolynomial (Fin 8) ℂ

/-- Set the two pivot coordinates to one in the prescribed chart. -/
def coneAffineDehom (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) : BiPoly 5 →ₐ[ℂ] A₈ :=
  aeval (Sum.elim (fibreBoundaryAffineBlock p (idx ∘ Sum.inl)) (fibreBoundaryAffineBlock q (idx ∘ Sum.inr)))

/-- Restore two independent scales to the chart ideal. -/
def coneAffineClosure (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) : Ideal (BiPoly 5) :=
  let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
  let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
  RingHom.ker (coneScaleEval (Ideal.Quotient.mk Q ∘ Y) (Ideal.Quotient.mk Q ∘ Z))

private theorem homogeneousLe {h : ℕ} {I J : Ideal (BiPoly h)} (hom : I.IsHomogeneous (coneDegreeSpace h))
    (test : ∀ (F : BiPoly h) (a b : ℕ), bidegree F a b → F∈I → F∈J) : I≤J := by
  obtain ⟨S,eqn⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp hom
  rw [eqn]
  apply Ideal.span_le.mpr
  rintro F ⟨s,hs,rfl⟩
  obtain ⟨⟨a,b⟩,deg⟩ := s.property
  by_cases neg : a<0 ∨ b<0
  · have zero : s.val=0 := (le_of_eq (piece_negative (h := h) (d := (a,b)) neg)) deg
    exact zero ▸ J.zero_mem
  push Not at neg
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le neg.1
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le neg.2
  exact test _ i j ((bidegree_iff_coneWeight _).mpr deg) (eqn ▸ Ideal.subset_span ⟨s,hs,rfl⟩)

private theorem scaleDegreeMem {S : Type*} [CommRing S] [Algebra ℂ S] {h a b : ℕ}
    (x y : Fin h → S) {F : BiPoly h} (deg : bidegree F a b) :
    F∈RingHom.ker (coneScaleEval x y) ↔ aeval (Sum.elim x y) F=0 := by
  let d : Bool →₀ ℕ := Finsupp.single false a + Finsupp.single true b
  change coneScaleEval x y F=0 ↔ _
  rw [scale_homogeneous x y F d (by simpa [d] using deg),monomial_eq_zero]

private theorem dehomEval {S : Type*} [CommRing S] [Algebra ℂ S] (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (e : A₈ →ₐ[ℂ] S) (F : BiPoly 5) :
    e (coneAffineDehom p q idx F)=aeval (Sum.elim (e ∘ fibreBoundaryAffineBlock p (idx ∘ Sum.inl))
      (e ∘ fibreBoundaryAffineBlock q (idx ∘ Sum.inr))) F := by
  rw [coneAffineDehom,comp_aeval_apply]
  congr 2
  funext i; cases i <;> rfl

private theorem closureDegreeMem (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (Q : Ideal A₈) {F : BiPoly 5} {a b : ℕ} (deg : bidegree F a b) :
    F∈coneAffineClosure p q idx Q ↔ coneAffineDehom p q idx F∈Q := by
  unfold coneAffineClosure
  rw [scaleDegreeMem _ _ deg,←Ideal.Quotient.eq_zero_iff_mem]
  exact iff_of_eq (congrArg (·=0) (dehomEval p q idx (Ideal.Quotient.mkₐ ℂ Q) F).symm)

/-- Every affine polynomial lifts to a form of some equal bidegree (n,n).
The two pivots used to balance terms evaluate to one. -/
theorem coneAffineHomogeneousLift (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (H : A₈) :
    ∃ (n : ℕ) (F : BiPoly 5), bidegree F n n ∧ coneAffineDehom p q idx F=H := by
  let δ := coneAffineDehom p q idx
  let V (n : ℕ) := coneDegreeSpace 5 ((n:ℤ),(n:ℤ))
  let t (i j : Fin 5) := (X (.inl i)*X (.inr j) : BiPoly 5)
  have dt (i j) : t i j ∈ V 1 := (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl i)).mul
    (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr j))
  have prod {a b : ℕ} {F G : BiPoly 5} (ha : F∈V a) (hb : G∈V b) : F*G∈V (a+b) := by
    change IsWeightedHomogeneous coneBlockWeight F ((a:ℤ),(a:ℤ)) at ha
    change IsWeightedHomogeneous coneBlockWeight G ((b:ℤ),(b:ℤ)) at hb
    change IsWeightedHomogeneous coneBlockWeight (F*G) (((a+b:ℕ):ℤ),((a+b:ℕ):ℤ))
    simpa only [Nat.cast_add,Prod.mk_add_mk] using ha.mul hb
  have pow (n : ℕ) : t p q^n∈V n := by
    induction n with
    | zero => rw [pow_zero]; exact isWeightedHomogeneous_one ℂ coneBlockWeight
    | succ n ih => rw [pow_succ]; exact prod ih (dt p q)
  have val (i j) : δ (t i j)=fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i*fibreBoundaryAffineBlock q (idx ∘ Sum.inr) j := by
    simp [δ,t,coneAffineDehom]
  have pivot : δ (t p q)=1 := by simp [val,fibreBoundaryAffineBlock]
  suffices ∃ (n : ℕ) (F : BiPoly 5), F∈V n ∧ δ F=H by
    obtain ⟨n,F,deg,eqn⟩ := this
    exact ⟨n,F,(bidegree_iff_coneWeight _).mpr deg,eqn⟩
  induction H using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isWeightedHomogeneous_C coneBlockWeight c,by simp [δ,coneAffineDehom]⟩
  | add a b ha hb =>
    obtain ⟨i,F,hF,eF⟩ := ha
    obtain ⟨j,G,hG,eG⟩ := hb
    exact ⟨i+j,_,(V _).add_mem (prod hF (pow j)) (Nat.add_comm j i ▸ prod hG (pow i)),by simp [pivot,eF,eG]⟩
  | mul_X a k ha =>
    obtain ⟨i,F,deg,orig⟩ := ha
    obtain ⟨j|j,rfl⟩ := idx.surjective k
    · exact ⟨i+1,_,prod deg (dt (p.succAbove j) q),by simp [orig,val,fibreBoundaryAffineBlock]⟩
    · exact ⟨i+1,_,prod deg (dt p (q.succAbove j)),by simp [orig,val,fibreBoundaryAffineBlock]⟩

/-- The affine ideal is recovered exactly, including its nilpotent structure.
For a homogeneous cone ideal, containment in the closure can be checked on the chart. -/
theorem coneAffineClosureCorrespondence (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) :
    let δ := (coneAffineDehom p q idx).toRingHom
    let P := coneAffineClosure p q idx Q
    P.IsHomogeneous (coneDegreeSpace 5) ∧ P.map δ=Q ∧
      ∀ I : Ideal (BiPoly 5), I.IsHomogeneous (coneDegreeSpace 5) → (I≤P ↔ I.map δ≤Q) := by
  intro δ P
  have hom : P.IsHomogeneous (coneDegreeSpace 5) := coneScaleKernelHomogeneous _ _
  have correspondence (I : Ideal (BiPoly 5)) (hi : I.IsHomogeneous (coneDegreeSpace 5)) : I≤P ↔ I.map δ≤Q := by
    rw [Ideal.map_le_iff_le_comap]
    exact ⟨fun le => homogeneousLe hi fun _ _ _ deg mem => (closureDegreeMem p q idx Q deg).mp (le mem),
      fun le => homogeneousLe hi fun _ _ _ deg mem => (closureDegreeMem p q idx Q deg).mpr (le mem)⟩
  refine ⟨hom,le_antisymm ((correspondence P hom).mp le_rfl) ?_,correspondence⟩
  intro H mem
  obtain ⟨n,F,deg,rfl⟩ := coneAffineHomogeneousLift p q idx H
  exact Ideal.mem_map_of_mem δ ((closureDegreeMem p q idx Q deg).mpr mem)

end
end SquareFreeQuintic
