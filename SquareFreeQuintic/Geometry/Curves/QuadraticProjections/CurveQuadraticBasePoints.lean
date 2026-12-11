/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveProductOrders
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! The five incidence products on the original curve have no common base point. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset TauCeti TauCeti.AlgebraicGeometry
noncomputable section

private theorem pairRotations : ∀ s : Finset (Fin 5),s.card=2 → Function.Injective (rotateFive s) := by
  decide

open Fin.NatCast in
private theorem fivePlaces {X : Type} (pattern : X → Finset (Fin 5)) (T : X → X)
    (good : X → Prop) (step : ∀ P,pattern (T P)=rotateFive (pattern P) 1)
    (stable : ∀ P,good P → good (T P)) (P : X) (pair : (pattern P).card=2) (base : good P) :
    ∃ q : Fin 5 ↪ X,∀ j,good (q j) := by
  have orbit (n : ℕ) : pattern (T^[n] P)=rotateFive (pattern P) n ∧ good (T^[n] P) := by
    induction n with
    | zero => simpa [rotateFive] using base
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_,stable _ ih.2⟩
      rw [step,ih.1]
      simp only [rotateFive,image_image,Function.comp_def,Nat.cast_succ,add_assoc]
  let q (j : Fin 5) := T^[j.val] P
  have image (j : Fin 5) : pattern (q j)=rotateFive (pattern P) j := by simpa [q] using (orbit j.val).1
  exact ⟨⟨q,fun {i j} eqn => pairRotations _ pair ((image i).symm.trans ((congrArg pattern eqn).trans (image j)))⟩,
    fun j => (orbit j.val).2⟩

private theorem degreeAtFive {K : Type} [Field K] [Algebra ℂ K] (hF : IsFunctionField ℂ K)
    (V : Divisor ℂ K) (eff : 0≤V) (q : Fin 5 ↪ Place ℂ K) (thick : ∀ i,2≤V.coeff (q i)) :
    10≤Divisor.degree V := by
  classical
  let s := univ.map q
  let Z : Divisor ℂ K := ∑ P ∈ s,WeilDivisor.ofPoint P
  have le : (2:ℕ) • Z≤V := by
    apply WeilDivisor.le_iff.mpr
    intro P
    rw [WeilDivisor.coeff_nsmul,show Z.coeff P=if P∈s then 1 else 0 from WeilDivisor.coeff_sum_ofPoint s P]
    split_ifs with member
    · obtain ⟨i,_,rfl⟩ := mem_map.mp member
      simpa using thick i
    · simpa using WeilDivisor.coeff_nonneg eff P
  have deg : Divisor.degree Z=5 := by
    simp [Z,s,Divisor.degree_ofPoint,fun P : Place ℂ K => P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  simpa [deg] using Divisor.degree_le_of_le le

/-- At every place of a (2,2) or (2,3) curve, one of the five products
has order zero as a section of the product bundle. The order-two obstruction
at the five translates of a common zero would exceed its degree. -/
theorem curveQuadraticProductFree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) (hF : IsFunctionField ℂ K) (P : Place ℂ K) :
    let a i := Units.mk0 (D.a i) (D.unitCoords i).1
    let b i := Units.mk0 (D.b i) (D.unitCoords i).2
    ∃ i,(curveSectionZeros hF a i).coeff P=0 ∧ (curveSectionZeros hF b i).coeff P=0 := by
  classical
  intro a b
  let A := curveSectionZeros hF a
  let B := curveSectionZeros hF b
  let W i := (2:ℕ) • A i+B i
  have effA (i) : 0≤A i := coordinateEffective hF a i
  have effB (i) : 0≤B i := coordinateEffective hF b i
  obtain ⟨_,da,db⟩ := curveBlockPoleDegrees D rank d mixed
  have da' : Divisor.degree (coordinatePoleDivisor hF a)=(2:ℤ) := by
    have h : Divisor.degree (coordinatePoleDivisor hF a)=(d 0:ℤ) := da
    rw [two] at h
    exact h
  have db' : Divisor.degree (coordinatePoleDivisor hF b)=(d 1:ℤ) := db
  have degW (i) : Divisor.degree (W i)=4+(d 1:ℤ) := by
    simp [W,A,B,curveSectionZeros,Divisor.degree_principal,da',db']
  by_contra fail
  let S := univ.filter (fun i => 0<(A i).coeff P)
  let U := univ.filter (fun i => 0<(B i).coeff P)
  have cover : S∪U=univ := by
    apply eq_univ_of_forall
    intro i
    have na := WeilDivisor.coeff_nonneg (effA i) P
    have nb := WeilDivisor.coeff_nonneg (effB i) P
    have hi : ¬((A i).coeff P=0 ∧ (B i).coeff P=0) := fun h => fail ⟨i,h⟩
    simp only [S,U,mem_union,mem_filter,mem_univ,true_and]
    omega
  have ca : S.card≤2 := curveBlockZeroCount D rank hF D.a (Or.inl rfl) _ 2 da' P
  have cb : U.card≤d 1 := curveBlockZeroCount D rank hF D.b (Or.inr rfl) _ _ db' P
  have total := card_union_le S U
  rw [cover,card_univ,Fintype.card_fin] at total
  have pair : S.card=2 := by omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (by omega : 1<S.card)
  have weight (Q : Place ℂ K) (l) : (W l).coeff Q=
      2*(Q.ord (D.a l)+(coordinatePoleDivisor hF a).coeff Q)+(Q.ord (D.b l)+(coordinatePoleDivisor hF b).coeff Q) := by
    simp only [W,A,B,curveSectionZeros,WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,Divisor.coeff_principal]; rfl
  have good : ∀ k,2≤(W k).coeff P := by
    have atPair (l) (mem : l∈S) : 2≤(W l).coeff P := by
      have pos := (mem_filter.mp mem).2
      have nb := WeilDivisor.coeff_nonneg (effB l) P
      change 0<(A l).coeff P at pos
      rw [show (W l).coeff P=2*(A l).coeff P+(B l).coeff P from rfl]
      omega
    have left := atPair i hi
    have right := atPair j hj
    intro k
    have order := curveIncidenceOrderMinimum D P i j k ne
    rw [weight] at left right ⊢
    dsimp only at order
    omega
  obtain ⟨ρ,σ,τ,π,cycle,hc,_,act⟩ := branchFiveCycle D
  let T := Place.equivOfRingEquiv σ.toRingEquiv τ hc
  have transA (Q l) : (A (π l)).coeff (T Q)=(A l).coeff Q :=
    curveSectionOrderTransport hF a σ.toRingEquiv τ hc π (fun t => (act t).2.1) Q l
  have transB (Q l) : (B (π l)).coeff (T Q)=(B l).coeff Q :=
    curveSectionOrderTransport hF b σ.toRingEquiv τ hc π (fun t => (act t).2.2) Q l
  let pattern (Q : Place ℂ K) := univ.filter fun j => 0<(A (ρ j)).coeff Q
  have card : (pattern P).card=2 := by
    have eqn : pattern P=S.map ρ.symm.toEmbedding := by ext j; simp [pattern,S]
    simpa only [eqn,card_map] using pair
  have step (Q) : pattern (T Q)=rotateFive (pattern Q) 1 := by
    ext j
    obtain ⟨i,rfl⟩ := (Equiv.addRight (1:Fin 5)).surjective j
    change i+1 ∈ pattern (T Q) ↔ i+1 ∈ rotateFive (pattern Q) 1
    simp [pattern,rotateFive,←cycle,transA]
  have stable (Q) (lower : ∀ i,2≤(W i).coeff Q) : ∀ i,2≤(W i).coeff (T Q) := by
    intro i
    obtain ⟨j,rfl⟩ := π.surjective i
    simpa only [W,WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,transA,transB] using lower j
  obtain ⟨q,thick⟩ := fivePlaces pattern T (fun Q => ∀ i,2≤(W i).coeff Q) step stable P card good
  have lower := degreeAtFive hF (W 0) (add_nonneg (nsmul_nonneg (effA 0) _) (effB 0)) q (fun j => thick j 0)
  rw [degW] at lower
  omega

end
end SquareFreeQuintic
