/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartBlocks
public import SquareFreeQuintic.Determinant.Residues.IntegralDeterminant

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

private def padicRatios (p : ℕ) [Fact p.Prime] (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (x : PrimitiveGridBlock × PrimitiveGridBlock) (i : Fin 8) : ℤ_[p] :=
  Sum.elim (padicGridRatios p x.1 a) (padicGridRatios p x.2 b) (vars i)

private theorem cast_padicRatios {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] (φ : ℤ_[p] →+* F)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (x : PrimitiveGridBlock × PrimitiveGridBlock)
    (ha : gridResidueVector p x.1 a ≠ 0) (hb : gridResidueVector p x.2 b ≠ 0) (i : Fin 8) :
    φ (padicRatios p vars a b x i) = gridAffineRatios vars a b x i := by
  cases eqn : vars i <;> simp [padicRatios,gridAffineRatios,eqn,padicGridRatios,
    (padicPivotUnit _ _ ha).map_ringInverse φ,(padicPivotUnit _ _ hb).map_ringInverse φ,div_eq_mul_inv]

private theorem integral_eval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : Fin 8 → R)
    (g : MvPolynomial (Fin 8) ℤ) : φ (eval z (MvPolynomial.map (Int.castRingHom R) g)) =
      eval (φ ∘ z) (MvPolynomial.map (Int.castRingHom S) g) := by
  rw [← mv_eval_map_at, MvPolynomial.map_map,Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom S)]
  rfl

private theorem integral_chart_zero {p : ℕ} [Fact p.Prime] (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (x : PrimitiveGridBlock × PrimitiveGridBlock) (ha : gridResidueVector p x.1 a ≠ 0)
    (hb : gridResidueVector p x.2 b ≠ 0) (g : MvPolynomial (Fin 8) ℤ)
    (hz : eval (gridAffineRatios vars a b x) (MvPolynomial.map (Int.castRingHom ℂ) g) = 0) :
    eval (padicRatios p vars a b x) (MvPolynomial.map (Int.castRingHom ℤ_[p]) g) = 0 := by
  have rat (K : Type) [Field K] [CharZero K] : (Rat.castHom K) ∘ gridAffineRatios (F := ℚ) vars a b x =
      gridAffineRatios vars a b x := by
    funext i
    cases eqn : vars i <;> simp [gridAffineRatios,eqn]
  let t := eval (gridAffineRatios (F := ℚ) vars a b x) (MvPolynomial.map (Int.castRingHom ℚ) g)
  have value (K : Type) [Field K] [CharZero K] : Rat.castHom K t =
      eval (gridAffineRatios vars a b x) (MvPolynomial.map (Int.castRingHom K) g) := by
    dsimp only [t]
    rw [integral_eval_map,rat K]
  have zero : t = 0 := (Rat.castHom ℂ).injective ((value ℂ).trans (hz.trans (map_zero _).symm))
  let φ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  apply (show Function.Injective φ from Subtype.coe_injective)
  rw [map_zero,integral_eval_map,show φ ∘ padicRatios p vars a b x = gridAffineRatios vars a b x from
    funext (cast_padicRatios φ vars a b x ha hb),← value ℚ_[p],zero,map_zero]

/-- The actual axis and minor obstruction gives the integral p-adic
smooth-chart input on all rows of the class. The remaining points need
only lie on the parent and have the centre's projective residues. -/
theorem gridChartGoodResidue {ι : Type*} {d ℓ : ℕ} (T : GridChartTree ι d)
    (q : GridChartPiece) (u : T.box) (pts : Fin ℓ → T.box) (s : GridPatchState ℂ GridChartPiece d)
    (selected : s.1 = some q) (v : ℤ) (good : gridChartGoodAway T u s v) (onQ : q.2.On q.1)
    (centre : ∀ f ∈ q.1, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0)
    (rows : ∀ i, ∀ f ∈ q.1, eval (gridAffineRatios T.vars T.a T.b (T.dir (pts i))) f = 0)
    (S : Finset ℕ) (same : ∀ i, pairedResidueClass S (T.dir u) (T.dir (pts i)))
    (p : ℕ) [Fact p.Prime] (hp : p ∈ S) (nd : ¬ (p : ℤ) ∣ v) :
    goodGridResidue (r := affineDimension q.1) (k := 8-affineDimension q.1) p (T.dir u) (fun i => T.dir (pts i)) := by
  obtain ⟨q',eqn,tests⟩ := good
  obtain rfl := Option.some.inj (eqn.symm.trans selected)
  obtain ⟨ha,hb,_,det⟩ := tests p nd
  let P := q'.2
  let r := Fintype.card P.free
  let k := Fintype.card ↥(P.freeᶜ)
  let dep := (Fintype.equivFin ↥(P.freeᶜ)).symm
  let perm : (Fin r ⊕ Fin k) ≃ Fin 8 := (Equiv.sumCongr (Fintype.equivFin P.free).symm dep).trans (Equiv.Set.sumCompl P.free)
  have dim : r = affineDimension q'.1 := by simpa only [Nat.card_eq_fintype_card] using onQ.1
  have total : r+k = 8 := by simpa [r,k] using Fintype.card_congr perm
  rw [← dim,show 8-r=k by omega]
  let vars := perm.trans T.vars
  let G (j : Fin k) := rename perm.symm (MvPolynomial.map (Int.castRingHom ℤ_[p]) (P.equations (dep j)))
  let z (x) := padicRatios p T.vars T.a T.b x
  have ev (x) (f : MvPolynomial (Fin 8) ℤ_[p]) :
      eval (pairedPadicChart vars T.a T.b x) (rename perm.symm f) = eval (z x) f := by
    rw [eval_rename]
    apply congrArg (fun y => eval y f)
    funext i
    change z x (perm (perm.symm i)) = z x i
    rw [perm.apply_symm_apply]
  have eqzero (x) (left : gridResidueVector p x.1 T.a ≠ 0) (right : gridResidueVector p x.2 T.b ≠ 0)
      (inside : ∀ f ∈ q'.1, eval (gridAffineRatios T.vars T.a T.b x) f = 0) (j : Fin k) :
      eval (pairedPadicChart vars T.a T.b x) (G j) = 0 :=
    (ev x _).trans (integral_chart_zero T.vars T.a T.b x left right _ (inside _ (onQ.2.1 (dep j))))
  refine ⟨vars,T.a,T.b,G,ha,hb,eqzero _ ha hb centre,?_,?_⟩
  · let y := z (T.dir u)
    have reorder : (Matrix.of fun j l => eval (pairedPadicChart vars T.a T.b (T.dir u)) (pderiv (Sum.inr l) (G j))) =
        (gridChartJacobian P.equations Subtype.val y).submatrix dep dep := by
      apply Matrix.ext
      intro j l
      have pos : perm.symm (dep l).val = Sum.inr l := perm.injective (by simp [perm])
      change eval (pairedPadicChart vars T.a T.b (T.dir u))
        (pderiv (Sum.inr l) (rename perm.symm (MvPolynomial.map (Int.castRingHom ℤ_[p]) (P.equations (dep j))))) = _
      rw [← pos,pderiv_rename perm.symm.injective,ev]
      rfl
    let red : ℤ_[p] →+* ZMod p := PadicInt.toZMod
    have lift : red ∘ y = gridAffineRatios T.vars T.a T.b (T.dir u) :=
      funext (cast_padicRatios red T.vars T.a T.b _ ha hb)
    have matrix : red.mapMatrix (gridChartJacobian P.equations Subtype.val y) =
        gridChartJacobian P.equations Subtype.val (gridAffineRatios T.vars T.a T.b (T.dir u)) := by
      apply Matrix.ext
      intro j l
      change red (eval y (pderiv l.val (MvPolynomial.map _ _))) = eval _ (pderiv l.val (MvPolynomial.map _ _))
      rw [pderiv_map,pderiv_map,integral_eval_map,lift]
    rwa [reorder,Matrix.det_submatrix_equiv_self,RingHom.map_det,matrix]
  · intro i
    obtain ⟨left,right,_⟩ := commonResiduePatch S _ _ (same i) p hp T.a T.b ha hb (fun _ _ => 0)
    exact eqzero _ left right (rows i)

/-- The norm lower bound with no separate p-adic hypotheses for the input
rows. Every prime avoiding the chosen chart obstruction can be used. -/
theorem gridChartNorm {L ι : Type*} [Field L] [NumberField L] {d ℓ : ℕ} (T : GridChartTree ι d)
    (q : GridChartPiece) (u : T.box) (pts : Fin ℓ → T.box) (state : GridPatchState ℂ GridChartPiece d)
    (selected : state.1 = some q) (v : ℤ) (good : gridChartGoodAway T u state v) (onQ : q.2.On q.1)
    (hr : 0 < affineDimension q.1)
    (centre : ∀ f ∈ q.1, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0)
    (rows : ∀ i, ∀ f ∈ q.1, eval (gridAffineRatios T.vars T.a T.b (T.dir (pts i))) f = 0)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (same : ∀ i, pairedResidueClass S (T.dir u) (T.dir (pts i)))
    (s t : Fin ℓ → ℤ) (A B : ℕ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (NumberField.RingOfIntegers L))
    (deg : ∀ j, ∀ m ∈ (P j).support, (∑ i, m (.inl i)) = A ∧ (∑ i, m (.inr i)) = B)
    (nz : (gridSectionMatrix (fun i => T.dir (pts i)) s t P).det ≠ 0) :
    (∏ p ∈ S.filter (fun p : ℕ => ¬ (p : ℤ) ∣ v), p)^(Module.finrank ℚ L * monomialWeight (affineDimension q.1) ℓ) ≤
      (Algebra.norm ℤ (gridSectionMatrix (fun i => T.dir (pts i)) s t P).det).natAbs :=
  goodPrimeGridNorm hr _ (fun p hp => prime p (mem_filter.mp hp).1) _ _
    (fun i p hp => same i p (mem_filter.mp hp).1)
    (fun p hp =>
      letI : Fact p.Prime := ⟨prime p (mem_filter.mp hp).1⟩
      gridChartGoodResidue T q u pts state selected v good onQ centre rows S same p
        (mem_filter.mp hp).1 (mem_filter.mp hp).2) s t A B P deg nz

end
end SquareFreeQuintic
