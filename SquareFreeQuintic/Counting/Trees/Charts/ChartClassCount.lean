/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartBlocks
public import SquareFreeQuintic.Counting.Patches.PatchBranchCount

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

/-- Joint class count on a fixed parent of the geometric path. Its free
coordinate count is the actual dimension; its equations and minor are those
of the selected patch. Each retained point can have its own exceptional primes. -/
theorem gridChartClassCount {ι : Type*} {d : ℕ} (T : GridChartTree ι d)
    (points : Finset T.box) (s : T.box → GridPatchState ℂ GridChartPiece d) (q : GridChartPiece)
    (same : ∀ u ∈ points, (s u).1 = some q) (v : T.box → ℤ)
    (good : ∀ u ∈ points, gridChartGoodAway T u (s u) (v u))
    (D M b : ℕ) (bd : q.2.Bounded D (T.H^2)) (onQ : q.2.On q.1)
    (A : Finset ℕ) (prime : ∀ p ∈ A, p.Prime) (hM : 1 ≤ M) (upper : ∀ p ∈ A, p ≤ M)
    (regular : ∀ u ∈ points, (A.filter (fun p : ℕ => (p : ℤ) ∣ v u)).card ≤ b) :
    letI (p : A) : Fact p.val.Prime := ⟨prime _ p.property⟩
    let h := affineDimension q.1
    (points.image (fun (u : T.box) (p : A) => pairedResidueLabel p.val (T.dir u))).card ≤
      2^A.card * ((D+1)^(8-h))^A.card * (2*M)^(h*A.card+8*b) := by
  intro h
  let (p : A) : Fact p.val.Prime := ⟨prime _ p.property⟩
  let P := q.2
  let r := Fintype.card P.free
  let k := Fintype.card ↥(P.freeᶜ)
  let free := (Fintype.equivFin P.free).symm
  let dep := (Fintype.equivFin ↥(P.freeᶜ)).symm
  let perm : (Fin r ⊕ Fin k) ≃ Fin 8 := (Equiv.sumCongr free dep).trans (Equiv.Set.sumCompl P.free)
  have hdim : r = h := by simpa only [Nat.card_eq_fintype_card] using onQ.1
  have total : r+k = 8 := by simpa [r,k] using Fintype.card_congr perm
  let vars := perm.trans T.vars
  let G (p : A) (j : Fin k) := rename perm.symm (MvPolynomial.map (Int.castRingHom (ZMod p.val)) (P.equations (dep j)))
  obtain ⟨e,he,degree,_⟩ := bd
  have deg (p : A) (j : Fin k) : (G p j).totalDegree ≤ D :=
    (totalDegree_rename_le _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans ((degree (dep j)).trans he))
  have chart (u : T.box) (hu : u ∈ points) (p : A) (nd : ¬ (p.val : ℤ) ∣ v u) :
      gridResidueVector p.val (T.dir u).1 T.a ≠ 0 ∧ gridResidueVector p.val (T.dir u).2 T.b ≠ 0 ∧
      let z := residuePatchChart p.val vars T.a T.b (T.dir u)
      (∀ j, eval z (G p j) = 0) ∧ (Matrix.of fun j l => eval z (pderiv (Sum.inr l) (G p j))).det ≠ 0 := by
    obtain ⟨q',eqn,tests⟩ := good u hu
    have eq' : q' = q := Option.some.inj (eqn.symm.trans (same u hu))
    subst q'
    obtain ⟨ha,hb,zeros,det⟩ := tests p.val nd
    let z := gridAffineRatios (F := ZMod p.val) T.vars T.a T.b (T.dir u)
    have ev (f : MvPolynomial (Fin 8) (ZMod p.val)) :
        eval (residuePatchChart p.val vars T.a T.b (T.dir u)) (rename perm.symm f) = eval z f := by
      rw [eval_rename]
      apply congrArg (fun x => eval x f)
      funext j
      change z (perm (perm.symm j)) = z j
      rw [perm.apply_symm_apply]
    refine ⟨ha,hb,fun j => (ev _).trans (zeros (dep j)),?_⟩
    have eqn : (Matrix.of fun j l => eval (residuePatchChart p.val vars T.a T.b (T.dir u))
        (pderiv (Sum.inr l) (G p j))) = (gridChartJacobian P.equations Subtype.val z).submatrix dep dep := by
      ext j l
      have pos : perm.symm (dep l).val = Sum.inr l := perm.injective (by simp [perm])
      change eval _ (pderiv (Sum.inr l) (rename perm.symm _)) = _
      rw [← pos,pderiv_rename perm.symm.injective,ev]
      rfl
    rw [eqn,Matrix.det_submatrix_equiv_self]
    exact det
  have filters (u : T.box) : (univ.filter (fun p : A => (p.val : ℤ) ∣ v u)).card = (A.filter (fun p : ℕ => (p : ℤ) ∣ v u)).card := by
    apply card_bij (fun (p : A) _ => p.val)
    · exact fun p hp => mem_filter.mpr ⟨p.property,(mem_filter.mp hp).2⟩
    · exact fun _ _ _ _ eqn => Subtype.ext eqn
    · intro p hp
      exact ⟨⟨p,(mem_filter.mp hp).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,rfl⟩
  have cost := patchBlockClassCount (fun p : A => p.val) points (fun u : T.box => T.dir u) v M D r k b
    hM (fun p => upper _ p.property) vars T.a T.b G deg chart (fun u hu => (filters u).le.trans (regular u hu))
  have codim : k = 8-h := by omega
  simpa only [Fintype.card_coe,hdim,codim] using cost

end
end SquareFreeQuintic
