/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartTree

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {ι : Type*} {d r : ℕ}

/-- Start in the first patch that contains the point. There is one ordered
list for the whole box and its size is fixed by the ambient degree budget. -/
theorem gridChartStartCover (T : GridChartTree ι d) (e : ℕ) (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (dim : affineDimension I ≤ T.dimension) (deg : affineDegree I ≤ e)
    (budget : patchDegreeBudget 8 0 T.dimension e ≤ T.initialDegree)
    (inside : ∀ u ∈ T.box, ∀ f ∈ I, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0) :
    ∃ L : List GridChartPiece, L.length ≤ patchCountBudget 8 0 T.dimension e ∧
      ∀ u : T.box, gridChartStateAt T 0 u
        (L.find? (fun C => decide (onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u))),⊥) := by
  obtain ⟨L,len,good,hit⟩ := boundedGridPatchCover T.dimension e I dim deg (T.box.image T.dir) T.vars T.a T.b
    (by rintro _ h; obtain ⟨u,hu,rfl⟩ := mem_image.mp h; exact inside u hu)
    (by rintro _ h; obtain ⟨u,hu,rfl⟩ := mem_image.mp h; exact T.axes u hu)
    T.H T.one_le (by rintro _ h; obtain ⟨u,hu,rfl⟩ := mem_image.mp h; exact T.height u hu)
  refine ⟨L,len,?_⟩
  intro u
  let pred (C : GridChartPiece) := decide (onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u))
  obtain ⟨Q,hQ,onQ⟩ := hit (T.dir u) (mem_image_of_mem _ u.property)
  cases eqn : L.find? pred with
  | none => exact False.elim ((List.find?_eq_none.mp eqn Q hQ) (by simpa [pred] using onQ))
  | some q =>
    obtain ⟨pr,_,dm,dg,on,bd⟩ := good q (List.mem_of_find?_eq_some eqn)
    exact ⟨q,rfl,pr,dm.trans dim,dg.trans (by exact_mod_cast budget),on,bd.mono budget,
      of_decide_eq_true (show pred q from List.find?_some eqn)⟩

/-- Away from this integer both axes are units and the chosen patch equations
vanish with invertible Jacobian minor. This is tested on the original point. -/
def gridChartGoodAway (T : GridChartTree ι d) (u : T.box) (s : GridPatchState ℂ GridChartPiece d) (v : ℤ) : Prop :=
  ∃ q, s.1 = some q ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ v →
    gridResidueVector p (T.dir u).1 T.a ≠ 0 ∧ gridResidueVector p (T.dir u).2 T.b ≠ 0 ∧
    (∀ i, eval (gridAffineRatios T.vars T.a T.b (T.dir u))
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (q.2.equations i)) = 0) ∧
    (gridChartJacobian q.2.equations Subtype.val (gridAffineRatios (F := ZMod p) T.vars T.a T.b (T.dir u))).det ≠ 0

/-- One obstruction function, fixed before choosing primes, works for every
reachable state and every family of prime blocks on the whole chart. -/
theorem gridChartPathObstructions (D : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ B : ℕ, ∀ (T : GridChartTree ι d) (start : T.box → GridPatchState ℂ GridChartPiece d),
    (∀ u : T.box, gridChartStateAt T 0 u (start u)) → (∀ i ≤ r, gridTreeDegree T i ≤ D) →
    ∃ minor : T.box → GridPatchState ℂ GridChartPiece d → ℤ, ∀ (u : T.box) (A : Fin r → Finset ℕ)
      (s : GridPatchState ℂ GridChartPiece d), s ∈ patchBlockPath (chartTreePlan T) start A u →
      minor u s ≠ 0 ∧ |(minor u s : ℝ)| ≤ C*T.H^B ∧ gridChartGoodAway T u s (minor u s) := by
  obtain ⟨C,hC,B,bound⟩ := boundedGridPatchObstruction D
  refine ⟨C,hC,B,?_⟩
  intro T start root stages
  have chooseOne (u : T.box) (s : GridPatchState ℂ GridChartPiece d) :
      ∃ v : ℤ, (∃ i ≤ r, gridChartStateAt T i u s) →
        v ≠ 0 ∧ |(v : ℝ)| ≤ C*T.H^B ∧ gridChartGoodAway T u s v := by
    by_cases valid : ∃ i ≤ r, gridChartStateAt T i u s
    · obtain ⟨i,hi,q,eqn,_,_,_,on,bd,hit⟩ := valid
      obtain ⟨v,nz,size,good⟩ := bound q.1 q.2 T.vars T.a T.b (T.dir u) T.H T.one_le
        (bd.mono (stages i hi)) on hit (T.axes _ u.property).1 (T.axes _ u.property).2 (T.height _ u.property)
      exact ⟨v,fun _ => ⟨nz,size,q,eqn,good⟩⟩
    · exact ⟨1,fun h => (valid h).elim⟩
  choose minor spec using chooseOne
  exact ⟨minor,fun u A s hs => spec u s (gridChartPath T start root A u s hs)⟩

/-- Jointly choose blocks for actual chart equations and minors. The
constants precede the point set, its height, its coefficients and the primes. -/
theorem gridChartRegularBlocks (D : ℕ) (hr : 0 < r) (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i)
    (w γ κ : ℝ) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ ζ C X₀ : ℝ, 0 < ζ ∧ 1 ≤ C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ < X → ∀ (T : GridChartTree ι d)
      (start : T.box → GridPatchState ℂ GridChartPiece d), (∀ u : T.box, gridChartStateAt T 0 u (start u)) →
      (∀ i ≤ r, gridTreeDegree T i ≤ D) → T.H ≤ X^w →
      ∃ (minor : T.box → GridPatchState ℂ GridChartPiece d → ℤ) (A : Fin r → Finset ℕ),
        (∀ u s, s ∈ patchBlockPath (chartTreePlan T) start A u → minor u s ≠ 0 ∧ gridChartGoodAway T u s (minor u s)) ∧
        (∀ i, a i+γ ≤ ζ*(A i).card ∧ ζ*(A i).card ≤ a i+2*γ) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i p, p ∈ A i → p.Prime ∧ X^ζ ≤ (p : ℝ) ∧ (p : ℝ) ≤ C*X^ζ) ∧
        ∃ good : Finset T.box, (T.box.card : ℝ)/2 ≤ good.card ∧ ∀ u ∈ good, ∀ i,
          (((A i).filter (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath (chartTreePlan T) start A u).map (minor u)).prod)).card : ℝ) ≤ κ*(A i).card := by
  obtain ⟨K,hK,B,bound⟩ := gridChartPathObstructions (ι := ι) (d := d) (r := r) D
  obtain ⟨ζ,C,hζ,hC,select⟩ := patchRegularPrimeBlocks (K := ℂ) (ι := ι) (σ := GridChartPiece)
    r d hr a ha (1+w*B) γ κ hγ hκ
  refine ⟨ζ,C,K,hζ,hC,hK,?_⟩
  intro X hX T start root stages height
  have pos := zero_lt_one.trans_le (hK.trans hX.le)
  obtain ⟨minor,good⟩ := bound T start root stages
  have scale : K*T.H^B ≤ X^(1+w*(B : ℝ)) := calc
    _ ≤ X*(X^w)^B := mul_le_mul hX.le (pow_le_pow_left₀ (zero_le_one.trans T.one_le) height B)
      (pow_nonneg (zero_le_one.trans T.one_le) _) pos.le
    _ = _ := by rw [Real.rpow_add pos,Real.rpow_one,Real.rpow_mul pos.le,Real.rpow_natCast]
  obtain ⟨A,width,disj,primes,points,many,reg⟩ := select X (hK.trans_lt hX) (chartTreePlan T) start minor
    (fun u A s hs => ⟨(good u A s hs).1,(good u A s hs).2.1.trans scale⟩)
  exact ⟨minor,A,fun u s hs => ⟨(good u A s hs).1,(good u A s hs).2.2⟩,width,disj,primes,points,many,reg⟩

end
end SquareFreeQuintic
