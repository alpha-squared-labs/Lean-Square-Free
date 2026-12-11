/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartBlocks
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedCover
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedObstruction

/-! Projected chart factors on the unchanged adaptive paths. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {ι : Type*} {d r : ℕ}

def gridChartProjectionDropsOne (T : GridChartTree ι d)
    (I : Ideal (MvPolynomial (Fin 8) ℂ)) (side : Bool) : Prop :=
  affineDimension (chartProjectionIdeal I (gridChartProjection T side)) + 1 = affineDimension I

/-- The cover of each eligible side is fixed by the parent and original box.
Its bounds may be read at any stage budget that bounds that parent. -/
structure GridChartProjectionCovers (T : GridChartTree ι d) where
  cover : Ideal (MvPolynomial (Fin 8) ℂ) → Bool → List GridProjectedPiece
  valid (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime] (side : Bool) (e : ℕ) :
    affineDegree I ≤ e → gridChartProjectionDropsOne T I side →
      gridChartProjectedCoverSpec T I side 4 (32*e) (cover I side)

private theorem projectedCoverBudgetsMono (h : ℕ) :
    Monotone (patchCountBudget 4 0 h) ∧ Monotone (patchDegreeBudget 4 0 h) := by
  induction h with
  | zero =>
    exact ⟨fun _ _ _ => le_rfl, fun _ _ le => by simpa [patchDegreeBudget] using le⟩
  | succ h ih =>
    have next : Monotone (patchNextDegree 4 0) := by
      intro a b le
      simp only [patchNextDegree, max_eq_left (Nat.zero_le _)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ le) le
    exact ⟨fun _ _ le => Nat.add_le_add_left (Nat.mul_le_mul (next le) (ih.1 (next le))) 1,
      fun _ _ le => max_le_max (max_le_max le le_rfl) (ih.2 (next le))⟩

/-- Relative dimension one gives a uniform input degree for every projected
cover, with a bound depending only on the already fixed parent budget. -/
theorem gridChartProjectionCovers (T : GridChartTree ι d) : Nonempty (GridChartProjectionCovers T) := by
  let parentDegree (I : Ideal (MvPolynomial (Fin 8) ℂ)) := ⌈affineDegree I⌉₊
  let covers (I : Ideal (MvPolynomial (Fin 8) ℂ)) (side : Bool) :=
    if h : ∃ L, gridChartProjectedCoverSpec T I side 4 (32*parentDegree I) L then h.choose else []
  refine ⟨⟨covers,?_⟩⟩
  intro I prime side e deg drop
  let v := gridChartProjection T side
  let J := chartProjectionIdeal I v
  let k := affineDimension J
  obtain ⟨free,inj,_⟩ := affineDimension_independent_coordinates J Ideal.IsPrime.ne_top'
  have dim : k ≤ 4 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective free inj
  have parent : affineDimension I = k+1 := Eq.symm drop
  have nonneg : 0≤affineDegree J := zero_le_one.trans (one_le_affineDegree J Ideal.IsPrime.ne_top')
  have degree : affineDegree J ≤ (32*parentDegree I : ℕ) := calc
    _ ≤ ((k+1:ℕ):ℚ)*affineDegree J :=
      le_mul_of_one_le_left nonneg (by exact_mod_cast (show 1 ≤ k+1 by omega))
    _ ≤ (2:ℚ)^(k+1)*affineDegree I := chartProjectionDegreeBound I v k rfl parent (gridParentGeneric I).2.1
    _ ≤ (2:ℚ)^5*(parentDegree I:ℚ) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.le_ceil (affineDegree I))
        (zero_le_one.trans (one_le_affineDegree I Ideal.IsPrime.ne_top')) (by positivity)
    _ = (32*parentDegree I : ℕ) := by norm_num [Nat.cast_mul]
  have existsL := gridChartProjectedCover T I side 4 (32*parentDegree I) dim degree
  have spec : gridChartProjectedCoverSpec T I side 4 (32*parentDegree I) (covers I side) := by
    simpa only [covers,dite_eq_left existsL] using existsL.choose_spec
  obtain ⟨len,valid,hit⟩ := spec
  have budget : 32*parentDegree I ≤ 32*e := Nat.mul_le_mul_left _ (Nat.ceil_le.mpr deg)
  obtain ⟨countMono,degreeMono⟩ := projectedCoverBudgetsMono 4
  refine ⟨len.trans (countMono budget),?_,hit⟩
  intro Q mem
  obtain ⟨pr,sub,dimQ,degQ,onQ,bd⟩ := valid Q mem
  exact ⟨pr,sub,dimQ,degQ.trans (by exact_mod_cast degreeMono budget),onQ,bd.mono (degreeMono budget)⟩

/-- The selected original point is smooth on its fixed projected piece at
every prime away from the joint obstruction. -/
def gridChartProjectedGoodAway (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (u : T.box) (state : GridPatchState ℂ GridChartPiece d) (v : ℤ) : Prop :=
  ∃ C, state.1 = some C ∧ ∀ side, gridChartProjectionDropsOne T C.1 side →
    ∃ Q, gridChartSelectedProjection T side u (L.cover C.1 side) = some Q ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p:ℤ)∣v →
        gridProjectedGoodAt Q.2 (gridChartProjection T side) T.vars T.a T.b (T.dir u) p

/-- The same height bound and modular tests apply to any geometrically
valid ambient state, including one reached after refining by projected labels. -/
theorem gridChartProjectedStateObstruction (D : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∃ B : ℕ, ∀ (T : GridChartTree ι d)
      (L : GridChartProjectionCovers T) (u : T.box) (s : GridPatchState ℂ GridChartPiece d),
      (∃ i, gridChartStateAt T i u s ∧ gridTreeDegree T i ≤ D) →
      ∃ v : ℤ, v ≠ 0 ∧ |(v:ℝ)| ≤ C*T.H^B ∧
        gridChartGoodAway T u s v ∧ gridChartProjectedGoodAway T L u s v := by
  obtain ⟨K,hK,B,parentBound⟩ := boundedGridPatchObstruction D
  obtain ⟨L,hL,E,baseBound⟩ := boundedGridProjectedPointObstruction (patchDegreeBudget 4 0 4 (32*D))
  have constant : 1 ≤ K*L*L := calc
    _ ≤ K := hK
    _ ≤ K*L := le_mul_of_one_le_right (zero_le_one.trans hK) hL
    _ ≤ K*L*L := le_mul_of_one_le_right (by positivity) hL
  refine ⟨K*L*L,constant,B+E+E,?_⟩
  intro T covers u s valid
  obtain ⟨i,⟨C,eqn,prime,_,deg,on,bd,hit⟩,stage⟩ := valid
  let _ : C.1.IsPrime := prime
  have ax := T.axes u u.property
  have ht := T.height u u.property
  obtain ⟨parent,nz,sz,tests⟩ := parentBound C.1 C.2 T.vars T.a T.b (T.dir u) T.H T.one_le
    (bd.mono stage) on hit ax.1 ax.2 ht
  have chooseSide (side : Bool) :
      ∃ v : ℤ, v ≠ 0 ∧ |(v:ℝ)|≤L*T.H^E ∧
        (gridChartProjectionDropsOne T C.1 side →
          ∃ Q, gridChartSelectedProjection T side u (covers.cover C.1 side) = some Q ∧
            ∀ (p : ℕ) [Fact p.Prime], ¬ (p:ℤ)∣v →
              gridProjectedGoodAt Q.2 (gridChartProjection T side) T.vars T.a T.b (T.dir u) p) := by
    by_cases drop : gridChartProjectionDropsOne T C.1 side
    · have spec := covers.valid C.1 side D (deg.trans (by exact_mod_cast stage)) drop
      obtain ⟨Q,selected,onQ⟩ := spec.2.2 u hit.1
      have memQ : Q ∈ covers.cover C.1 side := List.mem_of_find?_eq_some selected
      obtain ⟨_,_,_,_,equations,bounded⟩ := spec.2.1 Q memQ
      obtain ⟨v,live,height,good⟩ := baseBound Q.2 (gridChartProjection T side) T.vars T.a T.b (T.dir u)
        T.H T.one_le bounded (fun j => onQ.1 _ (equations.2.1 j)) onQ.2 ax ht
      exact ⟨v,live,height,fun _ => ⟨Q,selected,good⟩⟩
    · refine ⟨1,by norm_num,?_,fun h => (drop h).elim⟩
      simpa using (le_mul_of_one_le_right (show 0≤L from zero_le_one.trans hL)
        (one_le_pow₀ T.one_le (n := E))).trans' hL
  obtain ⟨left,nl,sl,gl⟩ := chooseSide false
  obtain ⟨right,nr,sr,gr⟩ := chooseSide true
  let combined := parent * left * right
  refine ⟨combined,mul_ne_zero (mul_ne_zero nz nl) nr,?_,?_,?_⟩
  · have heightNonneg : 0 ≤ T.H := zero_le_one.trans T.one_le
    simp only [combined,Int.cast_mul,abs_mul,pow_add]
    calc
      _ ≤ (K*T.H^B)*(L*T.H^E)*(L*T.H^E) :=
        mul_le_mul (mul_le_mul sz sl (abs_nonneg _) (by positivity)) sr (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have dvd : parent ∣ combined := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    exact ⟨C,eqn,fun p _ h => tests p (fun div => h (div.trans dvd))⟩
  · refine ⟨C,eqn,?_⟩
    intro side drop
    cases side
    · have dvd : left ∣ combined := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
      obtain ⟨Q,selected,good⟩ := gl drop
      exact ⟨Q,selected,fun p _ h => good p (fun div => h (div.trans dvd))⟩
    · have dvd : right ∣ combined := dvd_mul_left _ _
      obtain ⟨Q,selected,good⟩ := gr drop
      exact ⟨Q,selected,fun p _ h => good p (fun div => h (div.trans dvd))⟩

/-- Add the two projected factors to the original parent obstruction.
Both the ordered covers and the obstruction function work for every
possible deletion path on the same box. -/
theorem gridChartPathProjectedObstructions (D : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∃ B : ℕ, ∀ (T : GridChartTree ι d)
      (start : T.box → GridPatchState ℂ GridChartPiece d),
      (∀ u : T.box, gridChartStateAt T 0 u (start u)) → (∀ i ≤ r, gridTreeDegree T i ≤ D) →
      ∃ (L : GridChartProjectionCovers T) (minor : T.box → GridPatchState ℂ GridChartPiece d → ℤ),
        ∀ (u : T.box) (A : Fin r → Finset ℕ) (s : GridPatchState ℂ GridChartPiece d),
          s ∈ patchBlockPath (chartTreePlan T) start A u →
          minor u s ≠ 0 ∧ |(minor u s:ℝ)| ≤ C*T.H^B ∧
          gridChartGoodAway T u s (minor u s) ∧ gridChartProjectedGoodAway T L u s (minor u s) := by
  obtain ⟨C,hC,B,bound⟩ := gridChartProjectedStateObstruction (ι := ι) (d := d) D
  refine ⟨C,hC,B,?_⟩
  intro T start root stages
  obtain ⟨covers⟩ := gridChartProjectionCovers T
  have chooseState (u : T.box) (s : GridPatchState ℂ GridChartPiece d) :
      ∃ v : ℤ, (∃ i ≤ r, gridChartStateAt T i u s) →
        v ≠ 0 ∧ |(v:ℝ)| ≤ C*T.H^B ∧
        gridChartGoodAway T u s v ∧ gridChartProjectedGoodAway T covers u s v := by
    by_cases valid : ∃ i ≤ r, gridChartStateAt T i u s
    · obtain ⟨i,hi,hs⟩ := valid
      obtain ⟨v,nz,sz,g⟩ := bound T covers u s ⟨i,hs,stages i hi⟩
      exact ⟨v,fun _ => ⟨nz,sz,g⟩⟩
    · exact ⟨1,fun h => (valid h).elim⟩
  choose minor spec using chooseState
  exact ⟨covers,minor,fun u A s hs => spec u s (gridChartPath T start root A u s hs)⟩

/-- Regular prime blocks retaining at least half of the original points
simultaneously control the parent and every eligible projected chart. -/
theorem gridChartProjectedRegularBlocks (D : ℕ) (hr : 0 < r) (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i)
    (w γ κ : ℝ) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ ζ C X₀ : ℝ, 0 < ζ ∧ 1 ≤ C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ < X → ∀ (T : GridChartTree ι d)
      (start : T.box → GridPatchState ℂ GridChartPiece d), (∀ u : T.box, gridChartStateAt T 0 u (start u)) →
      (∀ i ≤ r, gridTreeDegree T i ≤ D) → T.H ≤ X^w →
      ∃ (L : GridChartProjectionCovers T) (minor : T.box → GridPatchState ℂ GridChartPiece d → ℤ)
        (A : Fin r → Finset ℕ),
        (∀ u s, s ∈ patchBlockPath (chartTreePlan T) start A u →
          minor u s ≠ 0 ∧ gridChartGoodAway T u s (minor u s) ∧ gridChartProjectedGoodAway T L u s (minor u s)) ∧
        (∀ i, a i+γ ≤ ζ*(A i).card ∧ ζ*(A i).card ≤ a i+2*γ) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i p, p ∈ A i → p.Prime ∧ X^ζ ≤ (p : ℝ) ∧ (p : ℝ) ≤ C*X^ζ) ∧
        ∃ good : Finset T.box, (T.box.card : ℝ)/2 ≤ good.card ∧ ∀ u ∈ good, ∀ i,
          (((A i).filter (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath (chartTreePlan T) start A u).map (minor u)).prod)).card : ℝ)
            ≤ κ*(A i).card := by
  obtain ⟨K,hK,B,bound⟩ := gridChartPathProjectedObstructions (ι := ι) (d := d) (r := r) D
  obtain ⟨ζ,C,hζ,hC,select⟩ := patchRegularPrimeBlocks (K := ℂ) (ι := ι) (σ := GridChartPiece)
    r d hr a ha (1+w*B) γ κ hγ hκ
  refine ⟨ζ,C,K,hζ,hC,hK,?_⟩
  intro X hX T start root stages height
  have pos := zero_lt_one.trans_le (hK.trans hX.le)
  obtain ⟨L,minor,good⟩ := bound T start root stages
  have scale : K*T.H^B ≤ X^(1+w*(B : ℝ)) := calc
    _ ≤ X*(X^w)^B := mul_le_mul hX.le (pow_le_pow_left₀ (zero_le_one.trans T.one_le) height B)
      (pow_nonneg (zero_le_one.trans T.one_le) _) pos.le
    _ = _ := by rw [Real.rpow_add pos,Real.rpow_one,Real.rpow_mul pos.le,Real.rpow_natCast]
  obtain ⟨A,width,disj,primes,points,many,reg⟩ := select X (hK.trans_lt hX) (chartTreePlan T) start minor
    (fun u A s hs => ⟨(good u A s hs).1,(good u A s hs).2.1.trans scale⟩)
  exact ⟨L,minor,A,fun u s hs => ⟨(good u A s hs).1,(good u A s hs).2.2⟩,width,disj,primes,points,many,reg⟩

end
end SquareFreeQuintic
