/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedUniformPrimes
public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedBalancedCut
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreeLeaves
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowPrimeWidths

/-! From the actual prime blocks and local leaf bounds to the cost of one box. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
/-- The biprojective five-stage instance of adaptive-prime counting, using
the deletion argument of OpenAI Math for weighted affine counting. Each
stage uses the refined projective classes and counts the original indices.
The extra integers are fixed before choosing the prime blocks. -/
theorem gridProjectedRegularWindowCount {ι : Type} {d : ℕ} (D N : ℕ) (ε γ κ : ℝ)
    (hε : 0<ε) (hγ : 0<γ) (hκ : 0<κ) (κle : κ≤1) (loss : κ*(1+5*γ)≤γ/2)
    (overhead : ∀ a q : ℝ, 0≤a → a≤1 → 0≤q → q≤5 → (a+2*γ)*(q+8*κ)≤a*q+ε/10) :
    ∃ (C X₀ : ℝ), 0<C ∧ 1≤X₀ ∧ ∀ X : ℝ, X₀<X → ∀ (T : GridChartTree ι d)
      (L : GridChartProjectionCovers T) (start : T.box → GridPatchState ℂ GridProjectedNode d),
      (∀ u : T.box, gridProjectedStateAt T L 0 u (start u)) → T.dimension=5 →
      (∀ i≤5, gridTreeDegree T i≤D) → (∀ i<5, T.degree i≤D) → T.H≤X^(2:ℝ) →
      ∀ (ρ : Fin 5 → ℝ), 0≤ρ 4 → cumulativeExponent ρ 0≤1 →
      ∀ (extra : T.box → GridPatchState ℂ GridProjectedNode d → ℤ),
      (∀ u s, extra u s≠0 ∧ |(extra u s:ℝ)|≤X^(N:ℝ)) →
      ∀ B : ℝ, 0≤B →
      (∀ (A : Fin 5 → Finset ℕ) (i : Fin 5) (u : T.box) (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ)),
        gridProjectedStageState T L start A i u=(some s,V) → affineDimension s.1.1=5-i.val →
        ∀ bad : ℤ, extra u (some s,V) ∣ bad → gridChartGoodAway T u (some s.1,V) bad →
        gridChartProjectedGoodAway T L u (some s.1,V) bad →
        (∀ p ∈ cumulativeBlockPrimes A i.val,p.Prime) →
        X^(ρ i.rev+γ/2) ≤ ((∏ p ∈ (cumulativeBlockPrimes A i.val).filter (fun p : ℕ => ¬(p:ℤ)∣bad),p:ℕ):ℝ) →
        gridProjectedStrictChild T L s u i V A ∨ ((gridProjectedClassPoints T L s u i A).card:ℝ)≤B) →
      (∀ (Q : Finset T.box) (s : GridProjectedNode) [s.1.1.IsPrime], affineDimension s.1.1=0 →
        (∀ z ∈ Q, (gridProjectedTreePlan T L).onPatch s z) → (Q.card:ℝ)≤B) →
      (T.box.card:ℝ) ≤ C*(univ.image start).card*B*X^((∑ k,cumulativeExponent ρ k)+ε/2) := by
  obtain ⟨ζ,W,X₀,Mcap,ζp,Ws,X₀s,chooseBlocks⟩ :=
    gridProjectedRegularBlocksUniformOfExtra (ι := ι) (d := d) D N (by decide : 0<5) 1 2 γ κ hγ hκ
  choose K Kp split using fun i : Fin 5 =>
    gridProjectedBlockStepPowerCost (ι := ι) (d := d) (r := 5) D Mcap (5-i.val) 5 W Ws
  let U := max 1 (univ.sup' (f := K) univ_nonempty)
  have U1 : 1≤U := le_max_left ..
  have KU (i : Fin 5) : K i≤U := (le_sup' K (mem_univ i)).trans (le_max_right ..)
  refine ⟨2*U^5,X₀,by positivity,X₀s,?_⟩
  intro X large T L start root dimension degree cols height ρ last top extra extraSize B hB stops terminal
  have x1 : 1<X := X₀s.trans_lt large
  have xp : 0<X := zero_lt_one.trans x1
  let a := windowPrimeWidth ρ
  obtain ⟨aRange,aPart,aTotal,aSum⟩ := windowPrimeWidths ρ last top
  have loss' : κ*((∑ i,a i)+(5:ℕ)*γ)≤γ/2 := by
    change κ*((∑ i,a i)+5*γ)≤γ/2
    rw [show (∑ i,a i)=cumulativeExponent ρ 0 from aTotal]
    exact (mul_le_mul_of_nonneg_left (add_le_add top le_rfl) hκ.le).trans loss
  obtain ⟨Aminor,A,valid,width,disj,primes,points,many,regular⟩ :=
    chooseBlocks a aRange X large T L start root degree height extra (fun u _ s _ => extraSize u s)
  let state := gridProjectedStageState T L start A
  have atState (i : ℕ) (hi : i≤5) (u : T.box) := gridProjectedStageSpec T L start root A i hi u
  have cumPrime (i : ℕ) {p : ℕ} (hp : p ∈ cumulativeBlockPrimes A i) : p.Prime := by
    obtain ⟨j,_,mem⟩ := mem_biUnion.mp hp
    exact (primes j p mem).1
  let growth (i : Fin 5) := U*X^((5-(i.val:ℝ))*a i+ε/10)
  have qCast (i : Fin 5) : ((5-i.val:ℕ):ℝ)=5-i.val := Nat.cast_sub (by omega)
  have growthPos (i : Fin 5) : 1≤growth i := by
    have dim : 0≤(5:ℝ)-i.val := (qCast i) ▸ Nat.cast_nonneg _
    exact one_le_mul_of_one_le_of_one_le U1 (Real.one_le_rpow x1.le (by
      exact add_nonneg (mul_nonneg dim (aRange i).1) (by positivity)))
  have count := gridProjectedTreeLeafCount T L start root A (fun j p hp => (primes j p hp).1)
    points dimension.le B hB growth growthPos
  have bound := count (by
    intro i s V u Q hu sub rank here past primeCum
    let M := Nat.floor (W*X^ζ)
    let b := Nat.floor (κ*(A i).card)
    let bad (z : T.box) := Aminor z (state i z)
    have row (z : T.box) (hz : z∈Q) : gridProjectedStateAt T L i z (some s,V) :=
      (here z hz) ▸ (atState i (by omega) z).1
    have validChart (z : T.box) (hz : z∈Q) : gridChartStateAt T i z (some s.1,V) := by
      obtain ⟨s',eq,_,atChart⟩ := row z hz
      have same : s'=s := (Option.some.inj eq).symm
      exact same ▸ atChart
    have good (z : T.box) (hz : z∈Q) : gridChartGoodAway T z (some s.1,V) (bad z) := by
      have prop := (valid z (state i z) (atState i (by omega) z).2).2.2.1
      have geom : gridProjectedAmbientState (state i z)=(some s.1,V) := congrArg gridProjectedAmbientState (here z hz)
      exact geom ▸ prop
    have badCount (z : T.box) (hz : z∈Q) : ((A i).filter (fun p : ℕ => (p:ℤ)∣bad z)).card ≤ b := by
      apply Nat.le_floor
      have factor : bad z ∣ ((patchBlockPath (gridProjectedTreePlan T L) start A z).map (Aminor z)).prod :=
        List.dvd_prod (List.mem_map_of_mem (atState i (by omega) z).2)
      have subBad : ((A i).filter (fun p : ℕ => (p:ℤ)∣bad z)) ⊆
          (A i).filter (fun p : ℕ => (p:ℤ) ∣ ((patchBlockPath (gridProjectedTreePlan T L) start A z).map (Aminor z)).prod) := by
        intro p hp
        obtain ⟨mem,dvd⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem,dvd.trans factor⟩
      exact ((Nat.cast_le (α := ℝ)).mpr (card_le_card subBad)).trans (regular z (sub hz) i)
    have mw : 1≤M := Nat.le_floor (by simpa using one_le_mul_of_one_le_of_one_le Ws (Real.one_le_rpow x1.le ζp.le))
    have Wpos : 0≤W*X^ζ := by positivity
    have raw := split i T L s V A i dimension (cols _ (by omega)) (degree _ (by omega)) (degree _ (by omega))
      rank (fun p hp => (primes i p hp).1) primeCum u Q past (validChart u hu) row bad good M b mw
      (fun p hp => Nat.le_floor (primes i p hp).2.2) badCount X ζ (a i) γ κ x1.le ζp.le hκ.le κle
      (width i).2.2 (Nat.floor_le (by positivity)) (width i).2.1 (Nat.floor_le Wpos)
    have q0 : 0≤((5-i.val:ℕ):ℝ) := Nat.cast_nonneg _
    have q5 : ((5-i.val:ℕ):ℝ)≤5 := by exact_mod_cast (Nat.sub_le 5 i.val)
    have exp : (a i+2*γ)*(((5-i.val:ℕ):ℝ)+8*κ) ≤ (5-(i.val:ℝ))*a i+ε/10 := calc
      _ ≤ a i*((5-i.val:ℕ):ℝ)+ε/10 := overhead (a i) (5-i.val:ℕ) (aRange i).1 (aRange i).2 q0 q5
      _ = _ := by rw [qCast i,mul_comm (a i)]
    exact raw.trans (mul_le_mul (KU i) (Real.rpow_le_rpow_of_exponent_le x1.le exp)
      (Real.rpow_nonneg xp.le _) (zero_le_one.trans U1))) (by
    intro i u hu s V here rank
    have good := valid u (state i u) (atState i (by omega) u).2
    have product := gridProjectedStageGoodProduct T L start root Aminor A u X ζ γ κ x1.le ζp.le hγ
      hκ.le κle a (fun k => ρ k.rev) (fun j => (aRange j).1) loss' (fun j => (width j).1)
      disj (fun j p hp => (primes j p hp).2.1)
      (fun j => (windowCumulativeExponent ρ).1 j.rev |>.trans_eq (aPart j).symm) (regular u hu) i
    have same : state i u=(some s,V) := here
    have geom : gridProjectedAmbientState (state i u)=(some s.1,V) := by simp only [same,gridProjectedAmbientState,Option.map_some]
    obtain ⟨_,dvd,g,h⟩ := good
    exact stops A i u s V here rank (Aminor u (state i u)) (same ▸ dvd) (geom ▸ g) (geom ▸ h)
      (fun p hp => cumPrime i.val hp) product) (by
    intro Q s V _ here dim
    by_cases empty : Q=∅
    · simpa [empty] using hB
    obtain ⟨u,hu⟩ := ne_empty_iff_nonempty.mp empty
    have row : gridProjectedStateAt T L 5 u (some s,V) := (here u hu) ▸ (atState 5 le_rfl u).1
    obtain ⟨parent,eq,_,C,eqC,prime,_,_,_,_,_⟩ := row
    have same : parent=s := (Option.some.inj eq).symm
    subst parent
    obtain rfl := Option.some.inj eqC
    let _ : s.1.1.IsPrime := prime
    apply terminal Q s dim
    intro z hz
    have row : gridProjectedStateAt T L 5 z (some s,V) := (here z hz) ▸ (atState 5 le_rfl z).1
    obtain ⟨old,eq,lab,C,eqC,_,_,_,_,_,on⟩ := row
    have same : old=s := (Option.some.inj eq).symm
    subst old
    obtain rfl := Option.some.inj eqC
    exact ⟨on,lab⟩)
  have telescope : (∏ i,growth i) = U^5*X^((∑ k,cumulativeExponent ρ k)+ε/2) := by
    have small : (∑ _k : Fin 5, ε/10)=ε/2 := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    dsimp only [growth]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.rpow_sum_of_pos xp,
      sum_add_distrib,show (∑ k : Fin 5,(5-(k.val:ℝ))*a k)=∑ k,cumulativeExponent ρ k from aSum,small]
  rw [telescope] at bound
  nlinarith only [many,bound]

end
end SquareFreeQuintic
