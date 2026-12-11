/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.DeterminantMethod
import Mathlib.Data.Pi.Interval
import Mathlib.NumberTheory.Bertrand

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter
noncomputable section

/-- The signed integer origin of the four-dimensional cell of side 1/M. -/
def directionGridCell (M : ℕ) (x : Fin 4 → ℝ) (i : Fin 4) : ℤ := ⌊(M : ℝ) * x i⌋

/-- The unscaled lattice at the signed origin c. -/
def gridLatticeVector (M : ℕ) (c : Fin 4 → ℤ) (q : Fin 5 → ℤ) : Fin 5 → ℤ :=
  Fin.cons (q 0) (fun i => (M : ℤ) * q i.succ - c i * q 0)

/-- A nonzero lattice vector in the integer cube of radius T. -/
def shortGridOrigin (M T : ℕ) (c : Fin 4 → ℤ) : Prop :=
  ∃ q : Fin 5 → ℤ, gridLatticeVector M c q ≠ 0 ∧
    ∀ i, (gridLatticeVector M c q i).natAbs ≤ T

def gridCube (b : Fin 4 → ℤ) (R : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun i => Icc (b i - R) (b i + R))

private theorem gridCube_card (b : Fin 4 → ℤ) (R : ℕ) :
    (gridCube b R).card = (2*R+1)^4 := by
  have h (i : Fin 4) : (Icc (b i - R) (b i + R)).card = 2*R+1 := by
    rw [Int.card_Icc]; omega
  simp [gridCube, Fintype.card_piFinset, h]

private theorem gridCell_mem (M : ℕ) (x : Fin 4 → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    directionGridCell M x ∈ gridCube 0 M := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := abs_le.mp (hx i)
  have lo := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg M (α := ℝ))
  have hi := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg M (α := ℝ))
  refine mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using lo), ?_⟩
  simpa [directionGridCell] using Int.floor_mono hi

/-- In the signed grid [-M,M]^4, a residue has at most 3^4 representatives,
including both endpoints. Count only origins of genuine short lattice vectors. -/
theorem signedShortGridOrigins (M T : ℕ) (hp : M.Prime) (hT : T < M)
    (s : Finset (Fin 4 → ℤ)) (bounded : s ⊆ gridCube 0 M)
    (short : ∀ c ∈ s, shortGridOrigin M T c) : s.card ≤ 3^4 * (2*T+1)^5 := by
  classical
  let reduce (c : Fin 4 → ℤ) := fun i => (c i : ZMod M)
  let carry (c : Fin 4 → ℤ) := fun i => c i / M
  have pos : 0 < (M : ℤ) := by exact_mod_cast hp.pos
  have fibre (a : Fin 4 → ZMod M) : (s.filter (fun c => reduce c = a)).card ≤ 3^4 := by
    calc
      _ ≤ (gridCube 0 1).card := by
        apply card_le_card_of_injOn carry
        · intro c hc
          apply Fintype.mem_piFinset.mpr
          intro i
          obtain ⟨lo,hi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp (bounded (mem_filter.mp hc).1) i)
          simp only [Pi.zero_apply, zero_sub, zero_add] at lo hi
          apply mem_Icc.mpr
          simp only [Pi.zero_apply, zero_sub, zero_add, Nat.cast_one]
          change (-1 : ℤ) ≤ c i / M ∧ c i / M ≤ 1
          refine ⟨(Int.le_ediv_iff_mul_le pos).2 (by simpa using lo), ?_⟩
          have lt : c i / M < 2 := (Int.ediv_lt_iff_lt_mul pos).2 (by linarith)
          omega
        · intro c hc d hd eqn
          have same := (mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm
          funext i
          have r := (ZMod.intCast_eq_intCast_iff' (c i) (d i) M).mp (congrFun same i)
          have q : c i / M = d i / M := congrFun eqn i
          calc
            c i = c i % M + M * (c i / M) := (Int.emod_add_mul_ediv ..).symm
            _ = d i := by rw [r,q,Int.emod_add_mul_ediv]
      _ = 3^4 := gridCube_card 0 1
  have count := card_le_mul_card_image (f := reduce) s (3^4) fun a _ => fibre a
  apply count.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (shortLatticeBoxes M T hp hT)
  rw [← Set.ncard_coe_finset]
  have : NeZero M := ⟨hp.ne_zero⟩
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro a ha
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
  obtain ⟨q,ne,small⟩ := short c hc
  refine ⟨gridLatticeVector M c q,ne,small,fun i => ?_⟩
  simp [gridLatticeVector,reduce,sub_eq_neg_add]

/-- Uniform diameter within a grid fibre implies finitely many partner cells.
The hypotheses are in scaled integral-basis directions, before rounding. -/
theorem gridPartnersOfDiameter {ι : Type*} (s : Finset ι) (M K : ℕ)
    (source target : ι → Fin 4 → ℝ)
    (control : ∀ a ∈ s, ∀ b ∈ s, directionGridCell M (source a) = directionGridCell M (source b) →
      ∀ i, |(M : ℝ) * (target a i - target b i)| ≤ K) (c : Fin 4 → ℤ) :
    ((s.filter fun a => directionGridCell M (source a) = c).image
      (fun a => directionGridCell M (target a))).card ≤ (2*K+1)^4 := by
  classical
  let points := s.filter (fun a => directionGridCell M (source a) = c)
  change (points.image _).card ≤ _
  rcases points.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  rw [← gridCube_card (directionGridCell M (target a)) K]
  apply card_le_card
  intro v hv
  obtain ⟨b,hbPoint,rfl⟩ := mem_image.mp hv
  obtain ⟨haS,ea⟩ := mem_filter.mp ha
  obtain ⟨hbS,eb⟩ := mem_filter.mp hbPoint
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨lo,hi⟩ := abs_le.mp (control b hbS a haS (eb.trans ea.symm) i)
  rw [mul_sub] at lo hi
  have ab := Int.floor_mono (show (M : ℝ)*target a i ≤ (M : ℝ)*target b i + K by linarith)
  have ba := Int.floor_mono (show (M : ℝ)*target b i ≤ (M : ℝ)*target a i + K by linarith)
  simp only [Int.floor_add_natCast] at ab ba
  apply mem_Icc.mpr
  dsimp [directionGridCell]
  omega

/-- Project the selected points to their ordered pair of signed grid origins. -/
def occupiedGridPairs {ι : Type*} (M : ℕ) (s : Finset ι) (x y : ι → Fin 4 → ℝ) :=
  s.image (fun a => (directionGridCell M (x a), directionGridCell M (y a)))

/-- Oscillation of the partner coordinates on one source cell in a fixed chart. -/
def gridPartnerDiameter {ι : Type*} (M K : ℕ) (s : Finset ι) (x y : ι → Fin 4 → ℝ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, directionGridCell M (x a) = directionGridCell M (x b) →
    ∀ i, |(M : ℝ) * (y a i - y b i)| ≤ K

private theorem occupiedGridPairs_card {ι : Type*} {M K : ℕ} {s : Finset ι}
    {x y : ι → Fin 4 → ℝ} (osc : gridPartnerDiameter M K s x y) :
    (occupiedGridPairs M s x y).card ≤ (2*K+1)^4 * (s.image (directionGridCell M ∘ x)).card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ ha
  · intro c _
    apply le_trans _ (gridPartnersOfDiameter s M K x y osc c)
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hp,eqn⟩ := mem_filter.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,eqn⟩)
    · intro p hp q hq h
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h

private theorem shortLeftGridPairs {ι : Type*} {M T K : ℕ} (prime : M.Prime) (lt : T < M)
    {s : Finset ι} {x y : ι → Fin 4 → ℝ} (osc : gridPartnerDiameter M K s x y)
    (hx : ∀ a ∈ s, ∀ i, |x a i| ≤ 1)
    (short : ∀ a ∈ s, shortGridOrigin M T (directionGridCell M (x a))) :
    (occupiedGridPairs M s x y).card ≤ (2*K+1)^4 * (3^4*(2*T+1)^5) := by
  apply (occupiedGridPairs_card osc).trans
  apply Nat.mul_le_mul_left
  apply signedShortGridOrigins M T prime lt
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact gridCell_mem M (x a) (hx a ha)
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact short a ha

/-- Within a chart, count the base layer and the union of the two possible
short-vector sides in a positive layer. Constants are uniform over the point set. -/
theorem pairedGridLayerCount {ι : Type*} {M T K : ℕ} (prime : M.Prime) (lt : T < M)
    (s : Finset ι) (x y : ι → Fin 4 → ℝ) (hx : ∀ a ∈ s, ∀ i, |x a i| ≤ 1)
    (hy : ∀ a ∈ s, ∀ i, |y a i| ≤ 1) (xy : gridPartnerDiameter M K s x y)
    (yx : gridPartnerDiameter M K s y x) :
    (occupiedGridPairs M s x y).card ≤ (2*K+1)^4 * (2*M+1)^4 ∧
    ((∀ a ∈ s, shortGridOrigin M T (directionGridCell M (x a)) ∨
      shortGridOrigin M T (directionGridCell M (y a))) →
      (occupiedGridPairs M s x y).card ≤ 2*((2*K+1)^4 * (3^4*(2*T+1)^5))) := by
  classical
  constructor
  · apply (occupiedGridPairs_card xy).trans
    apply Nat.mul_le_mul_left
    rw [← gridCube_card 0 M]
    apply card_le_card
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact gridCell_mem M (x a) (hx a ha)
  intro short
  let left := s.filter (fun a => shortGridOrigin M T (directionGridCell M (x a)))
  let right := s.filter (fun a => shortGridOrigin M T (directionGridCell M (y a)))
  have lsub : left ⊆ s := filter_subset _ _
  have rsub : right ⊆ s := filter_subset _ _
  have lh := shortLeftGridPairs prime lt (s := left) (x := x) (y := y)
    (fun a ha b hb => xy a (lsub ha) b (lsub hb)) (fun a ha => hx a (lsub ha))
    (fun _ ha => (mem_filter.mp ha).2)
  have rh := shortLeftGridPairs prime lt (s := right) (x := y) (y := x)
    (fun a ha b hb => yx a (rsub ha) b (rsub hb)) (fun a ha => hy a (rsub ha))
    (fun _ ha => (mem_filter.mp ha).2)
  have cover : occupiedGridPairs M s x y ⊆ occupiedGridPairs M left x y ∪
      (occupiedGridPairs M right y x).image Prod.swap := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    rcases short a ha with h | h
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩))
    · apply mem_union_right
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩))
  exact (card_le_card cover).trans ((card_union_le ..).trans (by
    have := card_image_le (s := occupiedGridPairs M right y x) (f := Prod.swap)
    omega))

def gridVectorNormSq (v : Fin 5 → ℤ) : ℕ := ∑ i, (v i).natAbs^2

def gridSquaredLengths (M : ℕ) (c : Fin 4 → ℤ) : Set ℕ :=
  {n | ∃ q, gridLatticeVector M c q ≠ 0 ∧ gridVectorNormSq (gridLatticeVector M c q) = n}

private theorem gridSquaredLengths_nonempty (M : ℕ) (c : Fin 4 → ℤ) : (gridSquaredLengths M c).Nonempty := by
  let q : Fin 5 → ℤ := Fin.cons 1 0
  exact ⟨_,q,fun h => by simpa [gridLatticeVector,q] using congrFun h 0,rfl⟩

/-- Euclidean length of the shortest nonzero vector before scaling. -/
def gridShortestLength (M : ℕ) (c : Fin 4 → ℤ) : ℝ :=
  Real.sqrt (sInf (gridSquaredLengths M c) : ℕ)

private theorem gridShortestLength_spec (M : ℕ) (c : Fin 4 → ℤ) :
    0 < gridShortestLength M c ∧ ∃ q, gridLatticeVector M c q ≠ 0 ∧
      ∀ i, ((gridLatticeVector M c q i).natAbs : ℝ) ≤ gridShortestLength M c := by
  obtain ⟨q,hq,len⟩ := Nat.sInf_mem (gridSquaredLengths_nonempty M c)
  have bound (i : Fin 5) : (gridLatticeVector M c q i).natAbs^2 ≤ sInf (gridSquaredLengths M c) := by
    rw [← len]
    exact single_le_sum (f := fun i => (gridLatticeVector M c q i).natAbs^2)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have pos : 0 < sInf (gridSquaredLengths M c) := by
    by_contra! zero
    apply hq
    funext i
    have h := (bound i).trans zero
    simpa using h
  refine ⟨Real.sqrt_pos.mpr (by exact_mod_cast pos),q,hq,fun i => ?_⟩
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast bound i

theorem gridShortestLength_pos (M : ℕ) (c : Fin 4 → ℤ) : 0 < gridShortestLength M c :=
  (gridShortestLength_spec M c).1

/-- The lower edge of the j-layer. The maximum includes the
baseline one, so j = 0 covers every occupied pair. Upper layer
edges may be imposed by restricting the finite point set. -/
def gridLayerRatio (M : ℕ) (X m : ℝ) (c d : Fin 4 → ℤ) : ℝ :=
  max 1 (max (X^(m/5) / gridShortestLength M c) (X^(m/5) / gridShortestLength M d))

/-- No nonempty layer lies above m/5: unscaled lattice vectors have integer coordinates. -/
theorem gridLayerExponent_le {M : ℕ} {X m j : ℝ} (hX : 1 < X) (hm : 0 ≤ m)
    (c d : Fin 4 → ℤ) (layer : X^j ≤ gridLayerRatio M X m c d) : j ≤ m/5 := by
  have least (a : Fin 4 → ℤ) : 1 ≤ gridShortestLength M a := by
    obtain ⟨_,q,ne,h⟩ := gridShortestLength_spec M a
    obtain ⟨i,hi⟩ : ∃ i, gridLatticeVector M a q i ≠ 0 := by
      by_contra! allZero
      exact ne (funext allZero)
    exact (show (1 : ℝ) ≤ (gridLatticeVector M a q i).natAbs by
      exact_mod_cast Int.natAbs_pos.mpr hi).trans (h i)
  have le (a : Fin 4 → ℤ) : X^(m/5) / gridShortestLength M a ≤ X^(m/5) :=
    div_le_self (by positivity) (least a)
  apply (Real.rpow_le_rpow_left_iff hX).mp
  exact layer.trans (max_le (Real.one_le_rpow hX.le (by positivity)) (max_le (le c) (le d)))

theorem gridLayerShortSide {M : ℕ} {X m j : ℝ} (hX : 1 < X) (hj : 0 < j)
    (c d : Fin 4 → ℤ) (layer : X^j ≤ gridLayerRatio M X m c d) :
    shortGridOrigin M ⌊X^(m/5-j)⌋₊ c ∨ shortGridOrigin M ⌊X^(m/5-j)⌋₊ d := by
  have xp := zero_lt_one.trans hX
  have powpos := Real.rpow_pos_of_pos xp j
  have small (v : Fin 4 → ℤ) (h : X^j ≤ X^(m/5) / gridShortestLength M v) :
      shortGridOrigin M ⌊X^(m/5-j)⌋₊ v := by
    obtain ⟨pos,q,ne,bound⟩ := gridShortestLength_spec M v
    have le := (le_div_iff₀ pos).mp h
    refine ⟨q,ne,fun i => Nat.le_floor ?_⟩
    rw [Real.rpow_sub xp]
    apply (bound i).trans
    exact (le_div_iff₀ powpos).2 (by rwa [mul_comm])
  rcases le_max_iff.mp layer with h | h
  · exact (not_le.mpr (Real.one_lt_rpow hX hj) h).elim
  rcases le_max_iff.mp h with h | h
  · exact Or.inl (small c h)
  · exact Or.inr (small d h)

/-- Apply Bertrand's postulate `Nat.exists_prime_lt_and_le_two_mul` to
the positive integer floor of `X^w` to choose the real-scale mesh. -/
theorem existsPrimeGridMesh {X w : ℝ} (hX : 1 ≤ X) (hw : 0 ≤ w) :
    ∃ M : ℕ, M.Prime ∧ X^w < M ∧ (M : ℝ) ≤ 2*X^w := by
  have one := Real.one_le_rpow hX hw
  obtain ⟨p,prime,hp,upper⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊X^w⌋₊
    (Nat.ne_of_gt (Nat.floor_pos.mpr one))
  exact ⟨p,prime,(Nat.lt_of_floor_lt hp), (by
    have u : (p : ℝ) ≤ 2 * (⌊X^w⌋₊ : ℝ) := by exact_mod_cast upper
    exact u.trans (by gcongr; exact Nat.floor_le (by positivity)))⟩

/-- The input exponent, for the actual Euclidean layer ratio. The constant
is independent of M, X, w, j and the finite sample in the chart. -/
theorem pairedGridLayerEstimate (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (s : Finset ι) (x y : ι → Fin 4 → ℝ)
      (X w j : ℝ) (M : ℕ), 1 < X → 0 < w → 0 ≤ j → j ≤ 4*w/5 →
      M.Prime → X^w < M → (M : ℝ) ≤ 2*X^w →
      (∀ a ∈ s, ∀ i, |x a i| ≤ 1) → (∀ a ∈ s, ∀ i, |y a i| ≤ 1) →
      gridPartnerDiameter M K s x y → gridPartnerDiameter M K s y x →
      (∀ a ∈ s, X^j ≤ gridLayerRatio M X (4*w)
        (directionGridCell M (x a)) (directionGridCell M (y a))) →
      ((occupiedGridPairs M s x y).card : ℝ) ≤ C*X^(4*w-5*j) := by
  let B := (2*K+1)^4
  refine ⟨40000*(B : ℝ),by dsimp [B]; positivity,?_⟩
  intro ι s x y X w j M hX hw hj top prime lower upper hx hy xy yx layer
  have xp := zero_lt_one.trans hX
  let t := 4*w/5-j
  let T := ⌊X^t⌋₊
  have tt : 0 ≤ t := by dsimp [t]; linarith
  have one := Real.one_le_rpow hX.le tt
  have trunc : (T : ℝ) ≤ X^t := Nat.floor_le (by positivity)
  have small : T < M := by
    have pw := Real.rpow_le_rpow_of_exponent_le hX.le (by dsimp [t]; linarith : t ≤ w)
    exact_mod_cast (trunc.trans_lt (pw.trans_lt lower))
  obtain ⟨base,late⟩ := pairedGridLayerCount prime small s x y hx hy xy yx
  rcases hj.eq_or_lt with rfl | positive
  · have a : ((occupiedGridPairs M s x y).card : ℝ) ≤ (B : ℝ)*(2*(M : ℝ)+1)^4 := by exact_mod_cast base
    have height : 2*(M : ℝ)+1 ≤ 5*X^w := by linarith [Real.one_le_rpow hX.le hw.le]
    have pow4 : X^(4*w-5*0) = (X^w)^4 := by
      rw [show 4*w-5*0 = w*(4:ℕ) by push_cast; ring, Real.rpow_mul xp.le,Real.rpow_natCast]
    rw [pow4]
    calc
      _ ≤ (B : ℝ)*(5*X^w)^4 := a.trans (by gcongr)
      _ ≤ _ := by
        have nonneg : 0 ≤ (B : ℝ)*(X^w)^4 := by positivity
        linarith only [nonneg]
  · have b := late fun a ha => gridLayerShortSide hX positive _ _ (layer a ha)
    have a : ((occupiedGridPairs M s x y).card : ℝ) ≤ 2*((B : ℝ)*(3^4*(2*(T : ℝ)+1)^5)) := by
      exact_mod_cast b
    have height : 2*(T : ℝ)+1 ≤ 3*X^t := by linarith
    have pow5 : X^(4*w-5*j) = (X^t)^5 := by
      rw [show 4*w-5*j = t*(5:ℕ) by dsimp [t]; ring,Real.rpow_mul xp.le,Real.rpow_natCast]
    rw [pow5]
    calc
      _ ≤ 2*((B : ℝ)*(3^4*(3*X^t)^5)) := a.trans (by gcongr)
      _ ≤ _ := by
        have nonneg : 0 ≤ (B : ℝ)*(X^t)^5 := by positivity
        linarith only [nonneg]

end
end SquareFreeQuintic
