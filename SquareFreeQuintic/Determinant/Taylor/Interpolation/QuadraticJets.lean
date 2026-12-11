/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceOrdering
import Mathlib.Tactic

/-! The degree-four Taylor equations for bidegree
(2,1). The three free entries are d₀₁, d₀₂,
and d₁₂ of the skew matrix with zero row sums. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology
noncomputable section

/-- Laurent column represented by bᵢ aⱼ aₖ. Column zero collects all
four diagonal terms with exponent zero. -/
def quadraticMonomial : Fin 37 → Fin 4 × Fin 4 × Fin 4 :=
  ![
    (0,0,0), (0,0,1), (0,0,2), (0,0,3), (0,1,1), (0,1,2), (0,1,3),
    (0,2,2), (0,2,3), (0,3,3), (1,0,0), (1,0,1), (1,0,2), (1,0,3),
    (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,0,0), (2,0,1),
    (2,0,2), (2,0,3), (2,1,1), (2,1,2), (2,1,3), (2,2,3), (2,3,3),
    (3,0,0), (3,0,1), (3,0,2), (3,0,3), (3,1,1), (3,1,2), (3,1,3),
    (3,2,2), (3,2,3)]

def quadraticBoundaryColumn (c : Fin 37) (i : Fin 4) : Fin 5 :=
  let (a,j,k) := quadraticMonomial c
  Fin.ofNat 5 ((2 + (if i = j then 1 else 0) + (if i = k then 1 else 0)) - (if i = a then 2 else 0))

private theorem columnInj : Function.Injective quadraticBoundaryColumn := by decide

private def quadraticRow : Fin 34 → Fin 4 → ℕ :=
  ![
    ![2,1,1,0], ![2,1,0,1], ![2,0,1,1], ![1,2,1,0], ![1,2,0,1], ![0,2,1,1],
    ![1,1,2,0], ![1,0,2,1], ![0,1,2,1], ![1,1,0,2], ![1,0,1,2], ![0,1,1,2],
    ![2,2,0,0], ![2,0,2,0], ![2,0,0,2], ![0,2,2,0], ![0,2,0,2], ![0,0,2,2],
    ![3,1,0,0], ![3,0,1,0], ![3,0,0,1], ![1,3,0,0], ![0,3,1,0], ![0,3,0,1],
    ![1,0,3,0], ![0,1,3,0], ![0,0,3,1], ![1,0,0,3], ![0,1,0,3], ![0,0,1,3],
    ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,0]]

private def quadraticEntry (r : Fin 34) (c : Fin 37) : ℤ :=
  ∏ i, Ring.choose (exponent (l := 2) (s := 1) (quadraticBoundaryColumn c) i) (quadraticRow r i)

/-- Coordinates of the order-five exceptional space in the three free squares. -/
def quadraticEdgeCoefficient : Fin 37 → Fin 3 → ℤ :=
  ![
    ![0,0,0], ![-8,0,0], ![0,-8,0], ![8,8,0], ![1,0,0], ![0,0,0], ![0,0,0], ![0,1,0],
    ![0,0,0], ![-1,-1,0], ![-1,0,0], ![8,0,0], ![0,0,0], ![0,0,0], ![0,0,-8], ![-8,0,8],
    ![0,0,1], ![0,0,0], ![1,0,-1], ![0,-1,0], ![0,0,0], ![0,8,0], ![0,0,0], ![0,0,-1],
    ![0,0,8], ![0,0,0], ![0,-8,-8], ![0,1,1], ![1,1,0], ![0,0,0], ![0,0,0], ![-8,-8,0],
    ![-1,0,1], ![0,0,0], ![8,0,-8], ![0,-1,-1], ![0,8,8]]

private def squareSample : Fin 3 → Fin 37 := ![4,7,16]

/-- Sparse multipliers on the 34 Taylor rows. -/
private def recoveryTerms : Fin 37 → List (Fin 34 × ℤ) :=
  ![
    [(0,28),(1,28),(2,28),(3,28),(4,28),(5,28),(6,28),(7,28),(8,28),(9,28),(10,28),(11,28),(12,28),(13,28),(14,28),(15,28),(16,28),(17,28),(18,12),(19,12),(20,12),(21,12),(22,12),(23,12),(24,12),(25,12),(26,12),(27,12),(28,12),(29,12),(33,12)],
    [(0,-16),(1,-16),(18,-12)],
    [(0,-16),(2,-16),(19,-12)],
    [(0,16),(3,-8),(4,-8),(6,-8),(7,-8),(9,-8),(10,-8),(12,-16),(13,-16),(14,-16),(18,8),(19,8),(20,-4),(21,-8),(24,-8),(27,-8),(30,-8)],
    [],
    [(0,4)],
    [(1,4)],
    [],
    [(2,4)],
    [(0,-2),(1,-2),(2,-2),(3,1),(4,1),(6,1),(7,1),(9,1),(10,1),(12,2),(13,2),(14,2),(18,-1),(19,-1),(20,-1),(21,1),(24,1),(27,1),(30,1)],
    [(12,4)],
    [(3,-16),(4,-16),(12,-32),(21,-12)],
    [(3,4)],
    [(4,4)],
    [(3,-16),(5,-16),(22,-12)],
    [(0,-8),(1,-8),(3,16),(6,-8),(8,-8),(9,-8),(11,-8),(12,16),(15,-16),(16,-16),(18,-8),(21,8),(22,8),(23,-4),(25,-8),(28,-8),(31,-8)],
    [],
    [(5,4)],
    [(0,1),(1,1),(3,-2),(4,-2),(5,-2),(6,1),(8,1),(9,1),(11,1),(12,-2),(15,2),(16,2),(18,1),(21,-1),(22,-1),(23,-1),(25,1),(28,1),(31,1)],
    [(13,4)],
    [(6,4)],
    [(6,-16),(7,-16),(13,-32),(24,-12)],
    [(7,4)],
    [(15,4)],
    [(6,-16),(8,-16),(15,-32),(25,-12)],
    [(8,4)],
    [(0,-8),(2,-8),(3,-8),(5,-8),(6,16),(10,-8),(11,-8),(13,16),(15,16),(17,-16),(19,-8),(22,-8),(24,8),(25,8),(26,-4),(29,-8),(32,-8)],
    [(0,1),(2,1),(3,1),(5,1),(6,-2),(7,-2),(8,-2),(10,1),(11,1),(13,-2),(15,-2),(17,2),(19,1),(22,1),(24,-1),(25,-1),(26,-1),(29,1),(32,1)],
    [(0,2),(1,2),(2,2),(3,-1),(4,-1),(6,-1),(7,-1),(9,-1),(10,-1),(12,-2),(13,-2),(14,2),(18,1),(19,1),(20,1),(21,-1),(24,-1),(27,-1),(30,-1)],
    [(9,4)],
    [(10,4)],
    [(0,-16),(1,-16),(2,-16),(3,8),(4,8),(6,8),(7,8),(9,-8),(10,-8),(12,16),(13,16),(14,-16),(18,-8),(19,-8),(20,-8),(21,8),(24,8),(27,-4),(30,8)],
    [(0,-1),(1,-1),(3,2),(4,2),(5,2),(6,-1),(8,-1),(9,-1),(11,-1),(12,2),(15,-2),(16,2),(18,-1),(21,1),(22,1),(23,1),(25,-1),(28,-1),(31,-1)],
    [(11,4)],
    [(0,8),(1,8),(3,-16),(4,-16),(5,-16),(6,8),(8,8),(9,-8),(11,-8),(12,-16),(15,16),(16,-16),(18,8),(21,-8),(22,-8),(23,-8),(25,8),(28,-4),(31,8)],
    [(0,-1),(2,-1),(3,-1),(5,-1),(6,2),(7,2),(8,2),(10,-1),(11,-1),(13,2),(15,2),(17,2),(19,-1),(22,-1),(24,1),(25,1),(26,1),(29,-1),(32,-1)],
    [(0,8),(2,8),(3,8),(5,8),(6,-16),(7,-16),(8,-16),(10,-8),(11,-8),(13,-16),(15,-16),(17,-16),(19,8),(22,8),(24,-8),(25,-8),(26,-8),(29,-4),(32,8)]]

private def recovery (c : Fin 37) (r : Fin 34) : ℤ :=
  ((recoveryTerms c).map fun (k,v) => if k = r then v else 0).sum

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem quadraticCertificate : ∀ c d : Fin 37,
    (∑ r, recovery c r * quadraticEntry r d) +
      12 * ∑ i, quadraticEdgeCoefficient c i * (if d = squareSample i then 1 else 0) =
      (if d = c then 12 else 0) := by decide

set_option maxRecDepth 32768 in
private theorem quadraticColumnExhausts : ∀ (I : Fin 4 → Fin 3) (J : Fin 4 → Fin 2),
    (∑ i, (I i).val) = 2 → (∑ i, (J i).val) = 1 →
    ∃ c : Fin 37, ∀ i, (quadraticBoundaryColumn c i).val + 2*(J i).val = 2+(I i).val := by decide

private theorem quadraticColumnOfSupport (P : BiPoly 4) (hP : bidegree P 2 1)
    (m) (hm : m ∈ P.support) (e : ExponentBox 4 2 1)
    (he : ∀ i, (m (.inl i) : ℤ) - 2*(m (.inr i) : ℤ) = exponent (l := 2) (s := 1) e i) :
    e ∈ Set.range quadraticBoundaryColumn := by
  obtain ⟨ha,hb⟩ := hP m hm
  let I (i : Fin 4) : Fin 3 := ⟨m (.inl i),Nat.lt_succ_of_le (ha ▸
    Finset.single_le_sum (f := fun i => m (.inl i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  let J (i : Fin 4) : Fin 2 := ⟨m (.inr i),Nat.lt_succ_of_le (hb ▸
    Finset.single_le_sum (f := fun i => m (.inr i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  obtain ⟨c,hc⟩ := quadraticColumnExhausts I J ha hb
  refine ⟨c,funext fun i => Fin.ext ?_⟩
  have h := he i
  have b := hc i
  simp only [I,J] at b
  simp only [exponent] at h
  omega

theorem quadraticBoundarySupport (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 2 1)
    (z : ℕ → Fin 4 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 4 2 1 → ℂ)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v e))) :
    ∀ e ∉ Set.range quadraticBoundaryColumn, v e = 0 := by
  exact boundaryLimitSupported _ P z scale v (fun t => quadraticColumnOfSupport (P t) (hP t)) hv

set_option maxHeartbeats 2000000 in
/-- The order-four Taylor equations leave three free directed square
coefficients. All mixed terms with three distinct indices vanish. -/
theorem quadraticBoundaryExceptionalForm (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 2 1)
    (z : ℕ → Fin 4 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 4 2 1 → ℂ)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v e))) (v0 : v ≠ 0)
    (hjet : ¬ HasJet (l := 2) (s := 1) v 4) :
    ∃ d : Fin 3 → ℂ, d ≠ 0 ∧ ∀ c,
      v (quadraticBoundaryColumn c) = ∑ i, (quadraticEdgeCoefficient c i : ℂ)*d i := by
  exact boundaryKernelOfCertificate (h := 4) (l := 2) (s := 1) (o := 4)
    quadraticBoundaryColumn columnInj quadraticRow (by decide)
    quadraticEntry (fun _ _ => rfl) quadraticEdgeCoefficient squareSample recovery 12
    (by decide) quadraticCertificate v (quadraticBoundarySupport P hP z scale v hv) v0 hjet

def quadraticTriangleSign (k : Fin 3) (i j : Fin 4) : ℤ :=
  let triangle : Fin 3 → Fin 3 → Fin 4 := ![![0,1,3],![0,2,3],![1,2,3]]
  if ∃ r, triangle k r = i ∧ triangle k (r+1) = j then 1 else
  if ∃ r, triangle k r = j ∧ triangle k (r+1) = i then -1 else 0

/-- dᵢⱼ in the is a linear combination of oriented triangles. -/
def quadraticSquare (d : Fin 3 → ℂ) (i j : Fin 4) : ℂ := ∑ k, (quadraticTriangleSign k i j : ℂ)*d k

/-- Interpret the certificate in the coefficients: skew and divergence-free
squares, ratio coefficient −8dᵢⱼ, and zero mixed terms. -/
theorem quadraticSquareRows (d : Fin 3 → ℂ) :
    (∀ i j, quadraticSquare d j i = -quadraticSquare d i j) ∧
    (∀ i, ∑ j, quadraticSquare d i j = 0) ∧
    ∀ c, let (i,j,k) := quadraticMonomial c
         (∑ a, (quadraticEdgeCoefficient c a : ℂ)*d a) =
           if j = k then quadraticSquare d i j else if i = j then -8*quadraticSquare d i k
           else if i = k then -8*quadraticSquare d i j else 0 := by
  have skew : ∀ (i j : Fin 4) (k : Fin 3), quadraticTriangleSign k j i = -quadraticTriangleSign k i j := by decide
  have div : ∀ (i : Fin 4) (k : Fin 3), ∑ j, quadraticTriangleSign k i j = 0 := by decide
  have row : ∀ c a, let (i,j,k) := quadraticMonomial c
                    quadraticEdgeCoefficient c a =
                      if j = k then quadraticTriangleSign a i j else if i = j then -8*quadraticTriangleSign a i k
                      else if i = k then -8*quadraticTriangleSign a i j else 0 := by decide
  refine ⟨fun i j => ?_,fun i => ?_,fun c => ?_⟩
  · simp only [quadraticSquare,skew i j,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  · simp only [quadraticSquare]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← Int.cast_sum,div,Int.cast_zero,zero_mul,Finset.sum_const_zero]
  · obtain ⟨i,j,k,h⟩ : ∃ i j k, quadraticMonomial c = (i,j,k) := ⟨_,_,_,rfl⟩
    simp only [h]
    have val (a : Fin 3) := row c a
    simp only [h] at val
    by_cases hjk : j = k
    · simp only [hjk,ite_true] at val ⊢
      simp only [val,quadraticSquare]
    by_cases hij : i = j
    · simp only [hjk,hij,ite_true,ite_false] at val ⊢
      simp only [val,quadraticSquare,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
        Finset.mul_sum,mul_assoc]
    by_cases hik : i = k
    · simp only [hjk,Ne.symm hjk,hik,ite_true,ite_false] at val ⊢
      simp only [val,quadraticSquare,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
        Finset.mul_sum,mul_assoc]
    · simp only [hjk,hij,hik,ite_false] at val ⊢
      simp only [val,Int.cast_zero,zero_mul,Finset.sum_const_zero]

private theorem quadraticActiveTriple (d : Fin 3 → ℂ) (hd : d ≠ 0) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ h, quadraticSquare d i h ≠ 0) ∧ (∃ h, quadraticSquare d j h ≠ 0) ∧
      ∃ h, quadraticSquare d k h ≠ 0 := by
  have skew := (quadraticSquareRows d).1
  have zero := (quadraticSquareRows d).2.1
  have diag (i) : quadraticSquare d i i = 0 := by linear_combination (skew i i) / 2
  obtain ⟨i,j,edge⟩ : ∃ i j, quadraticSquare d i j ≠ 0 := by
    by_contra! h
    apply hd
    funext k
    fin_cases k
    · simpa [quadraticSquare,quadraticTriangleSign,Fin.sum_univ_three,Fin.exists_fin_succ] using h 0 1
    · simpa [quadraticSquare,quadraticTriangleSign,Fin.sum_univ_three,Fin.exists_fin_succ] using h 0 2
    · simpa [quadraticSquare,quadraticTriangleSign,Fin.sum_univ_three,Fin.exists_fin_succ] using h 1 2
  obtain ⟨k,hkj,ek⟩ : ∃ k ≠ j, quadraticSquare d i k ≠ 0 := by
    by_contra! h
    exact edge ((Finset.sum_eq_single j (fun k _ ne => h k ne) (by simp)).symm.trans (zero i))
  have rev (u v) (e : quadraticSquare d u v ≠ 0) : quadraticSquare d v u ≠ 0 := (skew u v).trans_ne (neg_ne_zero.mpr e)
  exact ⟨i,j,k,fun e => edge (e ▸ diag j),fun e => ek (e ▸ diag k),Ne.symm hkj,
    ⟨j,edge⟩,⟨i,rev i j edge⟩,⟨i,rev i k ek⟩⟩

/-- Select the two ends of a square term so that after the five-cycle
translation the new complementary row also contains a square term. -/
theorem quadraticOrbitCharts (ρ : Equiv.Perm (Fin 5)) (I : Fin 4 ↪ Fin 5) (d : Fin 3 → ℂ)
    (hd : d ≠ 0) :
    ∃ η ν : Equiv.Perm (Fin 4), ∃ a : Fin 5,
      let J (j : Fin 4) := ρ (ρ.symm (I (ν j)) + a)
      quadraticSquare d (η 0) (η 1) ≠ 0 ∧ (∃ k, quadraticSquare d (ν 1) k ≠ 0) ∧
      J 1 ∉ Set.range I ∧ ∀ j ≠ 1, J j = I (η j) := by
  classical
  let f := ρ.symm ∘ I
  have fi : Function.Injective f := ρ.symm.injective.comp I.injective
  obtain ⟨o,om⟩ : ∃ o, o ∉ Set.range f := by
    by_contra! h
    exact (by decide : ¬ Fintype.card (Fin 5) ≤ Fintype.card (Fin 4))
      (Fintype.card_le_of_surjective f h)
  let T := Finset.univ.map (⟨f,fi⟩ : Fin 4 ↪ Fin 5)
  have on : o ∉ T := by simpa [T,Set.mem_range] using om
  have full : insert o T = Finset.univ := Finset.eq_univ_of_card _ (by simp [T,on])
  have hit (x : Fin 5) (hx : x ≠ o) : ∃ h, f h = x := by
    have m : x ∈ insert o T := full ▸ Finset.mem_univ x
    simpa [T,hx] using m
  let refl (x : Fin 5) := o + (o - x)
  have ri : Function.Injective refl := fun _ _ eq => sub_right_injective (add_left_cancel eq)
  let S := (Finset.univ.filter (fun j => ∃ k, quadraticSquare d j k ≠ 0)).map (⟨f,fi⟩ : Fin 4 ↪ Fin 5)
  have size : 3 ≤ S.card := by
    obtain ⟨i,j,k,ij,ik,jk,ai,aj,ak⟩ := quadraticActiveTriple d hd
    have sub : ({i,j,k} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => ∃ k, quadraticSquare d j k ≠ 0) := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [*]
    simpa [S,ij,ik,jk] using Finset.card_le_card sub
  have meet : ¬ Disjoint S (S.map (⟨refl,ri⟩ : Fin 5 ↪ Fin 5)) := by
    intro dis
    have b := Finset.card_le_univ (S ∪ S.map (⟨refl,ri⟩ : Fin 5 ↪ Fin 5))
    rw [Finset.card_union_of_disjoint dis] at b
    simp only [S,Finset.card_map,Fintype.card_fin] at b size
    omega
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp meet
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy'
  obtain ⟨j,jact,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨b,bact,br⟩ := Finset.mem_map.mp hy
  obtain ⟨i,edge⟩ := (Finset.mem_filter.mp jact).2
  have ij : i ≠ j := by
    rintro rfl
    exact edge (by linear_combination ((quadraticSquareRows d).1 i i) / 2)
  let a := f j - o
  have swap : f b + a = o := by
    change f b = o + (o-f j) at br
    dsimp [a]; rw [br]; abel
  obtain ⟨η,hη⟩ := Equiv.Perm.exists_extending_pair (![0,1] : Fin 2 → Fin 4) ![i,j] (by decide)
    (by intro u v eq; fin_cases u <;> fin_cases v <;> simp_all)
  have hi : η 0 = i := hη 0
  have hj : η 1 = j := hη 1
  let new (k : Fin 4) := if k = 1 then o else f (η k)
  have ni : Function.Injective new := by
    intro k l eq
    by_cases hk : k = 1 <;> by_cases hl : l = 1 <;> simp [new,hk,hl] at eq ⊢
    · exact (om ⟨_,eq.symm⟩).elim
    · exact (om ⟨_,eq⟩).elim
    · exact η.injective (fi eq)
  have pre (k : Fin 4) : ∃ s, f s + a = new k := by
    by_cases hk : k = 1
    · exact ⟨b,by simp [new,hk,swap]⟩
    · have ne : f (η k) - a ≠ o := by
        intro e
        have eq : f (η k) = f j := by rw [sub_eq_iff_eq_add] at e; rw [e]; dsimp [a]; abel
        exact hk (η.injective ((fi eq).trans hj.symm))
      obtain ⟨s,hs⟩ := hit _ ne
      exact ⟨s,by simp [hs,new,hk]⟩
  choose s hs using pre
  have si : Function.Injective s := fun k l e => ni ((hs k).symm.trans ((congrArg (fun w => f w + a) e).trans (hs l)))
  let ν := Equiv.ofBijective s ⟨si,Finite.surjective_of_injective si⟩
  have sb : s 1 = b := fi (add_right_cancel ((hs 1).trans (by simpa [new] using swap.symm)))
  refine ⟨η,ν,a,?_,?_,?_,?_⟩
  · rw [hi,hj,(quadraticSquareRows d).1]; exact neg_ne_zero.mpr edge
  · change ∃ k, quadraticSquare d (s 1) k ≠ 0
    rw [sb]; exact (Finset.mem_filter.mp bact).2
  · change ρ (f (s 1)+a) ∉ Set.range I
    rw [hs]; simp only [new,ite_true]
    rintro ⟨k,eq⟩; exact om ⟨k,by simpa [f] using congrArg ρ.symm eq⟩
  · intro k hk
    change ρ (f (s k)+a) = _
    rw [hs]; simp [new,hk,f]
/-- The shifted Laurent exponent of aⱼ²/aᵢ² with distinct indices. -/
def quadraticSquareColumn (i j : Fin 4) : ExponentBox 4 2 1 :=
  fun k => if k = i then 0 else if k = j then 4 else 2

private theorem squareColumns : ∀ (i j : Fin 4), i ≠ j → ∃ c : Fin 37,
    quadraticBoundaryColumn c = quadraticSquareColumn i j ∧
    ∀ k, quadraticEdgeCoefficient c k = quadraticTriangleSign k i j := by decide

theorem quadraticSquareValue (v : ExponentBox 4 2 1 → ℂ) (d : Fin 3 → ℂ)
    (form : ∀ c, v (quadraticBoundaryColumn c) = ∑ k, (quadraticEdgeCoefficient c k : ℂ)*d k)
    {i j : Fin 4} (ij : i ≠ j) : v (quadraticSquareColumn i j) = quadraticSquare d i j := by
  obtain ⟨c,hc,he⟩ := squareColumns i j ij
  rw [← hc,form]
  simp only [he,quadraticSquare]

private theorem reorderJet {h l s o : ℕ} (η : Equiv.Perm (Fin h)) (v : ExponentBox h l s → ℂ) :
    HasJet (l := l) (s := s) (fun e => v (e ∘ η.symm)) o → HasJet (l := l) (s := s) v o := by
  rintro ⟨u,ub,nonzero⟩
  refine ⟨u ∘ η.symm,by simpa only [Function.comp_apply,Equiv.sum_comp] using ub,?_⟩
  let ec := Equiv.arrowCongr η (Equiv.refl (Fin (l+2*s+1)))
  have entry (e : ExponentBox h l s) : (∏ i, ((Ring.choose (exponent (l := l) (s := s) (ec e) i)
      ((u ∘ η.symm) i) : ℤ) : ℂ)) = ∏ i, ((Ring.choose (exponent (l := l) (s := s) e i) (u i) : ℤ) : ℂ) :=
    Equiv.prod_comp η.symm (fun i => ((Ring.choose (exponent (l := l) (s := s) e i) (u i) : ℤ) : ℂ))
  let W (e : ExponentBox h l s) := v e * ∏ i, ((Ring.choose (exponent (l := l) (s := s) e i) ((u ∘ η.symm) i) : ℤ) : ℂ)
  change ∑ e, W e ≠ 0
  rw [← Equiv.sum_comp ec W]
  simp only [W,entry]
  exact nonzero

theorem quadraticReorderedLimit (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 2 1)
    (z : ℕ → Fin 4 → ℂ) (s : ℕ → ℂ) (η : Equiv.Perm (Fin 4))
    (v : ExponentBox 4 2 1 → ℂ) (d : Fin 3 → ℂ)
    (lim : ∀ e, Tendsto (fun t => s t * boundaryCoefficient (P t) (z t) (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v e)))
    (edges : ∀ c, v (quadraticBoundaryColumn c) = ∑ k, (quadraticEdgeCoefficient c k : ℂ)*d k)
    (dn : quadraticSquare d (η 0) (η 1) ≠ 0) (jet : ¬ HasJet (l := 2) (s := 1) v 4) :
    let H t := conjugateBiSection (RingEquiv.refl ℂ) η (P t)
    let v' (e : ExponentBox 4 2 1) := v (e ∘ η.symm)
    (∀ e, Tendsto (fun t => s t * boundaryCoefficient (H t) (z t ∘ η) (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v' e))) ∧
    ∃ d' : Fin 3 → ℂ, d' 0 ≠ 0 ∧ ∀ c, v' (quadraticBoundaryColumn c) = ∑ k, (quadraticEdgeCoefficient c k : ℂ)*d' k := by
  intro H v'
  have L (e) : Tendsto (fun t => s t * boundaryCoefficient (H t) (z t ∘ η) (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v' e)) := by
    simp only [H,sectionBoundaryReorder]
    exact lim (e ∘ η.symm)
  have pos : v' (quadraticSquareColumn 0 1) ≠ 0 := by
    have eqn : quadraticSquareColumn 0 1 ∘ η.symm = quadraticSquareColumn (η 0) (η 1) := by
      funext i
      simp [quadraticSquareColumn,Equiv.symm_apply_eq]
    exact (congrArg v eqn).trans_ne ((quadraticSquareValue v d edges (η.injective.ne (by decide))).trans_ne dn)
  obtain ⟨d',_,form⟩ := quadraticBoundaryExceptionalForm H (fun t =>
    conjugateBiSection_degree _ _ _ (hP t)) _ s v' L
    (fun h => pos (congrFun h _)) (fun h => jet (reorderJet η v h))
  have base := quadraticSquareValue v' d' form (by decide : (0 : Fin 4) ≠ 1)
  have sample : quadraticSquare d' 0 1 = d' 0 := by
    simp [quadraticSquare,quadraticTriangleSign,Fin.sum_univ_three,Fin.exists_fin_succ]
  exact ⟨L,d',by rwa [base,sample] at pos,form⟩

/-- A nonzero directed square in the moving limit forces a genuine pole
monomial in that row of all sufficiently late representatives. -/
theorem quadraticPoleRow (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 2 1)
    (z : ℕ → Fin 4 → ℂ) (s : ℕ → ℂ) (v : ExponentBox 4 2 1 → ℂ) (d : Fin 3 → ℂ)
    (lim : ∀ e, Tendsto (fun t => s t * boundaryCoefficient (P t) (z t) (exponent (l := 2) (s := 1) e)) atTop (𝓝 (v e)))
    (form : ∀ c, v (quadraticBoundaryColumn c) = ∑ k, (quadraticEdgeCoefficient c k : ℂ)*d k)
    {i j : Fin 4} (hn : quadraticSquare d i j ≠ 0) :
    ∀ᶠ t in atTop, ∃ m ∈ (P t).support, m (.inr i) = 1 ∧ m (.inl i) = 0 := by
  have ij : i ≠ j := by rintro rfl; exact hn (by linear_combination ((quadraticSquareRows d).1 i i) / 2)
  let e := quadraticSquareColumn i j
  filter_upwards [(lim e).eventually_ne ((quadraticSquareValue v d form ij).trans_ne hn)] with t ht
  have nonempty : ((P t).support.filter (fun m => ∀ k : Fin 4,
      (m (.inl k) : ℤ)-2*(m (.inr k) : ℤ) = exponent (l := 2) (s := 1) e k)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact ht (by simp [boundaryCoefficient,h])
  obtain ⟨m,hm⟩ := nonempty
  obtain ⟨hm,h⟩ := Finset.mem_filter.mp hm
  have neg := h i
  simp [e,exponent,quadraticSquareColumn] at neg
  have bound : m (.inr i) ≤ 1 := (hP t m hm).2 ▸ Finset.single_le_sum
    (f := fun k => m (.inr k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨m,hm,by omega,by omega⟩

end
end SquareFreeQuintic

