/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Binomial
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic

/-! The degree-seven jet. The last computation verifies a sparse lower
triangular row transformation over the field of 101 elements. -/

@[expose] public section
namespace SquareFreeQuintic
open scoped BigOperators
noncomputable section

/-- Laurent exponents after normalization of the two coordinate blocks. -/
def laurentSupport (j l s : ℕ) : Set (Fin j → ℤ) :=
  {e | ∃ I J : Fin j → ℕ, (∑ i, I i) ≤ l ∧ (∑ i, J i) ≤ s ∧
    ∀ i, e i = (I i : ℤ) - 2 * (J i : ℤ)}

/-- Actual Taylor indices and *distinct* Laurent exponents. -/
def jetRows := {u : Fin 3 → Fin 8 // (∑ i, (u i).val) ≤ 7}
def jetColumns := {v : Fin 3 → Fin 7 //
  (fun i => ((v i).val : ℤ) - 2) ∈ laurentSupport 3 4 1}

def orderSevenMatrix : Matrix jetRows jetColumns (ZMod 101) :=
  fun u v => ∏ i : Fin 3, ((Ring.choose (((v.val i).val : ℤ) - 2) (u.val i).val : ℤ) : ZMod 101)

/- Base-8 and base-7 codes place the Taylor rows and Laurent columns in pivot order. -/
private def rowCodes : Array ℕ := #[0, 64, 128, 192, 256, 8, 72, 136, 200, 16, 80, 144, 24, 88, 32, 1, 65, 129, 193, 9, 73, 137, 17, 81, 25, 2, 66, 130, 10, 74, 18, 3, 67, 11, 4, 210, 154, 147, 217, 203, 91, 273, 209, 266, 202, 265, 201, 329, 384, 320, 328, 392, 264, 272, 336, 280, 216, 224, 385, 321, 257, 258, 322, 259, 195, 196, 194, 208, 168, 160, 152, 161, 153, 139, 140, 133, 132, 131, 40, 48, 96, 104, 98, 90, 97, 89, 105, 49, 41, 33, 34, 42, 35, 27, 28, 26, 83, 84, 76, 75, 68, 69, 7, 5, 12, 13, 14, 20, 21, 19, 145, 112, 56, 146, 77, 448, 6, 70, 138, 82]

private def columnCodes : Array ℕ := #[114, 163, 212, 261, 310, 121, 170, 219, 268, 128, 177, 226, 135, 184, 142, 115, 164, 213, 262, 122, 171, 220, 129, 178, 136, 116, 165, 214, 123, 172, 130, 117, 166, 124, 118, 32, 200, 224, 248, 266, 182, 31, 80, 25, 74, 24, 73, 38, 16, 65, 23, 72, 296, 30, 79, 37, 86, 44, 17, 66, 308, 18, 67, 19, 68, 20, 259, 247, 198, 205, 254, 199, 206, 26, 217, 210, 211, 260, 100, 107, 149, 156, 151, 158, 150, 157, 218, 101, 108, 140, 102, 109, 103, 110, 104, 133, 152, 175, 168, 169, 161, 162, 112, 113, 119, 120, 134, 126, 127, 176]

/- Each row is a list of (source row, coefficient) in the permuted matrix.
The kernel checks triangularity, the diagonal and every pivot below. -/
private def rowOperations : Array (List (ℕ × ℕ)) := #[
  [(0,1)],
  [(1,1)],
  [(2,1)],
  [(3,1)],
  [(4,1)],
  [(5,1)],
  [(6,1)],
  [(7,1)],
  [(8,1)],
  [(9,1)],
  [(10,1)],
  [(11,1)],
  [(12,1)],
  [(13,1)],
  [(14,1)],
  [(15,1)],
  [(16,1)],
  [(17,1)],
  [(18,1)],
  [(19,1)],
  [(20,1)],
  [(21,1)],
  [(22,1)],
  [(23,1)],
  [(24,1)],
  [(25,1)],
  [(26,1)],
  [(27,1)],
  [(28,1)],
  [(29,1)],
  [(30,1)],
  [(31,1)],
  [(32,1)],
  [(33,1)],
  [(34,1)],
  [(35,1)],
  [(36,1)],
  [(37,1)],
  [(38,1)],
  [(39,1)],
  [(40,1)],
  [(35,53), (41,1)],
  [(38,26), (41,21), (42,1)],
  [(35,53), (43,1)],
  [(39,26), (43,21), (44,1)],
  [(35,96), (41,99), (43,99), (45,1)],
  [(38,99), (39,99), (41,59), (42,99), (43,59), (44,99), (45,21), (46,1)],
  [(38,50), (39,50), (45,2), (46,1), (47,1)],
  [(35,27), (38,27), (39,27), (41,3), (42,2), (43,3), (44,2), (46,50), (47,52), (48,1)],
  [(41,15), (42,44), (43,15), (44,44), (45,3), (46,66), (47,9), (48,73), (49,1)],
  [(39,75), (43,99), (44,100), (47,100), (50,1)],
  [(39,89), (43,68), (44,85), (45,1), (47,85), (50,18), (51,1)],
  [(50,2), (51,1), (52,1)],
  [(35,24), (41,100), (50,3), (51,52), (52,52), (53,1)],
  [(39,75), (41,21), (42,1), (45,3), (46,52), (47,52), (50,44), (51,22), (52,22), (53,82), (54,1)],
  [(38,77), (39,77), (45,96), (46,48), (47,48), (50,97), (51,99), (52,99), (55,1)],
  [(39,1), (45,97), (46,99), (47,99), (50,1), (51,51), (52,51), (55,21), (56,1)],
  [(39,24), (45,5), (46,53), (47,53), (50,20), (51,10), (52,10), (57,1)],
  [(38,27), (39,76), (41,3), (42,2), (46,50), (47,52), (58,1)],
  [(39,68), (41,15), (42,44), (45,3), (46,66), (47,9), (58,73), (59,1)],
  [(58,1), (59,2), (60,1)],
  [(35,24), (43,100), (58,52), (59,3), (60,52), (61,1)],
  [(39,26), (43,21), (44,1), (58,22), (59,44), (60,22), (61,82), (62,1)],
  [(58,99), (59,97), (60,99), (63,1)],
  [(39,100), (58,51), (59,1), (60,51), (63,21), (64,1)],
  [(39,77), (58,10), (59,20), (60,10), (65,1)],
  [(39,26), (58,9), (59,18), (60,9), (61,2), (62,1), (66,1)],
  [(39,75), (45,3), (46,52), (47,52), (50,18), (51,9), (52,9), (53,2), (54,1), (67,1)],
  [(36,49), (50,72), (51,36), (52,36), (53,12), (54,6), (67,6), (68,1)],
  [(50,43), (51,72), (52,72), (53,48), (54,24), (57,26), (67,24), (68,85), (69,1)],
  [(50,98), (51,49), (52,49), (53,34), (54,17), (55,1), (56,2), (57,52), (67,17), (68,1), (69,2), (70,1)],
  [(36,53), (39,72), (45,15), (46,58), (47,58), (71,1)],
  [(38,26), (39,26), (45,98), (46,49), (47,49), (71,21), (72,1)],
  [(37,99), (39,98), (73,1)],
  [(37,51), (39,26), (73,1), (74,1)],
  [(37,52), (39,55), (58,36), (59,72), (60,36), (61,12), (62,6), (66,6), (73,6), (74,6), (75,1)],
  [(58,72), (59,43), (60,72), (61,48), (62,24), (65,26), (66,24), (75,85), (76,1)],
  [(58,49), (59,98), (60,49), (61,34), (62,17), (63,1), (64,2), (65,52), (66,17), (75,1), (76,2), (77,1)],
  [(50,77), (51,89), (52,89), (53,91), (54,96), (55,95), (56,89), (57,92), (67,96), (68,94), (69,89), (70,95), (78,1)],
  [(50,95), (51,98), (52,98), (53,31), (54,66), (55,50), (56,100), (67,66), (68,34), (70,50), (78,18), (79,1)],
  [(50,40), (51,20), (52,20), (53,20), (54,10), (55,10), (56,20), (57,13), (67,10), (68,10), (69,18), (70,10), (80,1)],
  [(50,15), (51,58), (52,58), (53,9), (54,55), (55,3), (56,6), (57,93), (67,55), (68,1), (69,44), (70,3), (80,82), (81,1)],
  [(36,53), (82,1)],
  [(40,26), (82,21), (83,1)],
  [(36,96), (39,29), (45,86), (46,43), (47,43), (71,99), (73,5), (74,4), (82,99), (84,1)],
  [(38,99), (39,99), (40,99), (45,8), (46,4), (47,4), (71,59), (72,99), (73,31), (74,45), (82,59), (83,99), (84,21), (85,1)],
  [(38,50), (39,50), (40,50), (45,2), (46,1), (47,1), (73,33), (74,87), (84,2), (85,1), (86,1)],
  [(38,27), (40,76), (71,3), (72,2), (85,50), (86,52), (87,1)],
  [(40,68), (71,15), (72,44), (84,3), (85,66), (86,9), (87,73), (88,1)],
  [(87,1), (88,2), (89,1)],
  [(36,24), (82,100), (87,52), (88,3), (89,52), (90,1)],
  [(40,26), (82,21), (83,1), (87,22), (88,44), (89,22), (90,82), (91,1)],
  [(87,99), (88,97), (89,99), (92,1)],
  [(40,100), (87,51), (88,1), (89,51), (92,21), (93,1)],
  [(40,77), (87,10), (88,20), (89,10), (94,1)],
  [(40,26), (87,9), (88,18), (89,9), (90,2), (91,1), (95,1)],
  [(37,99), (40,98), (96,1)],
  [(37,51), (40,26), (96,1), (97,1)],
  [(37,96), (38,29), (45,86), (46,43), (47,43), (74,99), (84,86), (85,43), (86,43), (97,99), (98,1)],
  [(38,99), (39,99), (40,99), (45,8), (46,4), (47,4), (73,99), (74,59), (84,8), (85,4), (86,4), (96,99), (97,59), (98,21), (99,1)],
  [(37,53), (38,72), (40,48), (45,15), (46,58), (47,58), (58,20), (59,40), (60,20), (61,20), (62,10), (63,10), (64,20), (65,13), (66,10), (74,2), (75,10), (76,18), (77,10), (84,15), (85,58), (86,58), (96,64), (97,32), (98,100), (100,1)],
  [(38,99), (39,99), (40,99), (45,8), (46,4), (47,4), (58,58), (59,15), (60,58), (61,9), (62,55), (63,3), (64,6), (65,93), (66,55), (73,99), (74,59), (75,1), (76,44), (77,3), (84,8), (85,4), (86,4), (96,99), (97,59), (98,21), (99,1), (100,82), (101,1)],
  [(40,2), (58,50), (59,100), (60,50), (61,98), (62,49), (65,53), (66,49), (75,3), (76,2), (87,20), (88,40), (89,20), (90,39), (91,70), (95,70), (96,70), (97,56), (100,99), (101,98), (102,1)],
  [(58,68), (59,35), (60,68), (61,83), (62,92), (63,3), (64,6), (65,91), (66,92), (75,27), (76,55), (77,3), (100,52), (101,77), (102,75), (103,1)],
  [(38,24), (40,96), (45,5), (46,53), (47,53), (74,1), (84,5), (85,53), (86,53), (87,18), (88,36), (89,18), (90,59), (91,80), (94,50), (95,80), (96,27), (97,62), (98,100), (104,1)],
  [(38,24), (39,24), (40,24), (45,5), (46,53), (47,53), (73,100), (74,80), (84,5), (85,53), (86,53), (87,3), (88,6), (89,3), (90,2), (91,1), (94,60), (95,1), (96,100), (97,80), (98,21), (99,1), (104,82), (105,1)],
  [(87,53), (88,5), (89,53), (90,69), (91,85), (94,50), (95,85), (104,1), (105,2), (106,1)],
  [(37,24), (40,72), (87,86), (88,71), (89,86), (94,98), (96,96), (97,96), (104,58), (105,15), (106,58), (107,1)],
  [(87,46), (88,92), (89,46), (90,98), (91,49), (94,11), (95,49), (107,82), (108,1)],
  [(87,1), (88,2), (89,1), (90,2), (91,1), (92,1), (93,2), (94,1), (95,1), (104,1), (105,2), (106,1), (107,2), (108,1), (109,1)],
  [(37,50), (38,52), (41,1), (42,2), (71,1), (72,2), (110,1)],
  [(50,2), (51,1), (52,1), (53,2), (54,1), (55,1), (56,2), (57,1), (67,1), (68,1), (69,2), (70,1), (80,1), (81,2), (111,1)],
  [(78,1), (79,2), (112,1)],
  [(35,26), (36,26), (37,26), (113,1)],
  [(38,50), (39,50), (40,50), (45,2), (46,1), (47,1), (84,2), (85,1), (86,1), (98,2), (99,1), (114,1)],
  [(48,2), (49,1), (115,1)],
  [(102,51), (103,51), (116,1)],
  [(58,1), (59,2), (60,1), (61,2), (62,1), (63,1), (64,2), (65,1), (66,1), (75,1), (76,2), (77,1), (100,1), (101,2), (117,1)],
  [(36,50), (39,52), (43,1), (44,2), (73,2), (74,1), (118,1)],
  [(35,50), (40,52), (82,1), (83,2), (96,2), (97,1), (119,1)]]

/-- The least possible second exponent in a presentation e = I − 2J. -/
def laurentCostB (e : ℤ) : ℕ := ((-e).toNat + 1) / 2
def laurentCostA (e : ℤ) : ℕ := (e + 2 * (laurentCostB e : ℤ)).toNat

theorem laurentCanonical (e : ℤ) :
    e = (laurentCostA e : ℤ) - 2*(laurentCostB e : ℤ) := by
  unfold laurentCostA laurentCostB
  omega

theorem laurentSupport_iff {j l s : ℕ} (e : Fin j → ℤ) :
    e ∈ laurentSupport j l s ↔ (∑ i, laurentCostA (e i)) ≤ l ∧ (∑ i, laurentCostB (e i)) ≤ s := by
  constructor
  · rintro ⟨I,J,hI,hJ,he⟩
    have hj (i) : laurentCostB (e i) ≤ J i := by
      have := he i
      unfold laurentCostB
      omega
    have hi (i) : laurentCostA (e i) ≤ I i := by
      have := he i
      have := hj i
      have := laurentCanonical (e i)
      omega
    exact ⟨(Finset.sum_le_sum (fun i _ => hi i)).trans hI,
      (Finset.sum_le_sum (fun i _ => hj i)).trans hJ⟩
  · rintro ⟨hI,hJ⟩
    exact ⟨_,_,hI,hJ,fun i => laurentCanonical (e i)⟩

private def digits (d : ℕ) [NeZero d] (n : ℕ) : Fin 3 → Fin d :=
  ![Fin.ofNat d n, Fin.ofNat d (n/d), Fin.ofNat d (n/d/d)]

private def pack {d : ℕ} (v : Fin 3 → Fin d) : ℕ :=
  v 0 + d*(v 1 + d*(v 2 : ℕ))

private theorem digits_pack {d : ℕ} [NeZero d] (v : Fin 3 → Fin d) :
    digits d (pack v) = v := by
  ext i
  fin_cases i <;> simp [digits, pack, Nat.add_mul_div_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt, Nat.div_eq_of_lt, Nat.pos_of_ne_zero (NeZero.ne d)]

private def rowCode (i : Fin 120) : ℕ := rowCodes[i.val]?.getD 0
private def colCode (i : Fin 110) : ℕ := columnCodes[i.val]?.getD 0

private def isRow (n : ℕ) : Prop := n%8 + (n/8)%8 + (n/64)%8 ≤ 7
private def isColumn (n : ℕ) : Prop :=
  let a : ℤ := (n%7 : ℕ)
  let b : ℤ := (n/7%7 : ℕ)
  let c : ℤ := (n/49%7 : ℕ)
  laurentCostA (a-2) + laurentCostA (b-2) + laurentCostA (c-2) ≤ 4 ∧
    laurentCostB (a-2) + laurentCostB (b-2) + laurentCostB (c-2) ≤ 1

private theorem row_valid (n : ℕ) :
    (∑ i, ((digits 8 n) i).val) ≤ 7 ↔ isRow n := by
  simp [digits,isRow,Fin.sum_univ_three,Fin.ofNat,Nat.div_div_eq_div_mul]

private theorem col_valid (n : ℕ) :
    (fun i => (((digits 7 n) i).val : ℤ)-2) ∈ laurentSupport 3 4 1 ↔ isColumn n := by
  rw [laurentSupport_iff]
  simp [digits,isColumn,Fin.sum_univ_three,Fin.ofNat,Nat.div_div_eq_div_mul]

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_list_valid : ∀ i, isRow (rowCode i) := by
  unfold isRow
  decide
private theorem col_list_valid : ∀ i, isColumn (colCode i) := by
  unfold isColumn
  decide

private def rowIndex (i : Fin 120) : jetRows :=
  ⟨_, (row_valid _).mpr (row_list_valid i)⟩
private def colIndex (i : Fin 110) : jetColumns :=
  ⟨_, (col_valid _).mpr (col_list_valid i)⟩

private def decodeIndex (codes : Array ℕ) (len : ℕ) [NeZero len] (n : ℕ) : Fin len :=
  Fin.ofNat len ((codes.toList.idxOf n))

private theorem row_left : ∀ i : Fin 120,
    decodeIndex rowCodes 120 (pack (digits 8 (rowCode i))) = i := by decide
private theorem col_left : ∀ i : Fin 110,
    decodeIndex columnCodes 110 (pack (digits 7 (colCode i))) = i := by decide

private theorem row_right : ∀ n : Fin 512, isRow n →
    rowCode (decodeIndex rowCodes 120 n) = n := by unfold isRow; decide
private theorem col_right : ∀ n : Fin 343, isColumn n →
    colCode (decodeIndex columnCodes 110 n) = n := by unfold isColumn; decide

private def rowEquiv : Fin 120 ≃ jetRows where
  toFun := rowIndex
  invFun r := decodeIndex rowCodes 120 (pack r.val)
  left_inv := row_left
  right_inv r := by
    apply Subtype.ext
    have hsize : pack r.val < 512 := by
      dsimp [pack]
      have := (r.val 0).isLt; have := (r.val 1).isLt; have := (r.val 2).isLt
      omega
    have hv := (row_valid (pack r.val)).mp (by rw [digits_pack]; exact r.property)
    change digits 8 (rowCode (decodeIndex rowCodes 120 (pack r.val))) = r.val
    rw [row_right ⟨_,hsize⟩ hv, digits_pack]

private def colEquiv : Fin 110 ≃ jetColumns where
  toFun := colIndex
  invFun r := decodeIndex columnCodes 110 (pack r.val)
  left_inv := col_left
  right_inv r := by
    apply Subtype.ext
    have hsize : pack r.val < 343 := by
      dsimp [pack]
      have := (r.val 0).isLt; have := (r.val 1).isLt; have := (r.val 2).isLt
      omega
    have hv := (col_valid (pack r.val)).mp (by rw [digits_pack]; exact r.property)
    change digits 7 (colCode (decodeIndex columnCodes 110 (pack r.val))) = r.val
    rw [col_right ⟨_,hsize⟩ hv,digits_pack]

private def chooseValues : Array ℕ := #[1, 99, 3, 97, 5, 95, 7, 93, 1, 100, 1, 100, 1, 100, 1, 100, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0, 0, 0, 0, 1, 4, 6, 4, 1, 0, 0, 0]

private def binom (i j : ℕ) : ℕ := chooseValues[8*j+i]?.getD 0

private theorem choose_correct : ∀ i : Fin 8, ∀ j : Fin 7,
    ((Ring.choose ((j.val : ℤ)-2) i.val : ℤ) : ZMod 101) = (binom i j : ZMod 101) := by
  decide

private def entry (r c : ℕ) : ℕ :=
  binom (r%8) (c%7) * binom (r/8%8) (c/7%7) * binom (r/64%8) (c/49%7)

private def numericJet : Matrix (Fin 120) (Fin 110) (ZMod 101) :=
  fun i j => entry (rowCode i) (colCode j)

private theorem numericJet_eq : numericJet = orderSevenMatrix.submatrix rowEquiv colEquiv := by
  ext i j
  change _ = ∏ k : Fin 3, ((Ring.choose ((((digits 7 (colCode j)) k).val : ℤ)-2)
    ((digits 8 (rowCode i)) k).val : ℤ) : ZMod 101)
  simp only [choose_correct, Fin.prod_univ_three, numericJet, entry, Nat.cast_mul,
    digits, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.ofNat, Nat.div_div_eq_div_mul]
  rfl

private abbrev sparseRow := List (ℕ × ℕ)

private def combine (s : sparseRow) (x : Fin 120 → ZMod 101) : ZMod 101 :=
  (s.map fun t => (t.2 : ZMod 101) * x (Fin.ofNat 120 t.1)).sum

private def ops (i : Fin 120) : sparseRow := rowOperations[i.val]?.getD []

private def transform : Matrix (Fin 120) (Fin 120) (ZMod 101) :=
  fun i j => combine (ops i) (fun k => if k = j then 1 else 0)

private theorem apply_sparse_row (s : sparseRow) (x : Fin 120 → ZMod 101) :
    ∑ j, combine s (fun k => if k = j then 1 else 0) * x j = combine s x := by
  induction s with
  | nil => simp [combine]
  | cons t s ih =>
    simp only [combine,List.map_cons,List.sum_cons] at ih ⊢
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp [mul_ite,ite_mul,Finset.sum_ite_eq]

private def echelonJet : Matrix (Fin 120) (Fin 110) (ZMod 101) :=
  fun i j => combine (ops i) (fun k => numericJet k j)

private theorem transform_mul : transform * numericJet = echelonJet := by
  ext i j
  exact apply_sparse_row (ops i) (fun k => numericJet k j)

/- Packed copies of the two index lists (nine bits per code) and of the
binomial table (seven bits per entry) make the kernel computation use small
natural-number dot products. The three finite identities check the copies. -/
private def rowDigitCache : ℕ := 2081449070142100878246524713065552059778362334868661921154383322480841676794663322390535422281778639906690190758625808137854690517644703207644954894078866752847272885267956536460194579293580394605530875056168370393319567519939890502425931058272359965837633766955750359023124749143372400836098001317452571461227650791094910976

private def colDigitCache : ℕ := 3602062517558603981551893381957796506232701140682559898787025833010492757910538479133135017626841897015941026321643832447851940785345705340129415443074293627276651623455457730250715219641143823116471549210637945276178297368800653915612995390641307662717847099111445834805705241965145823860044678770

private def binomCache : ℕ := 38764785419279984769263901711972152313059877955966169414416039417270627851980975421525263322013031521954361729
private def fastBinom (u v : ℕ) := (binomCache >>> (7*(8*v+u)))%128
private def fastEntry (r c : ℕ) :=
  fastBinom (r%8) (c%7) * fastBinom (r/8%8) (c/7%7) * fastBinom (r/64%8) (c/49%7)
private def fastDot (s : sparseRow) (c : ℕ) : ℕ :=
  (s.map fun t => t.2 * fastEntry ((rowDigitCache >>> (9*(t.1%120)))%512) c).sum

private theorem fastRow_correct : ∀ i : Fin 120,
    (rowDigitCache >>> (9*i.val))%512 = rowCode i := by decide

private theorem fastCol_correct : ∀ j : Fin 110,
    (colDigitCache >>> (9*j.val))%512 = colCode j := by decide

private theorem fastEntry_correct (r c : ℕ) : fastEntry r c = entry r c := by
  have h : ∀ i : Fin 8, ∀ j : Fin 7, fastBinom i j = binom i j := by decide
  have pair (x y : ℕ) : fastBinom (x%8) (y%7) = binom (x%8) (y%7) :=
    h (Fin.ofNat 8 x) (Fin.ofNat 7 y)
  simp only [fastEntry,entry,pair]

private theorem fastDot_correct (s : sparseRow) (j : Fin 110) :
    (fastDot s (colCode j) : ZMod 101) = combine s (fun k => numericJet k j) := by
  induction s with
  | nil => simp [fastDot,combine]
  | cons t s ih =>
    simp only [fastDot,combine,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul] at ih ⊢
    have lookup : (rowDigitCache >>> (9*(t.1%120)))%512 = rowCode (Fin.ofNat 120 t.1) :=
      fastRow_correct (Fin.ofNat 120 t.1)
    rw [ih,fastEntry_correct,lookup]
    rfl

private def checkZeroEntries : Bool :=
  (List.range 120).all fun i =>
    let s := rowOperations[i]?.getD []
    (List.range (if i < 109 then i else 110)).all fun j =>
      decide (fastDot s ((colDigitCache >>> (9*j))%512) % 101 = 0)

private theorem zeroEntries_checked : checkZeroEntries = true := by decide +kernel

private theorem zeroEntry (i : Fin 120) (j : Fin 110) (hz : j.val < i.val ∨ 109 ≤ i.val) :
    echelonJet i j = 0 := by
  have row := List.all_eq_true.mp zeroEntries_checked i.val (List.mem_range.mpr i.isLt)
  have hj : j.val < (if i.val < 109 then i.val else 110) := by
    split_ifs <;> omega
  have hj' := of_decide_eq_true (List.all_eq_true.mp row j.val (List.mem_range.mpr hj))
  change fastDot (ops i) ((colDigitCache >>> (9*j.val))%512) % 101 = 0 at hj'
  rw [fastCol_correct] at hj'
  change combine (ops i) _ = 0
  rw [← fastDot_correct]
  apply ZMod.val_injective
  simpa only [ZMod.val_natCast,ZMod.val_zero] using hj'

private theorem lower : transform.IsLowerTriangular := by
  have ht : ∀ i : Fin 120, ((ops i).all (fun t => decide (t.1 ≤ i.val))) = true := by decide
  intro i j hij
  have h := List.all_eq_true.mp (ht i)
  unfold transform combine
  apply List.sum_eq_zero
  simp only [List.mem_map,forall_exists_index,and_imp]
  intro v k hk he
  obtain ⟨a,b⟩ := k
  have hle : a ≤ i.val := of_decide_eq_true (h _ hk)
  have hne : Fin.ofNat 120 a ≠ j := by
    intro eqn
    have := congrArg Fin.val eqn
    simp only [Fin.ofNat] at this
    have hlt : i.val < j.val := hij
    have hab : a < 120 := hle.trans_lt i.isLt
    rw [Nat.mod_eq_of_lt hab] at this
    omega
  change (b : ZMod 101) * (if Fin.ofNat 120 a = j then 1 else 0) = v at he
  simp only [hne, ↓reduceIte, mul_zero] at he
  exact he.symm

private theorem diag_nonzero : ∀ i, transform.diag i ≠ 0 := by decide

private def pivot (i : Fin 120) : WithTop (Fin 110) :=
  if h : i.val < 109 then ↑(⟨i.val,by omega⟩ : Fin 110) else ⊤

private theorem pivots : echelonJet.IsPivotedBy pivot := by
  apply Matrix.isPivotedBy_iff.mpr
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    unfold pivot
    split_ifs <;> simp_all
    omega
  · intro i hi j hj hij
    simp only [Set.mem_ofPred_eq,pivot] at hi hj ⊢
    split_ifs at * <;> simp_all
  · have nonzero : ∀ i : Fin 109, echelonJet (Fin.castLE (by decide) i)
        (Fin.castLE (by decide) i) ≠ 0 := by decide
    intro i
    constructor
    · intro j hj
      apply zeroEntry
      by_cases h : i.val < 109
      · exact Or.inl (by simpa [pivot,h,Fin.lt_def] using hj)
      · exact Or.inr (by omega)
    · intro c hc
      unfold pivot at hc
      split_ifs at hc with h
      · have he := WithTop.coe_injective hc
        subst c
        exact nonzero ⟨i.val,h⟩
      · simp at hc

/-- The exact support and Taylor row sets are enumerated by the two
equivalences. The unit lower triangular change of rows has 109 pivots. -/
theorem orderSevenRank :
    Nat.card jetRows = 120 ∧ Nat.card jetColumns = 110 ∧ orderSevenMatrix.rank = 109 := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  refine ⟨(Nat.card_congr rowEquiv.symm).trans (Nat.card_fin _),
    (Nat.card_congr colEquiv.symm).trans (Nat.card_fin _), ?_⟩
  rw [← Matrix.rank_submatrix orderSevenMatrix rowEquiv colEquiv, ← numericJet_eq,
    ← Matrix.rank_mul_eq_right_of_isLowerTriangular transform numericJet lower diag_nonzero,
    transform_mul, pivots.rank_eq]
  decide

/-- The common integer model for the complex Taylor map and its reduction. -/
def orderSevenIntegerMatrix : Matrix jetRows jetColumns ℤ :=
  fun u v => ∏ i : Fin 3, Ring.choose (((v.val i).val : ℤ) - 2) (u.val i).val

/-- The nonzero minor modulo 101 lifts to every characteristic-zero field. -/
theorem orderSevenCharZeroRank (K : Type*) [Field K] [CharZero K] :
    109 ≤ (orderSevenIntegerMatrix.map (Int.castRingHom K)).rank := by
  classical
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  let : Finite jetRows := Nat.finite_of_card_ne_zero (orderSevenRank.1 ▸ by decide)
  let : Finite jetColumns := Nat.finite_of_card_ne_zero (orderSevenRank.2.1 ▸ by decide)
  have red : orderSevenMatrix = orderSevenIntegerMatrix.map (Int.castRingHom (ZMod 101)) := by
    ext u v; simp [orderSevenMatrix,orderSevenIntegerMatrix]
  obtain ⟨r,c,h⟩ := (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := orderSevenMatrix) (p := 109)).mp orderSevenRank.2.2.ge
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r,c,?_⟩
  let A := orderSevenIntegerMatrix.submatrix r c
  rw [red] at h
  have hred : (Int.castRingHom (ZMod 101)) A.det ≠ 0 := by
    rw [RingHom.map_det]
    exact h
  have hz : A.det ≠ 0 := fun hz => hred (by rw [hz,map_zero])
  change ((Int.castRingHom K).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hz

instance jetColumnFintype : Fintype jetColumns :=
  letI : Finite jetColumns := Nat.finite_of_card_ne_zero (orderSevenRank.2.1 ▸ by decide)
  Fintype.ofFinite jetColumns

theorem orderSevenKernelBound (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LinearMap.ker (orderSevenIntegerMatrix.map (Int.castRingHom K)).mulVecLin) ≤ 1 := by
  rw [Matrix.finrank_ker_mulVecLin,← Nat.card_eq_fintype_card,orderSevenRank.2.1]
  have := orderSevenCharZeroRank K
  omega

/-- The two Laurent alternants. -/
def jetAlternant {K : Type*} [Field K] (a : Fin 4 → K) (d : Fin 4 → ℤ) : K :=
  (Matrix.of fun i j => (a i)^(d j)).det

theorem jetAlternantDenominator {K : Type*} [Field K] (a : Fin 4 → K) (ha : ∀ i, a i ≠ 0) :
    jetAlternant a ![-1,0,1,2] = (∏ i, (a i)⁻¹) * (Matrix.vandermonde a).det := by
  rw [← Matrix.det_mul_column]
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> simp [Matrix.vandermonde,ha] <;> field_simp

/-- The quotient of the alternants extends to the diagonal on the torus. -/
theorem jetAlternantQuotient {K : Type*} [Field K] (a : Fin 4 → K) (ha : ∀ i, a i ≠ 0) :
    jetAlternant a ![-2,0,1,3] =
      jetAlternant a ![-1,0,1,2] * ((∑ i, a i)*(∑ i, (a i)⁻¹) - 1) := by
  simp only [jetAlternant,Matrix.det_fin_four,Matrix.of_apply,Fin.sum_univ_four]
  norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,zpow_neg]
  field_simp [ha]
  ring

end
end SquareFreeQuintic
