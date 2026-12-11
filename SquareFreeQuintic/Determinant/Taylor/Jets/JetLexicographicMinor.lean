/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetMatrix
import all SquareFreeQuintic.Determinant.Taylor.Jets.JetMatrix
import Mathlib.LinearAlgebra.Matrix.Block

/-! Exact modular determinant of a specified order-seven Taylor minor. -/

public section
namespace SquareFreeQuintic
open Finset Matrix Equiv
open scoped BigOperators
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

/- The row and column lookups will be checked against the lexicographic selection. -/
private def minorRowIndices : Array ℕ := #[
  0, 1, 2, 3, 4, 48, 115, 5, 6, 7, 8, 52, 50, 51, 9, 10, 11, 67,
  53, 54, 12, 13, 56, 55, 14, 80, 69, 57, 78, 81, 68, 79, 111, 15, 16, 17,
  18, 60, 59, 58, 19, 20, 21, 46, 45, 47, 22, 23, 110, 42, 41, 24, 85, 72,
  38, 89, 84, 71, 88, 86, 87, 25, 26, 27, 66, 61, 62, 28, 29, 118, 44, 43,
  30, 119, 113, 95, 83, 36, 90, 82, 91, 31, 32, 77, 64, 63, 33, 99, 73, 39,
  109, 96, 93, 40, 92, 34, 100, 76, 65, 104, 98, 107, 94, 103, 101, 75, 105, 108,
  116
]

private def minorColumnIndices : Array ℕ := #[
  102, 100, 75, 66, 60, 104, 98, 74, 39, 107, 97, 37, 95, 40, 89, 103, 101, 76,
  77, 105, 99, 86, 108, 109, 106, 78, 80, 68, 67, 52, 79, 81, 69, 70, 48, 49,
  0, 1, 2, 3, 4, 50, 51, 5, 6, 7, 8, 53, 54, 9, 10, 11, 55, 56,
  12, 13, 57, 14, 87, 84, 71, 38, 88, 85, 72, 58, 59, 15, 16, 17, 18, 45,
  46, 19, 20, 21, 41, 42, 22, 23, 47, 24, 90, 82, 36, 91, 83, 61, 62, 25,
  26, 27, 43, 44, 28, 29, 35, 30, 92, 96, 93, 63, 64, 31, 32, 73, 94, 65,
  34
]

/- Pivoting uses only the row swaps below, in the recorded order. -/
private def eliminationRowSwaps : List (Fin 109 × Fin 109) := [
  (5,7), (6,8), (7,9), (8,10), (9,14), (10,15), (11,16), (12,20), (13,21),
  (14,24), (15,33), (16,34), (17,35), (18,36), (19,40), (20,41), (21,42), (22,46),
  (23,47), (24,51), (25,28), (26,28), (27,28), (29,34), (30,31), (31,32), (33,35),
  (34,35), (35,37), (36,61), (37,62), (38,63), (39,64), (40,51), (43,67), (44,68),
  (45,69), (46,67), (47,48), (48,51), (49,72), (50,73), (51,61), (53,61), (54,75),
  (55,67), (56,62), (57,67), (60,61), (61,70), (62,70), (63,70), (64,67), (66,67),
  (67,81), (68,82), (69,83), (70,84), (71,72), (72,82), (73,86), (74,87), (75,88),
  (76,83), (77,86), (78,90), (79,91), (80,83), (81,92), (82,83), (83,87), (84,86),
  (85,90), (86,91), (87,90), (88,92), (89,95), (90,96), (91,97), (92,93), (93,96),
  (94,99), (95,100), (97,101), (98,99), (99,100), (100,102), (105,106), (106,107)
]

private def permutedRowIndices : Array ℕ := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
  18, 19, 20, 21, 22, 23, 24, 78, 80, 69, 57, 52, 79, 111, 68, 67, 115, 60,
  25, 26, 27, 66, 48, 50, 51, 28, 29, 118, 46, 110, 54, 30, 119, 53, 85, 55,
  95, 56, 81, 89, 88, 86, 72, 44, 87, 84, 71, 61, 58, 31, 32, 77, 64, 42,
  45, 33, 99, 73, 47, 41, 109, 96, 83, 93, 91, 113, 36, 90, 82, 63, 62, 34,
  100, 76, 40, 43, 104, 98, 38, 107, 92, 39, 94, 59, 65, 103, 101, 105, 108, 75,
  116
]

private def eliminationPivotValues : Array ℕ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 95, 5, 5, 5, 99, 84, 40, 81, 61, 93, 26,
  1, 1, 1, 1, 67, 95, 84, 1, 1, 1, 2, 6, 1, 1, 1, 67, 97, 49,
  1, 67, 100, 2, 95, 95, 97, 98, 84, 17, 25, 58, 40, 1, 1, 1, 1, 95,
  25, 1, 1, 1, 31, 25, 1, 1, 98, 1, 95, 89, 97, 17, 25, 74, 81, 1,
  1, 1, 39, 25, 1, 1, 35, 1, 5, 97, 40, 24, 40, 1, 1, 1, 2, 2,
  1
]

/- Sparse unit lower triangular row change after the permutation. -/
private def eliminationRowCoefficients : Array sparseRow := #[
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
  [(0,2), (15,1)],
  [(1,2), (16,1)],
  [(2,2), (17,1)],
  [(3,2), (18,1)],
  [(5,2), (19,1)],
  [(6,2), (20,1)],
  [(7,2), (21,1)],
  [(9,2), (22,1)],
  [(10,2), (23,1)],
  [(12,2), (24,1)],
  [(25,1)],
  [(26,1)],
  [(27,1)],
  [(28,1)],
  [(29,1)],
  [(25,18), (30,1)],
  [(26,39), (31,1)],
  [(27,82), (32,1)],
  [(28,60), (33,1)],
  [(34,1)],
  [(4,2), (29,1), (34,77), (35,1)],
  [(0,1), (4,65), (15,2), (25,6), (29,83), (30,5), (34,66), (35,83), (36,1)],
  [(1,1), (4,2), (16,2), (26,98), (29,1), (31,2), (34,1), (35,1), (37,1)],
  [(2,1), (4,32), (17,2), (27,96), (29,16), (32,97), (34,33), (35,16), (38,1)],
  [(3,1), (4,35), (18,2), (28,1), (29,68), (33,99), (34,34), (35,68), (39,1)],
  [(4,67), (29,84), (34,68), (35,84), (40,1)],
  [(41,1)],
  [(41,18), (42,1)],
  [(5,1), (19,2), (25,96), (30,97), (41,6), (42,5), (43,1)],
  [(6,1), (20,2), (26,53), (31,49), (41,96), (42,97), (44,1)],
  [(7,1), (21,2), (27,4), (32,3), (41,4), (42,3), (45,1)],
  [(8,2), (28,100), (33,3), (41,95), (42,97), (46,1)],
  [(11,2), (27,95), (32,97), (47,1)],
  [(11,2), (27,95), (32,97), (47,1), (48,1)],
  [(9,1), (11,32), (22,2), (25,4), (27,5), (30,3), (32,37), (47,16), (48,33), (49,1)],
  [(10,1), (11,35), (23,2), (26,99), (27,97), (31,1), (32,31), (47,68), (48,34), (50,1)],
  [(11,67), (27,1), (29,52), (32,68), (41,3), (42,52), (47,84), (48,68), (51,1)],
  [(13,2), (26,3), (31,100), (52,1)],
  [(13,53), (26,29), (29,99), (31,24), (41,97), (42,99), (52,77), (53,1)],
  [(12,1), (13,35), (24,2), (25,98), (26,2), (29,33), (30,99), (31,33), (41,66), (42,33), (52,68), (53,34), (54,1)],
  [(13,67), (26,50), (28,51), (29,17), (31,17), (33,51), (41,34), (42,17), (48,51), (51,1), (52,84), (53,68), (55,1)],
  [(26,51), (31,51), (56,1)],
  [(14,2), (25,4), (26,1), (30,2), (31,1), (56,2), (57,1)],
  [(58,1)],
  [(59,1)],
  [(60,1)],
  [(46,52), (61,1)],
  [(58,18), (62,1)],
  [(59,85), (63,1)],
  [(60,77), (64,1)],
  [(35,52), (65,1)],
  [(35,39), (65,26), (66,1)],
  [(15,1), (35,98), (36,2), (58,6), (62,5), (65,99), (66,2), (67,1)],
  [(16,1), (35,53), (37,2), (59,97), (63,96), (65,69), (66,49), (68,1)],
  [(17,1), (35,99), (38,2), (60,4), (64,3), (65,66), (66,1), (69,1)],
  [(18,1), (35,52), (39,2), (46,51), (61,34), (65,1), (66,50), (70,1)],
  [(46,52), (61,1), (71,1)],
  [(46,77), (61,85), (71,85), (72,1)],
  [(19,1), (43,2), (46,4), (58,96), (61,70), (62,97), (71,70), (72,3), (73,1)],
  [(20,1), (44,2), (46,98), (59,3), (61,99), (63,4), (71,99), (72,99), (74,1)],
  [(21,1), (45,2), (46,2), (60,98), (61,35), (64,99), (71,35), (72,1), (75,1)],
  [(46,1), (61,68), (71,68), (72,2), (76,1)],
  [(46,65), (61,77), (71,77), (72,29), (76,65), (77,1)],
  [(22,1), (46,6), (49,2), (58,4), (61,4), (62,3), (71,4), (72,12), (76,6), (77,3), (78,1)],
  [(23,1), (46,46), (50,2), (59,99), (61,98), (63,98), (71,98), (72,92), (76,46), (77,99), (79,1)],
  [(52,52), (59,52), (63,3), (80,1)],
  [(24,1), (52,51), (54,2), (58,98), (59,51), (62,99), (63,1), (80,34), (81,1)],
  [(82,1)],
  [(46,55), (47,52), (52,55), (59,55), (60,3), (61,3), (63,9), (64,52), (71,3), (72,9), (76,55), (77,52), (80,3), (83,1)],
  [(84,1)],
  [(57,52), (58,3), (62,52), (82,85), (85,1)],
  [(46,65), (47,89), (52,65), (59,65), (60,77), (61,77), (63,29), (64,89), (71,77), (72,29), (76,65), (77,89), (80,77), (83,93), (84,95), (86,1)],
  [(65,35), (87,1)],
  [(65,82), (87,11), (88,1)],
  [(36,1), (57,43), (58,86), (62,43), (65,96), (67,2), (82,97), (85,96), (87,72), (88,97), (89,1)],
  [(37,1), (46,6), (47,2), (52,6), (59,6), (60,4), (61,4), (63,12), (64,2), (65,4), (68,2), (71,4), (72,12), (76,6), (77,2), (80,4), (83,35), (84,1), (86,3), (87,3), (88,3), (90,1)],
  [(38,1), (65,98), (69,2), (84,76), (87,23), (88,99), (91,1)],
  [(46,99), (47,33), (52,99), (59,99), (60,66), (61,66), (63,97), (64,33), (71,66), (72,97), (76,99), (77,33), (83,22), (84,67), (92,1)],
  [(46,65), (47,89), (52,65), (59,65), (60,77), (61,77), (63,29), (64,89), (71,77), (72,29), (76,65), (77,89), (83,93), (84,95), (92,18), (93,1)],
  [(43,1), (46,6), (47,2), (52,6), (57,6), (58,12), (59,6), (60,4), (61,4), (62,6), (63,12), (64,2), (71,4), (72,12), (73,2), (76,6), (77,2), (82,3), (83,35), (84,1), (85,4), (92,98), (93,3), (94,1)],
  [(44,1), (46,46), (47,49), (52,46), (59,46), (60,98), (61,98), (63,92), (64,49), (71,98), (72,92), (74,2), (76,46), (77,49), (80,98), (83,100), (84,75), (86,99), (93,99), (95,1)],
  [(47,68), (60,35), (64,68), (71,35), (77,68), (83,79), (84,34), (96,1)],
  [(47,50), (49,1), (57,46), (58,92), (60,100), (62,46), (64,50), (71,100), (77,50), (78,2), (82,99), (83,67), (84,25), (85,98), (96,75), (97,1)],
  [(57,99), (58,97), (62,99), (98,1)],
  [(46,99), (52,99), (59,99), (63,97), (72,97), (76,99), (92,1), (96,1), (99,1)],
  [(54,1), (57,20), (58,40), (62,20), (81,2), (82,1), (85,2), (98,42), (100,1)],
  [(35,51), (66,51), (87,25), (101,1)],
  [(35,20), (39,1), (65,2), (66,20), (70,2), (87,42), (88,1), (101,40), (102,1)],
  [(39,2), (54,2), (65,4), (67,1), (70,4), (81,4), (82,2), (85,4), (87,3), (88,2), (89,2), (98,3), (100,2), (102,2), (103,1)],
  [(35,50), (39,49), (46,50), (52,50), (59,50), (63,100), (65,98), (66,50), (68,1), (70,98), (72,100), (76,50), (87,99), (88,49), (90,2), (92,76), (96,76), (99,76), (101,100), (102,49), (104,1)],
  [(54,49), (57,50), (58,100), (62,50), (73,1), (81,98), (82,49), (85,98), (94,2), (98,99), (100,49), (105,1)],
  [(54,1), (57,1), (58,2), (62,1), (78,1), (81,2), (82,1), (85,2), (97,2), (98,1), (100,1), (106,1)],
  [(35,1), (39,1), (65,2), (66,1), (69,1), (70,2), (87,1), (88,1), (91,2), (101,2), (102,1), (107,1)],
  [(35,50), (39,50), (54,50), (57,50), (58,100), (62,50), (65,100), (66,50), (69,50), (70,100), (78,50), (81,100), (82,50), (85,100), (87,50), (88,50), (89,1), (91,100), (97,100), (98,50), (100,50), (101,100), (102,50), (103,2), (106,50), (107,50), (108,1)]
]

private def lexicographicCode (base value : ℕ) : ℕ :=
  value%base*base^2+(value/base)%base*base+(value/(base^2))%base

private def lexicographicRowOrder : List ℕ := [
  0, 1, 2, 3, 4, 49, 48, 115, 5, 6, 7, 8, 52, 50, 51, 9, 10, 11,
  67, 53, 54, 12, 13, 70, 56, 55, 14, 80, 69, 57, 78, 81, 68, 79, 111, 112,
  15, 16, 17, 18, 60, 59, 58, 19, 20, 21, 46, 45, 47, 22, 23, 110, 42, 41,
  24, 85, 72, 38, 89, 84, 71, 88, 86, 87, 25, 26, 27, 66, 61, 62, 28, 29,
  118, 44, 43, 30, 119, 113, 35, 95, 83, 36, 90, 82, 91, 31, 32, 77, 64, 63,
  33, 99, 73, 39, 109, 96, 37, 93, 40, 92, 34, 100, 76, 65, 104, 98, 74, 107,
  97, 94, 103, 101, 75, 105, 114, 108, 116, 117, 106, 102
]

private def lexicographicColumnOrder : List ℕ := [
  102, 100, 75, 66, 60, 104, 98, 74, 39, 107, 97, 37, 95, 40, 89, 103, 101, 76,
  77, 105, 99, 86, 108, 109, 106, 78, 80, 68, 67, 52, 79, 81, 69, 70, 48, 49,
  0, 1, 2, 3, 4, 50, 51, 5, 6, 7, 8, 53, 54, 9, 10, 11, 55, 56,
  12, 13, 57, 14, 87, 84, 71, 38, 88, 85, 72, 58, 59, 15, 16, 17, 18, 45,
  46, 19, 20, 21, 41, 42, 22, 23, 47, 24, 90, 82, 36, 91, 83, 61, 62, 25,
  26, 27, 43, 44, 28, 29, 35, 30, 92, 96, 93, 63, 64, 31, 32, 73, 33, 94,
  65, 34
]

private def omittedRows : List ℕ := [5,23,35,78,96,106,108,114,117,118,119]

private def lexicographicIndexKey (size base : ℕ) (code : Array ℕ) (i : ℕ) : ℕ :=
  lexicographicCode base (code[i]?.getD 0)*size+i

private def checkSortedIndices (key : ℕ → ℕ) : List ℕ → Bool
  | [] | [_] => true
  | i :: j :: rest => decide (key i ≤ key j) && checkSortedIndices key (j :: rest)

private theorem pairwiseOfCheckedIndices (key : ℕ → ℕ) :
    ∀ order, checkSortedIndices key order = true → order.Pairwise (fun i j => key i ≤ key j)
  | [], _ => .nil
  | [_], _ => by simp
  | i :: j :: rest, check => by
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp check
    have ij : key i ≤ key j := of_decide_eq_true first
    have restSorted := pairwiseOfCheckedIndices key (j :: rest) tail
    refine List.pairwise_cons.mpr ⟨fun k hk => ?_,restSorted⟩
    rcases List.mem_cons.mp hk with rfl | mem
    · exact ij
    · exact ij.trans (List.rel_of_pairwise_cons restSorted mem)

private theorem lexicographicSortOfCheckedIndices (size base : ℕ) (code : Array ℕ) (order : List ℕ)
    (perm : order.Perm (List.range size)) (check : checkSortedIndices (lexicographicIndexKey size base code) order = true) :
    (List.range size).mergeSort (fun i j => decide (lexicographicIndexKey size base code i ≤ lexicographicIndexKey size base code j)) =
      order := by
  let key := lexicographicIndexKey size base code
  let cmp (i j : ℕ) := decide (key i ≤ key j)
  have trans (i j k : ℕ) (ij : cmp i j) (jk : cmp j k) : cmp i k :=
    decide_eq_true ((of_decide_eq_true ij).trans (of_decide_eq_true jk))
  have total (i j : ℕ) : cmp i j || cmp j i := by
    rcases le_total (key i) (key j) with h | h <;> simp [cmp,h]
  have sorted : ((List.range size).mergeSort cmp).Pairwise (fun i j => key i ≤ key j) := by
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort trans total (List.range size)
  refine List.Perm.eq_of_pairwise ?_ sorted (pairwiseOfCheckedIndices key order check)
    ((List.mergeSort_perm _ cmp).trans perm.symm)
  intro i j im jm ij ji
  have hi := List.mem_range.mp (List.mem_mergeSort.mp im)
  have hj := List.mem_range.mp (perm.subset jm)
  have h := congrArg (fun v : ℕ => v % size) (le_antisymm ij ji)
  simpa only [key,lexicographicIndexKey,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h

private def deleteAtPositions (excluded : List ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | position, index :: rest =>
    if excluded.contains position then deleteAtPositions excluded (position+1) rest
    else index :: deleteAtPositions excluded (position+1) rest

private def lexicographicIndexSelection (size base : ℕ) (code : Array ℕ) (excluded : List ℕ) : List ℕ :=
  deleteAtPositions excluded 0 ((List.range size).mergeSort (fun i j =>
    decide (lexicographicIndexKey size base code i ≤ lexicographicIndexKey size base code j)))

private theorem minorRowIndices_checked :
    minorRowIndices.toList = lexicographicIndexSelection 120 8 rowCodes omittedRows := by
  rw [lexicographicIndexSelection,lexicographicSortOfCheckedIndices 120 8 rowCodes lexicographicRowOrder (by decide) (by decide)]
  decide +kernel

private theorem minorColumnIndices_checked :
    minorColumnIndices.toList = lexicographicIndexSelection 110 7 columnCodes [106] := by
  rw [lexicographicIndexSelection,lexicographicSortOfCheckedIndices 110 7 columnCodes lexicographicColumnOrder (by decide) (by decide)]
  decide +kernel

private def minorRowIndex (i : Fin 109) : Fin 120 :=
  Fin.ofNat 120 (minorRowIndices[i.val]?.getD 0)

private def minorColumnIndex (i : Fin 109) : Fin 110 :=
  Fin.ofNat 110 (minorColumnIndices[i.val]?.getD 0)

/-- The `109 × 109` submatrix over `ZMod 101` after the specified deletions from
lexicographically ordered rows and columns of the order-seven jet matrix. -/
def orderSevenLexicographicMinor : Matrix (Fin 109) (Fin 109) (ZMod 101) :=
  orderSevenMatrix.submatrix
    (fun i => rowEquiv (Fin.ofNat 120 ((lexicographicIndexSelection 120 8 rowCodes omittedRows)[i.val]?.getD 0)))
    (fun j => colEquiv (Fin.ofNat 110 ((lexicographicIndexSelection 110 7 columnCodes [106])[j.val]?.getD 0)))

private def eliminationRowPerm : Equiv.Perm (Fin 109) :=
  (eliminationRowSwaps.map (fun p => Equiv.swap p.1 p.2)).prod

private def permutedRowIndex (i : Fin 109) : Fin 120 :=
  Fin.ofNat 120 (permutedRowIndices[i.val]?.getD 0)

private theorem permutedRowIndex_eq (i : Fin 109) :
    permutedRowIndex i = minorRowIndex (eliminationRowPerm i) := by
  exact (show ∀ i, permutedRowIndex i = minorRowIndex (eliminationRowPerm i) by decide +kernel) i

private theorem eliminationRowPerm_sign : Equiv.Perm.sign eliminationRowPerm = -1 := by
  have neq : eliminationRowSwaps.all (fun p => decide (p.1 ≠ p.2)) = true := by decide
  have each (p) (hp : p ∈ eliminationRowSwaps) : Equiv.Perm.sign (Equiv.swap p.1 p.2) = -1 :=
    Equiv.Perm.sign_swap (of_decide_eq_true (List.all_eq_true.mp neq p hp))
  unfold eliminationRowPerm
  rw [map_list_prod,List.map_map]
  change (eliminationRowSwaps.map (fun p => Equiv.Perm.sign (Equiv.swap p.1 p.2))).prod = -1
  rw [List.map_congr_left each,List.map_const',List.prod_replicate]
  rw [show eliminationRowSwaps.length = 89 by decide]
  rfl

private def permutedJetMinor : Matrix (Fin 109) (Fin 109) (ZMod 101) :=
  orderSevenLexicographicMinor.submatrix eliminationRowPerm id

private theorem permutedJetMinor_entry (i j : Fin 109) :
    permutedJetMinor i j = numericJet (permutedRowIndex i) (minorColumnIndex j) := by
  unfold permutedJetMinor orderSevenLexicographicMinor
  rw [← minorRowIndices_checked, ← minorColumnIndices_checked]
  simp only [Matrix.submatrix_apply, id_eq, Array.getElem?_toList]
  rw [numericJet_eq, permutedRowIndex_eq]
  rfl

private def sparseEliminationRow (i : Fin 109) : sparseRow := eliminationRowCoefficients[i.val]?.getD []

private def applySparseEliminationRow (s : sparseRow) (x : Fin 109 → ZMod 101) : ZMod 101 :=
  (s.map fun t => (t.2 : ZMod 101)*x (Fin.ofNat 109 t.1)).sum

private def eliminationChangeMatrix : Matrix (Fin 109) (Fin 109) (ZMod 101) :=
  fun i j => applySparseEliminationRow (sparseEliminationRow i) (fun k => if k=j then 1 else 0)

private def echelonMatrix : Matrix (Fin 109) (Fin 109) (ZMod 101) :=
  fun i j => applySparseEliminationRow (sparseEliminationRow i) (fun k => permutedJetMinor k j)

private theorem eliminationChangeMatrix_mul : eliminationChangeMatrix * permutedJetMinor = echelonMatrix := by
  ext i j
  let x (k : Fin 109) := permutedJetMinor k j
  suffices ∀ s, ∑ k, applySparseEliminationRow s (fun v => if v=k then 1 else 0)*x k = applySparseEliminationRow s x
    from this (sparseEliminationRow i)
  intro s
  induction s with
  | nil => simp [applySparseEliminationRow]
  | cons t s ih =>
    simp only [applySparseEliminationRow,List.map_cons,List.sum_cons] at ih ⊢
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp [mul_ite,ite_mul,Finset.sum_ite_eq]

private theorem eliminationChangeMatrix_lower : eliminationChangeMatrix.IsLowerTriangular := by
  have data : ∀ i : Fin 109, ((sparseEliminationRow i).all (fun t => decide (t.1 ≤ i.val))) = true := by decide
  intro i j hj
  unfold eliminationChangeMatrix applySparseEliminationRow
  apply List.sum_eq_zero
  simp only [List.mem_map,forall_exists_index,and_imp]
  intro z t ht hz
  have bound : t.1 ≤ i.val := of_decide_eq_true (List.all_eq_true.mp (data i) _ ht)
  have ni : Fin.ofNat 109 t.1 ≠ j := by
    intro h
    have eq := congrArg Fin.val h
    simp only [Fin.ofNat,Nat.mod_eq_of_lt (bound.trans_lt i.isLt)] at eq
    have lt : i.val < j.val := hj
    omega
  simpa only [ni,ite_false,mul_zero] using hz.symm

private theorem eliminationChangeMatrix_diag : ∀ i, eliminationChangeMatrix.diag i = 1 := by decide +kernel

/- These nine-bit lookups use the pivot order and the original column
order. Two finite equalities tie them to the Taylor indices. -/
private def packedPermutedRowCodes : ℕ := 249873052839785789909566680162931515730633714538704069085155878933653416260730477526328242408277780268605206759875039203986173850575783385318898963188075660097385847878942190329322325699591420327581742255559241673168481522288774905452867431260090684342735064182959571471472683426427672742363136

private def packedMinorColumnCodes : ℕ := 4711758224708075844815867191853678702932116367793655982208468106970375385041203247316513980762726208907353757612423974352141665500696317301786413764564813765584667707862539035462911315849572631230033374947983345094766510942746242618854448762339730243232392585667268473559417857425068209824416368

private theorem pivotRowCache_correct : ∀ i : Fin 109,
    (packedPermutedRowCodes >>> (9*i.val))%512 = rowCode (permutedRowIndex i) := by decide

private theorem columnCache_correct : ∀ j : Fin 109,
    (packedMinorColumnCodes >>> (9*j.val))%512 = colCode (minorColumnIndex j) := by decide

private def fastMinorEntry (i j : ℕ) : ℕ :=
  fastEntry ((packedPermutedRowCodes >>> (9*(i%109)))%512)
    ((packedMinorColumnCodes >>> (9*(j%109)))%512)

private def fastMinorDot (s : sparseRow) (j : ℕ) : ℕ :=
  (s.map fun t => t.2*fastMinorEntry t.1 j).sum

private theorem fastMinorEntry_eq (i j : Fin 109) :
    (fastMinorEntry i.val j.val : ZMod 101) = permutedJetMinor i j := by
  rw [permutedJetMinor_entry]
  unfold fastMinorEntry
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
  rw [pivotRowCache_correct, columnCache_correct, fastEntry_correct]
  rfl

private theorem fastMinorDot_eq (s : sparseRow) (j : Fin 109) :
    (fastMinorDot s j.val : ZMod 101) = applySparseEliminationRow s (fun k => permutedJetMinor k j) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    simp only [fastMinorDot,applySparseEliminationRow,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul] at ih ⊢
    rw [ih,←fastMinorEntry_eq (Fin.ofNat 109 t.1) j]
    simp only [fastMinorEntry,Fin.ofNat,Nat.mod_mod]

private def checkEchelonRow (i : ℕ) : Bool :=
  let s := eliminationRowCoefficients[i]?.getD []
  (List.range i).all (fun j => decide (fastMinorDot s j % 101 = 0)) &&
    decide (fastMinorDot s i % 101 = eliminationPivotValues[i]?.getD 0)

/- Check eight rows at a time to keep the kernel reduction within the
project's memory budget. The last batch covers the remaining five rows. -/
private def checkEchelonBatch (start : ℕ) : Bool :=
  (List.range 8).all (fun j => checkEchelonRow (start+j))

private theorem echelonBatch0_checked : checkEchelonBatch 0 = true := by decide +kernel
private theorem echelonBatch8_checked : checkEchelonBatch 8 = true := by decide +kernel
private theorem echelonBatch16_checked : checkEchelonBatch 16 = true := by decide +kernel
private theorem echelonBatch24_checked : checkEchelonBatch 24 = true := by decide +kernel
private theorem echelonBatch32_checked : checkEchelonBatch 32 = true := by decide +kernel
private theorem echelonBatch40_checked : checkEchelonBatch 40 = true := by decide +kernel
private theorem echelonBatch48_checked : checkEchelonBatch 48 = true := by decide +kernel
private theorem echelonBatch56_checked : checkEchelonBatch 56 = true := by decide +kernel
private theorem echelonBatch64_checked : checkEchelonBatch 64 = true := by decide +kernel
private theorem echelonBatch72_checked : checkEchelonBatch 72 = true := by decide +kernel
private theorem echelonBatch80_checked : checkEchelonBatch 80 = true := by decide +kernel
private theorem echelonBatch88_checked : checkEchelonBatch 88 = true := by decide +kernel
private theorem echelonBatch96_checked : checkEchelonBatch 96 = true := by decide +kernel
private theorem echelonBatch104_checked : checkEchelonBatch 104 = true := by decide +kernel

private theorem echelonBatch_checked (b : Fin 14) : checkEchelonBatch (b.val*8) = true := by
  fin_cases b
  · exact echelonBatch0_checked
  · exact echelonBatch8_checked
  · exact echelonBatch16_checked
  · exact echelonBatch24_checked
  · exact echelonBatch32_checked
  · exact echelonBatch40_checked
  · exact echelonBatch48_checked
  · exact echelonBatch56_checked
  · exact echelonBatch64_checked
  · exact echelonBatch72_checked
  · exact echelonBatch80_checked
  · exact echelonBatch88_checked
  · exact echelonBatch96_checked
  · exact echelonBatch104_checked

private theorem echelonRow_checked (i : Fin 109) : checkEchelonRow i.val = true := by
  let b : Fin 14 := ⟨i.val/8,by have := i.isLt; omega⟩
  have index : b.val*8+i.val%8 = i.val := by dsimp only [b]; omega
  have checked := List.all_eq_true.mp (echelonBatch_checked b) (i.val%8)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [index] at checked

private theorem echelonMatrix_upper : echelonMatrix.IsUpperTriangular := by
  intro i j h
  have valid := echelonRow_checked i
  have zero := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 j.val (List.mem_range.mpr h))
  change fastMinorDot (sparseEliminationRow i) j.val % 101 = 0 at zero
  change applySparseEliminationRow (sparseEliminationRow i) _ = 0
  rw [←fastMinorDot_eq]
  apply ZMod.val_injective
  simpa only [ZMod.val_natCast,ZMod.val_zero] using zero

private def echelonPivot (i : Fin 109) : ZMod 101 := eliminationPivotValues[i.val]?.getD 0

private theorem echelonMatrix_diag (i : Fin 109) : echelonMatrix.diag i = echelonPivot i := by
  have valid := echelonRow_checked i
  have value := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  change fastMinorDot (sparseEliminationRow i) i.val % 101 = eliminationPivotValues[i.val]?.getD 0 at value
  have bound : eliminationPivotValues[i.val]?.getD 0 < 101 := by
    rw [← value]
    exact Nat.mod_lt _ (by decide)
  change applySparseEliminationRow (sparseEliminationRow i) (fun k => permutedJetMinor k i) = echelonPivot i
  rw [←fastMinorDot_eq]
  apply ZMod.val_injective
  simpa only [echelonPivot,ZMod.val_natCast,Nat.mod_eq_of_lt bound] using value

private theorem echelonPivot_prod : ∏ i : Fin 109, echelonPivot i = 83 := by
  let pivots (i : Fin 109) : ℕ := eliminationPivotValues[i.val]?.getD 0
  let cast := Nat.castRingHom (ZMod 101)
  have same : List.ofFn pivots = eliminationPivotValues.toList := by decide
  have prod : ((List.ofFn pivots).map cast).prod = ∏ i : Fin 109, echelonPivot i := by
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  calc
    _ = ((List.ofFn pivots).map cast).prod := prod.symm
    _ = (eliminationPivotValues.toList.map cast).prod := congrArg (fun l => (l.map cast).prod) same
    _ = cast eliminationPivotValues.toList.prod := (map_list_prod cast _).symm
    _ = 83 := by decide

private theorem detOfTriangularChange
    (M L U : Matrix (Fin 109) (Fin 109) (ZMod 101)) (low : L.IsLowerTriangular)
    (unitDiag : ∀ i, L.diag i = 1) (upper : U.IsUpperTriangular) (eqn : L*M = U) :
    M.det = ∏ i, U.diag i := by
  have changeDet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ low]
    change (∏ i, L.diag i) = 1
    simp only [unitDiag,prod_const_one]
  calc
    _ = L.det*M.det := by rw [changeDet,one_mul]
    _ = (L*M).det := (Matrix.det_mul _ _).symm
    _ = U.det := congrArg Matrix.det eqn
    _ = _ := Matrix.det_of_isUpperTriangular upper

private theorem detOfOddRows (M : Matrix (Fin 109) (Fin 109) (ZMod 101)) (p : Equiv.Perm (Fin 109))
    (sign : Equiv.Perm.sign p = -1) (value : (M.submatrix p id).det = 83) : M.det = 18 := by
  have signed : (83 : ZMod 101) = -M.det := by
    simpa only [value,sign,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul] using
      Matrix.det_permute p M
  calc
    _ = -(83 : ZMod 101) := by simpa only [neg_neg] using (congrArg Neg.neg signed).symm
    _ = 18 := by decide

/-- The selected order-seven jet minor has determinant `18` modulo `101`. -/
theorem orderSevenLexicographicMinor_det : orderSevenLexicographicMinor.det = 18 := by
  have orderedDet : permutedJetMinor.det = 83 := by
    calc
      _ = ∏ i, echelonMatrix.diag i :=
        detOfTriangularChange _ _ _ eliminationChangeMatrix_lower eliminationChangeMatrix_diag
          echelonMatrix_upper eliminationChangeMatrix_mul
      _ = ∏ i, echelonPivot i := Finset.prod_congr rfl (fun i _ => echelonMatrix_diag i)
      _ = _ := echelonPivot_prod
  exact detOfOddRows orderSevenLexicographicMinor eliminationRowPerm eliminationRowPerm_sign orderedDet

end
end SquareFreeQuintic
