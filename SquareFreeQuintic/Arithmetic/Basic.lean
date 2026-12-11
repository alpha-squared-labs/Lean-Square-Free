/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Counting conventions with real scale parameters and positive integer inputs. -/

@[expose] public section

namespace SquareFreeQuintic
open Polynomial Filter
open scoped BigOperators
noncomputable section

abbrev IntPoly := Polynomial ℤ

def rationalPolynomial (F : IntPoly) : Polynomial ℚ := F.map (Int.castRingHom ℚ)

def IrreducibleQuintic (F : IntPoly) : Prop :=
  F.natDegree = 5 ∧ Irreducible (rationalPolynomial F)

def HasFactorDegree (F : IntPoly) (d : ℕ) : Prop :=
  ∃ g : Polynomial ℚ, Irreducible g ∧ g ∣ rationalPolynomial F ∧ g.natDegree = d

def squarefreeCount (F : IntPoly) (Y : ℝ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ Y ∧ Squarefree (F.eval (n : ℤ))}

/-- Representatives in [0,q). Only positive moduli occur in the statements. -/
def rootCount (F : IntPoly) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun (r : ℕ) => (q : ℤ) ∣ F.eval (r : ℤ)).card

def localFactor (F : IntPoly) (p : Nat.Primes) : ℝ :=
  1 - (rootCount F (p.val ^ 2) : ℝ) / (p.val : ℝ) ^ 2

def density (F : IntPoly) : ℝ := ∏' p : Nat.Primes, localFactor F p

def fixedPrimeSquare (F : IntPoly) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ n : ℤ, (p : ℤ) ^ 2 ∣ F.eval n

def DensityEstimate (F : IntPoly) (k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    |(squarefreeCount F Y : ℝ) - density F * Y| ≤ C * Y / (Real.log Y) ^ k

def divisionPairs (F : IntPoly) (X : ℝ) (select : ℕ → Prop) : Set (ℕ × ℕ) :=
  {u | X < (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ 2 * X ∧ u.2.Prime ∧ select u.2 ∧
       (u.2 : ℤ) ^ 2 ∣ F.eval (u.1 : ℤ)}

def segmentCount (F : IntPoly) (X P : ℝ) : ℕ :=
  (divisionPairs F X fun p => P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P).ncard

/-- One constant and one starting scale for all P in a window (equivalently in η). -/
def WindowBound (F : IntPoly) (lo hi exponent : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ^ lo ≤ P → P ≤ X ^ hi →
    (segmentCount F X P : ℝ) ≤ C * X ^ exponent

def CofactorBound (F : IntPoly) (lo : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ^ lo ≤ P →
    (segmentCount F X P : ℝ) ≤ C * (1 + X ^ 5 / P ^ 2)

/-- Finiteness is explicit so that ncard on an infinite set cannot certify a tail bound. -/
def TailBound (F : IntPoly) (cut : ℝ → ℕ → Prop) (exponent : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    (divisionPairs F X (cut X)).Finite ∧ (divisionPairs F X (cut X)).ncard ≤ C * X ^ exponent

def aboveScale (X : ℝ) (p : ℕ) : Prop := X < (p : ℝ)

def fromPower (a X : ℝ) (p : ℕ) : Prop := X ^ a ≤ (p : ℝ)

def smallSieveCount (F : IntPoly) (X : ℝ) : ℕ :=
  Set.ncard {n : ℕ | X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → ¬ (p : ℤ) ^ 2 ∣ F.eval (n : ℤ)}

/-- Counts distinct inputs, including zeros of F if they occur in the interval. -/
def largeSquareInputs (F : IntPoly) (X : ℝ) : ℕ :=
  (Prod.fst '' divisionPairs F X (aboveScale X)).ncard

/-- Dyadic count of distinct inputs removed by a prime above X. -/
def InputLogBound (F : IntPoly) (k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    (largeSquareInputs F X : ℝ) ≤ C * X / (Real.log X) ^ k

def binomial (c : ℤ) : IntPoly := X ^ 5 + C c

end
end SquareFreeQuintic
