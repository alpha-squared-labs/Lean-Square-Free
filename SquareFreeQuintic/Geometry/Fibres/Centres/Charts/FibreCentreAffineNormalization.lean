/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.UniversallyJapanese

/-! Finiteness of the normalization of the affine charts. -/

@[expose] public section
namespace SquareFreeQuintic
open scoped nonZeroDivisors

/-- The normalization of a finite type domain over a field is finite in its
actual fraction field. -/
theorem fibreCentreAffineNormalizationFinite (k A K : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K] :
    Module.Finite A (integralClosure A K) := by
  let _ : TauCeti.Ring.IsNagata A := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k A
  exact TauCeti.Ring.IsNagata.finite_integralClosure_of_isLocalization A⁰ K

end SquareFreeQuintic
