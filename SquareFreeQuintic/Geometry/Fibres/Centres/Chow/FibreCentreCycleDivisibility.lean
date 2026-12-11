/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreSurfaceChowDegree
public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilLimit
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! Recovering the prescribed Chow product from divisibility in ordinary
matrix-entry polynomials and conservation of the weighted degrees. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Each generic bracket is quadratic in the entries of its two columns. -/
theorem fibreCentreBracketDegree (H : Pl) (h : ℕ) (hom : H.IsHomogeneous h) :
    (fibreCentreBracketMap H).IsHomogeneous (h*2) := by
  rw [Nat.mul_comm h 2]
  apply hom.aeval
  intro j
  exact ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

/-- At the correct total degree, divisibility in the polynomial ring of
the ten matrix entries already implies the Chow product identity on
every decomposable frame, with a single nonzero complex scalar. -/
theorem fibreCentreCycleProductIffDvd {κ : Type} [Fintype κ] (Q : Pl) (F : κ → Pl) (w d : κ → ℕ)
    (e : ℕ) (hom : Q.IsHomogeneous e) (live : fibreCentreBracketMap Q≠0)
    (degrees : ∀ a,(F a).IsHomogeneous (d a)) (sum : ∑ a,w a*d a=e) :
    fibreCentreChowProduct Q F w ↔ (∏ a,(fibreCentreBracketMap (F a))^(w a))∣fibreCentreBracketMap Q := by
  let G : Pl := ∏ a,(F a)^(w a)
  have prod : fibreCentreBracketMap G=∏ a,(fibreCentreBracketMap (F a))^(w a) := by simp [G]
  rw [←prod]
  have hg : G.IsHomogeneous e := by
    rw [←sum]
    exact IsHomogeneous.prod univ _ _ (fun a _ => by simpa only [Nat.mul_comm] using (degrees a).pow (w a))
  have value (c : ℂ) : fibreCentreBracketMap Q=fibreCentreBracketMap (C c*G) ↔
      ∀ v w' : Fin 5 → ℂ,eval (fibreCentreMinors v w') Q=c*∏ a,(eval (fibreCentreMinors v w') (F a))^(w a) := by
    rw [fibreCentreBracketFrameEq]
    simp only [G,map_mul,eval_C,map_prod,map_pow]
  constructor
  · rintro ⟨c,_,eqn⟩
    refine ⟨C c,?_⟩
    rw [(value c).mpr eqn,map_mul,algHom_C,MvPolynomial.algebraMap_eq]
    exact mul_comm ..
  · rintro ⟨B,eqn⟩
    have full := congrArg (homogeneousComponent (e*2)) eqn
    rw [homogeneousComponent_eq_self (fibreCentreBracketDegree Q e hom),mul_comm _ B,
      (fibreCentreBracketDegree G e hg).homogeneousComponent_mul_right,ite_eq_left le_rfl,
      Nat.sub_self,homogeneousComponent_zero] at full
    refine ⟨B.coeff 0,?_,(value _).mp ?_⟩
    · intro zero
      exact live (by rw [full,zero,map_zero,zero_mul])
    · simpa only [map_mul,algHom_C,MvPolynomial.algebraMap_eq] using full

/-- If the distinct component factors are relatively prime in the
matrix ring, the individual local multiplicity lower bounds suffice. -/
theorem fibreCentreCycleProductOfLocalPowers {κ : Type} [Fintype κ] (Q : Pl) (F : κ → Pl) (w d : κ → ℕ)
    (e : ℕ) (hom : Q.IsHomogeneous e) (live : fibreCentreBracketMap Q≠0)
    (degrees : ∀ a,(F a).IsHomogeneous (d a)) (sum : ∑ a,w a*d a=e)
    (distinct : Pairwise fun a b => IsRelPrime ((fibreCentreBracketMap (F a))^w a) ((fibreCentreBracketMap (F b))^w b))
    (localPowers : ∀ a,(fibreCentreBracketMap (F a))^w a∣fibreCentreBracketMap Q) :
    fibreCentreChowProduct Q F w :=
  (fibreCentreCycleProductIffDvd Q F w d e hom live degrees sum).mpr (Fintype.prod_dvd_of_isRelPrime distinct localPowers)

end
end SquareFreeQuintic
