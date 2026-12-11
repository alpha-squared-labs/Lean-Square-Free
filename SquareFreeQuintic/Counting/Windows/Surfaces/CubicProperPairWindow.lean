/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceCentreMixedDegree
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCentreRightVariation
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonSection
public import SquareFreeQuintic.Counting.Windows.Surfaces.CubicSurfaceWindow
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import Mathlib.Tactic

/-! Cubic left images whose coordinate-pair sections are
finite and whose left triple degrees are at most two. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Module OAI.QuarticPowerFree
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- Each left triple centre in the proper-pair case contributes at least
one to the mixed degree beyond the projected intersection. -/
theorem cubicLeftProperPairsMixedDegree (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s)
    (bound : finrank (pairedField D I) K * s ≤ 2) :
    let k := finrank (pairedField D I) K
    2*(k*s)+k*l+1 ≤ d 1 := by
  obtain ⟨T,nonempty,support,_⟩ := cubicLeftCentreFinite D full mixed three I cut bound
  obtain ⟨w,hw⟩ := nonempty
  obtain ⟨live,on,axes⟩ := support w hw
  obtain ⟨V,p,q,j,_,constant,left,small,right,vary⟩ :=
    cubicLeftCentreVaryingRightResidue D full mixed three rows two proper I w live
      ((surfaceConePoints D.a w).mpr on) axes
  exact surfaceProjectionMixedStrictAtValuation D I full mixed cut V p q j constant left small right vary

/-- After the direct rows are removed, the cubic degree-two triples
give `(H²,HJ,J²) ≥ (3,7,5)` when the coordinate-pair sections are finite. -/
theorem middleCubicSurfaceProperPairs (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0<s → s≤3 → ∀ P, ¬birationalSection D I P 1 s)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) := by
  classical
  choose l s P cut bound using fun I => rows I
  let k (I : Fin 3 ↪ Fin 5) := finrank (pairedField D I) K
  have q (I : Fin 3 ↪ Fin 5) : k I*s I = 2 :=
    cubicLeftAllQuadraticOfProperPairs D full mixed three rows two proper I (cut I) (bound I)
  have u (I : Fin 3 ↪ Fin 5) : 2 ≤ k I*l I := by
    have mem : P I ∈ imageIdeal D I := (cut I).2.2 ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have nz : P I ≠ 0 := fun zero => (cut I).2.1 (zero ▸ Ideal.zero_mem _)
    have lp := (pairedEquationPositive D I full (P I) (cut I).1 nz mem).1
    have kp : 0 < k I := Nat.pos_of_ne_zero (fun zero => by have eq := q I; simp [zero] at eq)
    by_contra! bad
    have prodPos := Nat.mul_pos kp lp
    obtain ⟨degree,eq⟩ := (mul_eq_one_iff_of_one_le kp lp).mp (show k I*l I = 1 by omega)
    have seq : s I = 2 := by simpa only [degree,one_mul] using q I
    exact noDirect I (s I) (by omega) (by omega) (P I)
      ⟨eq ▸ cut I,IntermediateField.finrank_eq_one_iff_eq_top.mp degree⟩
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  have h : 7 ≤ d 1 := by
    have order := cubicLeftProperPairsMixedDegree D full mixed three rows two proper I (cut I) (bound I)
    change 2*(k I*s I)+k I*l I+1 ≤ d 1 at order
    rw [q I] at order
    have := u I
    omega
  have j : 5 ≤ d 2 := by
    by_cases larger : ∃ J, 3 ≤ k J*l J
    · obtain ⟨J,large⟩ := larger
      have lo := (surfaceProjectionIntersectionBounds D J full mixed (cut J)).2.1
      change 2*(k J*l J) ≤ d 2 at lo
      omega
    · have exactU (J : Fin 3 ↪ Fin 5) : k J*l J = 2 := by
        have upper : ¬3 ≤ k J*l J := fun le => larger ⟨J,le⟩
        have := u J
        omega
      exact cubicLeftSmallTriplesRightDegree D full mixed three
        (fun J => ⟨l J,s J,P J,cut J,bound J,exactU J⟩) two
  exact Or.inl ⟨three.ge,h,j⟩

end
end SquareFreeQuintic
