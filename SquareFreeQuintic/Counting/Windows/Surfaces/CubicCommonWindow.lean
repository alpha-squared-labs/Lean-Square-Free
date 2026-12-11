/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCycleSurface
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceIntermediateProjection
public import SquareFreeQuintic.Counting.Windows.Surfaces.MiddleWindowSurfaces
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre

/-! The reduction in the presence of a common coordinate
curve after all left projection degrees have become two. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Module OAI.QuarticPowerFree
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- After excluding the direct rows, a common coordinate curve gives
the middle-window model unless the mixed degree is exactly six and both
weights of every retained triple are two. -/
theorem middleCubicSurfaceCommonCurveReduction (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0 < s → s ≤ 3 →
      ∀ P, ¬birationalSection D I P 1 s)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2)
    (i j : Fin 5) (apart : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) ∨
      (d 1 = 6 ∧ 5 ≤ d 2 ∧ ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
        sectionEquation D I P l s ∧ finrank (pairedField D I) K*s = 2 ∧
          finrank (pairedField D I) K*l = 2) := by
  classical
  choose l s P cut small using rows
  let k (I : Fin 3 ↪ Fin 5) := finrank (pairedField D I) K
  have q (I : Fin 3 ↪ Fin 5) : k I*s I = 2 :=
    cubicLeftAllQuadraticOfCommonCurve D full mixed three i j apart curve I (cut I) (small I)
  have u (I : Fin 3 ↪ Fin 5) : 2 ≤ k I*l I := by
    have mem : P I ∈ imageIdeal D I := (cut I).2.2 ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have nz : P I ≠ 0 := fun zero => (cut I).2.1 (zero ▸ Ideal.zero_mem _)
    have lp := (pairedEquationPositive D I full (P I) (cut I).1 nz mem).1
    have kp : 0 < k I := Nat.pos_of_ne_zero (fun zero => by have eq := q I; simp [zero] at eq)
    by_contra! bad
    have pos := Nat.mul_pos kp lp
    obtain ⟨rank,eq⟩ := (mul_eq_one_iff_of_one_le kp lp).mp (show k I*l I = 1 by omega)
    have seq : s I = 2 := by simpa only [rank,one_mul] using q I
    exact noDirect I (s I) (by omega) (by omega) (P I)
      ⟨eq ▸ cut I,IntermediateField.finrank_eq_one_iff_eq_top.mp rank⟩
  have lower (I : Fin 3 ↪ Fin 5) : 4+k I*l I ≤ d 1 := by
    have h := surfaceProjectionMixedLower D I full mixed (cut I)
    change 2*(k I*s I)+k I*l I ≤ d 1 at h
    rwa [q I] at h
  by_cases big : ∃ I, 3 ≤ k I*l I
  · obtain ⟨I,big⟩ := big
    have h := lower I
    have right := (surfaceProjectionIntersectionBounds D I full mixed (cut I)).2.1
    change 2*(k I*l I) ≤ d 2 at right
    exact Or.inl (Or.inl ⟨three.ge,by omega,by omega⟩)
  have eq (I : Fin 3 ↪ Fin 5) : k I*l I = 2 := by
    have upper : ¬3 ≤ k I*l I := fun ge => big ⟨I,ge⟩
    have := u I
    omega
  obtain ⟨w,on,wi,wj,live⟩ := cubicLeftPairHasTwoZeroPoint D full mixed three
    (fun I => ⟨l I,s I,P I,cut I,small I⟩) i j apart curve
  have right := surfaceRightDegreeOfLeftPair D full mixed
    (fun I => ⟨l I,s I,P I,cut I,eq I⟩) w on apart wi wj live
  by_cases h : 7 ≤ d 1
  · exact Or.inl (Or.inl ⟨three.ge,h,right⟩)
  have six := lower (Fin.castLEEmb (by decide))
  have fixed := eq (Fin.castLEEmb (by decide))
  exact Or.inr ⟨by omega,right,fun I => ⟨l I,s I,P I,cut I,q I,eq I⟩⟩

end
end SquareFreeQuintic
