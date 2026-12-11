/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicMixedContribution
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicDualTrack
public import SquareFreeQuintic.Counting.Windows.Surfaces.LowSurfaceTilt
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.MiddleSurfaceClassification
import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftCentre
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! The low- and middle-window threshold applications of the cubic row with `q_I=1` and `l ≥ 3`. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

/-- The cubic row with a left degree at least three gives
the actual surface threshold in both left windows. -/
theorem cubicSpanWindowHigherThresholds (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (eqn : sectionEquation D I P l 1)
    (one : Module.finrank (pairedField D I) K=1) (large : 3 ≤ l) :
    (∀ η j : ℝ,1 ≤ η → η ≤ 1.2501 → 0 ≤ j →
      ∃ t : ℝ, (t=1/6 ∨ t=1/4) ∧ shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
        (leftWindowGridWeight (5-2*η)+j) t+0.000001 ≤ lowWindowLayerExponents η j 1) ∧
    (∀ (i : Fin 9) (α : ℝ), (middleWindowRows i).lo ≤ α → α ≤ (middleWindowRows i).hi →
      ∃ t : ℝ,(t=(middleWindowRows i).tSurface ∨ t=1/4 ∨ t=1/3) ∧ ∀ j : ℝ,0 ≤ j →
        shortLatticeThreshold 2 d (leftWindowGridWeight α+j) (leftWindowGridWeight (5-2*α)+j) t+
          0.000001 ≤ middleSurfaceExponent (middleWindowRows i).tSurface α+j) := by
  obtain ⟨h,j⟩ := cubicSpanWindowHigherRow D full mixed three unit I eqn one large
  have low : 29/6 ≤ mixedVolume 2 d 1 (1/6) ∧ 35 ≤ 10*d 0+d 1 := by
    constructor
    · norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,three]
      have hr : (7:ℝ) ≤ d 1 := by exact_mod_cast h
      have jr : (6:ℝ) ≤ d 2 := by exact_mod_cast j
      linarith only [hr,jr]
    · omega
  have middle : middleSurfaceAlternatives (d 0) (d 1) (d 2) :=
    Or.inl ⟨three.ge,h,by omega⟩
  exact ⟨fun η j lo hi nonneg => lowSurfaceMixedThreshold d η j lo hi nonneg (Or.inl low),
    fun i α lo hi => middleSurfaceMixedThreshold d middle i α lo hi⟩

/-- The cubic double orbit gives the (3,8,4) surface row in the low
and middle windows, using the mixed degrees of the actual branch. -/
theorem cubicSpanWindowDualTrackThresholds (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (rows : ∀ I : Fin 3 ↪ Fin 5,∃ P, birationalSection D I P 2 1) :
    (∀ η j : ℝ,1 ≤ η → η ≤ 1.2501 → 0 ≤ j →
      ∃ t : ℝ, (t=1/6 ∨ t=1/4) ∧ shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
        (leftWindowGridWeight (5-2*η)+j) t+0.000001 ≤ lowWindowLayerExponents η j 1) ∧
    (∀ (i : Fin 9) (α : ℝ), (middleWindowRows i).lo ≤ α → α ≤ (middleWindowRows i).hi →
      ∃ t : ℝ,(t=(middleWindowRows i).tSurface ∨ t=1/4 ∨ t=1/3) ∧ ∀ j : ℝ,0 ≤ j →
        shortLatticeThreshold 2 d (leftWindowGridWeight α+j) (leftWindowGridWeight (5-2*α)+j) t+
          0.000001 ≤ middleSurfaceExponent (middleWindowRows i).tSurface α+j) := by
  obtain ⟨h,j⟩ := cubicSpanWindowDualTrack D full mixed three (fun I => by
    obtain ⟨P,hP,eq⟩ := rows I
    exact ⟨P,hP,IntermediateField.finrank_eq_one_iff_eq_top.mpr eq⟩)
  have low : 29/6 ≤ mixedVolume 2 d 1 (1/6) ∧ 35 ≤ 10*d 0+d 1 := by
    constructor
    · norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,three]
      have hr : (8:ℝ) ≤ d 1 := by exact_mod_cast h
      have jr : (4:ℝ) ≤ d 2 := by exact_mod_cast j
      linarith only [hr,jr]
    · omega
  have middle : middleSurfaceAlternatives (d 0) (d 1) (d 2) :=
    Or.inr (Or.inl ⟨three.ge,h,j⟩)
  exact ⟨fun η j lo hi nonneg => lowSurfaceMixedThreshold d η j lo hi nonneg (Or.inl low),
    fun i α lo hi => middleSurfaceMixedThreshold d middle i α lo hi⟩

/-- The two cubic cases with a projection of degree at least three or
with all projection degrees one, after the three direct rows have
been excluded. The degrees refer to the actual paired projections. -/
theorem middleCubicSurfaceLargeOrUnit (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ),0<s → s ≤ 3 →
      ∀ P,¬birationalSection D I P 1 s)
    (cases :
      (∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (P : BiPoly 3),
        sectionEquation D I P l s ∧ 3 ≤ Module.finrank (pairedField D I) K*s) ∨
      (∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
        sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1)) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) := by
  classical
  have leftPos (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (hP : sectionEquation D I P l s) :
      0<l := by
    have mem : P ∈ imageIdeal D I :=
      hP.2.2 ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    exact (pairedEquationPositive D I full P hP.1 (fun h => hP.2.1 (h ▸ Ideal.zero_mem _)) mem).1
  rcases cases with ⟨I,l,s,P,hP,large⟩ | unit
  · let k := Module.finrank (pairedField D I) K
    have bound := surfaceProjectionIntersectionBounds D I full mixed hP
    change k*s ≤ d 0 ∧ 2*(k*l) ≤ d 2 ∧ (k*s=d 0 ∨ 2*(k*l)=d 2 → 2*(k*s)+k*l ≤ d 1) at bound
    have eq : k*s=d 0 := by
      change 3 ≤ k*s at large
      omega
    have kp : 0<k := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero,zero_mul] at eq
      omega
    have u : 2 ≤ k*l := by
      by_contra! small
      have lp := leftPos I hP
      have one := Nat.mul_pos kp lp
      obtain ⟨rank,rfl⟩ := (mul_eq_one_iff_of_one_le kp lp).mp (show k*l=1 by omega)
      have se : s=3 := by simpa only [rank,one_mul,three] using eq
      exact noDirect I s (by omega) (by omega) P
        ⟨hP,IntermediateField.finrank_eq_one_iff_eq_top.mp rank⟩
    have h := bound.2.2 (Or.inl eq)
    exact Or.inr (Or.inl ⟨three.ge,by omega,by omega⟩)
  · choose l s P hP q using fun I => unit I
    have ones (I : Fin 3 ↪ Fin 5) : Module.finrank (pairedField D I) K=1 ∧ s I=1 := by
      have nz : Module.finrank (pairedField D I) K*s I ≠ 0 := by rw [q I]; decide
      exact (mul_eq_one_iff_of_one_le (Nat.pos_of_ne_zero (left_ne_zero_of_mul nz))
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul nz))).mp (q I)
    have rel (I) : sectionEquation D I (P I) (l I) 1 := (ones I).2 ▸ hP I
    by_cases large : ∃ I,3 ≤ l I
    · obtain ⟨I,hi⟩ := large
      obtain ⟨h,j⟩ := cubicSpanWindowHigherRow D full mixed three unit I (rel I) (ones I).1 hi
      exact Or.inl ⟨three.ge,h,by omega⟩
    · have exactLeft (I) : l I=2 := by
        by_contra apart
        have pos := leftPos I (rel I)
        have le : l I<3 := by
          by_contra! h
          exact large ⟨I,h⟩
        have one : l I=1 := by omega
        exact noDirect I 1 (by decide) (by decide) (P I)
          ⟨one ▸ rel I,IntermediateField.finrank_eq_one_iff_eq_top.mp (ones I).1⟩
      obtain ⟨h,j⟩ := cubicSpanWindowDualTrack D full mixed three
        (fun I => ⟨P I,exactLeft I ▸ rel I,(ones I).1⟩)
      exact Or.inr (Or.inl ⟨three.ge,h,j⟩)

/-- In the common-line case, a line in two coordinate hyperplanes
gives `J² ≥ 5` if its three other coordinate restrictions
are nonzero and every retained row has `k_I*l_I = 2`. -/
theorem cubicCommonLineRightDegree (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K * l = 2)
    (i j : Fin 5) (ne : i ≠ j) (u v : Fin 5 → ℂ)
    (ui : u i = 0) (uj : u j = 0) (vi : v i = 0) (vj : v j = 0)
    (line : ∀ t : ℂ, fibreCentreOnProjectedSurface D.a (fun k => u k + t*v k))
    (live : ∀ k, k ≠ i → k ≠ j → u k ≠ 0 ∨ v k ≠ 0) :
    5 ≤ d 2 := by
  classical
  let S := ((Finset.univ : Finset (Fin 5)).erase i).erase j
  let p (k : Fin 5) := Polynomial.C (u k) + Polynomial.C (v k)*Polynomial.X
  let bad := S.biUnion (fun k => (p k).roots.toFinset)
  obtain ⟨t,ht⟩ := bad.exists_notMem
  refine surfaceRightDegreeOfLeftPair D full mixed rows _ (line t) ne
    (by simp [ui,vi]) (by simp [uj,vj]) (fun k ki kj van => ht ?_)
  have nz : p k ≠ 0 := by
    intro zero
    have h (q : ℕ) := congrArg (fun f : Polynomial ℂ => f.coeff q) zero
    have left : u k = 0 := by simpa [p,Polynomial.coeff_C_mul_X] using h 0
    have right : v k = 0 := by simpa [p,Polynomial.coeff_C_mul_X] using h 1
    exact (live k ki kj).elim (fun e => e left) (fun e => e right)
  have root : t ∈ (p k).roots := (Polynomial.mem_roots nz).mpr (by
    change (p k).eval t = 0
    simpa only [p,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,mul_comm (v k) t]
      using van)
  exact Finset.mem_biUnion.mpr
    ⟨k,Finset.mem_erase.mpr ⟨kj,Finset.mem_erase.mpr ⟨ki,Finset.mem_univ _⟩⟩,Multiset.mem_toFinset.mpr root⟩

end
end SquareFreeQuintic
