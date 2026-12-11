/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicRetainedHilbert
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentDegrees
import Mathlib.Tactic

/-! The two vertex contributions to for a cubic left image with (q_I=1). -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset
open scoped Topology
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem quadraticComparison (a b c d e f : ℝ)
    (order : ∀ n : ℕ,0<n → a*n^2+b*n+c≤d*n^2+e*n+f) :
    a≤d ∧ (a=d → b≤e) := by
  constructor
  · apply le_of_tendsto_of_tendsto (quadraticLimit a b c) (quadraticLimit d e f)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
    exact div_le_div_of_nonneg_right (order n pos) (sq_nonneg _)
  · intro equal
    apply le_of_tendsto_of_tendsto (quadraticLimit b c 0) (quadraticLimit e f 0)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
    have h := order n pos
    rw [equal] at h
    have lin : b*(n:ℝ)+c≤e*(n:ℝ)+f := by linarith only [h]
    have weighted := mul_le_mul_of_nonneg_right lin (Nat.cast_nonneg n : 0≤(n:ℝ))
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [weighted]

private theorem volumeTwo (d : ℕ → ℕ) (A B : ℝ) :
    mixedVolume 2 d A B=d 0*A^2+2*d 1*A*B+d 2*B^2 := by
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose]

private theorem pairedTwo (l : ℕ) (A B : ℝ) :
    pairedVolume 2 l 1 A B=A^2+2*(2+(l:ℝ))*A*B+2*l*B^2 := by
  norm_num [pairedVolume]
  ring

private theorem twoOmittedVertices (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1)
    (I : Fin 3 ↪ Fin 5) (m n : ℕ) :
    biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b m n+2*(m*(n+1))≤biHilbert D.a D.b m n := by
  classical
  let S := univ.image I
  let U := {v : Fin 5 // v∉S}
  let pick : U ↪ Fin 5 := ⟨Subtype.val,Subtype.val_injective⟩
  have sizeS : S.card=3 := by
    rw [show S=univ.image I from rfl,Finset.card_image_of_injective _ I.injective,Finset.card_univ,Fintype.card_fin]
  have size : Fintype.card U=2 := by
    change Fintype.card {v : Fin 5 // ¬v∈S}=2
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_of_subtype S (fun _ => Iff.rfl),sizeS]
  let charts (u : U) : CubicExceptionalArc D (pick u) :=
    Classical.choice (cubicSpanWindowExceptionalArc D full mixed three unit (pick u))
  have h := cubicExceptionalHilbertAugmentation D S (I 0) (Finset.mem_image_of_mem _ (mem_univ _))
    pick (fun u => u.property) charts m n
  simpa only [size] using h

/-- With all `q_I=1`, retain only the selected left system and keep the
full right system. Its mixed degree is at least `l+2`. Restoring the
omitted left coordinates increases the mixed degree by at least two. -/
theorem cubicSpanWindowMixedContribution (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (eqn : sectionEquation D I P l 1)
    (one : Module.finrank (pairedField D I) K=1) :
    ∃ e : ℕ → ℕ, e 0=1 ∧ e 2=d 2 ∧ l+2≤e 1 ∧ e 1+2≤d 1 ∧
      ∀ A B : ℕ,0<A → 0<B →
        Tendsto (fun m : ℕ => 2*(biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b (A*m) (B*m):ℝ)/(m:ℝ)^2)
          atTop (𝓝 (mixedVolume 2 e A B)) := by
  let H (m n : ℕ) := biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b m n
  have gen := (cubicSpanTripleField D full I eqn (by simpa only [mul_one] using one)).1
  obtain ⟨e,retainedRay⟩ := cubicRetainedMixedRays D I gen full.1
  obtain ⟨c,cn,compare⟩ := cubicRetainedHilbertCompare D I full gen
  have fullRay (A B : ℕ) (ha : 0<A) (hb : 0<B) :
      Tendsto (fun k : ℕ => 2*(biHilbert D.a D.b (A*k) (B*k):ℝ)/(k:ℝ)^2) atTop
        (𝓝 (mixedVolume 2 d A B)) := by
    simpa only [MixedDegrees,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat] using mixed A B ha hb
  have left (A B : ℕ) (ha : 0<A) (hb : 0<B) :
      mixedVolume 2 e A B≤((A:ℝ)+c*B)^2 := by
    have lim : Tendsto (fun k : ℕ => 2*(((A+c*B)*k+2).choose 2:ℝ)/(k:ℝ)^2)
        atTop (𝓝 (((A:ℝ)+c*B)^2)) := by
      have h := (chooseLimit 2 (A+c*B)).const_mul (2:ℝ)
      convert h using 1
      · funext k
        rw [Nat.mul_comm k, mul_div_assoc]
      · norm_num
        ring
    apply le_of_tendsto_of_tendsto (retainedRay A B ha hb) lim
    filter_upwards with k
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [Nat.add_mul,Nat.mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (compare (A*k) (B*k)).1) (by norm_num)
  have right (A B : ℕ) (ha : 0<A) (hb : 0<B) :
      mixedVolume 2 d A B ≤ mixedVolume 2 e (c*A) B := by
    rw [←Nat.cast_mul]
    apply le_of_tendsto_of_tendsto (fullRay A B ha hb) (retainedRay (c*A) B (Nat.mul_pos cn ha) hb)
    filter_upwards with k
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [Nat.mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (compare (A*k) (B*k)).2.1) (by norm_num)
  have pair (A B : ℕ) (ha : 0<A) (hb : 0<B) :
      pairedVolume 2 l 1 A B ≤ mixedVolume 2 e A B := by
    have lim := pairedDifferenceLimit 2 l 1 A B (Or.inl rfl) ha hb
    simp_rw [←pairedHilbertFunction D 2 l 1 (Or.inl rfl) I P eqn] at lim
    apply le_of_tendsto_of_tendsto lim (retainedRay A B ha hb)
    filter_upwards with k
    rw [Nat.mul_comm k A,Nat.mul_comm k B,show (2:ℕ).factorial=2 by decide]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (compare (A*k) (B*k)).2.2) (by norm_num)
  have extra (A B : ℕ) (ha : 0<A) (hb : 0<B) :
      mixedVolume 2 e A B+4*A*B ≤ mixedVolume 2 d A B := by
    have lim : Tendsto (fun k : ℕ => (4*(A*k*(B*k+1):ℕ):ℝ)/(k:ℝ)^2) atTop (𝓝 (4*A*B)) := by
      apply (quadraticLimit (4*A*B) (4*A) 0).congr
      intro k
      push_cast
      ring
    apply le_of_tendsto_of_tendsto ((retainedRay A B ha hb).add lim) (fullRay A B ha hb)
    filter_upwards with k
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h : (H (A*k) (B*k):ℝ)+2*((A*k)*(B*k+1):ℕ)≤biHilbert D.a D.b (A*k) (B*k) := by
      exact_mod_cast twoOmittedVertices D full mixed three unit I (A*k) (B*k)
    dsimp only [H] at h
    push_cast at h ⊢
    linarith only [h]
  have e0 : (e 0:ℝ)≤1 := (quadraticComparison (e 0) (2*e 1) (e 2) 1 (2*c) ((c:ℝ)^2)
    (fun A pos => by
      have h := left A 1 pos one_pos
      rw [volumeTwo] at h
      norm_num at h
      nlinarith only [h])).1
  have e2 : (d 2:ℝ)≤e 2 := (quadraticComparison (d 2) (2*d 1) (d 0) (e 2) (2*e 1*c) (e 0*(c:ℝ)^2)
    (fun B pos => by
      have h := right 1 B one_pos pos
      rw [volumeTwo,volumeTwo] at h
      norm_num at h
      nlinarith only [h])).1
  have comparePair := quadraticComparison 1 (2*(2+(l:ℝ))) (2*l) (e 0) (2*e 1) (e 2)
    (fun A pos => by
      have h := pair A 1 pos one_pos
      rw [pairedTwo,volumeTwo] at h
      norm_num at h
      nlinarith only [h])
  have compareExtra := quadraticComparison (e 2) (2*e 1+4) (e 0) (d 2) (2*d 1) (d 0)
    (fun B pos => by
      have h := extra 1 B one_pos pos
      rw [volumeTwo,volumeTwo] at h
      norm_num at h
      nlinarith only [h])
  have sameLeft := le_antisymm comparePair.1 e0
  have sameRight := le_antisymm compareExtra.1 e2
  have h1 := comparePair.2 sameLeft
  have h2 := compareExtra.2 sameRight
  refine ⟨e,?_,?_,?_,?_,retainedRay⟩
  · exact_mod_cast sameLeft.symm
  · exact_mod_cast sameRight
  · exact_mod_cast (show (l:ℝ)+2≤e 1 by linarith only [h1])
  · exact_mod_cast (show (e 1:ℝ)+2≤d 1 by linarith only [h2])

/-- The two coordinate vertices give the mixed bound `HJ ≥ l+4`. -/
theorem cubicSpanWindowMixedBound (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (eqn : sectionEquation D I P l 1)
    (one : Module.finrank (pairedField D I) K=1) : l+4≤d 1 := by
  obtain ⟨_,_,_,lower,extra,_⟩ := cubicSpanWindowMixedContribution D full mixed three unit I eqn one
  omega

/-- a row with `q_I=1` and `l ≥ 3` gives the actual
mixed degree lower bound `(H², HJ, J²) ≥ (3, 7, 6)`. -/
theorem cubicSpanWindowHigherRow (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (eqn : sectionEquation D I P l 1)
    (one : Module.finrank (pairedField D I) K=1) (large : 3≤l) :
    7≤d 1 ∧ 6≤d 2 := by
  have h := cubicSpanWindowMixedBound D full mixed three unit I eqn one
  have j := (surfaceProjectionIntersectionBounds D I full mixed eqn).2.1
  rw [one,one_mul] at j
  omega

end
end SquareFreeQuintic
