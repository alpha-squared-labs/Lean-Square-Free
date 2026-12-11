/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private theorem leadingIntersection {e h d q v u : ℕ}
    (ray : ∀ n : ℕ, 0<n → q*n^2+2*v*n+u ≤ e*n^2+2*h*n+d) :
    q ≤ e ∧ (q=e → v ≤ h) := by
  let n := 2*h+d+1
  have positive : 0<n := by dsimp [n]; omega
  have rest : 2*h*n+d < n^2 := by
    have le := Nat.mul_le_mul_left d positive
    dsimp only [n] at *; nlinarith
  have line := ray n positive
  constructor
  · by_contra! small
    have := Nat.mul_le_mul_right (n^2) (show e+1≤q by omega)
    nlinarith only [this,line,rest,Nat.zero_le (2*v*n),Nat.zero_le u]
  · rintro rfl
    by_contra! small
    have := Nat.mul_le_mul_right n (show h+1 ≤ v by omega)
    nlinarith only [this,line,show d < n by dsimp [n]; omega,Nat.zero_le u,Nat.zero_le n]

/-- Positive Hilbert rays compare the projected endpoints with the complete
blocks after multiplying by the actual field degree. At an equal endpoint
they also compare the mixed coefficient. The unconditional mixed lower
bound is `surfaceProjectionMixedLower`. -/
theorem surfaceProjectionIntersectionBounds {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F)
    (I : Fin 3 ↪ Fin 5) (full : fullProjections Z 2) {d : ℕ → ℕ} (mixed : MixedDegrees Z 2 d)
    {l s : ℕ} {P : BiPoly 3} (sectionEq : sectionEquation Z I P l s) :
    let k := Module.finrank (pairedField Z I) F
    k*s ≤ d 0 ∧ 2*(k*l) ≤ d 2 ∧
      (k*s = d 0 ∨ 2*(k*l) = d 2 → 2*(k*s)+k*l ≤ d 1) := by
  intro k
  have ray (a b : ℕ) (ha : 0<a) (hb : 0<b) :
      k*s*a^2+2*(2*(k*s)+k*l)*a*b+2*(k*l)*b^2 ≤ d 0*a^2+2*d 1*a*b+d 2*b^2 := by
    have le := pairedProjectionVolumeLe Z (Or.inl rfl) I full.1 full.2.1 mixed k le_rfl sectionEq a b ha hb
    norm_num [mixedVolume,pairedVolume,Finset.sum_range_succ,Nat.choose] at le
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast; linarith
  have left := leadingIntersection (q := k*s) (v := 2*(k*s)+k*l) (u := 2*(k*l))
    (e := d 0) (h := d 1) (d := d 2) (fun n hn => by simpa using ray n 1 hn one_pos)
  have right := leadingIntersection (q := 2*(k*l)) (v := 2*(k*s)+k*l) (u := k*s)
    (e := d 2) (h := d 1) (d := d 0) (fun n hn => by
      have := ray 1 n one_pos hn; simp only [one_pow,mul_one] at this; omega)
  exact ⟨left.1,right.1,fun eq => eq.elim left.2 right.2⟩

end
end SquareFreeQuintic
