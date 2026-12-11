/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryProductPieces
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeHilbert

/-! Degrees of the products of coordinate linear spaces. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial Finset Submodule
open scoped Topology Pointwise
noncomputable section

/-- The Hilbert function on a product of two coordinate projective spaces
in the original two five-coordinate blocks. -/
def fibreBoundaryCoordinatePair {p q : ℕ} (ι : Fin (p+1) ↪ Fin 5) (κ : Fin (q+1) ↪ Fin 5)
    (a b : ℕ) : ℕ := biHilbert (C ∘ fibreBoundaryCoordinateBlock ℂ ι)
      (fibreBoundaryCoordinateBlock (MvPolynomial (Fin (p+1)) ℂ) κ) a b

/-- The two free supports give independent monomial bases in every bidegree. -/
theorem fibreBoundaryCoordinatePairHilbert {p q : ℕ} (ι : Fin (p+1) ↪ Fin 5) (κ : Fin (q+1) ↪ Fin 5)
    (a b : ℕ) : fibreBoundaryCoordinatePair ι κ a b = (a+p).choose p * (b+q).choose q := by
  let ones : Fin 5 → ℂ := fun _ => 1
  have trivial : biHilbert ones ones 0 0 = 1 := by
    unfold biHilbert
    rw [biMonomialSpanPowers,pow_zero,mul_one,Submodule.one_eq_span]
    exact finrank_span_singleton one_ne_zero
  have switch : biHilbert (fibreBoundaryCoordinateBlock ℂ ι) (fun _ => 1) a 0 =
      biHilbert (C ∘ ones) (fibreBoundaryCoordinateBlock ℂ ι) 0 a := by
    unfold biHilbert
    rw [biMonomialSpanPowers,biMonomialSpanPowers,pow_zero,mul_one,pow_zero,one_mul]
  rw [fibreBoundaryCoordinatePair,fibreBoundaryCoordinateProductHilbert,switch,
    fibreBoundaryCoordinateProductHilbert,trivial,one_mul]

private theorem chooseLimit (r A : ℕ) :
    Tendsto (fun n : ℕ => ((n*A+r).choose r : ℝ)/(n:ℝ)^r) atTop (𝓝 ((A:ℝ)^r/r.factorial)) := by
  let f (t : ℝ) := ∏ i ∈ range r, ((A:ℝ)+((i:ℝ)+1)*t)
  have continuous : Continuous f := by unfold f; fun_prop
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim := (continuous.continuousAt.tendsto.comp inv).div_const (r.factorial:ℝ)
  rw [show f 0 = (A:ℝ)^r by simp [f]] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
  have eqn := oneBoxScale r n A 0 (by omega) (Nat.zero_le _)
  simp only [Nat.sub_zero,Nat.cast_zero,sub_zero] at eqn
  change f (n:ℝ)⁻¹ / _ = _
  field_simp
  simpa only [f,one_div,mul_comm] using eqn

/-- On a three-dimensional product of coordinate spaces the degree on
the ray (A,B) is the corresponding term in the binomial cube. -/
theorem fibreBoundaryCoordinatePairDegree {p q : ℕ} (ι : Fin (p+1) ↪ Fin 5) (κ : Fin (q+1) ↪ Fin 5)
    (dim : p+q=3) (A B : ℕ) :
    Tendsto (fun n : ℕ => 6*fibreBoundaryCoordinatePair ι κ (n*A) (n*B)/(n:ℝ)^3) atTop
      (𝓝 ((6:ℝ)*A^p*B^q/(p.factorial*q.factorial))) := by
  have limits := ((chooseLimit p A).mul (chooseLimit q B)).const_mul 6
  convert limits using 1
  · ext n
    rw [fibreBoundaryCoordinatePairHilbert,Nat.cast_mul,←dim,pow_add]
    ring
  · congr 1
    ring

/-- The four boundary degrees on a ray in the original block order, for
a vertex or line in the first or second block, respectively. -/
theorem fibreBoundaryComponentDegrees (v : Fin 1 ↪ Fin 5) (c : Fin 4 ↪ Fin 5)
    (l : Fin 2 ↪ Fin 5) (s : Fin 3 ↪ Fin 5) (A B : ℕ) :
    let degree {p q : ℕ} (ι : Fin (p+1) ↪ Fin 5) (κ : Fin (q+1) ↪ Fin 5) (z : ℝ) :=
      Tendsto (fun n : ℕ => 6*fibreBoundaryCoordinatePair ι κ (n*A) (n*B)/(n:ℝ)^3) atTop (𝓝 z)
    degree v c ((B:ℝ)^3) ∧ degree l s (3*(A:ℝ)*B^2) ∧
      degree c v ((A:ℝ)^3) ∧ degree s l (3*(A:ℝ)^2*B) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · convert fibreBoundaryCoordinatePairDegree v c rfl A B using 3
    norm_num [Nat.factorial]
  · convert fibreBoundaryCoordinatePairDegree l s rfl A B using 3
    norm_num [Nat.factorial]
    ring
  · convert fibreBoundaryCoordinatePairDegree c v rfl A B using 3
    norm_num [Nat.factorial]
  · convert fibreBoundaryCoordinatePairDegree s l rfl A B using 3
    norm_num [Nat.factorial]
    ring

end
end SquareFreeQuintic
