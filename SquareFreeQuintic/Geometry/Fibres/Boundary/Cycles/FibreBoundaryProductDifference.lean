/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeHilbert
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeHilbert

/-! Third bidegree difference of the product of a surface and projective four-space. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial Finset
open scoped Topology
noncomputable section

/-- Shifted bidegree pieces of the projected surface times the free four-dimensional projective block. -/
def fibreBoundaryProductPiece (H : ℕ → ℝ) (a b x y : ℕ) : ℝ :=
  if x≤a ∧ y≤b then H (a-x)*((b-y+4).choose 4 : ℝ) else 0

private def scaledProduct (a c b A B : ℝ) (x y : ℕ) : ℝ[X] :=
  let z := C A - C (x:ℝ)*X
  (C a*z*z+C c*X*z+C b*X*X) * ∏ j ∈ range 4, (C B + C ((j:ℝ)+1-y)*X)

private theorem productScale (H : ℕ → ℝ) (a c b : ℝ)
    (poly : ∀ᶠ m : ℕ in atTop, H m=a*m^2+c*m+b) (A B : ℕ) (ha : 0<A) (hb : 0<B) (x y : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^6*(scaledProduct a c b A B x y).eval (n:ℝ)⁻¹ =
      24*fibreBoundaryProductPiece H (n*A) (n*B) x y := by
  obtain ⟨n₀,later⟩ := eventually_atTop.mp poly
  filter_upwards [eventually_ge_atTop (n₀+x+y+1)] with n hn
  have boundA := Nat.le_mul_of_pos_right n ha
  have boundB := Nat.le_mul_of_pos_right n hb
  have hx : x≤n*A := by omega
  have hy : y≤n*B := by omega
  have nz : n≠0 := by omega
  have nz' : (n:ℝ)≠0 := by exact_mod_cast nz
  have eqn := oneBoxScale 4 n B y nz hy
  norm_num [Nat.factorial] at eqn
  simp only [scaledProduct,eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_prod,
    fibreBoundaryProductPiece,hx,hy,and_self,ite_true,later (n*A-x) (by omega)]
  push_cast [Nat.cast_sub hx]
  let L := ∏ j ∈ range 4, ((B:ℝ)+((j:ℝ)+1-y)*(n:ℝ)⁻¹)
  change (n:ℝ)^4 * L = _ at eqn
  change _ * (_ * L) = _
  rw [show (n:ℝ)^6=(n:ℝ)^2*n^4 by ring]
  calc
    _ = (a*((n:ℝ)*A-x)^2+c*(n*A-x)+b)*((n:ℝ)^4*L) := by field_simp
    _ = _ := by rw [eqn]; ring

private theorem tripleScale (H : ℕ → ℝ) (a c b : ℝ) (poly : ∀ᶠ m : ℕ in atTop, H m=a*m^2+c*m+b)
    (A B : ℕ) (ha : 0<A) (hb : 0<B) (cuts : List (ℕ × ℕ)) (x y : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^6 * (coneCutDifference (scaledProduct a c b A B) cuts x y).eval (n:ℝ)⁻¹ =
      24*coneCutDifference (fibreBoundaryProductPiece H (n*A) (n*B)) cuts x y := by
  induction cuts generalizing x y with
  | nil => exact productScale H a c b poly A B ha hb x y
  | cons uv cuts ih =>
    obtain ⟨u,v⟩ := uv
    filter_upwards [ih x y,ih (x+u) (y+v)] with n left right
    simp only [coneCutDifference,eval_sub,mul_sub,left,right]

set_option maxHeartbeats 4000000 in
private theorem thirdCoefficient (a c b A B : ℝ) (d h : ℕ) :
    let P := coneCutDifference (scaledProduct a c b A B) [(d,h),(d,h),(d,h)] 0 0
    (∀ i<3, P.coeff i = 0) ∧
      P.coeff 3 = 8*a*(3*(d:ℝ)^2*h*B^3+9*d*h^2*A*B^2+3*h^3*A^2*B) := by
  intro P
  constructor
  · intro i hi
    interval_cases i <;>
      simp [P,coneCutDifference,scaledProduct,prod_range_succ,prodCoeff1,prodCoeff2,
        Polynomial.coeff_one,Polynomial.coeff_C,Polynomial.coeff_X] <;> ring
  · simp [P,coneCutDifference,scaledProduct,prod_range_succ,prodCoeff1,prodCoeff2,prodCoeff3,
      Polynomial.coeff_one,Polynomial.coeff_C,Polynomial.coeff_X]
    ring

/-- The leading normalized third difference along any positive ray. This
is the product Hilbert function with all three (d,h) shifts; e denotes
twice the quadratic leading coefficient of the base surface. -/
theorem fibreBoundaryProductDifferenceLimit (H : ℕ → ℝ) (e c b : ℝ)
    (poly : ∀ᶠ n : ℕ in atTop,H n=e/2*n^2+c*n+b)
    (A B d h : ℕ) (ha : 0<A) (hb : 0<B) :
    Tendsto (fun n : ℕ => 6*coneCutDifference (fibreBoundaryProductPiece H (n*A) (n*B))
      [(d,h),(d,h),(d,h)] 0 0/(n:ℝ)^3) atTop
      (𝓝 (e*(3*(d:ℝ)^2*h*B^3+9*d*h^2*A*B^2+3*h^3*A^2*B))) := by
  let P := coneCutDifference (scaledProduct (e/2) c b A B) [(d,h),(d,h),(d,h)] 0 0
  have ⟨vanish,leading⟩ := thirdCoefficient (e/2) c b A B d h
  have lim := (normalizedConeLimit P 3 vanish).div_const 4
  have result : P.coeff 3/4=e*(3*(d:ℝ)^2*h*B^3+9*d*h^2*A*B^2+3*h^3*A^2*B) := by
    rw [leading]; ring
  rw [result] at lim
  apply lim.congr'
  filter_upwards [tripleScale H (e/2) c b poly A B ha hb [(d,h),(d,h),(d,h)] 0 0,
    eventually_gt_atTop (0:ℕ)] with n eqn hn
  change (n:ℝ)^6 * P.eval (n:ℝ)⁻¹ = _ at eqn
  field_simp
  simp only [one_div]
  linear_combination eqn

end
end SquareFreeQuintic
