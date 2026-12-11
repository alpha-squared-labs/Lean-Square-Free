/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.LeftSurfaceWindowCut
public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverLocalPencil
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
noncomputable section

/-- Restrict the primitive quadratic pencil to a coordinate line. The
other four lines meet it at distinct finite points in this chart.
Their fourth powers divide the restricted leading coefficient. -/
theorem planeCoverRestrictedLeadingDegree {R : Type*} [CommRing R] [Algebra ℂ R]
    (res : R →ₐ[ℂ] ℂ[X]) (a : Fin 5 → R) (θ : Fin 5 → ℂ) (roots : Function.Injective θ)
    (A B D : R) (p : Fin 4 → ℂ) (distinct : Function.Injective p)
    (line : res (a 0) = 0) (points : ∀ j, X-C (p j) ∣ res (a j.succ))
    (nz : res A ≠ 0)
    (traceDiv : a 0^2 ∣ B+2*algebraMap ℂ R (θ 0)*A)
    (normDiv : ∀ i, a i^4 ∣ A*algebraMap ℂ R (θ i)^2+B*algebraMap ℂ R (θ i)+D) :
    16 ≤ (res A).natDegree := by
  have scalar (x : ℂ) : res (algebraMap ℂ R x) = C x := res.commutes x
  obtain ⟨u,tr⟩ := traceDiv
  obtain ⟨v,norm⟩ := normDiv 0
  have trace₀ := congrArg res tr
  have norm₀ := congrArg res norm
  simp only [map_add,map_mul,map_ofNat,map_pow,scalar,line,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at trace₀ norm₀
  have factors (j : Fin 4) : (X-C (p j))^4 ∣ res A := by
    have image := _root_.map_dvd res.toRingHom (normDiv j.succ)
    simp only [map_pow] at image
    have h := (pow_dvd_pow_of_dvd (points j) 4).trans image
    change (X-C (p j))^4 ∣ res (A*algebraMap ℂ R (θ j.succ)^2+B*algebraMap ℂ R (θ j.succ)+D) at h
    simp only [map_add,map_mul,map_pow,scalar] at h
    have evalEq : res A*C (θ j.succ)^2 + res B*C (θ j.succ) + res D =
        C (θ j.succ-θ 0)^2 * res A := by
      rw [map_sub]
      linear_combination norm₀ + (C (θ j.succ)-C (θ 0))*trace₀
    rw [evalEq] at h
    have diff : θ j.succ ≠ θ 0 := roots.ne j.succ_ne_zero
    exact ((isUnit_C.mpr (sub_ne_zero.mpr diff).isUnit).pow 2).dvd_mul_left.mp h
  have dvd := Fintype.prod_dvd_of_coprime (s := fun j : Fin 4 => (X-C (p j))^4)
    (fun _ _ ne => (pairwise_coprime_X_sub_C distinct ne).pow) factors
  have bound := natDegree_le_of_dvd dvd nz
  simpa [natDegree_prod _ _ (fun j _ => pow_ne_zero 4 (X_sub_C_ne_zero (p j))),natDegree_pow] using bound

/-- The degree bound λ+8 on the primitive leading coefficient excludes
c=0 for every λ≤7 once the local trace and norm divisibilities are known. -/
theorem planeCoverExcludesSmallDegree {R : Type*} [CommRing R] [Algebra ℂ R]
    (res : R →ₐ[ℂ] ℂ[X]) (a : Fin 5 → R) (θ : Fin 5 → ℂ) (roots : Function.Injective θ)
    (A B D : R) (p : Fin 4 → ℂ) (distinct : Function.Injective p) (l : ℕ) (small : l≤7)
    (line : res (a 0) = 0) (points : ∀ j, X-C (p j) ∣ res (a j.succ)) (nz : res A ≠ 0)
    (degree : (res A).natDegree ≤ l+8) (traceDiv : a 0^2 ∣ B+2*algebraMap ℂ R (θ 0)*A)
    (normDiv : ∀ i, a i^4 ∣ A*algebraMap ℂ R (θ i)^2+B*algebraMap ℂ R (θ i)+D) : False := by
  have := planeCoverRestrictedLeadingDegree res a θ roots A B D p distinct line points nz traceDiv normDiv
  omega

/-- The λ≤7 contradiction, starting with integral normalized root values
in the five local coordinate rings of the double cover. The leading
coefficient is proved nonzero on the line from primitivity. -/
theorem planeCoverSmallDegreeFromLocalRings {R K : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Field K] [Algebra R K] (res : R →ₐ[ℂ] ℂ[X]) (a : Fin 5 → R) (θ : Fin 5 → ℂ)
    (roots : Function.Injective θ) (A B D : R) (ap : A≠0) (n : K)
    (root : algebraMap R K A*n^2+algebraMap R K B*n+algebraMap R K D=0)
    (M : Fin 5 → Submonoid R) (S : Fin 5 → Subalgebra R K)
    [∀ i, IsLocalization (M i) (S i)] [∀ i, IsIntegrallyClosed (S i)]
    (prime : ∀ i, Prime (a i)) (avoid : ∀ i t, t ∈ M i → ¬a i ∣ t)
    (primitive : ∀ i, ¬(a i ∣ A ∧ a i ∣ B ∧ a i ∣ D)) (outside : ∀ i, n ∉ S i)
    (y : Fin 5 → K) (integral : ∀ i, IsIntegral (S i) (y i))
    (shift : ∀ i, n = algebraMap R K (algebraMap ℂ R (θ i))+algebraMap R K (a i)^2*y i)
    (p : Fin 4 → ℂ) (distinct : Function.Injective p) (line : res (a 0)=0)
    (points : ∀ j, X-C (p j) ∣ res (a j.succ)) (vanishes : res A=0 → a 0 ∣ A)
    (l : ℕ) (small : l≤7) (degree : (res A).natDegree ≤ l+8) : False := by
  have localRows (i) := planeCoverLineDivisibilities (S := S i) (M i) A B D (algebraMap ℂ R (θ i))
    (a i) ap (prime i) (avoid i) (primitive i) n (y i)
    (fun ⟨z,eqn⟩ => outside i (eqn ▸ z.property)) (integral i) (shift i) root
  exact planeCoverExcludesSmallDegree res a θ roots A B D p distinct l small line points
    (fun h => (localRows 0).1 (vanishes h)) degree (localRows 0).2.1 (fun i => (localRows i).2.2)

/-- The three full-volume comparisons and the degree-62 alternative.
The local contact and full-volume determinant are separate geometric
inputs. B(1,1/2) and its filtration use the complete blocks. -/
theorem planeCoverSurfaceBudgets (l h d : ℕ) (right : 2*l≤d)
    (mixed : l+4≤h) (small : l≤7 → l+6≤h) :
    let V := mixedVolume 2 (middleModelDegree 2 h d)
    let w : ℝ := 0.15605
    let cost := fun z D => jointThreshold 2 (V 1 (1/2)) (1/2) (1-z*w) (filtrationMean V (1/2)) w (D*w)
    (l=2 → 11≤V 1 (1/2) ∧ cost 6 7 < 0.0837) ∧
    (l=3 → 25/2≤V 1 (1/2) ∧ cost 6 9 < 0.0837) ∧
    (l=4 → 14≤V 1 (1/2) ∧ cost 5 10 < 0.0837) ∧ (5≤l → 62≤4*2+4*h+d) := by
  intro V w cost
  have volume : V 1 (1/2) = 2+h+(d:ℝ)/4 := by dsimp only [V]; rw [middleModelVolume]; push_cast; ring
  have positive : 0<V 1 (1/2) := by rw [volume]; positivity
  have mean : filtrationMean V (1/2) = 1/6 := by
    dsimp only [V]; rw [middleModelFiltrationMean _ _ _ _ le_rfl (by push_cast; positivity)]; ring
  have row (z D v q : ℝ) (zp : 0≤z) (dp : 0<D) (vp : 0≤v) (qp : 0≤q)
      (vol : v^2 ≤ V 1 (1/2)) (save : q^2*D≤z)
      (margin : 1.5*(1/2-(1-z*w)/6) < (0.0837+w*q)*v) : cost z D < 0.0837 := by
    dsimp only [cost]; rw [mean]
    simpa only [Real.one_rpow,div_one] using windowThresholdFromPowers 2 _ (1/2) (1-z*w) (1/6) w (D*w) 1
      0.0837 (1/2-(1-z*w)/6) v q 1 (by decide) positive (mul_pos dp (by norm_num [w])) zero_lt_one
      (by dsimp [w]; linarith) (by norm_num [w]) (by norm_num) vp qp zero_le_one vol
      (by dsimp [w]; nlinarith) (by norm_num) (by linarith) (by norm_num at margin ⊢; linarith)
  have lower (n : ℕ) (eqn : l=n) (low : n≤7) : (2:ℝ)+((n+6:ℕ):ℝ)+2*n/4 ≤ V 1 (1/2) := by
    subst n
    have hh : ((l+6:ℕ):ℝ) ≤ h := by exact_mod_cast small low
    have hd : 2*(l:ℝ) ≤ d := by exact_mod_cast right
    rw [volume]; linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro eqn; have b := lower 2 eqn (by decide); norm_num at b
    exact ⟨b,row 6 7 3.316 0.925 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by norm_num) (by norm_num [w])⟩
  · intro eqn; have b := lower 3 eqn (by decide); norm_num at b
    exact ⟨b,row 6 9 3.535 0.816 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by norm_num) (by norm_num [w])⟩
  · intro eqn; have b := lower 4 eqn (by decide); norm_num at b
    exact ⟨b,row 5 10 3.741 0.707 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by norm_num) (by norm_num [w])⟩
  · intro five; by_cases short : l≤7
    · have := small short; omega
    · omega

end
end SquareFreeQuintic
