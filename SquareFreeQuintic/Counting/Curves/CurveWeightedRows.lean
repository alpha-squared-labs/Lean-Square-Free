/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveAffineBlock
public import SquareFreeQuintic.Determinant.ShortLattice.CurveWeightedDeterminant

/-! The auxiliary modulus bound on the original integral pairs of a single pole. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Each actual slice uses a linear integral coordinate and a right coordinate
of degree b. A modulus coprime to the common divisor integer works for every
slice. Both coordinate heights are those of the original window. -/
theorem curveSinglePoleModulusCount {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (θ : 𝓞 L) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ)
    {a b : ℕ} (F : CurveParameterForms a b) (linear : a=1) (hb : 0<b) (E C X P : ℝ)
    (S : Set (ℕ×ℕ)) (finite : S.Finite) (cost : ℕ → Prop)
    (rows : CurveRowsInWindow T D σ θ μ m F E C X P S)
    (slices : CurvePoleSlices T θ μ m ℓ C₀ F (curveParameterHeight E C X P) cost) :
    ∃ (M : ℤ) (c : ℕ), M≠0 ∧ |(M:ℝ)|≤curveDivisorHeightBound a b (curveParameterHeight E C X P) C₀ ∧ cost c ∧
      ∀ (q n : ℕ),0<q → IsCoprime (q:ℤ) M →
      let U := E*(C*P^(1/5:ℝ))
      let V := E*(C*(X*P^(-2/5:ℝ)))
      (n.factorial:ℝ)*(∏ j : Fin n,U^(j.val%b)*V^(j.val/b))<(q:ℝ)^(∑ i : Fin n,(Ioi i).card) →
      S.ncard≤c*(q*n) := by
  classical
  let := finite.fintype
  obtain ⟨A,B,x,y,l,r,u,v,k,M,Z,nx,ny,al,bl,det,_,_,nm,size,_,budget,menu,all⟩ := slices
  choose row _ box using fun w : S => rows w.val w.property
  choose tag mem arg _ _ left right using fun w : S => all w.val (row w)
  let label (w : S) : ↥Z := ⟨tag w,mem w⟩
  refine ⟨M,Z.card,nm,size,budget,?_⟩
  intro q n pq cop U V cut
  by_contra! large
  have many : Fintype.card ↥Z*(q*n)<Fintype.card ↥S := by simpa only [Fintype.card_coe,Set.fintypeCard_eq_ncard] using large
  obtain ⟨z,more⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label many
  let I := univ.filter (fun i => label i=z)
  have tagEq (i : ↥I) : tag i.val=z.val := congrArg Subtype.val ((mem_filter.mp i.property).2 : label i.val=z)
  let mat : Matrix (Fin 2) (Fin 2) ℤ := !![-r,v*z.val 0;l,-u*z.val 0]
  have live : mat 0 0≠0 ∨ mat 1 0≠0 := by
    change -r≠0 ∨ l≠0
    by_contra! eqn
    simp_all
  obtain ⟨p,dp,⟨i,ip⟩,ep⟩ := curvePoleCoordinatePolynomials A F.left a F.left_degree F.left_free x nx al mat live
  obtain ⟨s,ds,⟨j,js⟩,es⟩ := curvePoleCoordinatePolynomials B F.right b F.right_degree F.right_free y ny bl mat live
  let t (w : ↥I) := arg w.val
  have vec (t : ℤ) : ![mat 0 0*t+mat 0 1,mat 1 0*t+mat 1 1]=![v*z.val 0-r*t,-u*z.val 0+l*t] := by
    funext i; fin_cases i <;> simp [mat] <;> ring
  have leftEq (w : ↥I) (i) : z.val 1*T.coord (row w.val).α i=z.val 3*(p i).eval (t w) := by
    rw [ep,vec,←tagEq w]; exact left w.val i
  have rightEq (w : ↥I) (i) : z.val 2*T.coord (row w.val).β i=z.val 4*(s i).eval (t w) := by
    rw [es,vec,←tagEq w]; exact right w.val i
  have nz (i) := (menu z.val z.property i).2
  have inj : Function.Injective t := by
    intro v w eqn
    have same {g c : ℤ} (ng : g≠0) (f : Fin 5 → Polynomial ℤ) (v' w' : 𝓞 L)
        (ev : ∀ i,g*T.coord v' i=c*(f i).eval (t v)) (ew : ∀ i,g*T.coord w' i=c*(f i).eval (t w)) : v'=w' := by
      apply T.B.repr.injective
      apply Finsupp.ext
      intro i
      exact mul_left_cancel₀ ng ((ev i).trans (eqn ▸ (ew i).symm))
    have eqA := same (nz 1) p _ _ (leftEq v) (leftEq w)
    have eqB := same (nz 2) s _ _ (rightEq v) (rightEq w)
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have inc := (row v.val).incidence
      rw [eqA,eqB,(row w.val).incidence] at inc
      exact Nat.cast_injective (R := 𝓞 L) (sub_left_inj.mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hμ.ne') inc.symm))
    · apply Nat.eq_of_mul_eq_mul_right hm
      rw [←(row v.val).normA,eqA,(row w.val).normA]
  have unit (k) : IsCoprime (q:ℤ) (z.val k) := cop.of_isCoprime_of_dvd_right (menu z.val z.property k).1
  have plen : (Polynomial.C (z.val 3)*p i).natDegree=1 := by
    rw [natDegree_C_mul (nz 3),(dp i).antisymm (le_natDegree_of_ne_zero ip),linear]
  have slen : (Polynomial.C (z.val 4)*s j).natDegree=b := by
    rw [natDegree_C_mul (nz 4),(ds j).antisymm (le_natDegree_of_ne_zero js)]
  have result := curveWeightedModulusCount pq _ _ plen hb slen (z.val 1) (z.val 2) (unit 1) (unit 2) t
    (fun w => T.coord (row w.val).α i) (fun w => T.coord (row w.val).β j) inj
    (fun w => by simpa using (leftEq w i).symm) (fun w => by simpa using (rightEq w j).symm)
    U V (fun w => (box w.val i).1) (fun w => (box w.val j).2) cut
  exact (not_lt_of_ge (show I.card≤q*n by simpa only [Fintype.card_coe] using result)) more

end
end SquareFreeQuintic
