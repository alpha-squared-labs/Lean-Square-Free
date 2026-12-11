/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveClearedRoots
public import TauCeti.NumberTheory.NumberField.SplittingField
public import SquareFreeQuintic.Arithmetic.NumberFields.NumberField

/-! Selection of two independent integral factors from geometric zeros. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial NumberField
open scoped NumberField
noncomputable section

/-- Two distinct projective zeros, counted without multiplicity. The missing
affine degree records the zero at [1:0]. -/
def curveTwoGeometricPoles (G : MvPolynomial (Fin 2) ℤ) (n : ℕ) : Prop :=
  let p : Polynomial ℤ := MvPolynomial.aeval ![Polynomial.X,1] G
  let R := (p.map (Int.castRingHom ℚ)).rootSet ℂ
  R.Nontrivial ∨ (R.Nonempty ∧ p.natDegree<n)

/-- Integral linear values with independent coefficient vectors, chosen once
in a field of degree ≤ n!. Every bounded row divides the same scaled integer,
and the coefficient houses are bounded uniformly. -/
theorem curveGeometricPoleForms (G : MvPolynomial (Fin 2) ℤ) (n : ℕ) (hom : G.IsHomogeneous n)
    (two : curveTwoGeometricPoles G n) (B : ℝ) (one : 1≤B)
    (coef : ∀ i, |((MvPolynomial.aeval ![Polynomial.X,1] G : Polynomial ℤ).coeff i:ℝ)|≤B) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a b c d : 𝓞 K) (k : ℤ),
      Module.finrank ℚ K≤n.factorial ∧ a*d-b*c≠0 ∧ k≠0 ∧ |(k:ℝ)|≤B^n ∧
      (∀ w∈([a,b,c,d] : List (𝓞 K)), house (w:K)≤B^(n+1)+1) ∧
      ∀ M s t : ℤ, MvPolynomial.eval ![s,t] G∣M →
        a*s+b*t∣((k*M:ℤ):𝓞 K) ∧ c*s+d*t∣((k*M:ℤ):𝓞 K) := by
  classical
  let p : Polynomial ℤ := MvPolynomial.aeval ![Polynomial.X,1] G
  let q := p.map (Int.castRingHom ℚ)
  let K := q.SplittingField
  let R := q.rootSet ℂ
  have poles : R.Nontrivial ∨ (R.Nonempty ∧ p.natDegree<n) := two
  obtain ⟨z,hz⟩ : R.Nonempty := poles.elim Set.Nontrivial.nonempty And.left
  have zq := Polynomial.mem_rootSet.mp hz
  have nq : q≠0 := zq.1
  have np : p≠0 := by intro dead; exact nq (by simp [q,dead])
  have pd : 0<p.natDegree := (natDegree_pos_of_aeval_root nq zq.2 (fun x h => (algebraMap ℚ ℂ).injective (by simpa using h))).trans_le natDegree_map_le
  have dn : p.natDegree≤n := hom.natDegree_aeval_X_one_le
  have cap := (cofactorSplittingDegree q).trans (Nat.factorial_le (natDegree_map_le.trans dn))
  let _ : Fact ((q.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let _ : Fact ((q.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits q⟩
  let toK : R ≃ q.rootSet K := Gal.rootsEquivRoots q ℂ K
  let u := p.leadingCoeff
  have nu : u≠0 := leadingCoeff_ne_zero.mpr np
  have nk : (u:K)≠0 := Int.cast_ne_zero.mpr nu
  have ht := (coef p.natDegree : |(u:ℝ)|≤B)
  let A := B^(n+1)+1
  have hu : house ((u:𝓞 K):K)≤A := by
    change house ((algebraMap (𝓞 K) K) (u:𝓞 K))≤A
    rw [map_intCast,house_intCast,Int.cast_abs]
    change |(u:ℝ)|≤B^(n+1)+1
    exact ht.trans ((le_self_pow₀ one (by omega : n+1≠0)).trans (by linarith))
  let k := u^(p.natDegree-1)
  have kb : |(k:ℝ)|≤B^n := by
    simp only [k,Int.cast_pow,abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht _).trans (pow_le_pow_right₀ one (by omega))
  have integr (j : ↥R) :
      ∃ α : 𝓞 K, (α:K)=(u:K)*(toK j).val ∧
        (p.integralNormalization.map (Int.castRingHom (𝓞 K))).IsRoot α := by
    have rootQ := (Polynomial.mem_rootSet.mp (toK j).property).2
    have rt : Polynomial.aeval ((toK j).val) p=0 :=
      (aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (Subsingleton.elim ..) p _).trans rootQ
    have root := integralNormalization_aeval_eq_zero rt (fun x hx => (Int.cast_eq_zero.mp hx))
    let α : 𝓞 K := ⟨(u:K)*(toK j).val,⟨p.integralNormalization,monic_integralNormalization np,root⟩⟩
    refine ⟨α,rfl,?_⟩
    apply IsRoot.of_map (f := algebraMap (𝓞 K) K) _ (FaithfulSMul.algebraMap_injective ..)
    rw [Polynomial.map_map,show (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K))=algebraMap ℤ K from Subsingleton.elim ..,IsRoot,eval_map_algebraMap]
    exact root
  choose α val root using integr
  have height (j) : house ((-α j:𝓞 K):K)≤A := by
    have h := curveClearedRootHouse K p np B one coef (α j) (root j)
    have neg (x : K) : house (-x)=house x := by simp [house]
    change house (-(α j:K))≤_
    rw [neg]
    dsimp only [A]
    exact h.trans (by gcongr)
  have div (j) (M s t : ℤ) (h : MvPolynomial.eval ![s,t] G∣M) :
      (u:𝓞 K)*s + (-α j)*t ∣ ((k*M:ℤ):𝓞 K) := by
    simpa only [neg_mul,←sub_eq_add_neg] using curveClearedRootDivisor K G n hom p rfl pd (α j) (root j) M s t h
  rcases poles with distinct | ⟨_,inf⟩
  · obtain ⟨x,hx,y,hy,ne⟩ := distinct
    let j : ↥R := ⟨x,hx⟩
    let l : ↥R := ⟨y,hy⟩
    have diff : α j≠α l := by
      intro eqn
      have same := mul_left_cancel₀ nk ((val j).symm.trans ((congrArg (fun v : 𝓞 K => (v:K)) eqn).trans (val l)))
      exact ne (congrArg Subtype.val (toK.injective (Subtype.ext same)))
    refine ⟨K,inferInstance,inferInstance,u,-α j,u,-α l,k,cap,?_,pow_ne_zero _ nu,kb,?_,fun M s t h => ⟨div j M s t h,div l M s t h⟩⟩
    · rw [show (u:𝓞 K)*(-α l)-(-α j)*u=(u:𝓞 K)*(α j-α l) by ring]
      exact mul_ne_zero (Int.cast_ne_zero.mpr nu) (sub_ne_zero.mpr diff)
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> first | exact hu | exact height _
  · let j : ↥R := ⟨z,hz⟩
    refine ⟨K,inferInstance,inferInstance,u,-α j,0,1,k,cap,by simpa using (Int.cast_ne_zero.mpr nu : (u:𝓞 K)≠0),pow_ne_zero _ nu,kb,?_,?_⟩
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact hu
      · exact height _
      · simp [house]; positivity
      · simp [house]; positivity
    · intro M s t h
      refine ⟨div j M s t h,?_⟩
      have g := curveInfinityRootDivisor G n hom p rfl inf M s t h
      obtain ⟨w,hw⟩ := dvd_mul_of_dvd_right g k
      simp only [zero_mul,one_mul,zero_add]
      exact ⟨(w:𝓞 K),by rw [hw,Int.cast_mul]⟩

end
end SquareFreeQuintic
