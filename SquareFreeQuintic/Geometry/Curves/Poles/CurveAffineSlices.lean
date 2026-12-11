/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveAffineBlock
public import SquareFreeQuintic.Geometry.Curves.Poles.CurvePoleDegree

/-! The field-valued affine polynomials on each integral single-pole slice. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem fieldValue {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (x : 𝓞 L) (g c : ℤ) (ng : g≠0) (v : Fin 5 → ℤ) (eqn : ∀ i,g*T.coord x i=c*v i) :
    (c:L)/(g:L)*((∑ i,v i • T.B i : 𝓞 L):L)=(x:L) := by
  have id : g • x = c • (∑ i,v i • T.B i) := calc
    _ = g • (∑ i,T.coord x i • T.B i) := congrArg (g • ·) (T.B.sum_repr x).symm
    _ = _ := by simp only [Finset.smul_sum,smul_smul,eqn]
  let z : 𝓞 L := ∑ i,v i • T.B i
  have eqn' : (g:𝓞 L)*x=(c:𝓞 L)*z := by simpa only [←zsmul_eq_mul] using id
  have image := congrArg (algebraMap (𝓞 L) L) eqn'
  simp only [map_mul,map_intCast] at image
  change (g:L)*(x:L)=(c:L)*(z:L) at image
  change (c:L)/(g:L)*(z:L)=(x:L)
  field_simp [(Int.cast_ne_zero.mpr ng : (g:L)≠0)]
  linear_combination -image

/-- Once the five integers are fixed, all selected rows are evaluations of
the same two field polynomials of degrees a and b at an integer parameter. -/
theorem curveSinglePolePolynomials {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (θ : 𝓞 L) (μ m : ℕ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ) {a b : ℕ} (F : CurveParameterForms a b)
    (H : ℝ) (cost : ℕ → Prop) (slices : CurvePoleSlices T θ μ m ℓ C₀ F H cost) :
    ∃ (Z : Finset (Fin 5 → ℤ)) (P Q : ↥Z → Polynomial L), cost Z.card ∧
      (∀ j,(P j).natDegree=a ∧ (Q j).natDegree=b) ∧
      ∀ w (row : CurveParameterRow T θ μ m F H w), ∃ (j : ↥Z) (t : ℤ), (P j).eval (t:L)=(row.α:L) ∧ (Q j).eval (t:L)=(row.β:L) := by
  classical
  obtain ⟨U,V,x,y,A,B,C,D,k,M,Z,nx,ny,l,r,det,_,_,_,_,_,budget,menu,rows⟩ := slices
  let mat (j : ↥Z) : Matrix (Fin 2) (Fin 2) ℤ := !![-B,D*j.val 0; A,-C*j.val 0]
  have live (j) : mat j 0 0≠0 ∨ mat j 1 0≠0 := by
    change -B≠0 ∨ A≠0
    by_contra! bad
    simp_all
  choose p dp _ evP using fun j => curvePoleBlockPolynomial T U F.left a F.left_degree F.left_free x nx l (mat j) (live j)
  choose q dq _ evQ using fun j => curvePoleBlockPolynomial T V F.right b F.right_degree F.right_free y ny r (mat j) (live j)
  let make (f : Polynomial (𝓞 L)) (c g : ℤ) := Polynomial.C ((c:L)/(g:L))*f.map (algebraMap (𝓞 L) L)
  let P (j : ↥Z) := make (p j) (j.val 3) (j.val 1)
  let Q (j : ↥Z) := make (q j) (j.val 4) (j.val 2)
  have nonzero (j : ↥Z) (i) : (j.val i:L)≠0 := Int.cast_ne_zero.mpr (menu j j.property i).2
  have degree (j : ↥Z) (w : Polynomial (𝓞 L)) (i k : Fin 5) :
      (make w (j.val i) (j.val k)).natDegree=w.natDegree := by
    dsimp only [make]
    rw [natDegree_C_mul (div_ne_zero (nonzero j i) (nonzero j k)),natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ..)]
  refine ⟨Z,P,Q,budget,fun j => ⟨(degree j ..).trans (dp j),(degree j ..).trans (dq j)⟩,?_⟩
  intro w row
  obtain ⟨z,hz,t,hs,ht,left,right⟩ := rows w row
  let j : ↥Z := ⟨z,hz⟩
  have coords : ![mat j 0 0*t+mat j 0 1,mat j 1 0*t+mat j 1 1]=![D*z 0-B*t,-C*z 0+A*t] := by
    funext i; fin_cases i <;> simp [mat,j] <;> ring
  have val (f : Polynomial (𝓞 L)) (c g : ℤ) :
      (make f c g).eval (t:L)=(c:L)/(g:L)*((f.eval (t:𝓞 L):𝓞 L):L) := by
    dsimp only [make]
    rw [eval_mul,eval_C]
    congr 1
    have eqn := Polynomial.eval_map_apply (p := f) (algebraMap (𝓞 L) L) (t:𝓞 L)
    rwa [map_intCast] at eqn
  refine ⟨j,t,?_,?_⟩
  · rw [show P j=make (p j) (z 3) (z 1) from rfl,val,evP,coords]
    exact fieldValue T _ _ _ (menu z hz 1).2 _ left
  · rw [show Q j=make (q j) (z 4) (z 2) from rfl,val,evQ,coords]
    exact fieldValue T _ _ _ (menu z hz 2).2 _ right

/-- More than 2a+b distinct integer parameters force all five polynomial
incidences identically on the slice, and hence the single-pole degree gap. -/
theorem curveDenseSliceDegrees {L : Type} [Field L] [NumberField L] (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (θ : 𝓞 L) (distinct : Function.Injective (fun i => σ i (θ:L))) (μ : ℕ) (pos : 0<μ)
    (P Q : Polynomial L) (a b : ℕ) (ha : 0<a) (hb : 0<b) (dp : P.natDegree=a) (dq : Q.natDegree=b)
    {ι : Type*} [Fintype ι] (t : ι → ℤ) (u : ι → ℕ) (inj : Function.Injective t)
    (many : 2*a+b<Fintype.card ι)
    (inc : ∀ j,(P.eval (t j:L))^2*Q.eval (t j:L)=(μ:L)*((u j:L)-(θ:L))) :
    3*a+1≤b := by
  let A (i) := P.map (σ i).toRingHom
  let B (i) := Polynomial.C ((μ:ℂ)⁻¹)*Q.map (σ i).toRingHom
  let m (i) := A i^2*B i+Polynomial.C (σ i (θ:L))
  have notzero : (μ:ℂ)≠0 := Nat.cast_ne_zero.mpr pos.ne'
  have left (i) : (A i).natDegree=a := (natDegree_map_eq_of_injective (σ i).injective _).trans dp
  have right (i) : (B i).natDegree=b := by dsimp only [B]; rw [natDegree_C_mul (inv_ne_zero notzero),natDegree_map_eq_of_injective (σ i).injective,dq]
  have bound (i) : (m i).natDegree≤2*a+b := (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (by rw [natDegree_pow,left,right])) (by simp))
  have value (i j) : (m i).eval (t j:ℂ)=(u j:ℂ) := by
    have im := congrArg (σ i) (inc j)
    simp only [map_mul,map_pow,map_natCast,map_sub] at im
    have ev (f : Polynomial L) : (f.map (σ i).toRingHom).eval (t j:ℂ)=σ i (f.eval (t j:L)) := by
      have s := Polynomial.eval_map_apply (p := f) (σ i).toRingHom (t j:L)
      simpa only [map_intCast,AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using s
    simp only [m,A,B,eval_add,eval_pow,eval_mul,eval_C,ev]
    field_simp [notzero]
    linear_combination im
  have identical (i) : m i=m 0 := eq_of_natDegree_lt_card_of_eval_eq _ _ (Int.cast_injective.comp inj)
    (fun j => (value i j).trans (value 0 j).symm) (lt_of_le_of_lt (max_le (bound i) (bound 0)) many)
  exact (curveSinglePoleDegrees _ distinct A B (m 0) a b ha hb left right (fun i => by
    rw [←identical i]; dsimp only [m]; abel)).2.1

/-- On the original integer pairs, a failure of the degree gap costs at most
2a+b pairs per divisor slice. A pair is determined by its slice and parameter
through incidence and the norm in the root field. -/
theorem curveSinglePoleDegreeAlternative {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L) (distinct : Function.Injective (fun i => σ i (θ:L)))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ)
    {a b : ℕ} (F : CurveParameterForms a b) (ha : 0<a) (hb : 0<b) (H : ℝ) (cost : ℕ → Prop)
    (slices : CurvePoleSlices T θ μ m ℓ C₀ F H cost) (S : Set (ℕ×ℕ)) (finite : S.Finite)
    (row : ∀ w : S,CurveParameterRow T θ μ m F H w.val) :
    ∃ c : ℕ, cost c ∧ (S.ncard≤c*(2*a+b) ∨ 3*a+1≤b) := by
  classical
  obtain ⟨Z,P,Q,budget,degree,all⟩ := curveSinglePolePolynomials T θ μ m ℓ C₀ F H cost slices
  choose label arg left right using fun w : S => all w.val (row w)
  refine ⟨Z.card,budget,?_⟩
  by_cases small : S.ncard≤Z.card*(2*a+b)
  · exact Or.inl small
  right
  let := finite.fintype
  have large : Fintype.card ↥Z*(2*a+b)<Fintype.card ↥S := by
    simpa only [Fintype.card_coe,Set.fintypeCard_eq_ncard] using lt_of_not_ge small
  obtain ⟨j,many⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label large
  let U := univ.filter (fun w : S => label w=j)
  have tag (i : ↥U) : label i.val=j := (mem_filter.mp i.property).2
  have leftAt (i : ↥U) : (P j).eval (arg i.val:L)=((row i.val).α:L) := tag i ▸ left i.val
  have rightAt (i : ↥U) : (Q j).eval (arg i.val:L)=((row i.val).β:L) := tag i ▸ right i.val
  have inject : Function.Injective (fun i : ↥U => arg i.val) := by
    intro i k eqn
    change arg i.val = arg k.val at eqn
    have ae : (row i.val).α=(row k.val).α := Subtype.coe_injective
      ((leftAt i).symm.trans (by rw [eqn]; exact leftAt k))
    have be : (row i.val).β=(row k.val).β := Subtype.coe_injective
      ((rightAt i).symm.trans (by rw [eqn]; exact rightAt k))
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have inc := (row i.val).incidence
      rw [ae,be,(row k.val).incidence] at inc
      exact Nat.cast_injective (R := 𝓞 L) (sub_left_inj.mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hμ.ne') inc.symm))
    · apply Nat.eq_of_mul_eq_mul_right hm
      rw [←(row i.val).normA,ae,(row k.val).normA]
  apply curveDenseSliceDegrees σ θ distinct μ hμ (P j) (Q j) a b ha hb (degree j).1 (degree j).2
    (fun i : ↥U => arg i.val) (fun i => i.val.val.1) inject (by simpa only [Fintype.card_coe] using many)
  intro i
  rw [leftAt,rightAt]
  have inc := congrArg (algebraMap (𝓞 L) L) (row i.val).incidence
  simpa only [map_mul,map_pow,map_natCast,map_sub] using inc

end
end SquareFreeQuintic
