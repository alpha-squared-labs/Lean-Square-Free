/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveLineGoodClass
public import SquareFreeQuintic.Counting.Windows.Curves.CurveShortCoordinates
public import SquareFreeQuintic.Determinant.ShortLattice.CurveWeightedDeterminant

/-! Bounded occupancy of a single good class in the two short bases. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial Module OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Strict inequality comparing the short coordinate heights to the modulus
power of the determinant of n consecutive parameter degrees. -/
def curveShortClassCut (b n q : ℕ) (U V : ℝ) : Prop :=
  (n.factorial:ℝ)*(∏ j : Fin n,U^(j.val%b)*V^(j.val/b)) < (q:ℝ)^(∑ i : Fin n,(Ioi i).card)

/-- The obstruction, tag count, and determinant dimension precede the point
sample. Each divisor tag in one actual biprojective class costs at most n
ordered pairs, using either the linear coordinate or the mixed columns. -/
theorem curveShortClassCount {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (θ : 𝓞 L) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ)
    {b : ℕ} (F : CurveParameterForms 1 b) (hb : 0 < b) (H : ℝ) (cost : ℕ → Prop)
    {condition : MvPolynomial (Fin 2) ℤ → Prop} (cert : CurveDivisorCertificate T θ μ m ℓ C₀ F H condition)
    (slices : CurvePoleSlices T θ μ m ℓ C₀ F H cost) :
    ∃ (bad : ℤ) (c : ℕ),bad≠0 ∧
      |(bad:ℝ)|≤2*(integralKernelHeight (5*(1+1)) (2*H^(1+1)))^2*curveDivisorHeightBound 1 b H C₀ ∧ cost c ∧
      ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) → let q := ∏ p∈S,p
      IsCoprime (q:ℤ) bad → ∀ (n : ℕ),0 < n → ∀ U V : ℝ,
      (curveShortClassCut 1 n q U U ∨ curveShortClassCut b n q U V) →
      ∀ {ι : Type} [Fintype ι] (w : ι → ℕ×ℕ),Function.Injective w →
      ∀ (row : ∀ i,CurveParameterRow T θ μ m F H (w i)) (base : PrimitiveGridBlock × PrimitiveGridBlock)
      (pts : ι → PrimitiveGridBlock × PrimitiveGridBlock), (∀ i,pairedResidueClass S base (pts i)) →
      ∀ (e f : Fin 5 ≃ Fin 5) (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ)),
      (∀ i,∃ g : ℤ,g≠0 ∧ ∀ k,T.coord (row i).α (e k)=g*(pts i).1.val k) →
      (∀ i k,|(left.repr (T.coord (row i).α ∘ e) k:ℝ)|≤U) →
      (∀ i k,|(right.repr (T.coord (row i).β ∘ f) k:ℝ)|≤V) → Fintype.card ι≤c*n := by
  classical
  obtain ⟨Δ,nd,bound,recover⟩ := curveLineGoodClass T θ μ m ℓ C₀ F H cert
  obtain ⟨A,B,x,y,l,r,u,v,k,M,Z,nx,ny,al,bl,det,_,_,nm,size,_,budget,menu,all⟩ := slices
  refine ⟨Δ*M,Z.card,mul_ne_zero nd nm,?_,budget,?_⟩
  · rw [Int.cast_mul,abs_mul]
    exact mul_le_mul bound size (abs_nonneg _) ((abs_nonneg _).trans bound)
  intro S prime q good n pn U V cut ι _ w distinct row base pts residue e f left right orig ux vy
  choose tag mem arg sEq tEq av bv using fun i => all (w i) (row i)
  let label (i : ι) : ↥Z := ⟨tag i,mem i⟩
  by_contra! large
  have many : Fintype.card ↥Z*n<Fintype.card ι := by simpa only [Fintype.card_coe] using large
  obtain ⟨z,more⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label many
  let I := univ.filter (fun i => label i=z)
  have count : Fintype.card (Fin n)≤Fintype.card ↥I := by simpa only [Fintype.card_fin,Fintype.card_coe] using more.le
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le count
  let atRow (i : Fin n) : ι := (emb i).val
  have tagEq (i) : tag (atRow i)=z.val := congrArg Subtype.val ((mem_filter.mp (emb i).property).2 : label (atRow i)=z)
  let mat : Matrix (Fin 2) (Fin 2) ℤ := !![-r,v*z.val 0;l,-u*z.val 0]
  have live : mat 0 0≠0 ∨ mat 1 0≠0 := by
    change -r≠0 ∨ l≠0
    by_contra! dead
    simp_all
  obtain ⟨p,dp,ip,ep⟩ := curvePoleCoordinatePolynomials A F.left 1 F.left_degree F.left_free x nx al mat live
  obtain ⟨s,ds,js,es⟩ := curvePoleCoordinatePolynomials B F.right b F.right_degree F.right_free y ny bl mat live
  let t (i) := arg (atRow i)
  have vec (a : ℤ) : ![mat 0 0*a+mat 0 1,mat 1 0*a+mat 1 1]=![v*z.val 0-r*a,-u*z.val 0+l*a] := by
    funext i; fin_cases i <;> simp [mat] <;> ring
  have leftEq (i j) : z.val 1*T.coord (row (atRow i)).α j=z.val 3*(p j).eval (t i) := by
    rw [ep,vec,←tagEq i]; exact av (atRow i) j
  have rightEq (i j) : z.val 2*T.coord (row (atRow i)).β j=z.val 4*(s j).eval (t i) := by
    rw [es,vec,←tagEq i]; exact bv (atRow i) j
  have nz (k) := (menu z.val z.property k).2
  have inj : Function.Injective t := by
    intro i j eqn
    have same {g c : ℤ} (ng : g≠0) (h : Fin 5 → Polynomial ℤ) (a b : 𝓞 L)
        (ev : ∀ k,g*T.coord a k=c*(h k).eval (t i)) (ew : ∀ k,g*T.coord b k=c*(h k).eval (t j)) : a=b := by
      apply T.B.repr.injective
      exact Finsupp.ext (fun k => mul_left_cancel₀ ng ((ev k).trans (eqn ▸ (ew k).symm)))
    have eqA := same (nz 1) p _ _ (leftEq i) (leftEq j)
    have eqB := same (nz 2) s _ _ (rightEq i) (rightEq j)
    apply emb.injective
    apply Subtype.ext
    apply distinct
    apply Prod.ext
    · have inc := (row (atRow i)).incidence
      rw [eqA,eqB,(row (atRow j)).incidence] at inc
      exact Nat.cast_injective (R := 𝓞 L) (sub_left_inj.mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hμ.ne') inc.symm))
    · apply Nat.eq_of_mul_eq_mul_right hm
      rw [←(row (atRow i)).normA,eqA,(row (atRow j)).normA]
  let o : Fin n := ⟨0,pn⟩
  have congruent (i) : (q:ℤ)∣t i-t o := by
    have cls : pairedResidueClass S (pts (atRow o)) (pts (atRow i)) :=
      fun p hp pp => ((residue _ p hp pp).symm.trans (residue _ p hp pp))
    have cross := recover S prime e _ _ (row (atRow o)) (row (atRow i)) _ _ cls (orig _) (orig _)
    rw [sEq,tEq,sEq,tEq,tagEq,tagEq] at cross
    exact curvePoleParameterCongruence _ _ _ _ _ _ _ _ _ _ det (menu z.val z.property 0).1 good cross
  obtain ⟨i,h,dh,hx⟩ := curveShortCoordinate p dp ip e left
  obtain ⟨j,k,dk,ky⟩ := curveShortCoordinate s ds js f right
  let a (l) := left.repr (T.coord (row (atRow l)).α ∘ e) i
  let b' (l) := right.repr (T.coord (row (atRow l)).β ∘ f) j
  have he (l) : (Polynomial.C (z.val 3)*h).eval (t l)=z.val 1*a l := by
    simpa using (hx _ _ _ _ (leftEq l)).symm
  have ke (l) : (Polynomial.C (z.val 4)*k).eval (t l)=z.val 2*b' l := by
    simpa using (ky _ _ _ _ (rightEq l)).symm
  have hd := (natDegree_C_mul (p := h) (nz 3)).trans dh
  have kd := (natDegree_C_mul (p := k) (nz 4)).trans dk
  have unit (k) : IsCoprime (q:ℤ) (z.val k) := (good.of_isCoprime_of_dvd_right (dvd_mul_left M Δ)).of_isCoprime_of_dvd_right (menu z.val z.property k).1
  rcases cut with cut|cut
  · exact cut.not_ge (curveWeightedClassThreshold _ _ hd Nat.zero_lt_one hd _ _ (unit 1) (unit 1) t a a inj _ congruent he he U U (fun l => ux _ i) (fun l => ux _ i))
  · exact cut.not_ge (curveWeightedClassThreshold _ _ hd hb kd _ _ (unit 1) (unit 2) t a b' inj _ congruent he ke U V (fun l => ux _ i) (fun l => vy _ j))

end
end SquareFreeQuintic
