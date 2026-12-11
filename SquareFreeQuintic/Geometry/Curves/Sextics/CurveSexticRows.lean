/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticBoundary

/-! Every original integral pair has a finite rational parameter on the new
chart, including when its former projective parameter was infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

theorem curveSexticOriginalRow {L K : Type} [Field L] [NumberField L] [Field K] [Algebra ℂ K]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (G : CurveSexticProjectiveChart T D)
    (θ : 𝓞 L) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (ord : ∀ i z,T.σ i z=σ i z)
    (roots : D.θ=fun i => T.σ i (θ:L))
    (m : Matrix (Fin 2) (Fin 2) ℚ) (det : m 0 0*m 1 1-m 0 1*m 1 0≠0)
    (x y : Fin 5 → ℂ) (pt : onBranch D x y) (boundary : ∀ k,x k^2*y k=x 0^2*y 0)
    (l : ℂ) (nl : l≠0) (pole : T.A⁻¹.mulVec x G.i=l*(m 0 0:ℚ) ∧ T.A⁻¹.mulVec x G.j=l*(m 1 0:ℚ))
    (μ h : ℕ) (mu : 0<μ) (A C X P : ℝ) (n p : ℕ) (pair : (n,p)∈curvePairs D σ θ μ h A C X P) :
    ∃ (t : ℚ) (w : ℂ),∀ k,((curveSexticPullback m (G.left k)).eval (t:ℂ))^2*
      (curveSexticPullback m (G.right k)).eval (t:ℂ)=w*((n:ℂ)-D.θ k) := by
  obtain ⟨_,_,_,_,_,α,β,inc,_,_,hit⟩ := pair
  let F (z : Fin 2 → ℂ) (k : Fin 5) := (MvPolynomial.eval z (G.left k))^2*MvPolynomial.eval z (G.right k)
  have scale (z : Fin 2 → ℂ) (c : ℂ) (k) : F (c • z) k=c^6*F z k := by
    simp only [F,(G.left_degree k).eval_smul,(G.right_degree k).eval_smul,pow_one]; ring
  let dir : Fin 2 → ℂ := ![(m 0 0:ℂ),(m 1 0:ℂ)]
  obtain ⟨_,base,b,nb,base'⟩ := G.points x y pt
  have poles : ![T.A⁻¹.mulVec x G.i,T.A⁻¹.mulVec x G.j]=l • dir := by
    funext k; fin_cases k <;> first | exact pole.1 | exact pole.2
  have bd (k) : F dir k=F dir 0 := by
    apply mul_left_cancel₀ (mul_ne_zero nb (pow_ne_zero 6 nl))
    rw [mul_assoc,mul_assoc,←scale,←scale,←poles]
    change b*((MvPolynomial.eval _ (G.left k))^2*MvPolynomial.eval _ (G.right k))=_
    rw [show ∀ i,b*F ![T.A⁻¹.mulVec x G.i,T.A⁻¹.mulVec x G.j] i=x i^2*y i by
      intro i; dsimp only [F]; rw [base i,base' i]; ring]
    exact (boundary k).trans (by dsimp only [F]; rw [base 0,base' 0]; ring)
  let xx (k : Fin 5) := T.σ k (α:L)
  let yy (k : Fin 5) := T.σ k (β:L)
  have actual : onBranch D xx yy := by simpa only [xx,yy,ord] using hit
  obtain ⟨_,left,b',nb',right⟩ := G.points xx yy actual
  let q (j : Fin 2) : ℚ := if j=0 then T.coord α G.i else T.coord α G.j
  let old (j : Fin 2) : ℂ := q j
  have oldeq : ![T.A⁻¹.mulVec xx G.i,T.A⁻¹.mulVec xx G.j]=old := by
    rw [show T.A⁻¹.mulVec xx=_ from T.inverse_coordinates α]
    funext j; fin_cases j <;> simp [old,q]
  have values (i) : b'*F old i=(μ:ℂ)*((n:ℂ)-D.θ i) := by
    have hi := congrArg (T.σ i) (congrArg (algebraMap (𝓞 L) L) inc)
    simp only [map_mul,map_pow,map_natCast,map_sub] at hi
    rw [←oldeq]
    dsimp only [F]
    rw [left i,roots]
    change b'*(xx i^2*MvPolynomial.eval _ (G.right i))=_
    rw [show b'*(xx i^2*MvPolynomial.eval _ (G.right i))=xx i^2*yy i by rw [right i]; ring]
    exact hi
  let delta := m 0 0*m 1 1-m 0 1*m 1 0
  let U := (m 1 1*q 0-m 0 1*q 1)/delta
  let V := (m 0 0*q 1-m 1 0*q 0)/delta
  have coords (i : Fin 2) : q i=m i 0*U+m i 1*V := by
    have eqn : q i*delta=m i 0*(m 1 1*q 0-m 0 1*q 1)+m i 1*(m 0 0*q 1-m 1 0*q 0) := by
      fin_cases i
      · change q 0*delta=m 0 0*_+m 0 1*_; dsimp only [delta]; ring
      · change q 1*delta=m 1 0*_+m 1 1*_; dsimp only [delta]; ring
    calc
      _ = q i*delta/delta := (mul_div_cancel_right₀ _ det).symm
      _ = _ := by rw [eqn,add_div]; dsimp only [U,V]; ring
  have nv : V≠0 := by
    intro dead
    have changeVec : old=(U:ℂ) • dir := by
      funext i
      have h := coords i
      rw [dead,mul_zero,add_zero] at h
      fin_cases i <;> dsimp [old,dir] <;> exact_mod_cast h.trans (mul_comm ..)
    have same : F old 0=F old 1 := by rw [changeVec,scale,scale,bd 1]
    have diff := (values 0).symm.trans ((congrArg (b'*·) same).trans (values 1))
    exact D.distinct.ne (by decide : (0:Fin 5)≠1) (sub_right_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr mu.ne') diff))
  let t := U/V
  let z (i : Fin 2) : ℂ := (m i 0:ℂ)*(t:ℂ)+(m i 1:ℂ)
  have chart : old=(V:ℂ) • z := by
    funext i
    change (q i:ℂ)=(V:ℂ)*((m i 0:ℂ)*(t:ℂ)+(m i 1:ℂ))
    exact_mod_cast (show q i=V*(m i 0*t+m i 1) by dsimp [t]; rw [coords i]; field_simp [nv])
  have rate : b'*(V:ℂ)^6≠0 := mul_ne_zero nb' (pow_ne_zero _ (by exact_mod_cast nv))
  refine ⟨t,(μ:ℂ)/(b'*(V:ℂ)^6),?_⟩
  intro i
  rw [curveSexticPullbackAt,curveSexticPullbackAt]
  change F z i=_
  have eqn := values i
  rw [chart,scale,←mul_assoc] at eqn
  field_simp [rate]
  linear_combination eqn

end
end SquareFreeQuintic
