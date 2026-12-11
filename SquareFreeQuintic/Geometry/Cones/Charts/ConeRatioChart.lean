/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import Mathlib.Tactic

/-! Principal ideals on the two-pivot chart of the actual paired cone. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ}

/-- Evaluation in the affine chart obtained by setting the two pivots to one. -/
def coneRatioEval (x y : Fin h → K) (p q : Fin h) : BiPoly h →ₐ[ℂ] K :=
  aeval (Sum.elim (fun i => x i / x p) (fun i => y i / y q))

private theorem coneRatioEvalComp (x y : Fin h → K) (p q : Fin h) :
    (eval (fun b => if b then (y q)⁻¹ else (x p)⁻¹)).comp (coneScaleEval x y) =
      (coneRatioEval x y p q).toRingHom := by
  apply ringHom_ext
  · intro c
    simp [coneScaleEval,coneRatioEval]
  · rintro (i|i) <;> simp [coneScaleEval,coneRatioEval,div_eq_mul_inv]

/-- In each single bidegree, vanishing at the scaled point amounts to
vanishing in any chart with live pivots. -/
theorem coneRatioEvalHomogeneousZero (x y : Fin h → K) (p q : Fin h)
    (hp : x p ≠ 0) (hq : y q ≠ 0) {F : BiPoly h} {a b : ℕ} (grade : bidegree F a b) :
    F ∈ RingHom.ker (coneScaleEval x y) ↔ coneRatioEval x y p q F = 0 := by
  let t (j : Bool) := if j then (y q)⁻¹ else (x p)⁻¹
  let m : Bool →₀ ℕ := Finsupp.single false a + Finsupp.single true b
  have scaled := scale_homogeneous x y F m (by simpa [m] using grade)
  have evalScale := DFunLike.congr_fun (coneRatioEvalComp x y p q) F
  change eval t (coneScaleEval x y F) = coneRatioEval x y p q F at evalScale
  change coneScaleEval x y F = 0 ↔ _
  rw [←evalScale,scaled,monomial_eq_zero,eval_monomial]
  have nz : m.prod (fun i n => t i ^ n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by cases i <;> simp [t,hp,hq]))
  exact ⟨fun e => by rw [e,zero_mul], fun e => (mul_eq_zero.mp e).resolve_right nz⟩

/-- An affine-chart function that is polynomial in the ratios can be
represented by a bihomogeneous form of equal left and right degrees. -/
theorem coneRatioHomogeneousLift (x y : Fin h → K) (p q : Fin h)
    (hp : x p ≠ 0) (hq : y q ≠ 0) (H : BiPoly h) :
    ∃ (n : ℕ) (F : BiPoly h), F ∈ coneDegreeSpace h (n,n) ∧
      coneRatioEval x y p q F = coneRatioEval x y p q H := by
  let e := coneRatioEval x y p q
  let V (n : ℕ) := coneDegreeSpace h ((n:ℤ),(n:ℤ))
  let t (i j : Fin h) := (X (.inl i)*X (.inr j) : BiPoly h)
  have dt (i j) : t i j ∈ V 1 := (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl i)).mul
    (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr j))
  have prod {a b : ℕ} {F G : BiPoly h} (ha : F∈V a) (hb : G∈V b) : F*G∈V (a+b) := by
    change IsWeightedHomogeneous coneBlockWeight F ((a:ℤ),(a:ℤ)) at ha
    change IsWeightedHomogeneous coneBlockWeight G ((b:ℤ),(b:ℤ)) at hb
    change IsWeightedHomogeneous coneBlockWeight (F*G) (((a+b:ℕ):ℤ),((a+b:ℕ):ℤ))
    simpa only [Nat.cast_add,Prod.mk_add_mk] using ha.mul hb
  have power (n : ℕ) : t p q^n∈V n := by
    induction n with
    | zero => rw [pow_zero]; exact isWeightedHomogeneous_one ℂ coneBlockWeight
    | succ n ih => rw [pow_succ]; exact prod ih (dt p q)
  have evalLeft : e (X (.inl p))=1 := by simp [e,coneRatioEval,hp]
  have evalRight : e (X (.inr q))=1 := by simp [e,coneRatioEval,hq]
  have pivot : e (t p q)=1 := by rw [show t p q= _ * _ from rfl,map_mul,evalLeft,evalRight,mul_one]
  change ∃ (n : ℕ) (F : BiPoly h), F∈V n ∧ e F=e H
  induction H using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isWeightedHomogeneous_C coneBlockWeight c,rfl⟩
  | add a b ha hb =>
    obtain ⟨i,F,hF,eF⟩ := ha
    obtain ⟨j,G,hG,eG⟩ := hb
    exact ⟨i+j,_,(V _).add_mem (prod hF (power j)) (Nat.add_comm j i ▸ prod hG (power i)),
      by simp [pivot,eF,eG]⟩
  | mul_X a k ha =>
    obtain ⟨i,F,deg,orig⟩ := ha
    rcases k with j|j
    · exact ⟨i+1, F*t j q,prod deg (dt j q),by simp [orig,t,evalRight]⟩
    · exact ⟨i+1, F*t p j,prod deg (dt p j),by simp [orig,t,evalLeft]⟩

/-- After restriction to the live pivots, membership in a homogeneous
principal section is divisibility in the actual affine image ring. -/
theorem coneRatioPrincipalMembership (x y : Fin h → K) (p q : Fin h) (hp : x p ≠ 0)
    (hq : y q ≠ 0) {F g : BiPoly h} {a b c d : ℕ}
    (grade : F ∈ coneDegreeSpace h (a,b)) (ggrade : g ∈ coneDegreeSpace h (c,d)) :
    let e := coneRatioEval x y p q
    let J := RingHom.ker (coneScaleEval x y) ⊔ Ideal.span {g}
    let w := (X (.inl p)*X (.inr q) : BiPoly h)
    (∃ n : ℕ, w^n*F ∈ J) ↔ ∃ H : BiPoly h, e F = e g * e H := by
  intro e J w
  have pv : e w=1 := by simp [e,w,coneRatioEval,hp,hq]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨P,Pk,Q,Qk,eq⟩ := Submodule.mem_sup.mp hn
    obtain ⟨H,rfl⟩ := Ideal.mem_span_singleton'.mp Qk
    have zero : e P=0 := by
      have he := DFunLike.congr_fun (coneRatioEvalComp x y p q) P
      rw [RingHom.comp_apply,show coneScaleEval x y P=0 from Pk,map_zero] at he
      exact he.symm
    have ee := congrArg e eq
    simp only [map_add,map_mul,map_pow,pv,one_pow,one_mul,zero,zero_add] at ee
    exact ⟨H,ee.symm.trans (mul_comm ..)⟩
  · rintro ⟨H,rel⟩
    obtain ⟨n,G,ng,eG⟩ := coneRatioHomogeneousLift x y p q hp hq H
    let m := c + d + n
    let L := X (.inl p)^(a+m-(c+n)) * X (.inr q)^(b+m-(d+n)) * G
    have left : w^m*F ∈ coneDegreeSpace h ((a+m:ℕ),(b+m:ℕ)) := by
      have ww : IsWeightedHomogeneous coneBlockWeight w (1,1) :=
        (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl p)).mul
          (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr q))
      have level : m • ((1,1) : ℤ × ℤ) + ((a:ℤ),(b:ℤ)) = (((a+m:ℕ):ℤ),((b+m:ℕ):ℤ)) := by
        apply Prod.ext <;> simp <;> omega
      rw [←level]
      exact (ww.pow m).mul grade
    have right : g*L ∈ coneDegreeSpace h ((a+m:ℕ),(b+m:ℕ)) := by
      have dl := (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl p)).pow (a+m-(c+n))
      have dr := (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr q)).pow (b+m-(d+n))
      have lam : c+n ≤ a+m := by dsimp only [m]; omega
      have lbm : d+n ≤ b+m := by dsimp only [m]; omega
      have level : ((c:ℤ),(d:ℤ)) +
          ((a+m-(c+n)) • coneBlockWeight (.inl p) +
            (b+m-(d+n)) • coneBlockWeight (.inr q) + ((n:ℤ),(n:ℤ))) =
          (((a+m:ℕ):ℤ),((b+m:ℕ):ℤ)) := by
        apply Prod.ext <;> simp [coneBlockWeight,Nat.cast_sub lam,Nat.cast_sub lbm] <;> omega
      rw [←level]
      exact ggrade.mul ((dl.mul dr).mul ng)
    have live : e L = e G := by simp [e,L,coneRatioEval,hp,hq]
    change e G = e H at eG
    have van : e (w^m*F-g*L) = 0 := by simp [map_sub,pv,live,eG,rel]
    have hk : w^m*F-g*L ∈ RingHom.ker (coneScaleEval x y) :=
      (coneRatioEvalHomogeneousZero x y p q hp hq
        ((bidegree_iff_coneWeight _).mpr ((coneDegreeSpace h _).sub_mem left right))).mpr van
    have hspan : g*L ∈ Ideal.span ({g} : Set (BiPoly h)) :=
      (Ideal.span {g}).mul_mem_right L (Ideal.mem_span_singleton_self g)
    exact ⟨m,Submodule.mem_sup.mpr ⟨_,hk,_,hspan,sub_add_cancel ..⟩⟩

end
end SquareFreeQuintic
