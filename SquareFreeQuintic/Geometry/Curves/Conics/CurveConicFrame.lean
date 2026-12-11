/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicPlane
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveIntegralRows
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.IntegralKernels

/-! Bounded integral parameters from a projective frame of sampled conic directions. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix
noncomputable section

/-- The alternating bracket of two parameters, in the orientation corresponding
to the rows (t²,st,s²) of the conic. -/
def curveConicBracket {k : Type*} [CommRing k] (u v : Fin 2 → k) : k := u 1*v 0-u 0*v 1

/-- The first three sampled points define the common parameter frame. -/
def curveConicFrame (f : Fin 5 → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![f 0 1*curveConicBracket (f 1) (f 2),-f 0 0*curveConicBracket (f 1) (f 2);
     f 1 1*curveConicBracket (f 0) (f 2),-f 1 0*curveConicBracket (f 0) (f 2)]

theorem curveConicFrameUnit (f : Fin 5 → Fin 2 → ℂ)
    (sep : ∀ i j,i≠j → curveConicBracket (f i) (f j)≠0) : IsUnit (curveConicFrame f).det := by
  have eqn : (curveConicFrame f).det= -(curveConicBracket (f 0) (f 1))*
      curveConicBracket (f 1) (f 2)*curveConicBracket (f 0) (f 2) := by
    simp [curveConicFrame,curveConicBracket,det_fin_two]; ring
  rw [eqn]
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sep 0 1 (by decide))) (sep 1 2 (by decide))) (sep 0 2 (by decide))).isUnit

private def triple {k : Type*} [CommRing k] (x y z : Fin 3 → k) : k :=
  Matrix.det (![x,y,z] : Matrix (Fin 3) (Fin 3) k)

private theorem factor (M : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 2 → ℂ) (l r s : ℂ) :
    triple (l • M.mulVec (curveConicVeronese a)) (r • M.mulVec (curveConicVeronese b))
      (s • M.mulVec (curveConicVeronese c))=l*r*s*M.det*
      (curveConicBracket a b*curveConicBracket a c*curveConicBracket b c) := by
  let W : Matrix (Fin 3) (Fin 3) ℂ := ![curveConicVeronese a,curveConicVeronese b,curveConicVeronese c]
  have eqn : (![l • M.mulVec (curveConicVeronese a),r • M.mulVec (curveConicVeronese b),
      s • M.mulVec (curveConicVeronese c)] : Matrix (Fin 3) (Fin 3) ℂ)=
      diagonal ![l,r,s]*(W*M.transpose) := by
    ext i j
    rw [diagonal_mul, Matrix.mul_apply]
    fin_cases i <;> simp [W,mulVec,dotProduct,mul_comm]
  have detW : W.det=curveConicBracket a b*curveConicBracket a c*curveConicBracket b c := by
    rw [det_fin_three]; norm_num [W,curveConicVeronese,curveConicBracket]; ring
  rw [triple,eqn,det_mul,det_mul,det_diagonal,det_transpose,detW]
  simp [Fin.prod_univ_three]; ring

private theorem tripleCast (x y z : Fin 3 → ℤ) :
    ((triple x y z:ℤ):ℂ)=triple (fun j => (x j:ℂ)) (fun j => (y j:ℂ)) (fun j => (z j:ℂ)) := by
  unfold triple
  rw [det_fin_three (![x,y,z] : Matrix (Fin 3) (Fin 3) ℤ),
      det_fin_three (![fun j => (x j:ℂ),fun j => (y j:ℂ),fun j => (z j:ℂ)] : Matrix (Fin 3) (Fin 3) ℂ)]
  simp

private theorem tripleBound (x y z : Fin 3 → ℤ) (H : ℝ)
    (hx : ∀ j,|(x j:ℝ)|≤H) (hy : ∀ j,|(y j:ℝ)|≤H) (hz : ∀ j,|(z j:ℝ)|≤H) :
    |((triple x y z : ℤ):ℝ)|≤6*H^3 := by
  apply (OAI.QuarticPowerFree.det_abs_le_uniform (![x,y,z] : Matrix (Fin 3) (Fin 3) ℤ) H ?_).trans_eq
  · norm_num [Nat.factorial]
  · intro i j; fin_cases i <;> first | exact hx j | exact hy j | exact hz j

private theorem extraPoint (f : Fin 5 → Fin 2 → ℂ) (z : Fin 2 → ℂ) (live : z≠0)
    (sep : ∀ i j,i≠j → curveConicBracket (f i) (f j)≠0) :
    ∃ q : Fin 5,q≠0 ∧ q≠1 ∧ q≠2 ∧ curveConicBracket (f q) z≠0 := by
  by_cases hit : curveConicBracket (f 3) z≠0
  · exact ⟨3,by decide,by decide,by decide,hit⟩
  refine ⟨4,by decide,by decide,by decide,fun bad => ?_⟩
  have k := not_ne_iff.mp hit
  have both (j : Fin 2) : curveConicBracket (f 3) (f 4)*z j=0 := by
    unfold curveConicBracket at k bad ⊢
    fin_cases j
    · change _ * z 0 = 0
      linear_combination f 4 0*k - f 3 0*bad
    · change _ * z 1 = 0
      linear_combination f 4 1*k - f 3 1*bad
  exact live (funext fun j => (mul_eq_zero.mp (both j)).resolve_left (sep 3 4 (by decide)))

/-- Five distinct integral directions on the conic determine one common frame.
Every further integral direction of height H has primitive coordinates in that
frame of height at most 36 H^6, including all five frame directions themselves. -/
theorem curveConicIntegralParameter (M : Matrix (Fin 3) (Fin 3) ℂ) (unit : M.det≠0)
    (f : Fin 5 → Fin 2 → ℂ) (sep : ∀ i j,i≠j → curveConicBracket (f i) (f j)≠0)
    (sample : Fin 5 → Fin 3 → ℤ) (v : Fin 3 → ℤ) (z : Fin 2 → ℂ) (live : z≠0)
    (c : Fin 5 → ℂ) (scale : ℂ) (nc : ∀ i,c i≠0) (ns : scale≠0)
    (frame : ∀ i,(fun j => (sample i j:ℂ))=c i • M.mulVec (curveConicVeronese (f i)))
    (row : (fun j => (v j:ℂ))=scale • M.mulVec (curveConicVeronese z))
    (H : ℝ) (bound : ∀ i j,|(sample i j:ℝ)|≤H) (bv : ∀ j,|(v j:ℝ)|≤H) :
    ∃ (s t : ℤ) (weight : ℂ),IsCoprime s t ∧ weight≠0 ∧
      (![(s:ℂ),(t:ℂ)] : Fin 2 → ℂ)=weight • (curveConicFrame f).mulVec z ∧
      |(s:ℝ)|≤36*H^6 ∧ |(t:ℝ)|≤36*H^6 := by
  obtain ⟨q,q₀,q₁,q₂,qz⟩ := extraPoint f z live sep
  let x (i j : Fin 5) := triple (sample q) (sample i) v * triple (sample q) (sample j) (sample 2)
  let k := (c q)^2*c 0*c 1*c 2*scale*M.det^2*curveConicBracket (f q) (f 0)*
    curveConicBracket (f q) (f 1)*curveConicBracket (f q) (f 2)*curveConicBracket (f q) z
  have nk : k≠0 := by
    dsimp only [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nc q)) (nc 0)) (nc 1)) (nc 2)) ns) (pow_ne_zero _ unit))
      (sep _ _ q₀)) (sep _ _ q₁)) (sep _ _ q₂)) qz
  have eqn : (![(x 0 1:ℂ),(x 1 0:ℂ)] : Fin 2 → ℂ)=k • (curveConicFrame f).mulVec z := by
    funext j
    fin_cases j <;> simp [x,k,tripleCast,frame,row,factor,curveConicFrame,dotProduct,Fin.sum_univ_two,curveConicBracket] <;> ring
  have nonzero : x 0 1≠0 ∨ x 1 0≠0 := by
    by_contra! dead
    have van : (curveConicFrame f).mulVec z=0 := by
      apply (smul_eq_zero.mp (show k • (curveConicFrame f).mulVec z=0 from by rw [←eqn,dead.1,dead.2]; simp)).resolve_left nk
    exact live ((Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (curveConicFrameUnit f sep))) (van.trans (mulVec_zero _).symm))
  obtain ⟨s,t,g,primitive,ng,hs,ht,bs,bt⟩ := curvePrimitiveIntegralPair _ _ nonzero
  have gc : (g:ℂ)≠0 := by exact_mod_cast ng
  have value : (![(s:ℂ),(t:ℂ)] : Fin 2 → ℂ)=(k/(g:ℂ)) • (curveConicFrame f).mulVec z := by
    funext j
    apply mul_left_cancel₀ gc
    change (g:ℂ)*_=(g:ℂ)*(k/(g:ℂ)*_)
    rw [←mul_assoc,show (g:ℂ)*(k/(g:ℂ))=k from by field_simp]
    fin_cases j
    · change (g:ℂ)*s=k*(curveConicFrame f).mulVec z 0
      simpa only [Matrix.cons_val_zero,hs,Int.cast_mul,Pi.smul_apply,smul_eq_mul] using congrFun eqn 0
    · change (g:ℂ)*t=k*(curveConicFrame f).mulVec z 1
      simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,ht,Int.cast_mul,Pi.smul_apply,smul_eq_mul] using congrFun eqn 1
  have bx (i j) : |(x i j:ℝ)|≤36*H^6 := by
    dsimp only [x]
    rw [Int.cast_mul,abs_mul]
    calc
      _ ≤ (6*H^3)*(6*H^3) := mul_le_mul (tripleBound _ _ _ H (bound q) (bound i) bv)
        (tripleBound _ _ _ H (bound q) (bound j) (bound 2)) (abs_nonneg _) (abs_nonneg _ |>.trans (tripleBound _ _ _ H (bound q) (bound i) bv))
      _ = _ := by ring
  exact ⟨s,t,k/g,primitive,div_ne_zero nk gc,value,bs.trans (bx 0 1),bt.trans (bx 1 0)⟩

end
end SquareFreeQuintic
