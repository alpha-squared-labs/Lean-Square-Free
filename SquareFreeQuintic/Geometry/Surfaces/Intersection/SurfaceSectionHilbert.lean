/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! The actual Hilbert budget of a divisor cut on a paired surface. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset MvPolynomial
open scoped Topology
noncomputable section

private def surfaceCellLinear (p q u v : ℕ) : ℝ :=
  if p = 2 then 3-2*u else if p = 1 then 2*(if q = 1 then 1-(v:ℝ) else 1) else 0

private def binomialConstant (p u : ℕ) : ℝ :=
  if p = 2 then (2-(u:ℝ))*(1-u)/2 else if p = 1 then 1-(u:ℝ) else 1

private theorem surfaceCellQuadratic (p q u v a b : ℕ) (small : p+q ≤ 2)
    (ua : u ≤ a) (vb : v ≤ b) :
    2*((a-u+p).choose p:ℝ)*((b-v+q).choose q:ℝ) =
      (if p = 2 then 1 else 0)*(a:ℝ)^2 + (if p = 1 ∧ q = 1 then 2 else 0)*a*b +
      (if q = 2 then 1 else 0)*(b:ℝ)^2 + surfaceCellLinear p q u v*a +
      surfaceCellLinear q p v u*b + 2*binomialConstant p u*binomialConstant q v := by
  have pLe : p ≤ 2 := by omega
  have qLe : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q
  all_goals first | omega | norm_num [surfaceCellLinear,binomialConstant,Nat.choose_one_right,
    Nat.cast_choose_two,Nat.cast_sub ua,Nat.cast_sub vb]
  all_goals ring

private theorem surfaceCellBound (H : ℕ → ℕ → ℕ) (M N : ℕ) (p q u v : Fin N → ℕ)
    (cells : ∀ a b, M < a → M < b → H a b = ∑ i, (a-u i+p i).choose (p i)*(b-v i+q i).choose (q i))
    (P : Polynomial ℚ) (degree : P.natDegree = 2)
    (diag : ∀ᶠ k : ℕ in atTop, (H k k:ℚ) = P.eval (k:ℚ)) (i : Fin N) : p i+q i ≤ 2 := by
  let S := cellRay (p i) (q i) (u i) (v i) 1 1
  have values : ∀ᶠ k : ℕ in atTop, S.eval (k:ℚ) =
      ((k-u i+p i).choose (p i)*(k-v i+q i).choose (q i):ℕ) := by
    simpa only [one_mul] using cellRay_eventually (p i) (q i) (u i) (v i) 1 1 one_pos one_pos
  have nonneg := values.mono (fun k h => show 0 ≤ S.eval (k:ℚ) by rw [h]; positivity)
  have major : ∀ᶠ k : ℕ in atTop, S.eval (k:ℚ) ≤ P.eval (k:ℚ) := by
    filter_upwards [values,diag,eventually_gt_atTop M] with k hv hd hm
    rw [hv,←hd,cells _ _ hm hm]
    exact_mod_cast Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j => (k-u j+p j).choose (p j)*(k-v j+q j).choose (q j)) (mem_univ i)
  exact (cellRay_degree _ _ _ _ 1 1 one_pos one_pos).symm.trans_le
    ((OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ nonneg major).trans_eq degree)

set_option maxHeartbeats 1400000 in
/-- On the actual paired surface the positive-ray degrees determine the
entire quadratic part of the eventual bivariate Hilbert polynomial. -/
theorem branchSurfaceHilbertPolynomial {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) :
    ∃ (M : ℕ) (L R C : ℝ), ∀ a b : ℕ, M < a → M < b →
      2*(biHilbert D.a D.b a b:ℝ) =
        (d 0:ℝ)*(a:ℝ)^2+2*d 1*a*b+(d 2:ℝ)*(b:ℝ)^2+L*a+R*b+C := by
  classical
  let H := biHilbert D.a D.b
  obtain ⟨M₀,N,p,q,u,v,raw⟩ := coneHilbertCells D.a D.b
  obtain ⟨P,degree,_,diag⟩ := diagonalHilbertPolynomial D.a D.b 0 D.normalized dim D.generated
  have cells (a b : ℕ) (ha : M₀ < a) (hb : M₀ < b) :
      H a b = ∑ i, (a-u i+p i).choose (p i)*(b-v i+q i).choose (q i) := by
    have eqn := coneScaleKernelDimension D.a D.b a b
    change (Module.finrank ℂ (coneQuotientPiece (RingHom.ker (coneScaleEval D.a D.b)) (a,b)):ℝ) = (H a b:ℝ) at eqn
    exact ((Nat.cast_inj (R := ℝ)).mp eqn).symm.trans (raw a b ha hb)
  have small := surfaceCellBound H M₀ N p q u v cells P degree diag
  let M := max M₀ (max (univ.sup u) (univ.sup v))
  let E := ∑ i : Fin N, if p i = 2 then (1:ℝ) else 0
  let G := ∑ i : Fin N, if p i = 1 ∧ q i = 1 then (2:ℝ) else 0
  let F := ∑ i : Fin N, if q i = 2 then (1:ℝ) else 0
  let L := ∑ i : Fin N, surfaceCellLinear (p i) (q i) (u i) (v i)
  let R := ∑ i : Fin N, surfaceCellLinear (q i) (p i) (v i) (u i)
  let C := ∑ i : Fin N, 2*binomialConstant (p i) (u i)*binomialConstant (q i) (v i)
  have formula (a b : ℕ) (ha : M < a) (hb : M < b) :
      2*(H a b:ℝ) = E*(a:ℝ)^2+G*a*b+F*(b:ℝ)^2+L*a+R*b+C := by
    have ua (i : Fin N) : u i ≤ a :=
      (le_sup (f := u) (mem_univ i)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ha.le))
    have vb (i : Fin N) : v i ≤ b :=
      (le_sup (f := v) (mem_univ i)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb.le))
    rw [cells a b ((le_max_left _ _).trans_lt ha) ((le_max_left _ _).trans_lt hb)]
    simp only [E,G,F,L,R,C,Nat.cast_sum,Nat.cast_mul,mul_sum,sum_mul,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => by
      simpa only [mul_assoc] using surfaceCellQuadratic (p i) (q i) (u i) (v i) a b (small i) (ua i) (vb i))
  have ray (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
      Tendsto (fun n : ℕ => 2*(H (A*n) (B*n):ℝ)/(n:ℝ)^2) atTop
        (𝓝 (E*(A:ℝ)^2+G*A*B+F*(B:ℝ)^2)) := by
    apply (quadraticLimit _ (L*A+R*B) C).congr'
    filter_upwards [eventually_gt_atTop M] with n hn
    rw [formula _ _ (hn.trans_le (Nat.le_mul_of_pos_left _ ha)) (hn.trans_le (Nat.le_mul_of_pos_left _ hb))]
    push_cast
    ring
  have coeff (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
      E*(A:ℝ)^2+G*A*B+F*(B:ℝ)^2 = (d 0:ℝ)*(A:ℝ)^2+2*d 1*A*B+(d 2:ℝ)*(B:ℝ)^2 := by
    have lim := mixed A B ha hb
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose] at lim
    exact tendsto_nhds_unique (ray A B ha hb) (by simpa only [H] using lim)
  have c11 := coeff 1 1 (by decide) (by decide)
  have c21 := coeff 2 1 (by decide) (by decide)
  have c12 := coeff 1 2 (by decide) (by decide)
  norm_num at c11 c21 c12
  have es : E = d 0 := by linarith
  have gs : G = 2*(d 1:ℝ) := by linarith
  have fs : F = d 2 := by linarith
  exact ⟨M,L,R,C,fun a b ha hb => by simpa only [es,gs,fs,H] using formula a b ha hb⟩

set_option maxHeartbeats 1000000 in
/-- Cutting the actual paired surface by one nonzero member of bidegree
`(u,v)` gives a linear Hilbert polynomial. Its left coefficient is
`u H² + v HJ` and its right coefficient is `u HJ + v J²`. -/
theorem branchSurfaceSectionHilbert {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (u v : ℕ) (f : BiPoly 5) (hom : f ∈ coneDegreeSpace 5 (u,v))
    (nonzero : coneScaleEval D.a D.b f ≠ 0) :
    let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {f}
    ∃ (M : ℕ) (C : ℝ), ∀ a b : ℕ, M < a → M < b →
      conePieceDimension J (a,b) = (u*(d 0:ℝ)+v*d 1)*a+(u*(d 1:ℝ)+v*d 2)*b+C := by
  intro J
  let I := RingHom.ker (coneScaleEval D.a D.b)
  have col : I.colon {f} = I := by
    ext g
    rw [Submodule.mem_colon_singleton,smul_eq_mul]
    change coneScaleEval D.a D.b (g*f) = 0 ↔ coneScaleEval D.a D.b g = 0
    rw [map_mul,mul_eq_zero,or_iff_left nonzero]
  obtain ⟨M,L,R,C,poly⟩ := branchSurfaceHilbertPolynomial D dim mixed
  refine ⟨max (M+u) (M+v),(L*u+R*v-(u^2*(d 0:ℝ)+2*d 1*u*v+v^2*d 2))/2,fun a b ha hb => ?_⟩
  have au : M+u < a := (le_max_left _ _).trans_lt ha
  have bv : M+v < b := (le_max_right _ _).trans_lt hb
  have step := conePieceColonCut I (coneScaleKernelHomogeneous D.a D.b) hom ((a:ℤ),(b:ℤ))
  rw [col,Prod.mk_sub_mk,←Nat.cast_sub (R := ℤ) (by omega : u ≤ a),
    ←Nat.cast_sub (R := ℤ) (by omega : v ≤ b)] at step
  change conePieceDimension (RingHom.ker (coneScaleEval D.a D.b)) (a,b) =
    conePieceDimension J (a,b)+conePieceDimension (RingHom.ker (coneScaleEval D.a D.b))
      (((a-u : ℕ) : ℤ),((b-v : ℕ) : ℤ)) at step
  rw [coneScaleKernelDimension,coneScaleKernelDimension] at step
  have first := poly a b (by omega) (by omega)
  have previous := poly (a-u) (b-v) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : u ≤ a),Nat.cast_sub (by omega : v ≤ b)] at previous
  change (biHilbert D.a D.b a b:ℝ) = conePieceDimension J (a,b)+(biHilbert D.a D.b (a-u) (b-v):ℝ) at step
  linear_combination -step+first/2-previous/2

/-- A family with (c(n+1)) independent columns at left degree (n+k)
forces a lower bound on the left coefficient of the section polynomial. -/
theorem surfaceSectionLeftDegree {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (u v : ℕ) (f : BiPoly 5) (hom : f ∈ coneDegreeSpace 5 (u,v))
    (nonzero : coneScaleEval D.a D.b f ≠ 0) (k c : ℕ)
    (columns : ∀ n b : ℕ, (c:ℝ)*(n+1) ≤
      conePieceDimension (RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {f}) (((n+k : ℕ):ℤ),b)) :
    (c:ℝ) ≤ u*(d 0:ℝ)+v*d 1 := by
  obtain ⟨M,C,hilbert⟩ := branchSurfaceSectionHilbert D dim mixed u v f hom nonzero
  let A := (u:ℝ)*d 0+v*d 1
  let B := (u:ℝ)*d 1+v*d 2
  by_contra! h
  have gap : 0 < (c:ℝ)-A := sub_pos.mpr h
  let E := A*k+B*(M+1)+C-c
  obtain ⟨N,large⟩ := exists_nat_gt (E/((c:ℝ)-A))
  let n := M+N+1
  have enough : M < n+k := by dsimp [n]; omega
  have compare := columns n (M+1)
  rw [hilbert (n+k) (M+1) enough (Nat.lt_succ_self M)] at compare
  have compare' : (c:ℝ)*((n:ℝ)+1) ≤ A*((n:ℝ)+k)+B*((M:ℝ)+1)+C := by
    simpa only [Nat.cast_add,Nat.cast_one] using compare
  have lo : E < (n:ℝ)*((c:ℝ)-A) :=
    ((div_lt_iff₀ gap).mp large).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show N ≤ n by dsimp [n]; omega)) gap.le)
  dsimp only [E] at lo
  linarith

end
end SquareFreeQuintic
