/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.PlaneRelativeGrid
public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneUnitQuarticDeterminant

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix MvPolynomial Metric Finset
noncomputable section
universe u

/-- On an actual integral direction cell the exceptional quartic relation
gives the same savings for all five-pair columns. The chart pivot and
the branch can depend on the cell. The base point need only be balanced. -/
theorem planeUnitQuarticFilteredGrid {ℓ : ℕ} (nonempty : 0<ℓ) (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (B : ℝ) (bound : 1 ≤ B) (U : Matrix (Fin 5) (Fin 5) ℂ)
    (j₀ : Fin 5) (ne : (0:Fin 5)≠j₀) (order : Fin ℓ → ℕ) (P : Fin ℓ → BiPoly 5)
    (l b : ℕ) (degree : ∀ j, bidegree (pairedBoundarySection θ 0 j₀^(order j)*P j) l b)
    (w ξ : ℝ) (wp : 0<w) (left : 0≤ξ) (right : ξ<1) :
    let z := 1-ξ
    let c := (z+3*w)/(2*z*w^2)
    let saving := (c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2)
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (mesh : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), D.θ=θ → fullProjections D 2 → ∀ m : PlaneBranchPencilModel D, m.l=4 → 2 ≤ m.v →
      ∀ (V : Matrix (Fin 5) (Fin 5) ℂ) (base : Fin 4 → ℝ), BalancedDirection U B base →
      ∀ pts : Fin ℓ → PairedDirectionPoint U V D.θ B,
        (∀ i, directionGridCell mesh (pts i).left=directionGridCell mesh base) →
        (∀ i,0≤(pts i).z ∧ (pts i).z≤1/X) →
        (∀ i,Sum.elim (U.mulVec (integralDirection (pts i).left)) (V.mulVec (integralDirection (pts i).right))
          ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) →
        ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _) (pairedBoundarySection θ 0 j₀^(order j)*P j)).det‖ ≤
          C*X^(-(ξ*(∑ j,order j : ℕ)+saving)) := by
  intro z c saving
  let S := closedBall (0 : Option (Fin 2) → ℂ) (max 1 (B^2))
  let Q (j) := map (C : ℂ →+* MvPolynomial (Option (Fin 2)) ℂ) (P j)
  have spec (p : Option (Fin 2) → ℂ) (j) : map (eval p) (Q j)=P j := by
    ext t; simp [Q,coeff_map]
  have factor (p : Option (Fin 2) → ℂ) (j) :
      map (eval p) (planeFilteredColumn θ j₀ (order j) (Q j))=pairedBoundarySection θ 0 j₀^(order j)*P j := by
    simp only [planeFilteredColumn,map_mul,map_pow,spec]
    congr 2
    ext t; simp [coeff_map]
  have zp : 0<z := sub_pos.mpr right
  obtain ⟨r,E,rp,ep,upper⟩ := planeUnitQuarticFilteredDeterminant.{u} nonempty θ distinct j₀ ne order B bound
    (fun j => MvPolynomial.X (some j)) (MvPolynomial.X none) Q S (isCompact_closedBall ..) l b
    (fun p _ j => factor p j ▸ degree j) w z wp zp
  obtain ⟨C₀,cp,chart⟩ := planeRelativeGridBox U B bound
  have dilation : ∀ᶠ T : ℝ in atTop, 1≤T ∧ C₀/r≤T^w ∧ 2≤T^z := (eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop wp).eventually_ge_atTop (C₀/r)).and ((tendsto_rpow_atTop zp).eventually_ge_atTop 2))
  obtain ⟨T,one,space,time⟩ := dilation.exists
  have tp := zero_lt_one.trans_le one
  refine ⟨E*T^saving,mul_pos ep (Real.rpow_pos_of_pos tp _),?_⟩
  filter_upwards [eventually_ge_atTop T] with X big mesh size F _ _ D roots full m quartic high V base balanced pts cells times point
  have hx := one.trans big
  have xp := zero_lt_one.trans_le hx
  have y : 1≤X/T := (one_le_div tp).mpr big
  let a (x) := U.mulVec (integralDirection x)
  let s (j : Fin 2) := a base (m.idx j.succ)/a base (m.idx 0)
  have sample (i j) := chart (m.idx (Fin.succ j)) (m.idx 0) (pts i).left base (pts i).leftBalance balanced mesh X w hx size (cells i)
  choose v coords err using fun i j => (sample i j).2.2
  let p : Option (Fin 2) → ℂ := Option.elim' ((X^(-ξ):ℝ):ℂ) s
  have mem : p∈S := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left ..))]
    intro j
    cases j with
    | none =>
      change ‖((X^(-ξ):ℝ):ℂ)‖≤_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos xp _)]
      exact (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr left)).trans (le_max_left ..)
    | some j => exact ((sample ⟨0,nonempty⟩ j).2.1).trans (le_max_right ..)
  let v' (i) : Option (Fin 2) → ℂ := Option.elim' ((X^ξ*(pts i).z : ℝ):ℂ) (v i)
  have inc (i) : ((pts i).z:ℂ)=eval p (MvPolynomial.X none)*v' i none := by
    simp only [eval_X]
    change _= ((X^(-ξ):ℝ):ℂ)*(↑(X^ξ*(pts i).z):ℂ)
    norm_cast
    rw [←mul_assoc,←Real.rpow_add xp,neg_add_cancel,Real.rpow_zero,one_mul]
  have changeScale (q : ℝ) : (X/T)^(-q)=T^q*X^(-q) := by
    rw [Real.div_rpow xp.le tp.le,Real.rpow_neg tp.le,div_inv_eq_mul,mul_comm]
  have within (i j) : ‖v' i j‖≤Option.elim' (1/2) (fun _ => r) j*(X/T)^(-Option.elim' z (fun _ : Fin 2 => w) j) := by
    cases j with
    | some j =>
      change ‖v i j‖≤r*(X/T)^(-w)
      rw [changeScale,←mul_assoc]
      exact (err i j).trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ rp).mp space |>.trans_eq (mul_comm ..))
        (Real.rpow_nonneg xp.le _))
    | none =>
      change ‖((X^ξ*(pts i).z:ℝ):ℂ)‖≤1/2*(X/T)^(-z)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg xp.le _) (times i).1),changeScale,←mul_assoc]
      calc
        _ ≤ X^ξ*(1/X) := mul_le_mul_of_nonneg_left (times i).2 (Real.rpow_nonneg xp.le _)
        _ = X^(-z) := by rw [show -z=ξ-1 by dsimp [z]; ring,Real.rpow_sub xp,Real.rpow_one]; ring
        _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg xp.le _) (by linarith)
  have det := upper F D roots full m quartic high (X/T) y p mem U V pts v' point
    (fun i j => by simpa only [eval_X,p,v',s,a,Option.elim'_some] using coords i j) inc within
  have total : (∏ j, ‖(eval p (MvPolynomial.X none))^(order j)‖) = X^(-ξ*(∑ j,order j : ℕ)) := by
    simp only [eval_X,p,Option.elim'_none,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos xp _)]
    simp only [Nat.cast_sum,mul_sum,Real.rpow_sum_of_pos xp,Real.rpow_mul_natCast xp.le]
  rw [total] at det
  simp only [factor] at det
  change _ ≤ X^(-ξ*(∑ j,order j : ℕ))*E*(X/T)^(-saving) at det
  apply det.trans_eq
  rw [changeScale,neg_add,neg_mul,Real.rpow_add xp]
  ring

end
end SquareFreeQuintic
