/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldBilinearWindow

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

private theorem cubicBudget {V height cap w v q : ℝ} (vh : 0 < V) (wh : 0 < w)
    (vp : 0 < v) (qp : 0 < q) (cubeV : v^3 < V) (cubeQ : q^3 < 1/w)
    (cost : height ≤ cap) (strict : (4/3:ℝ)*cap < v*(w*q)) (γ : ℝ) :
    jointThreshold 3 V height 0 γ w w < 0 := by
  have root (x y : ℝ) (xp : 0 < x) (yp : 0 < y) (cube : x^3 < y) : x < y^(1/(3:ℝ)) := by
    rw [one_div,Real.lt_rpow_inv_iff_of_pos xp.le yp.le (by norm_num)]
    exact_mod_cast cube
  have vr := root _ _ vp vh cubeV
  have qr := root _ _ qp (one_div_pos.mpr wh) cubeQ
  simp only [jointThreshold,Nat.cast_ofNat,zero_mul,sub_zero,sub_lt_zero]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos vh _)).mpr
  calc
    _ ≤ (4/3:ℝ)*cap := by linarith
    _ < v*(w*q) := strict
    _ ≤ V^(1/(3:ℝ))*(w*(1/w)^(1/(3:ℝ))) := by gcongr
    _ = _ := mul_comm ..

/-- At xi = 0 the height minus the real saving is strictly negative
on both birational (1,1) rows. All root comparisons are
proved by cubing rational bounds in the ordered real field. -/
theorem threefoldBilinearWindowBudgets (height γ : ℝ) :
    (height ≤ (1/2+1/50000:ℝ) →
      jointThreshold 3 (pairedVolume 3 1 1 1 (1/2)) height 0 γ 0.15605 0.15605 < 0) ∧
    (height ≤ ((1.4851+2.0302)/5:ℝ) →
      jointThreshold 3 (pairedVolume 3 1 1 1 1) height 0 γ (19/125) (19/125) < 0) := by
  constructor <;> intro upper
  · exact cubicBudget (v := 49/20) (q := 9/5) (by norm_num [pairedVolume]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [pairedVolume]) (by norm_num) upper (by norm_num) γ
  · exact cubicBudget (v := 7/2) (q := 9/5) (by norm_num [pairedVolume]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [pairedVolume]) (by norm_num) upper (by norm_num) γ

private theorem originalPrimitiveBlock {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (a : 𝓞 K) (axis : Fin 5) (ha : a ≠ 0) (hx : integralGridAxis T a = axis) :
    ∃ (c : ℤ) (u : PrimitiveGridBlock), ∀ z, c*u.val z = T.coord a (Equiv.swap 0 axis z) := by
  have nonzero : (fun z => T.coord a (Equiv.swap 0 axis z)) ≠ 0 := by
    intro zero
    apply integralGridAxisNeZero T a ha
    simpa [hx] using congrFun zero 0
  obtain ⟨c,_,u,rep⟩ := primitiveGridLift _ nonzero
  exact ⟨c,u,fun z => (rep z).symm⟩

/-- Both numerical rows cut the entire balanced grid cell without further
congruence subdivision: take the empty prime set in the integer norm
comparison after checking its strict real margin. -/
theorem threefoldBilinearCellCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo w H J B : ℝ) (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5)
    (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) (j : Fin 4) (diff : 0 ≠ j) :
    let t := (b:ℝ)/a
    let height := (hi+t*(5-2*lo))/5
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    ((t=1/2 ∧ w=0.15605 ∧ height ≤ 1/2+1/50000) ∨
      (t=1 ∧ w=19/125 ∧ height ≤ (1.4851+2.0302)/5)) →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, birationalSection Z I P 1 1 →
      ∀ (M μ n₀ : ℕ) (α₀ β₀ : 𝓞 K), X^w ≤ (M:ℝ) → X ≤ n₀ → balancedIntegralInput T θ μ B (n₀,α₀,β₀) →
      integralGridAxis T α₀ = left → integralGridAxis T β₀ = right →
      ∀ {N : ℕ} (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      (∀ i, X ≤ n i ∧ balancedIntegralInput T θ μ B (n i,α i,β i)) →
      (∀ i, integralGridAxis T (α i) = left ∧ integralGridAxis T (β i) = right) →
      (∀ i, directionGridCell M (integralGridDirection T (α i) left) = directionGridCell M (integralGridDirection T α₀ left)) →
      (∀ i, Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i)) ∈
        zeroLocus ℂ (imageIdeal Z (Function.Embedding.refl _))) →
      (∀ i, ∀ τ : K →ₐ[ℚ] ℂ, 0 < ‖τ (α i:K)‖ ∧ 0 < ‖τ (β i:K)‖ ∧
        ‖τ (α i:K)‖ ≤ H*X^(hi/5) ∧ ‖τ (β i:K)‖ ≤ J*X^((5-2*lo)/5)) →
      ∃ Q : BiPoly 5, bidegree Q (m*a) (m*b) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))) Q = 0 := by
  intro t height ref row
  have wp : 0 < w := by rcases row with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> norm_num
  have strict : jointThreshold 3 (pairedVolume 3 1 1 1 t) height 0 (filtrationMean (pairedVolume 3 1 1) t) w w < 0 := by
    rcases row with ⟨tval,rfl,hh⟩ | ⟨tval,rfl,hh⟩
    · rw [tval]; exact (threefoldBilinearWindowBudgets height _).1 hh
    · rw [tval]; exact (threefoldBilinearWindowBudgets height _).2 hh
  filter_upwards [threefoldBilinearWindowSection.{u} T θ model bound a b ha hb hi lo 0 w 0 H J B
    le_rfl zero_lt_one wp hH hJ hB left right I axis j diff] with m cut
  filter_upwards [cut] with X cutX F _ _ Z roots full d mixed bounded P sec M μ n₀ α₀ β₀ mesh start anchor ax bx
    N n α β inp axes cell points heights
  let τ := RingHom.equivRatAlgHom K ℂ (T.σ 0)
  have ne (a' : 𝓞 K) (pos : 0 < ‖τ (a':K)‖) : a' ≠ 0 := by rintro rfl; simp at pos
  choose c u repA using fun i => originalPrimitiveBlock T (α i) left (ne _ (heights i τ).1) (axes i).1
  choose g v repB using fun i => originalPrimitiveBlock T (β i) right (ne _ (heights i τ).2.1) (axes i).2
  let base : PrimitiveGridBlock := ⟨fun _ => 1,by decide⟩
  exact cutX F Z roots full d mixed bounded P sec strict ∅ (by simp) (by simp) (base,base)
    (fun i => (u i,v i)) (by simp [pairedResidueClass]) (by simp) M μ n₀ α₀ β₀ mesh start anchor ax bx n α β
    inp axes cell points heights c g repA repB

end
end SquareFreeQuintic
