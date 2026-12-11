/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutDegree
public import SquareFreeQuintic.Geometry.Fibres.Rulings.RulingHilbert
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutDegree
import all SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
import Mathlib.RingTheory.AlgebraTower

/-! A degree-one pencil on the coordinate hyperplane section. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Submodule
open scoped Topology
noncomputable section

private theorem pencilWords {H F G : Type} [CommRing H] [Algebra ℂ H] [Field F] [Algebra ℂ F]
    [CommRing G] [Algebra ℂ G] [Algebra F G] [IsScalarTower ℂ F G]
    (f : H →ₐ[ℂ] G) (W : Submodule ℂ H) (fg : W.FG) (one : 1 ∈ W) (t : H) (ht : t ∈ W)
    (T : F) (tr : Transcendental ℂ T) (compat : f t = algebraMap F G T)
    {b : ℕ} (a : Fin b → H) (ind : LinearIndependent F (f ∘ a))
    (M : ℕ) (bounded : ∀ i, a i ∈ W^M) (k : ℕ) :
    b*k ≤ Module.finrank ℂ (W^(M+k) : Submodule ℂ H) := by
  let U := W^(M+k)
  let word (p : Fin k × Fin b) : U := ⟨t^p.1.val*a p.2,by
    rw [show U = W^k*W^M from (congrArg (W^·) (Nat.add_comm M k)).trans (pow_add ..)]
    exact mul_mem_mul ((pow_le_pow_right' (Submodule.one_le.mpr one) p.1.isLt.le) (W.pow_mem_pow ht _)) (bounded _)⟩
  have boosted := linearIndependent_smul (powers_independent tr k) ind
  have family : LinearIndependent ℂ word := by
    apply LinearIndependent.of_comp (f.toLinearMap.comp U.subtype)
    convert boosted using 1
    funext p
    change f (t^p.1.val*a p.2) = T^p.1.val • f (a p.2)
    rw [map_mul,map_pow,compat,Algebra.smul_def,map_pow]
  have : Module.Finite ℂ U := Module.Finite.of_fg (fg.pow _)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using family.fintype_card_le_finrank

private theorem shiftedPencilSlope (b M : ℕ) :
    Tendsto (fun n : ℕ => ((b*(n-M) : ℕ):ℝ)/n) atTop (𝓝 (b:ℝ)) := by
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => (b:ℝ) - ((b:ℝ)*M)*(n:ℝ)⁻¹) atTop (𝓝 (b:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (b:ℝ))).sub (inv.const_mul ((b:ℝ)*M))
  apply lim.congr'
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (0:ℕ)] with n hm hn
  rw [Nat.cast_mul,Nat.cast_sub hm]
  field_simp

/-- The generic algebra of a linear pencil on a surface hyperplane
section has dimension at most e over the parameter field. Every element
is represented, up to a nonzero scalar in that field, by a section
element. No flatness over every closed pencil value is required. -/
theorem fibreBoundaryPencilRank {A H F G : Type} [CommRing A] [CommRing H] [Algebra ℂ A] [Algebra ℂ H]
    [Field F] [Algebra ℂ F] [CommRing G] [Algebra ℂ G] [Algebra F G] [IsScalarTower ℂ F G]
    (V : Submodule ℂ A) (fg : V.FG) (one : 1 ∈ V) (e : ℕ)
    (surface : Tendsto (fun n : ℕ => 2*(Module.finrank ℂ (V^n : Submodule ℂ A):ℝ)/(n:ℝ)^2) atTop (𝓝 (e:ℝ)))
    (q : A →ₐ[ℂ] H) (x : A) (hx : x ∈ V) (regular : Function.Injective (x*·)) (zero : q x = 0)
    (f : H →ₐ[ℂ] G) (t : H) (T : F) (tr : Transcendental ℂ T) (compat : f t = algebraMap F G T)
    (cover : ∀ z : G, ∃ a : H, ∃ s : Fˣ, f a = s • z) :
    let W := V.map q.toLinearMap
    t ∈ W → (∀ a : H, ∃ M : ℕ, a ∈ W^M) →
      Module.Finite F G ∧ Module.finrank F G ≤ e := by
  intro W ht known
  have w1 : (1:H) ∈ W := ⟨1,one,map_one q⟩
  have wfg : W.FG := fg.map _
  have independentBound {b : ℕ} (z : Fin b → G) (ind : LinearIndependent F z) : b ≤ e := by
    choose a s eqn using fun i => cover (z i)
    have ia : LinearIndependent F (f ∘ a) := (funext eqn : f ∘ a = fun i => s i • z i) ▸ ind.units_smul s
    choose d ds using fun i => known (a i)
    let M := ∑ i, d i
    have bd (i : Fin b) : a i ∈ W^M :=
      pow_le_pow_right' (Submodule.one_le.mpr w1) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (ds i)
    let D (n : ℕ) := Module.finrank ℂ (V^n : Submodule ℂ A)
    let h (n : ℕ) := b*(n-M)
    have step (n : ℕ) : D n + h (n+1) ≤ D (n+1) := by
      have diff := cutDimensionStep V fg q x 1 n (by simpa using hx) regular zero
      rw [Nat.add_comm 1 n] at diff
      apply le_trans _ diff
      apply Nat.add_le_add_left
      by_cases hm : M ≤ n+1
      · have lower := pencilWords f W wfg w1 t ht T tr compat a ia M bd (n+1-M)
        rw [show M+(n+1-M) = n+1 by omega] at lower
        exact lower
      · simp [h,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hm)]
    exact_mod_cast rulingLeadingLower D h b e step (shiftedPencilSlope b M) surface
  have rk : Module.rank F G ≤ e := by
    by_contra! bad
    obtain ⟨z,ind⟩ := (Module.le_rank_iff (R := F) (M := G) (n := e+1)).mp
      (by simpa only [Nat.cast_succ] using Cardinal.natCast_add_one_le_iff.mpr bad)
    have := independentBound z ind
    omega
  have : Module.Finite F G := Module.finite_of_rank_le_nat rk
  exact ⟨this,by exact_mod_cast (show ((Module.finrank F G : ℕ):Cardinal) ≤ e by rwa [Module.finrank_eq_rank])⟩

end
end SquareFreeQuintic
