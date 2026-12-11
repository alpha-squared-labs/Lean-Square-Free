/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Length
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic

/-! Comparing the adic colength of a finite birational algebra with that of its base. -/

@[expose] public section
namespace SquareFreeQuintic
open LinearMap Submodule
open scoped nonZeroDivisors
noncomputable section

private theorem finiteFractionSubalgebraEmbedding {A K : Type} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (B : Subalgebra A K) [Module.Finite A B] :
    ∃ g : B →ₗ[A] A, Function.Injective g := by
  let S := B.toSubmodule
  have fg : S.FG := Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite A B))
  obtain ⟨c,hc,contained⟩ := FractionalIdeal.isFractional_of_fg (S := A⁰) fg
  have values (b : B) : ∃ a : A, algebraMap A K a = c • (b : K) := contained b b.property
  choose value hv using values
  have hinj := IsFractionRing.injective A K
  let g : B →ₗ[A] A :=
    { toFun := value
      map_add' := fun b d => hinj (by
        rw [hv (b+d),map_add,hv b,hv d]
        change c • ((b : K)+(d : K)) = c • (b : K)+c • (d : K)
        rw [smul_add])
      map_smul' := fun a b => hinj (by
        change algebraMap A K (value (a • b)) = algebraMap A K (a*value b)
        rw [hv (a • b),map_mul,hv b]
        change c • (a • (b : K)) = algebraMap A K a * (c • (b : K))
        simp only [Algebra.smul_def]
        ring) }
  refine ⟨g,fun b d eq => ?_⟩
  have equal : c • (b : K) = c • (d : K) := (hv b).symm.trans ((congrArg (algebraMap A K) eq).trans (hv d))
  rw [Algebra.smul_def,Algebra.smul_def] at equal
  exact Subtype.ext (mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)) equal)

/-- After one bounded shift, the parameter-power colength on any finite
subalgebra of the fraction field is bounded by the original colength.
Both lengths are computed over the original ring. -/
theorem fibreCentreFiniteBirationalColength {A K : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] (B : Subalgebra A K) [Module.Finite A B] (I : Ideal A) :
    ∃ k : ℕ, ∀ n : ℕ, Module.length A (B ⧸ ((I.map (algebraMap A B))^n : Ideal B)) ≤
      Module.length A (A ⧸ I^(n+k)) := by
  obtain ⟨g,inj⟩ := finiteFractionSubalgebraEmbedding B
  let L : Ideal A := g.range
  obtain ⟨k,artinRees⟩ := I.exists_pow_inf_eq_pow_smul (L : Submodule A A)
  refine ⟨k,fun n => ?_⟩
  let H := (I.map (algebraMap A B))^n
  let Q := I^(n+k)
  have mapped : (H.restrictScalars A).map g = I^n • (L : Submodule A A) := by
    rw [show H = (I^n).map (algebraMap A B) from (Ideal.map_pow (algebraMap A B) I n).symm,
      ←Ideal.smul_top_eq_map,Submodule.map_smul'',Submodule.map_top]
  let q := Q.mkQ.comp g
  have kerLe : q.ker ≤ H.restrictScalars A := by
    intro x hx
    have gx : g x ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hx
    have deep : g x ∈ I^(n+k) • (⊤ : Submodule A A) ⊓ L := by
      rw [Ideal.smul_eq_mul,Ideal.mul_top]
      exact ⟨gx,LinearMap.mem_range_self g x⟩
    rw [artinRees (n+k) (Nat.le_add_left k n),Nat.add_sub_cancel] at deep
    have member : g x ∈ (H.restrictScalars A).map g := by
      rw [mapped]
      exact Submodule.smul_mono le_rfl inf_le_right deep
    obtain ⟨y,hy,eq⟩ := Submodule.mem_map.mp member
    exact inj eq ▸ hy
  change Module.length A (B ⧸ H.restrictScalars A) ≤ _
  calc
    _ ≤ Module.length A (B ⧸ q.ker) :=
      Module.length_le_of_surjective (Submodule.factor kerLe) (Submodule.factor_surjective kerLe)
    _ = Module.length A q.range := q.quotKerEquivRange.length_eq
    _ ≤ _ := Module.length_le_of_injective _ (Submodule.subtype_injective _)

end
end SquareFreeQuintic
