/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.RingTheory.KoszulComplex.Basis
public import Mathlib.RingTheory.Filtration
import Mathlib.Tactic

/-! Exactness of the high parameter-power subcomplex in the local multiplicity calculation. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter TauCeti Submodule LinearMap
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- A Koszul boundary raises the filtration by the ideal of the parameters by one. -/
theorem fibreBoundaryKoszulRaises {ι : Type} [Fintype ι] (b : Module.Basis ι R M) (φ : Module.Dual R M)
    (i n : ℕ) :
    Submodule.map (koszulDifferential φ i) (φ.range^n • ⊤) ≤ φ.range^(n+1) • ⊤ := by
  rw [Submodule.map_smul'',Submodule.map_top,pow_succ,mul_smul]
  apply smul_mono_right
  rintro _ ⟨z,rfl⟩
  rw [b.koszulDifferential_eq_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ⟨b j,rfl⟩ trivial

/-- In positive degree every cycle of sufficiently high parameter order has a
primitive of order at least one less. No regular-sequence assumption is needed. -/
theorem fibreBoundaryKoszulHighCycles [IsNoetherianRing R] [Module.Finite R M]
    (φ : Module.Dual R M) (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, φ.range^(n+1) • ⊤ ⊓ (koszulDifferential φ i).ker ≤
      Submodule.map (koszulDifferential φ (i+1)) (φ.range^n • ⊤) := by
  let I : Ideal R := φ.range
  let d := koszulDifferential φ i
  obtain ⟨c,stable⟩ := (I.stableFiltration_stable (⊤ : Submodule R _)).inter_right
    (F' := I.trivialFiltration d.ker)
  filter_upwards [eventually_ge_atTop c] with n hn
  change I^(n+1) • ⊤ ⊓ d.ker ≤ _
  rw [←show I • (I^n • ⊤ ⊓ d.ker) = I^(n+1) • ⊤ ⊓ d.ker from stable n hn]
  apply Submodule.smul_le.mpr
  rintro _ ⟨v,rfl⟩ z ⟨order,cycle⟩
  refine ⟨ExteriorAlgebra.wedgeLeft v (i+1) z,Submodule.smul_top_le_comap_smul_top _ _ order,?_⟩
  have eqn := LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add φ v i) z
  simpa only [LinearMap.add_apply,LinearMap.comp_apply,show koszulDifferential φ i z=0 from cycle,
    map_zero,zero_add,LinearMap.smul_apply,LinearMap.id_apply] using eqn

/-- The degree-zero term has the same lifting property in every positive
parameter order, including when all parameters vanish. -/
theorem fibreBoundaryKoszulHighZero (φ : Module.Dual R M) (n : ℕ) :
    φ.range^(n+1) • ⊤ ≤ Submodule.map (koszulDifferential φ 0) (φ.range^n • ⊤) := by
  rw [pow_succ',mul_smul]
  apply Submodule.smul_le.mpr
  rintro _ ⟨v,rfl⟩ z order
  refine ⟨ExteriorAlgebra.wedgeLeft v 0 z,Submodule.smul_top_le_comap_smul_top _ _ order,?_⟩
  exact LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero φ v) z

end
end SquareFreeQuintic
