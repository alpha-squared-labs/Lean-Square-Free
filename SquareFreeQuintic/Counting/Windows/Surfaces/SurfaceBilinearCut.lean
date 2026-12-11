/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.SurfaceBilinearMenus
public import SquareFreeQuintic.Counting.Windows.Surfaces.ShortLatticeMenuWindow

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Module Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- All paired grid layers of the birational (1,1) surface row admit
a proper cut, with its degree bound fixed before the branch. -/
theorem bilinearSurfaceWindowCut {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ : ℕ) (H : ℝ) (hp : 0<H) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η : ℝ) (M : ℕ), 0<M →
      ∀ (l b : Fin 5) (c g : Fin 4 → ℤ),
      let j := (gridLayerIndex M X (4*0.15605) 0.00001 c g:ℝ)*0.00001
      ∀ ρ : ℝ, 0.0837+j≤ρ →
      ∀ (S : Finset ℕ) (prime : ∀ p∈S,p.Prime), X^ρ≤((∏ p∈S,p:ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i,pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p∈S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := 2) (k := 6) p base pts) →
      ∀ (s t : Fin N → ℤ) (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      (∀ i,α i≠0 ∧ β i≠0 ∧ α i^2*β i=(μ:𝓞 K)*((n i:𝓞 K)-θ)) →
      (∀ i,integralGridLabel T M (n i,α i,β i)=((l,b),c,g)) →
      (∀ i z,s i*(pts i).1.val z=T.coord (α i) (Equiv.swap 0 l z)) →
      (∀ i z,t i*(pts i).2.val z=T.coord (β i) (Equiv.swap 0 b z)) →
      (∀ i z, ‖T.σ z (α i:K)‖≤H*X^(η/5) ∧ ‖T.σ z (β i:K)‖≤H*X^((5-2*η)/5)) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), fullProjections D 2 →
      ∀ (ι : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D ι P 1 1 →
      ∃ m≤degree, ∃ Q : BiPoly 5, bidegree Q (m*2) m ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 := by
  classical
  obtain ⟨menus,cover⟩ := bilinearSurfaceFiniteMenus.{u}
  refine ⟨menus.sup HorizontalSurfaceMenu.degree,?_⟩
  filter_upwards [horizontalWindowCutOfMenus.{u} T θ μ H hp menus] with X cut η M mesh l b c g j ρ threshold
    S prime product N base pts same regular s t n α β data labels ra rb heights F _ _ D full ι P sec
  exact cut η M mesh l b c g ρ threshold S prime product base pts same regular s t n α β data labels
    ra rb heights F D (cover F D full ι P sec)

end
end SquareFreeQuintic
