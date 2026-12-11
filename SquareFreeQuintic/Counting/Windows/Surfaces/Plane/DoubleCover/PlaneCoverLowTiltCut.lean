/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.LowSurfaceShortLattice
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverHorizontalMenus
public import SquareFreeQuintic.Counting.Windows.Surfaces.ShortLatticeMenuWindow

/-! The plane double cover on the tilted (4,1) ray. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Matrix Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- At a fixed Segre degree cap the tilted plane-cover rows use finitely
many lists of filtered columns, uniform in both short bases. -/
theorem planeDoubleCoverLowTiltFiniteMenus (bound : ℕ) :
    ∃ menus : Finset (LowSurfaceShortLatticeMenu 4),
      ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Branch F), fullProjections D 2 →
      ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0 = 2 → projectedDegree D.a 2 1 →
      mixedVolume 2 d 1 1 ≤ bound →
      ∀ (I : Fin 3 ↪ Fin 5) (a : ℕ) (P : BiPoly 3), sectionEquation D I P a 2 → 3 ≤ a →
      ∀ U V : Matrix (Fin 5) (Fin 5) ℂ, IsUnit U.det → IsUnit V.det →
      ∃ E ∈ menus, LinearIndependent ℂ (fun j =>
        aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns j))) := by
  obtain ⟨menus,cover⟩ := planeDoubleCoverColumnFiniteCover bound
    (fun E : LowSurfaceShortLatticeMenu 4 => E.degree*4) LowSurfaceShortLatticeMenu.degree
    LowSurfaceShortLatticeMenu.count LowSurfaceShortLatticeMenu.columns LowSurfaceShortLatticeMenu.admissible
  refine ⟨menus,fun F _ _ D full d mixed left plane cap I a P row high U V hu hv => ?_⟩
  obtain ⟨lower,slope,budget⟩ := planeDoubleCoverLowTiltFixedRay D full mixed left plane I row high
  have vp : 0 < mixedVolume 2 d 1 (1/4) := (by norm_num : (0:ℝ)<55/8).trans_le lower
  obtain ⟨m,lists⟩ := (lowSurfaceShortLatticeMenus D mixed 4 (by decide) vp slope
    (fun η lo hi => by simpa only [add_zero,Nat.cast_ofNat] using budget η 0 lo hi le_rfl)).exists
  obtain ⟨E,_,ind⟩ := lists U V hu hv
  exact cover F D full d mixed left plane cap U V ⟨E,ind⟩

/-- On every low-window layer the plane double cover with paired left
degree at least three has a proper section of bounded bidegree
(4m,m) through all original integral samples in the good class. -/
theorem planeDoubleCoverLowTiltWindowCut {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ bound : ℕ) (H : ℝ) (hp : 0 < H) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ η ∈ Set.Icc (1:ℝ) 1.2501, ∀ (M : ℕ), 0 < M →
      ∀ (l b : Fin 5) (c g : Fin 4 → ℤ),
      let j := (gridLayerIndex M X (4*0.15605) 0.00001 c g:ℝ)*0.00001
      ∀ ρ : ℝ, lowWindowLayerExponents η j 1 ≤ ρ →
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
      ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Branch F), fullProjections D 2 →
      ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0 = 2 → projectedDegree D.a 2 1 → mixedVolume 2 d 1 1 ≤ bound →
      ∀ (I : Fin 3 ↪ Fin 5) (a : ℕ) (P : BiPoly 3), sectionEquation D I P a 2 → 3 ≤ a →
      ∃ m ≤ degree, ∃ Q : BiPoly 5, bidegree Q (m*4) m ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 := by
  classical
  obtain ⟨menus,cover⟩ := planeDoubleCoverLowTiltFiniteMenus bound
  refine ⟨menus.sup LowSurfaceShortLatticeMenu.degree,?_⟩
  filter_upwards [shortLatticeWindowCutOfMenus.{0,0} T θ μ H hp menus
    (fun E => E.degree*4) LowSurfaceShortLatticeMenu.degree LowSurfaceShortLatticeMenu.count
    LowSurfaceShortLatticeMenu.columns LowSurfaceShortLatticeMenu.admissible LowSurfaceShortLatticeMenu.positive
    (Set.Icc (1:ℝ) 1.2501) (fun η j => lowWindowLayerExponents η j 1) (fun E _ => by
      obtain ⟨δ,gap,margin⟩ := E.margin
      exact ⟨δ,gap,fun η h j hj => margin η j h.1 h.2 hj⟩)] with
    X cut η range M mesh l b c g j ρ threshold S prime product N base pts same regular s t n α β
    data labels ra rb heights F _ _ D full d mixed left plane cap I a P row high
  obtain ⟨E,mem,Q,degree,proper,zero⟩ := cut η range M mesh l b c g ρ threshold S prime product base pts same
    regular s t n α β data labels ra rb heights F D (cover F D full d mixed left plane cap I a P row high)
  exact ⟨E.degree,Finset.le_sup mem,Q,degree,proper,zero⟩

end
end SquareFreeQuintic
