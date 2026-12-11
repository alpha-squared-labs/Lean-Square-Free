/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeSection
public import SquareFreeQuintic.Counting.Grids.ReducedIntegralGrid

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Module Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u v

/-- A finite collection of filtered short-coordinate lists supplies one
starting scale for every covered branch, grid layer, and good class. -/
theorem shortLatticeWindowCutOfDimensionAt (r : ℕ) (hr : 0 < r)
    {K : Type} [Field K] [NumberField K] {I : Type v}
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ : ℕ) (H : ℝ) (hp : 0 < H)
    (menus : Finset I) (A B count : I → ℕ)
    (columns : (E : I) → Fin (count E) → FilteredSectionIndex 5 (A E) (B E))
    (admissible : ∀ E i, columns E i ∈ filteredSectionMenu 5 (A E) (B E))
    (positive : ∀ E, 0 < count E) (ω τ : ℝ) (hω : 0 ≤ ω) (hτ : 0 < τ)
    (heights : Set ℝ) (cutoff : ℝ → ℝ → ℝ)
    (budget : ∀ E ∈ menus, ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ heights, ∀ j : ℝ, 0 ≤ j → j ≤ ω/5 →
      shortLatticeColumnExponent (count E) (A E) (B E) (∑ i,((columns E i).1.val:ℝ))
        ((η-ω)/5+j+τ) ((5-2*η-ω)/5+j+τ)+δ ≤ cutoff η j*monomialWeight r (count E)) :
    ∀ᶠ X : ℝ in atTop, ∀ η ∈ heights, ∀ (M : ℕ), 0<M →
      ∀ (l b : Fin 5) (c g : Fin 4 → ℤ),
      let j := (gridLayerIndex M X ω τ c g:ℝ)*τ
      ∀ ρ : ℝ, cutoff η j≤ρ →
      ∀ (S : Finset ℕ) (prime : ∀ p∈S,p.Prime), X^ρ≤((∏ p∈S,p:ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i,pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p∈S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := 8-r) p base pts) →
      ∀ (s t : Fin N → ℤ) (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      (∀ i,α i≠0 ∧ β i≠0 ∧ α i^2*β i=(μ:𝓞 K)*((n i:𝓞 K)-θ)) →
      (∀ i,integralGridLabel T M (n i,α i,β i)=((l,b),c,g)) →
      (∀ i z,s i*(pts i).1.val z=T.coord (α i) (Equiv.swap 0 l z)) →
      (∀ i z,t i*(pts i).2.val z=T.coord (β i) (Equiv.swap 0 b z)) →
      (∀ i z, ‖T.σ z (α i:K)‖≤H*X^(η/5) ∧ ‖T.σ z (β i:K)‖≤H*X^((5-2*η)/5)) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ U V : Matrix (Fin 5) (Fin 5) ℂ, IsUnit U.det → IsUnit V.det →
        ∃ E∈menus, LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b)
          (shortFilteredPolynomial 1 1 U V (columns E j)))) →
      ∃ E ∈ menus, ∃ Q : BiPoly 5, bidegree Q (A E) (B E) ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 := by
  classical
  obtain ⟨basis,C,_,height⟩ := reducedIntegralPairedHeights T H hp
  choose δ gap margin using budget
  filter_upwards [eventually_gt_atTop (1:ℝ),(eventually_all_finset menus.attach).mpr
    (fun E _ => shortLatticeSectionOfDimension.{u} r hr T θ μ C (positive E) (columns E) (admissible E)
      (δ E E.property) (gap E E.property))] with
    X big cuts η heightMem M mesh l b c g j ρ threshold
    S prime product N base pts same regular s t n α β data labels ra rb heights F _ _ D cover
  let left := basis M c
  let right := basis M g
  obtain ⟨E,mem,ind⟩ := cover _ _
    (shortConjugateMatrixUnit T l left) (shortConjugateMatrixUnit T b right)
  have bounds (i : Fin N) := (height M X ω τ η (5-2*η) (n i) (α i) (β i)
    mesh big hω hτ (data i).1 (data i).2.1 (fun z => (heights i z).1)
    (fun z => (heights i z).2)).2.2
  have axes (i) : integralGridAxis T (α i)=l ∧ integralGridAxis T (β i)=b :=
    Prod.ext_iff.mp (congrArg Prod.fst (labels i))
  have coords (i) (z : Fin 5) :
      |(left.repr (fun k => T.coord (α i) (Equiv.swap 0 l k)) z:ℝ)|≤C*X^((η-ω)/5+j+τ) ∧
      |(right.repr (fun k => T.coord (β i) (Equiv.swap 0 b k)) z:ℝ)|≤C*X^((5-2*η-ω)/5+j+τ) := by
    have va : integralGridVector T (α i) = fun k => T.coord (α i) (Equiv.swap 0 l k) :=
      funext fun k => by simp only [integralGridVector,(axes i).1]
    have vb : integralGridVector T (β i) = fun k => T.coord (β i) (Equiv.swap 0 b k) :=
      funext fun k => by simp only [integralGridVector,(axes i).2]
    simpa only [labels i,va,vb,left,right,j] using bounds i z
  have layer : 0 ≤ j := by dsimp [j]; positivity
  have upper : j ≤ ω/5 := by
    have index := (gridLayerIndex_spec M big hω hτ c g).1
    have cap := ((Nat.cast_le (α := ℝ)).mpr index).trans (Nat.floor_le (div_nonneg (by positivity) hτ.le))
    exact (le_div_iff₀ hτ).mp cap
  have valid := (margin E mem η heightMem j layer upper).trans (mul_le_mul_of_nonneg_right threshold (Nat.cast_nonneg _))
  let label : menus := ⟨E,mem⟩
  exact ⟨E,mem,cuts label (mem_attach menus label) _ _ ρ valid S prime product base pts same regular l b left right
    s t n α β data ra rb (fun i k => (coords i k).1) (fun i k => (coords i k).2) F D ind⟩

/-- The low- and middle-window short-coordinate bound. -/
theorem shortLatticeWindowCutOfDimension (r : ℕ) (hr : 0 < r)
    {K : Type} [Field K] [NumberField K] {I : Type v}
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ : ℕ) (H : ℝ) (hp : 0 < H)
    (menus : Finset I) (A B count : I → ℕ)
    (columns : (E : I) → Fin (count E) → FilteredSectionIndex 5 (A E) (B E))
    (admissible : ∀ E i, columns E i ∈ filteredSectionMenu 5 (A E) (B E))
    (positive : ∀ E, 0 < count E) (heights : Set ℝ) (cutoff : ℝ → ℝ → ℝ)
    (budget : ∀ E ∈ menus, ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ heights, ∀ j : ℝ, 0 ≤ j →
      shortLatticeColumnExponent (count E) (A E) (B E) (∑ i,((columns E i).1.val:ℝ))
        (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)+δ ≤ cutoff η j*monomialWeight r (count E)) :
    ∀ᶠ X : ℝ in atTop, ∀ η ∈ heights, ∀ (M : ℕ), 0<M →
      ∀ (l b : Fin 5) (c g : Fin 4 → ℤ),
      let j := (gridLayerIndex M X (4*0.15605) 0.00001 c g:ℝ)*0.00001
      ∀ ρ : ℝ, cutoff η j≤ρ →
      ∀ (S : Finset ℕ) (prime : ∀ p∈S,p.Prime), X^ρ≤((∏ p∈S,p:ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i,pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p∈S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := 8-r) p base pts) →
      ∀ (s t : Fin N → ℤ) (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      (∀ i,α i≠0 ∧ β i≠0 ∧ α i^2*β i=(μ:𝓞 K)*((n i:𝓞 K)-θ)) →
      (∀ i,integralGridLabel T M (n i,α i,β i)=((l,b),c,g)) →
      (∀ i z,s i*(pts i).1.val z=T.coord (α i) (Equiv.swap 0 l z)) →
      (∀ i z,t i*(pts i).2.val z=T.coord (β i) (Equiv.swap 0 b z)) →
      (∀ i z, ‖T.σ z (α i:K)‖≤H*X^(η/5) ∧ ‖T.σ z (β i:K)‖≤H*X^((5-2*η)/5)) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ U V : Matrix (Fin 5) (Fin 5) ℂ, IsUnit U.det → IsUnit V.det →
        ∃ E∈menus, LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b)
          (shortFilteredPolynomial 1 1 U V (columns E j)))) →
      ∃ E ∈ menus, ∃ Q : BiPoly 5, bidegree Q (A E) (B E) ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 := by
  apply shortLatticeWindowCutOfDimensionAt r hr T θ μ H hp menus A B count columns admissible positive
    (4*0.15605) 0.00001 (by norm_num) (by norm_num) heights cutoff
  intro E mem
  obtain ⟨δ,dp,finite⟩ := budget E mem
  refine ⟨δ,dp,fun η hη j j0 _ => ?_⟩
  simpa only [leftWindowGridWeight,add_right_comm _ (0.00001:ℝ) j] using finite η hη j j0

/-- A finite menu for the good classes of two-dimensional parents. -/
theorem shortLatticeWindowCutOfMenus {K : Type} [Field K] [NumberField K] {I : Type v}
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ : ℕ) (H : ℝ) (hp : 0 < H)
    (menus : Finset I) (A B count : I → ℕ)
    (columns : (E : I) → Fin (count E) → FilteredSectionIndex 5 (A E) (B E))
    (admissible : ∀ E i, columns E i ∈ filteredSectionMenu 5 (A E) (B E))
    (positive : ∀ E, 0 < count E) (heights : Set ℝ) (cutoff : ℝ → ℝ → ℝ)
    (budget : ∀ E ∈ menus, ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ heights, ∀ j : ℝ, 0 ≤ j →
      shortLatticeColumnExponent (count E) (A E) (B E) (∑ i,((columns E i).1.val:ℝ))
        (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)+δ ≤ cutoff η j*monomialWeight 2 (count E)) :
    ∀ᶠ X : ℝ in atTop, ∀ η ∈ heights, ∀ (M : ℕ), 0<M →
      ∀ (l b : Fin 5) (c g : Fin 4 → ℤ),
      let j := (gridLayerIndex M X (4*0.15605) 0.00001 c g:ℝ)*0.00001
      ∀ ρ : ℝ, cutoff η j≤ρ →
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
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ U V : Matrix (Fin 5) (Fin 5) ℂ, IsUnit U.det → IsUnit V.det →
        ∃ E∈menus, LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b)
          (shortFilteredPolynomial 1 1 U V (columns E j)))) →
      ∃ E ∈ menus, ∃ Q : BiPoly 5, bidegree Q (A E) (B E) ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 :=
  shortLatticeWindowCutOfDimension.{u,v} 2 (by decide) T θ μ H hp menus A B count
    columns admissible positive heights cutoff budget


/-- A fixed finite collection of horizontal column lists gives one degree and
one starting scale for all good classes covered by those columns. -/
theorem horizontalWindowCutOfMenus {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ : ℕ) (H : ℝ) (hp : 0<H) (menus : Finset HorizontalSurfaceMenu) :
    ∀ᶠ X : ℝ in atTop, ∀ (η : ℝ) (M : ℕ), 0<M →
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
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ U V : Matrix (Fin 5) (Fin 5) ℂ, IsUnit U.det → IsUnit V.det →
        ∃ E∈menus, LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b)
          (shortFilteredPolynomial 1 1 U V (E.columns j)))) →
      ∃ m ≤ menus.sup HorizontalSurfaceMenu.degree, ∃ Q : BiPoly 5, bidegree Q (m*2) m ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 := by
  classical
  filter_upwards [shortLatticeWindowCutOfMenus.{u,0} T θ μ H hp menus
    (fun E : HorizontalSurfaceMenu => E.degree*2) HorizontalSurfaceMenu.degree HorizontalSurfaceMenu.count
    HorizontalSurfaceMenu.columns HorizontalSurfaceMenu.admissible HorizontalSurfaceMenu.positive Set.univ
    (fun _ j => 0.0837+j) (fun E _ => by
      obtain ⟨δ,gap,margin⟩ := horizontalMenuLayerMargin E
      exact ⟨δ,gap,fun η _ j hj => margin η j hj⟩)] with X cut η M mesh l b c g j ρ threshold
    S prime product N base pts same regular s t n α β data labels ra rb heights F _ _ D cover
  obtain ⟨E,mem,Q,degree,proper,zero⟩ := cut η (Set.mem_univ _) M mesh l b c g ρ threshold S prime product
    base pts same regular s t n α β data labels ra rb heights F D cover
  exact ⟨E.degree,Finset.le_sup mem,Q,degree,proper,zero⟩

end
end SquareFreeQuintic
