/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.PlaneQuarticClassCut

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
variable {F : Type*} [Field F] [Algebra ℂ F]

private theorem surfaceMixedEqual (D : Branch F) {a b : ℕ → ℕ} (first : MixedDegrees D 2 a) (second : MixedDegrees D 2 b) :
    a 0=b 0 ∧ a 1=b 1 ∧ a 2=b 2 := by
  have eqn (n : ℕ) (pos : 0<n) := tendsto_nhds_unique (first n 1 pos one_pos) (second n 1 pos one_pos)
  have one := eqn 1 (by decide)
  have two := eqn 2 (by decide)
  have three := eqn 3 (by decide)
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose] at one two three
  exact ⟨by exact_mod_cast (by linarith : (a 0:ℝ)=b 0),by exact_mod_cast (by linarith : (a 1:ℝ)=b 1),
    by exact_mod_cast (by linarith : (a 2:ℝ)=b 2)⟩

/-- A list of actual filtered columns with the strict finite margin required
for the specified plane row. All its data precede the moving branch. -/
structure PlaneFixedMenu (r : Fin 4) where
  degree : ℕ
  count : ℕ
  positive : 0<count
  columns : Fin count → FilteredSectionIndex 5 (degree*2) (degree*1)
  admissible : ∀ i,columns i∈filteredSectionMenu 5 (degree*2) (degree*1)
  margin :
    let w : ℝ := 0.15605
    let z := planeFixedTime r
    let c := planeFixedContact r/(2*z*w^2)
    let saving := (1-z)*(∑ i,(columns i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(count:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(count:ℝ)*(z+2*w+2))
    (count:ℝ)*degree-saving<0.0837*monomialWeight 2 count

/-- The exceptional quartic subcase. -/
abbrev PlaneQuarticMenu := PlaneFixedMenu 1

/-- The bihomogeneous columns attached to a menu for the specified roots. -/
def planeFixedMenuColumns (θ : Fin 5 → ℂ) {r : Fin 4} (E : PlaneFixedMenu r) (i : Fin E.count) : BiPoly 5 :=
  pairedBoundarySection θ 0 1 ^ (E.columns i).1.val * filteredSectionMonomial (E.columns i)

abbrev planeQuarticMenuColumns (θ : Fin 5 → ℂ) (E : PlaneQuarticMenu) := planeFixedMenuColumns θ E

/-- Each fixed plane in its matching row eventually supplies independent
filtered columns with the required finite good-prime margin. -/
theorem planeFixedBranchMenus (D : Branch F) (full : fullProjections D 2) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) (pencil : PlaneBranchPencilModel D)
    (r : Fin 4) (fits : planeRowMatches r pencil.l pencil.v) :
    ∀ᶠ m : ℕ in atTop, ∃ E : PlaneFixedMenu r, E.degree=m ∧
      LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b) (planeFixedMenuColumns D.θ E i)) := by
  classical
  let w : ℝ := 0.15605
  let z := planeFixedTime r
  let ξ := 1-z
  obtain ⟨d',mixed',basis⟩ := branchFilteredJetMargin D 2 (by decide) full.1
  have u := (surfaceMixedEqual D mixed' mixed).1.trans unit
  have cut := planeFixedRowBudget D full mixed' u pencil r fits
  have large := basis 2 1 (by decide) (by decide) (1/2) ξ w (planeFixedContact r) 0.0837 (sub_lt_self _ (planeFixedParameters r).1.1)
    (by norm_num [w]) (planeFixedParameters r).2.1 (by simpa only [Nat.cast_one,Nat.cast_ofNat,w,z,ξ] using cut)
  filter_upwards [large] with m atM
  obtain ⟨E,subset,ind,_,_,margin⟩ := atM
  have pos : 0<E.card := by
    by_contra! bad
    have vac := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
    subst E
    norm_num [monomialWeight] at margin
  let idx := (Fintype.equivFinOfCardEq (show Fintype.card ↥E=E.card by simp)).symm
  let e (i) := (idx i).val
  have sum : (∑ i,(e i).1.val : ℕ)=∑ t ∈ E,t.1.val := (Fintype.sum_equiv idx _ _ (fun _ => rfl)).trans
    (E.sum_coe_sort (fun t => t.1.val))
  let M : PlaneFixedMenu r := ⟨m,E.card,pos,e,fun i => subset (idx i).property,by
    rw [sum,Nat.cast_sum]
    fin_cases r <;> norm_num [Nat.factorial,w,z,ξ,planeFixedTime,planeFixedContact] at margin ⊢ <;> linarith only [margin]⟩
  exact ⟨M,rfl,ind.comp idx idx.injective⟩

/-- Every fixed quartic branch admits independent filtered columns meeting the
finite strict margin at every sufficiently large degree. -/
theorem planeQuarticBranchMenus (D : Branch F) (full : fullProjections D 2) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) (six : d 1=6) :
    ∀ᶠ m : ℕ in atTop, ∃ E : PlaneQuarticMenu, E.degree=m ∧
      LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b) (planeQuarticMenuColumns D.θ E i)) := by
  obtain ⟨p⟩ := planeUnitBranchModel D full mixed unit
  obtain ⟨deg,order⟩ := (planeUnitQuarticMixedCriterion D full mixed unit p).1.mp six
  exact planeFixedBranchMenus D full d mixed unit p 1 ⟨deg,fun _ => order.ge,by intro bad; norm_num at bad⟩

/-- The actual strict quartic row on a fixed branch, at every
sufficiently large section degree followed by every sufficiently
large scale. Both choices work for the entire height window. -/
theorem planeQuarticWindowSection {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l b : Fin 5)
    (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J)
    (D : Branch F) (roots : ∀ i,D.θ i=T.σ i (θ:K)) (full : fullProjections D 2)
    (d : ℕ → ℕ) (mixed : MixedDegrees D 2 d) (unit : d 0=1) (six : d 1=6) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η : ℝ,
      pairedClassSampleSection T θ D 2 2 1 m η η 0.15605 0.0837 H J C₀ X l b := by
  filter_upwards [planeQuarticBranchMenus D full d mixed unit six] with m row
  obtain ⟨E,rfl,ind⟩ := row
  filter_upwards [planeQuarticFiniteSection E.positive T θ model l b C₀ H J cp hp jp E.columns E.admissible E.margin] with X atX η
  exact atX η F D roots full d mixed unit six ind

end
end SquareFreeQuintic
