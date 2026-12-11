/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut
public import SquareFreeQuintic.Counting.Windows.Threefolds.BilinearWindowBudget
public import SquareFreeQuintic.Counting.Windows.Threefolds.QuadraticWindowCoverCut
public import SquareFreeQuintic.Counting.Windows.Sections.LeftLinearTableCut
public import SquareFreeQuintic.Counting.Windows.Threefolds.QuarticWindowCut

/-! The already available half-ray threefold sections. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Set OAI.QuarticPowerFree
open scoped NumberField Topology
noncomputable section
universe u

/-- Half-ray image types with a certified contact bound and prime-product
margin. The birational `(2,1)` row needs the larger of the two cutoffs. -/
def threefoldFixedWindowRow (l s : ℕ) (birational : Prop) (ρ : ℝ) : Prop :=
  (l = 1 ∧ 1 ≤ s ∧ s ≤ 4) ∨ (s = 1 ∧ ((l = 2 ∧ (¬birational ∨ 0.06725 ≤ ρ)) ∨ l = 4))

/-- At `t = 1/2`, one stage degree suffices over the full low and middle
interval. An extra independent column group costs one in each bidegree. -/
theorem threefoldFixedWindowSections {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (bound : ℕ) (H J B : ℝ) (hH : 0<H) (hJ : 0<J) (hB : 0<B)
    (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) :
    let cuts (m : ℕ) (X η : ℝ) := ∀ (ρ : ℝ), 0.0652≤ρ →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i=T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1≤bound →
      ∀ (P : BiPoly 4) (l s : ℕ), sectionEquation Z I P l s →
      threefoldFixedWindowRow l s (pairedField Z I=⊤) ρ →
      ∃ e : ℕ, e≤1 ∧ pairedClassSampleSection T θ Z 3 (m*2+e) (m+e) 1 η η 0.15605 ρ H J B X left right
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ Icc (1:ℝ) 1.485, cuts m X η := by
  intro cuts
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice (s := Icc (1:ℝ) 1.485) isCompact_Icc
    (fun (_ : Unit) m X y => cuts m X y) (by
      intro x _
      let ε : ℝ := 1/100000
      let hi := x+ε
      let lo := x-ε
      have nb : Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds (by dsimp [lo,ε]; linarith) (by dsimp [hi,ε]; linarith)
      refine ⟨(),Ioo lo hi,nb,?_⟩
      have cost : (hi+(1/2:ℝ)*(5-2*lo))/5 ≤ 1/2+1/50000 := by dsimp [hi,lo,ε]; linarith
      have bilinearMargin := (threefoldBilinearWindowBudgets _ (filtrationMean (pairedVolume 3 1 1) (1/2))).1 cost
      have quadraticMargin := (threefoldQuadraticHalfWindowBudgets _ cost).1
      have bilinear := threefoldBilinearWindowSection.{u} T θ model bound 2 1 (by decide) (by decide)
        hi lo 0 0.15605 0.0652 H J B le_rfl zero_lt_one (by norm_num) hH hJ hB left right I axis 1 (by decide)
      have quadratic := threefoldQuadraticWindowSection.{u} T θ model bound 2 1 (by decide) (by decide)
        hi lo (1-4*0.15605) 0.15605 0.06725 H J B (by norm_num) (by norm_num) (by norm_num)
        hH hJ hB left right I axis 1 (by decide)
      have cover := threefoldQuadraticCoverCutAt.{u} T θ model bound 2 1 (by decide) (by decide)
        hi lo 0.15605 0.0652 H J B hH hJ hB left right I axis 1 (by decide)
        (Or.inl ⟨by norm_num,rfl,le_rfl,by simpa using cost⟩)
      have linearOne := leftLinearTableCut.{u} T θ model 3 bound 2 1 1 2 (by decide) (by decide)
        hi lo 0 0.15605 0.0652 H J B hH hJ hB left right I axis 1 (by decide)
        (Or.inl ⟨rfl,rfl,Or.inl ⟨by norm_num,rfl,le_rfl,by simpa using cost,Or.inl ⟨rfl,rfl⟩⟩⟩)
      have linear (k : Fin 3) := leftLinearTableCut.{u} T θ model 3 bound 2 1 (k.val+2) 1 (by decide) (by decide)
        hi lo 0 0.15605 0.0652 H J B hH hJ hB left right I axis 1 (by decide)
        (Or.inl ⟨rfl,rfl,Or.inl ⟨by norm_num,rfl,le_rfl,by simpa using cost,Or.inr ⟨by omega,by omega,rfl⟩⟩⟩)
      have quartic (k : ℕ) (hk : k=1 ∨ k=2) := threefoldQuarticWindowCut.{u} T θ model bound 2 1 k hk
        (by decide) (by decide) hi lo 0.0652 H J B hH hJ hB left right I axis 1 (by decide)
        (by norm_num) (by simpa using cost) le_rfl
      filter_upwards [bilinear,quadratic,cover,linearOne,eventually_all.mpr linear,quartic 1 (Or.inl rfl),
        quartic 2 (Or.inr rfl)] with m atB atQ atC atL₁ atL atQ₁ atQ₂
      filter_upwards [atB,atQ,atC,atL₁,eventually_all.mpr atL,atQ₁,atQ₂,eventually_ge_atTop (1:ℝ)]
        with X atB atQ atC atL₁ atL atQ₁ atQ₂ hX y hy
      intro ρ budget F _ _ Z roots full d mixed volume P l s eqn row
      have finish (e : ℕ) (small : e≤1) {p : ℝ} (primes : p≤ρ)
          (cut : pairedClassSampleSection T θ Z 3 (m*2+e) (m+e) 1 hi lo 0.15605 p H J B X left right) :
          ∃ e : ℕ, e≤1 ∧ pairedClassSampleSection T θ Z 3 (m*2+e) (m+e) 1 y y 0.15605 ρ H J B X left right :=
        ⟨e,small,pairedClassSampleSectionMono T θ Z 3 (m*2+e) (m+e) 1 hi lo y y 0.15605 p ρ H J B X left right
          hX hH.le hJ.le hy.2.le hy.1.le primes cut⟩
      rcases row with ⟨rfl,low,high⟩ | ⟨rfl,⟨rfl,wide⟩ | rfl⟩
      · by_cases one : s=1
        · subst s
          by_cases top : pairedField Z I=⊤
          · apply finish 0 (by decide) budget
            have strict := bilinearMargin.trans (by norm_num : (0:ℝ)<0.0652)
            simpa only [pairedClassSampleSection,Nat.one_mul,Nat.mul_one,Nat.add_zero] using
              atB F Z roots full d mixed volume P ⟨eqn,top⟩ (by simpa using strict)
          · apply finish 1 (by decide) budget
            simpa only [pairedClassSampleSection,Nat.one_mul,Nat.mul_one,show (2:ℕ)-1=1 by decide] using
              atL₁ F Z roots full d mixed volume P eqn (fun _ => top)
        · let k : Fin 3 := ⟨s-2,by omega⟩
          have same : k.val+2=s := by dsimp [k]; omega
          apply finish 0 (by decide) budget
          simpa only [pairedClassSampleSection,Nat.one_mul,Nat.mul_one,Nat.add_zero,Nat.sub_self] using
            atL k F Z roots full d mixed volume P (by simpa only [same] using eqn)
              (fun hs => (one (same.symm.trans hs)).elim)
      · by_cases top : pairedField Z I=⊤
        · apply finish 0 (by decide) (wide.resolve_left (fun proper => proper top))
          have strict := quadraticMargin
          simpa only [pairedClassSampleSection,Nat.one_mul,Nat.mul_one,Nat.add_zero] using
            atQ F Z roots full d mixed volume P ⟨eqn,top⟩ (by
              simpa only [Nat.cast_one,Nat.cast_ofNat,sub_sub_cancel,max_self] using strict)
        · exact finish 1 (by decide) budget (by
            simpa only [Nat.mul_one] using atC F Z roots full d mixed volume P eqn top)
      · by_cases top : pairedField Z I=⊤
        · apply finish 0 (by decide) budget
          simpa only [pairedClassSampleSection,Nat.one_mul,Nat.mul_one,Nat.add_zero,Nat.sub_self] using
            atQ₁ F Z roots full d mixed volume P eqn (by simp [top])
        · apply finish 1 (by decide) budget
          simpa only [pairedClassSampleSection,Nat.one_mul,Nat.mul_one,show (2:ℕ)-1=1 by decide] using
            atQ₂ F Z roots full d mixed volume P eqn (by simp [top]))
  filter_upwards [uniform] with m current
  filter_upwards [current] with X actual η mem
  exact actual ⟨η,mem⟩

end
end SquareFreeQuintic
