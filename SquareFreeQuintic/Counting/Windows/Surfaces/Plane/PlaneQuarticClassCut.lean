/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticConjugates
public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection

@[expose] public section
namespace SquareFreeQuintic
open Matrix Finset MvPolynomial Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- The four fixed plane degree, time and contact models. -/
def planeFixedDegree : Fin 4 → ℕ := ![3,4,4,5]

/-- Time weight z=1−ξ for each of the four fixed rows. -/
def planeFixedTime : Fin 4 → ℝ := ![5*0.15605,3/8,6*0.15605,1]

/-- Contact weight in the full five-pair matrix for each fixed row. -/
def planeFixedContact : Fin 4 → ℝ := ![6*0.15605,3/8+3*0.15605,8*0.15605,max (9*0.15605) (1+3*0.15605)]

/-- The two quartic rows are distinguished by the common order along the five lines. -/
def planeRowMatches (r : Fin 4) (l v : ℕ) : Prop :=
  l=planeFixedDegree r ∧ (r=1 → 2≤v) ∧ (r=2 → v≤1)

theorem planeFixedParameters (r : Fin 4) :
    (0<planeFixedTime r ∧ planeFixedTime r≤1) ∧ 0<planeFixedContact r ∧
    (if decide (r=1) then planeFixedDegree r=4 ∧ planeFixedContact r=planeFixedTime r+3*0.15605
     else planeProjectedRow (planeFixedDegree r) 0.15605 (planeFixedTime r) (planeFixedContact r)) := by
  fin_cases r <;> norm_num [planeFixedTime,planeFixedContact,planeFixedDegree,planeProjectedRow]

/-- Numerical strictness for each row with the original mixed coefficients. -/
theorem planeFixedRowBudget {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (unit : d 0=1) (q : PlaneBranchPencilModel D)
    (r : Fin 4) (fits : planeRowMatches r q.l q.v) :
    jointThreshold 2 (mixedVolume 2 d 1 (1/2)) (1/2) (1-planeFixedTime r)
      (filtrationMean (mixedVolume 2 d) (1/2)) 0.15605 (planeFixedContact r)<0.0837 := by
  obtain ⟨_,three,quartic,small,five,_⟩ := planeUnitBranchWindowRows D full mixed unit q
  fin_cases r
  · exact (three fits.1).2
  · exact (quartic fits.1 (fits.2.1 rfl)).2.2
  · exact (small fits.1 (fits.2.2 rfl)).2
  · exact (five fits.1).2 _ (planeFixedParameters 3).2.1 le_rfl

/-- Finite-degree good-prime cut for any fixed row, uniform in all moving
branches with an admissible list of independent columns. -/
theorem planeFixedFiniteSection {K : Type} [Field K] [NumberField K] {m ℓ : ℕ} (pos : 0<ℓ) (r : Fin 4)
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (l b : Fin 5) (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J)
    (e : Fin ℓ → FilteredSectionIndex 5 (m*2) (m*1)) (menu : ∀ i,e i∈filteredSectionMenu 5 (m*2) (m*1)) :
    let w : ℝ := 0.15605
    let z := planeFixedTime r
    let ξ := 1-z
    let c := planeFixedContact r/(2*z*w^2)
    let saving := ξ*(∑ i,(e i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))
    (ℓ:ℝ)*m-saving<0.0837*monomialWeight 2 ℓ →
    ∀ᶠ X : ℝ in atTop, ∀ η : ℝ, ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F),
    (∀ i,D.θ i=T.σ i (θ:K)) → fullProjections D 2 → ∀ q : PlaneBranchPencilModel D, planeRowMatches r q.l q.v →
    LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b)
      (pairedBoundarySection D.θ 0 1^(e i).1.val*filteredSectionMonomial (e i))) →
      pairedClassSampleSection T θ D 2 2 1 m η η w 0.0837 H J C₀ X l b := by
  classical
  intro w z ξ c saving margin
  let δ := 0.0837*monomialWeight 2 ℓ-((ℓ:ℝ)*m-saving)
  have gap : 0<δ := sub_pos.mpr margin
  have par := planeFixedParameters r
  have zz : 1-ξ=z := by dsimp only [ξ]; ring
  choose C pc estimates using fun σ => planeFixedConjugateGridBound.{u} pos T θ model σ l b C₀ w ξ cp
    (by norm_num [w]) (sub_nonneg.mpr par.1.2) (sub_lt_self _ par.1.1) (planeFixedDegree r) (decide (r=1))
    (planeFixedContact r) (zz.symm ▸ par.2.2) e menu
  let total := 1+∑ σ,C σ
  have totalPos : 0<total := by have := sum_nonneg (s := univ) (fun σ _ => (pc σ).le); dsimp [total]; linarith
  have sub (σ) : C σ≤total := by
    have h := single_le_sum (f := C) (fun t _ => (pc t).le) (mem_univ σ)
    dsimp [total]; linarith
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  let axes := Function.Embedding.refl (Fin 5)
  let empty (i : Fin ℓ) : Fin 0 → Fin 5 := Fin.elim0
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr estimates,quinticWindowMinorVanishes (h := 5) (A := m*2) (B := m*1) (n := 0)
    (ℓ := ℓ) (d := 6) T θ model (by decide : 0<2) H J total δ hp jp totalPos gap] with X one analytic cut η F _ _ D roots full pencil fits ind
  intro S prime product N base pts same regular mesh μ n₀ α₀ β₀ size _ _ _ _ n α β data pivot cells point heights s t ra rb
  let τ := RingHom.equivRatAlgHom K ℂ (T.σ 0)
  have live (a : 𝓞 K) (h : 0<‖τ (a:K)‖) : a≠0 := by rintro rfl; simp at h
  have kernel := integralWindowSectionCut T θ model ref D roots pos l b axes 0 1 (by decide) e menu empty empty pts s t α β
    (fun i => live _ (heights i τ).1) (fun i => live _ (heights i τ).2.1) ra rb
  apply kernel (by simpa only [Fintype.prod_empty,one_mul,mul_one,show D.θ ∘ axes=D.θ from rfl,
    show D.a ∘ axes=D.a from rfl,show D.b ∘ axes=D.b from rfl] using ind)
  intro pick
  refine cut S prime η η saving 0.0837 product ?_ base (pts ∘ pick) (fun i => same (pick i)) ?_ l b axes 0 1 (by decide)
    e menu empty empty (s ∘ pick) (t ∘ pick) (α ∘ pick) (β ∘ pick) (fun i => ra (pick i)) (fun i => rb (pick i)) (fun i => heights (pick i)) ?_
  · dsimp only [δ]; push_cast; linarith
  · intro p hp'
    let _ : Fact p.Prime := ⟨prime p hp'⟩
    obtain ⟨vars,a,b,G,na,nb,z,jac,rows⟩ := regular p hp'
    exact ⟨vars,a,b,G,na,nb,z,jac,fun i => rows (pick i)⟩
  · intro σ
    have est := analytic σ mesh μ size F D roots full pencil fits.1 (fun h => fits.2.1 (of_decide_eq_true h)) (n ∘ pick) (α ∘ pick) (β ∘ pick)
      (fun i => data (pick i)) (fun i => pivot (pick i)) (fun i => (cells (pick i)).trans (cells (pick ⟨0,pos⟩)).symm) (fun i => point (pick i))
    rw [zz] at est
    exact est.trans (mul_le_mul_of_nonneg_right (sub σ) (Real.rpow_nonneg (zero_le_one.trans one) _))

/-- The exceptional row at a specified finite bidegree. Any
independent full-coordinate menu satisfying the finite margin
cuts the actual integral sample on the branch. The scale is
uniform in the branch, the cell, and the window parameter. -/
theorem planeQuarticFiniteSection {K : Type} [Field K] [NumberField K] {m ℓ : ℕ} (pos : 0<ℓ)
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (l b : Fin 5) (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J)
    (e : Fin ℓ → FilteredSectionIndex 5 (m*2) (m*1)) (menu : ∀ i,e i∈filteredSectionMenu 5 (m*2) (m*1)) :
    let w : ℝ := 0.15605
    let z : ℝ := 3/8
    let ξ := 1-z
    let c := (z+3*w)/(2*z*w^2)
    let saving := ξ*(∑ i,(e i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))
    (ℓ:ℝ)*m-saving<0.0837*monomialWeight 2 ℓ →
    ∀ᶠ X : ℝ in atTop, ∀ η : ℝ, ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F),
    (∀ i,D.θ i=T.σ i (θ:K)) → fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 → d 1=6 →
    LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b)
      (pairedBoundarySection D.θ 0 1^(e i).1.val*filteredSectionMonomial (e i))) →
      pairedClassSampleSection T θ D 2 2 1 m η η w 0.0837 H J C₀ X l b := by
  intro w z ξ c saving margin
  filter_upwards [planeFixedFiniteSection.{u} pos 1 T θ model l b C₀ H J cp hp jp e menu margin] with X go η F _ _ D roots full d mixed unit six ind
  obtain ⟨p⟩ := planeUnitBranchModel D full mixed unit
  obtain ⟨deg,order⟩ := (planeUnitQuarticMixedCriterion D full mixed unit p).1.mp six
  exact go η F D roots full p ⟨deg,fun _ => order.ge,by intro bad; norm_num at bad⟩ ind

end
end SquareFreeQuintic
