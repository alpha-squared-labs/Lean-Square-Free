/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.FibreCentreCycleWindow
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowCompactness
import Mathlib.Tactic

/-! A common subsequence of the actual branch weights and nonzero Chow representatives. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter Fin.NatCast
open scoped Topology
noncomputable section

local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The weighted degree of a cycle product is forced by its homogeneous
degree on the decomposable locus and one nonvanishing value there. -/
theorem fibreCentreCycleProductDegree {κ : Type} [Fintype κ] (Q : Pl) (e : ℕ) (degree : Q.IsHomogeneous e)
    (Z : FibreCentreSurfaceCycle κ Q) (live : ∃ v w : Fin 5 → ℂ,
      eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) Q≠0) :
    ∑ a,Z.weight a*Z.degree a=e := by
  obtain ⟨v,w,nz⟩ := live
  let minor (v w : Fin 5 → ℂ) (s : FibreCentrePluckerIndex) := v s.val.1*w s.val.2-w s.val.1*v s.val.2
  obtain ⟨c,_,eqn⟩ := Z.product
  change ∀ v w,eval (minor v w) Q=c*∏ a,eval (minor v w) (Z.form a)^Z.weight a at eqn
  have scale : minor ((2:ℂ) • v) w=(2:ℂ) • minor v w := by
    funext s
    simp only [minor,Pi.smul_apply,smul_eq_mul]
    ring
  have scaled := eqn ((2:ℂ) • v) w
  simp only [scale,degree.eval_smul,(Z.formDegree _).eval_smul,mul_pow,←pow_mul,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at scaled
  have eqp : (2:ℂ)^e=(2:ℂ)^(∑ a,Z.degree a*Z.weight a) := by
    apply mul_right_cancel₀ nz
    change _ * eval (minor v w) Q=_ * eval (minor v w) Q
    conv_rhs => rw [eqn]
    linear_combination scaled
  have nat : (2:ℕ)^e=(2:ℕ)^(∑ a,Z.degree a*Z.weight a) := by exact_mod_cast eqp
  simpa only [mul_comm] using (Nat.pow_right_injective (by decide : 2 ≤ 2) nat).symm

/-- Along a subsequence of direction branches of fixed projected degree,
all ten generic line multiplicities and the cyclic labelling are fixed. -/
theorem fibreCentreMovingPivotWeights (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (surf : ∀ n,projectedDegree (D n).a 2 e) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ),StrictMono k ∧
      ∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j) := by
  classical
  let T := Equiv.Perm (Fin 5) × (Fin 5 → Fin 2 → Fin (5*(e/3)+1))
  have choice (n : ℕ) : ∃ s : T,∀ i j,fibreBoundaryPivotWeight (D n).a (s.1 i)
      {a : Fin 4 | (s.1 i).succAbove a≠s.1 (i+((j.val+1:ℕ):Fin 5))} 1 ((s.2 i j).val) := by
    obtain ⟨ρ,μ,m,_,line,_,_,_,bound⟩ := fibreBoundaryBranchIncidenceWeights (D n) (D n).a 2 (Or.inl ⟨rfl,rfl⟩) e (surf n)
    have small (i j) : m i j≤5*(e/3) := by
      calc
        m i j ≤ ∑ t,m t j := single_le_sum (f := fun t => m t j) (fun _ _ => Nat.zero_le _) (mem_univ i)
        _ ≤ ∑ u,∑ t,m t u := single_le_sum (f := fun u => ∑ t,m t u) (fun _ _ => Nat.zero_le _) (mem_univ j)
        _ ≤ _ := bound
    exact ⟨(ρ,fun i j => ⟨m i j,Nat.lt_succ_of_le (small i j)⟩),fun i j => (line i j).1⟩
  choose state good using choice
  have existsState : ∃ᶠ n in atTop,∃ s : T,state n=s := Frequently.of_forall fun n => ⟨_,rfl⟩
  obtain ⟨s,frequent⟩ := frequently_exists.mp existsState
  obtain ⟨k,incr,eqn⟩ := extraction_of_frequently_atTop frequent
  exact ⟨k,s.1,fun i j => (s.2 i j).val,incr,fun n => eqn n ▸ good (k n)⟩

/-- A single subsequence has constant actual line weights and a nonzero
homogeneous projective limit. Any top-dimensional cone cycle representing
this limit at an all-nonzero centre has degree at least their sum. -/
theorem fibreCentreMovingChowBudget (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (surf : ∀ n,projectedDegree (D n).a 2 e)
    (P : ℕ → Pl) (deg : ∀ n,(P n).IsHomogeneous e)
    (source : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (D n).a) (P n)) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
      (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      StrictMono k ∧ (∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ n,(R n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (fibreCentreSurfaceIdeal (D (k n)).a) (R n).val) ∧
      (∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      Q.val.IsHomogeneous e ∧
      (∃ v w : Fin 5 → ℂ,eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) Q.val≠0) ∧
      ∀ (κ : Type) [Fintype κ] (Z : FibreCentreSurfaceCycle κ Q.val) (o : Fin 5 → ℂ), (∀ j,o j≠0) →
        (∀ a (z : Fin 5 → ℂ),(∀ F∈Z.ideal a,aeval z F=0) → ∀ t : ℂ,∀ F∈Z.ideal a,aeval (fun j => t*o j+z j) F=0) →
        ∑ j,∑ i,m i j≤e := by
  obtain ⟨k,ρ,m,incr,pivot⟩ := fibreCentreMovingPivotWeights K D e surf
  obtain ⟨l,R,Q,inc,forms,conv,degree,live⟩ := fibreCentreSurfaceChowSubsequence (fun n => K (k n)) (fun n => (D (k n)).a)
    (fun n j => ((D (k n)).unitCoords j).1) e (fun n => surf (k n)) (P ∘ k) (fun n => deg (k n)) (fun n => source (k n))
  let f := k ∘ l
  refine ⟨f,ρ,m,R,Q,incr.comp inc,fun n => pivot (l n),forms,conv,degree,live,?_⟩
  intro κ _ Z o unit cone
  have bound := fibreCentreCyclicLineBudget (fun n => K (f n)) (fun n => (D (f n)).a) (fun n j => ((D (f n)).unitCoords j).1)
    (fun _ => e) (fun n => surf (f n)) e R Q (fun n => (forms n).1) (fun n => (forms n).2) conv Z o unit cone
    ρ m (fun i j _ => Eventually.of_forall fun n => pivot (l n) i j)
  rwa [fibreCentreCycleProductDegree Q.val e degree Z live] at bound

end
end SquareFreeQuintic
