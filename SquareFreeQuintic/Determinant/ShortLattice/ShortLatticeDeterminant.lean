/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeColumns
public import SquareFreeQuintic.Determinant.Grid.ConjugateDeterminant
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Module Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem residualBound {ℓ : ℕ} (a : Fin ℓ → ℂ) (I : Fin ℓ → ℕ) {H X U : ℝ}
    (hx : 0<X) (height : ∀ i, ‖a i‖ ≤ H*X^U) :
    (∏ i, ‖a i‖^(I i)) ≤ H^(∑ i,I i)*X^(U*(∑ i,I i : ℕ)) := by
  calc
    _ ≤ ∏ i, (H*X^U)^(I i) := prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (height i) _)
    _ = _ := by rw [prod_pow_eq_pow_sum,mul_pow,Real.rpow_mul_natCast hx.le]

/-- Archimedean half for a whole filtered square minor. Each boundary
power removes exactly two left and one right height factors. -/
theorem shortLatticeDeterminantBound {A B ℓ : ℕ} (e : Fin ℓ → FilteredSectionIndex 5 A B)
    (menu : ∀ j, e j ∈ filteredSectionMenu 5 A B)
    (a b : Fin ℓ → Fin 5 → ℂ) (c : ℂ) {H X U V : ℝ} (hx : 0<X) (hH : 1≤H) (hc : ‖c‖≤H)
    (left : ∀ i t, ‖a i t‖≤H*X^U) (right : ∀ i t, ‖b i t‖≤H*X^V) :
    let M := Matrix.of fun i j => filteredSectionValue (a i) (b i) c (e j)
    let k := ∑ j, ((e j).1.val:ℝ)
    ‖M.det‖ ≤ (ℓ.factorial:ℝ)*(H^(A+B))^ℓ *
      X^((ℓ:ℝ)*((A:ℝ)*U+(B:ℝ)*V)-(2*U+V)*k) := by
  intro M k
  let exp (j : Fin ℓ) := ((A:ℝ)*U+(B:ℝ)*V)-(2*U+V)*(e j).1.val
  have entry (i j) : ‖M i j‖≤H^(A+B)*X^(exp j) := by
    let I := fun t => ((e j).2.1 t).val
    let J := fun t => ((e j).2.2 t).val
    let d := (e j).1.val
    have ⟨hl,hr⟩ := (mem_filter.mp (menu j)).2
    change 2*d+∑ t,I t=A at hl
    change d+∑ t,J t=B at hr
    change ‖c^d*(∏ t,(a i t)^I t*(b i t)^J t)‖ ≤ _
    rw [prod_mul_distrib,norm_mul,norm_mul,norm_pow,norm_prod,norm_prod]
    simp only [norm_pow]
    calc
      _ ≤ H^d*((H^(∑ t,I t)*X^(U*(∑ t,I t:ℕ)))*(H^(∑ t,J t)*X^(V*(∑ t,J t:ℕ)))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _) (mul_le_mul (residualBound _ I hx (left i))
          (residualBound _ J hx (right i)) (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = H^(d+(∑ t,I t)+(∑ t,J t))*X^(U*(∑ t,I t:ℕ)+V*(∑ t,J t:ℕ)) := by
        rw [pow_add,pow_add,Real.rpow_add hx]; ring
      _ ≤ _ := by
        have relation : U*(∑ t,I t:ℕ)+V*(∑ t,J t:ℕ)=exp j := by
          have h₁ : (2:ℝ)*d+(∑ t,I t:ℕ)=A := by exact_mod_cast hl
          have h₂ : (d:ℝ)+(∑ t,J t:ℕ)=B := by exact_mod_cast hr
          change _=(A:ℝ)*U+(B:ℝ)*V-(2*U+V)*d
          linear_combination U*h₁ + V*h₂
        rw [relation]
        gcongr <;> omega
  have bound := M.abv_det_le_factorial_prod' (NormedField.toAbsoluteValue ℂ) entry
  change ‖M.det‖ ≤ _ at bound
  have sum : (∑ j,exp j)=(ℓ:ℝ)*((A:ℝ)*U+(B:ℝ)*V)-(2*U+V)*k := by
    simp [exp,k,sum_sub_distrib,mul_sum]; ring
  simpa only [Fintype.card_fin,prod_mul_distrib,prod_const,card_univ,← Real.rpow_sum_of_pos hx,sum,mul_assoc] using bound

/-- A finite, strict margin forces the original integral minor to
vanish, uniformly in the two short bases, layer heights and
good class. The constant μ is fixed before the starting scale. -/
theorem shortLatticeMinorVanishes {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (μ : ℕ) {r A B ℓ : ℕ} (hr : 0<r) (H δ : ℝ) (gap : 0<δ) :
    ∀ᶠ X : ℝ in atTop, ∀ U V ρ : ℝ, ∀ (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime),
      X^ρ ≤ ((∏ p ∈ S,p : ℕ):ℝ) →
      ∀ (e : Fin ℓ → FilteredSectionIndex 5 A B), (∀ j,e j∈filteredSectionMenu 5 A B) →
      (ℓ:ℝ)*((A:ℝ)*U+(B:ℝ)*V)-(2*U+V)*(∑ j,((e j).1.val:ℝ))+δ ≤ ρ*monomialWeight r ℓ →
      ∀ (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i,pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p∈S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := 8-r) p base pts) →
      ∀ (l b : Fin 5) (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ)) (s t : Fin ℓ → ℤ)
        (n : Fin ℓ → ℕ) (α β : Fin ℓ → 𝓞 K),
      let x := fun i k => T.coord (α i) (Equiv.swap 0 l k)
      let y := fun i k => T.coord (β i) (Equiv.swap 0 b k)
      (∀ i, α i^2*β i=(μ:𝓞 K)*((n i:𝓞 K)-θ)) →
      (∀ i k,s i*(pts i).1.val k=x i k) → (∀ i k,t i*(pts i).2.val k=y i k) →
      (∀ i k, |(left.repr (x i) k:ℝ)|≤H*X^U) → (∀ i k, |(right.repr (y i) k:ℝ)|≤H*X^V) →
      let P := fun j => shortLatticeColumn (integralConjugateMatrix T l) (integralConjugateMatrix T b)
        (shortBasisMatrix left) (shortBasisMatrix right) (e j)
      (gridSectionMatrix pts s t P).det=0 := by
  obtain ⟨R,rp,root⟩ := gridConjugateRootBound T θ
  let D := max 1 (max H (μ*R))
  have dp : 1≤D := le_max_left ..
  have dh : H≤D := (le_max_left ..).trans (le_max_right ..)
  let C := (ℓ.factorial:ℝ)*(D^(A+B))^ℓ
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop gap).eventually_gt_atTop C] with
    X big absorb U V ρ S prime product e menu margin base pts same regular l b left right s t n α β x y inc ra rb ha hb P
  let M := gridSectionMatrix pts s t P
  let E := (ℓ:ℝ)*((A:ℝ)*U+(B:ℝ)*V)-(2*U+V)*(∑ j,((e j).1.val:ℝ))
  have xp := zero_lt_one.trans_le big
  have posD := zero_lt_one.trans_le dp
  have arch (σ : gridCoefficientField K →+* ℂ) : ‖σ (M.det:gridCoefficientField K)‖ ≤ C*X^E := by
    let φ := σ.comp (algebraMap (𝓞 (gridCoefficientField K)) (gridCoefficientField K))
    let c : ℂ := μ*(σ (gridFieldEmbeddings T 0 (θ:K))-σ (gridFieldEmbeddings T 1 (θ:K)))
    let a := fun i k => (left.repr (x i) k:ℂ)
    let g := fun i k => (right.repr (y i) k:ℂ)
    have bound : ‖c‖≤D := by
      rw [show ‖c‖=_ from norm_mul ..,Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (root σ 0 1) (Nat.cast_nonneg μ)).trans ((le_max_right ..).trans (le_max_right ..))
    have mat : φ.mapMatrix M=Matrix.of (fun i j => filteredSectionValue (a i) (g i) c (e j)) := by
      ext i j
      change φ (eval (Sum.elim _ _) (P j)) = _
      rw [mapIntegralBlockEval]
      simp only [ra,rb,Matrix.of_apply]
      exact shortLatticeIntegralValue T θ l b left right
        (e j) σ (n i) μ (α i) (β i) (inc i)
    change ‖φ M.det‖ ≤ _
    rw [RingHom.map_det,mat]
    apply shortLatticeDeterminantBound e menu a g c xp dp bound
    · intro i k
      simpa [a] using (ha i k).trans (mul_le_mul_of_nonneg_right dh (Real.rpow_nonneg xp.le U))
    · intro i k
      simpa [g] using (hb i k).trans (mul_le_mul_of_nonneg_right dh (Real.rpow_nonneg xp.le V))
  have upper : C*X^E < ((∏ p ∈ S,p : ℕ):ℝ)^(monomialWeight r ℓ) := calc
    _ < X^E*X^δ := by rw [mul_comm C]; gcongr
    _ = X^(E+δ) := (Real.rpow_add xp ..).symm
    _ ≤ X^(ρ*monomialWeight r ℓ) := Real.rpow_le_rpow_of_exponent_le big margin
    _ ≤ _ := by rw [Real.rpow_mul_natCast xp.le]; exact pow_le_pow_left₀ (Real.rpow_nonneg xp.le _) product _
  by_contra nz
  exact (normCutOfConjugateBounds M _ _ _ (by dsimp [C]; positivity) upper arch).not_ge
    (goodPrimeGridNorm hr S prime base pts same regular s t A B P
      (fun j => shortFilteredPolynomialDegree _ _ _ _ (e j) (menu j)) nz)

end
end SquareFreeQuintic
