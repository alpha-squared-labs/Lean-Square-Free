/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Comparison of the colength of parameter powers in a fixed finite algebra. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Module
open scoped Pointwise
noncomputable section

private theorem spanPowerWords {R : Type*} [CommRing R] {ι : Type*} (v : ι → R) (n : ℕ) :
    (Ideal.span (Set.range v))^n = Ideal.span (Set.range (fun w : Fin n → ι => ∏ j, v (w j))) := by
  have spanPower (n : ℕ) : (Ideal.span (Set.range v))^n = Ideal.span ((Set.range v)^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Ideal.one_eq_top]; exact Ideal.span_singleton_one.symm
    | succ n ih => rw [pow_succ,pow_succ (Set.range v),ih,Ideal.span_mul_span]
  rw [spanPower]
  congr 1
  ext t
  rw [Set.mem_pow_iff_prod]
  constructor
  · rintro ⟨f,mem,rfl⟩
    choose w hw using mem
    exact ⟨w,Finset.prod_congr rfl fun j _ => hw j⟩
  · rintro ⟨w,rfl⟩
    exact ⟨v ∘ w,fun j => Set.mem_range_self (w j),rfl⟩

private theorem spanBasisProducts {R : Type*} [CommRing R] [Algebra ℂ R]
    {β ι : Type*} [Fintype β] [Fintype ι] (b : Basis β ℂ R) (v : ι → R) :
    (Ideal.span (Set.range v)).restrictScalars ℂ =
      Submodule.span ℂ (Set.range (fun i : β × ι => b i.1 * v i.2)) := by
  classical
  let W := Submodule.span ℂ (Set.range (fun i : β × ι => b i.1 * v i.2))
  apply le_antisymm
  · intro r hr
    obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (show r ∈ Ideal.span (Set.range v) from hr)
    apply W.sum_mem
    intro i _
    rw [←b.sum_repr (a i),sum_mul]
    apply W.sum_mem
    intro j _
    rw [smul_mul_assoc]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self (j,i)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

private def coordinatePolynomial {ι R : Type*} [CommRing R] [Algebra ℂ R]
    (l : R →ₗ[ℂ] ℂ) (f : MvPolynomial ι R) : MvPolynomial ι ℂ :=
  (AddMonoidAlgebra.coeff f).sum fun d a => monomial d (l a)

private theorem coordinatePolynomialValue {ι R : Type*} [CommRing R] [Algebra ℂ R]
    (l : R →ₗ[ℂ] ℂ) (f : MvPolynomial ι R) (s : ι → ℂ) :
    aeval s (coordinatePolynomial l f) = l (eval (algebraMap ℂ R ∘ s) f) := by
  classical
  rw [aeval_eq_eval,coordinatePolynomial]
  change eval s (Finsupp.sum _ _) = l (eval₂ (RingHom.id R) (algebraMap ℂ R ∘ s) f)
  rw [eval₂]
  simp only [Finsupp.sum,map_sum,eval_monomial,RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro d _
  have scalar : (d.prod fun j e => (algebraMap ℂ R ∘ s) j ^ e) =
      algebraMap ℂ R (d.prod fun j e => s j ^ e) := by
    simp only [Finsupp.prod,map_prod,map_pow,Function.comp_apply]
  rw [scalar,mul_comm _ (algebraMap ℂ R _),←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

/-- In a fixed finite algebra, the colength of the power of an ideal generated
by polynomially varying parameters is at most its colength at a fixed parameter
on a principal open containing that parameter. -/
theorem fibreCentreParameterPowerRankOpen {R ι : Type*} [CommRing R] [Algebra ℂ R] [Module.Finite ℂ R]
    [Fintype ι] {r : ℕ} (g : ι → MvPolynomial (Fin r) R) (s₀ : Fin r → ℂ) (n : ℕ) :
    let J (s : Fin r → ℂ) := (Ideal.span (Set.range fun j => eval (algebraMap ℂ R ∘ s) (g j)))^n
    ∃ d : MvPolynomial (Fin r) ℂ, aeval s₀ d ≠ 0 ∧
      ∀ s : Fin r → ℂ, aeval s d ≠ 0 → finrank ℂ (R ⧸ J s) ≤ finrank ℂ (R ⧸ J s₀) := by
  classical
  intro J
  let β := Fin (finrank ℂ R)
  let W := Fin n → ι
  let b : Basis β ℂ R := Module.finBasis ℂ R
  let P : β × W → MvPolynomial (Fin r) R := fun j => C (b j.1) * ∏ i, g (j.2 i)
  let M : Matrix β (β × W) (MvPolynomial (Fin r) ℂ) := fun i j => coordinatePolynomial (b.coord i) (P j)
  let N (s : Fin r → ℂ) := M.map (aeval s)
  have rank (s : Fin r → ℂ) : (N s).rank = finrank ℂ (J s) := by
    let h (w : W) := ∏ i, eval (algebraMap ℂ R ∘ s) (g (w i))
    let x (j : β × W) := b j.1 * h j.2
    have col (j : β × W) : (N s).col j = b.equivFun (x j) := by
      funext i
      change aeval s (coordinatePolynomial (b.coord i) (P j)) = _
      rw [coordinatePolynomialValue]
      have value : eval (algebraMap ℂ R ∘ s) (P j) = x j := by simp [P,h,x]
      rw [value]
      rfl
    have columns : Set.range (N s).col = b.equivFun '' Set.range x := by
      rw [←Set.range_comp]
      exact congrArg Set.range (funext col)
    have ideal : (J s).restrictScalars ℂ = Submodule.span ℂ (Set.range x) := by
      change ((Ideal.span (Set.range fun j => eval (algebraMap ℂ R ∘ s) (g j)))^n).restrictScalars ℂ = _
      rw [spanPowerWords]
      exact spanBasisProducts b h
    rw [←Matrix.finrank_span_range_col,columns]
    change finrank ℂ (Submodule.span ℂ (b.equivFun.toLinearMap '' Set.range x)) = _
    rw [←Submodule.map_span,←ideal]
    exact b.equivFun.finrank_map_eq _
  let D := (N s₀).rank
  obtain ⟨a,c,minor⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (show D ≤ (N s₀).rank from le_rfl)
  let d := (M.submatrix a c).det
  have det (s : Fin r → ℂ) : aeval s d = ((N s).submatrix a c).det := by
    change (aeval s).toRingHom (M.submatrix a c).det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨d,by rwa [det],fun s ns => ?_⟩
  have lower : (N s₀).rank ≤ (N s).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨a,c,(det s) ▸ ns⟩
  rw [rank,rank] at lower
  have dims (t : Fin r → ℂ) := Submodule.finrank_quotient_add_finrank ((J t).restrictScalars ℂ)
  have eq (t : Fin r → ℂ) : finrank ℂ (R ⧸ J t) + finrank ℂ (J t) = finrank ℂ R := dims t
  have cur := eq s
  have orig := eq s₀
  omega

end
end SquareFreeQuintic
