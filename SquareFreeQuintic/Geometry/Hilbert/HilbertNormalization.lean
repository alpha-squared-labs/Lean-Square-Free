/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertGrowth
import Mathlib.RingTheory.AlgebraTower

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule MvPolynomial OAI.QuarticPowerFree
open scoped Pointwise
noncomputable section

/-- For any k up to the field degree, words of length k−1 already contain
k independent elements. The overhead depends only on the requested k. -/
theorem normalizationIndependentWords {E F ι : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
    (x : ι → F) (o : ι) (one : x o = 1) (gen : IntermediateField.adjoin E (Set.range x) = ⊤)
    (k : ℕ) (count : k ≤ Module.finrank E F) :
    ∃ b : Fin k → F, LinearIndependent E b ∧ ∀ i, b i ∈ (Set.range x)^(k-1) := by
  let U := span E (Set.range x)
  have oneU : 1 ≤ U := Submodule.one_le.mpr (one ▸ subset_span ⟨o,rfl⟩)
  have increasing := pow_right_monotone oneU
  have generates : Algebra.adjoin E (Set.range x) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic (R := E) x)).mp gen
  have stable (n : ℕ) (eqn : U^n=U^(n+1)) : U^n=⊤ := by
    have stays (k : ℕ) : U^(n+k)=U^n := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.add_succ,pow_succ,ih,← pow_succ,← eqn]
    have word (x' : F) (hx : x' ∈ Submonoid.closure (Set.range x)) : ∃ k : ℕ, x' ∈ U^k := by
      induction hx using Submonoid.closure_induction with
      | mem x' hx => exact ⟨1,by simpa using (subset_span hx : x' ∈ U)⟩
      | one => exact ⟨0,by simp [Submodule.one_le.mp (le_refl (1 : Submodule E F))]⟩
      | mul x' y _ _ hx hy =>
        obtain ⟨p,px⟩ := hx
        obtain ⟨q,qy⟩ := hy
        exact ⟨p+q,by rw [pow_add]; exact mul_mem_mul px qy⟩
    apply top_unique
    have all : span E (Submonoid.closure (Set.range x) : Set F) = ⊤ := by
      rw [← Algebra.adjoin_eq_span,generates]; rfl
    rw [← all]
    apply span_le.mpr
    intro x' hx
    obtain ⟨k,mem⟩ := word x' hx
    rw [← stays k]
    exact increasing (Nat.le_add_left ..) mem
  have grow (n : ℕ) : U^n=⊤ ∨ n+1 ≤ Module.finrank E (U^n : Submodule E F) := by
    induction n with
    | zero =>
      right
      have nz : (1 : F) ∈ U^0 := by simp [Submodule.one_le.mp (le_refl (1 : Submodule E F))]
      have nt : Nontrivial ↥(U^0) := ⟨⟨⟨1,nz⟩,0,fun eqn => one_ne_zero (congrArg Subtype.val eqn)⟩⟩
      exact Module.finrank_pos
    | succ n ih =>
      by_cases full : U^n=⊤
      · exact Or.inl (top_unique (full ▸ increasing (Nat.le_succ n)))
      · have step : U^n < U^(n+1) := lt_of_le_of_ne (increasing (Nat.le_succ n)) (fun he => full (stable n he))
        exact Or.inr ((ih.resolve_left full).trans_lt (Submodule.finrank_lt_finrank_of_lt step))
  have dim : k ≤ Module.finrank E (U^(k-1) : Submodule E F) := by
    rcases grow (k-1) with full|many
    · rwa [full,finrank_top]
    · omega
  rw [show U^(k-1)=span E ((Set.range x)^(k-1)) from span_pow ..] at dim
  obtain ⟨b,mem,_,ind⟩ := exists_fun_fin_finrank_span_eq E ((Set.range x)^(k-1))
  let embed (i : Fin k) : Fin (Module.finrank E (span E ((Set.range x)^(k-1)))) := ⟨i.val,i.isLt.trans_le dim⟩
  have inj : Function.Injective embed := fun i j h => Fin.ext (show (embed i).val=(embed j).val from congrArg _ h)
  exact ⟨b ∘ embed,ind.comp _ inj,fun i => mem (embed i)⟩

/-- Over the normalization field E, coordinate words of length e−1
already contain a field basis. Includes e=1 and repeated generators. -/
theorem normalizationWordBasis {E F ι : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
    (x : ι → F) (o : ι) (one : x o = 1) (gen : IntermediateField.adjoin E (Set.range x) = ⊤) :
    let e := Module.finrank E F
    ∃ b : Fin e → F, LinearIndependent E b ∧ ∀ i, b i ∈ (Set.range x)^(e-1) :=
  normalizationIndependentWords x o one gen _ le_rfl

/-- The lower binomial estimate, for dehomogenized coordinates of
an ordinary or Segre–Veronese embedding. The dimension e is
the degree of the extension of the chosen normalization field. -/
theorem normalizationHilbertLower {F ι : Type*} [Field F] [Algebra ℂ F] [Fintype ι]
    (x : ι → F) (o : ι) (one : x o = 1) (E : IntermediateField ℂ F) [FiniteDimensional E F]
    (gen : IntermediateField.adjoin E (Set.range x) = ⊤) {r : ℕ} (y : Fin r → E)
    (independent : AlgebraicIndependent ℂ y) (linear : ∀ i, (y i : F) ∈ span ℂ (Set.range x))
    (M : ℕ) (large : Module.finrank E F ≤ M) :
    let e := Module.finrank E F
    e*(M-e+1+r).choose r ≤ Module.finrank ℂ ((span ℂ (Set.range x))^M : Submodule ℂ F) := by
  classical
  intro e
  let j := M-e+1
  let U := span ℂ (Set.range x)
  have ep : 0 < e := Module.finrank_pos
  have decomp : j+(e-1)=M := by change M-e+1+(e-1)=M; change e ≤ M at large; omega
  obtain ⟨b,ind,mem⟩ := normalizationWordBasis x o one gen
  let I := simplexExponents r j
  let w (d : I) := (aeval y : MvPolynomial (Fin r) ℂ →ₐ[ℂ] E) (monomial d.val 1)
  have li : LinearIndependent ℂ w :=
    (((basisMonomials (Fin r) ℂ).linearIndependent.comp (fun d : I => d.val) Subtype.val_injective).map'
      (aeval y).toLinearMap (LinearMap.ker_eq_bot.mpr independent))
  have bound (d : I) : (w d : F) ∈ U^j := by
    let n := fun i : Fin r => d.val i
    have sum : (∑ i,n i) ≤ j := by simpa [Finsupp.degree_eq_sum,n] using
        (mem_simplexExponents _).mp d.property
    have m := coordinateProductMemPower U univ (fun i => (y i : F)^n i) n (fun i _ => U.pow_mem_pow (linear i) _)
    have mono := pow_right_monotone (Submodule.one_le.mpr (one ▸ (subset_span ⟨o,rfl⟩ : x o ∈ U)))
    simpa [w,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),n] using mono sum m
  have bmem (i) : b i ∈ U^(e-1) := by
    rw [show U^(e-1)=span ℂ ((Set.range x)^(e-1)) from span_pow ..]
    exact subset_span (mem i)
  let f (p : I × Fin e) : ↥(U^M : Submodule ℂ F) := ⟨w p.1 • b p.2,by
    rw [← decomp, pow_add]
    exact mul_mem_mul (bound p.1) (bmem p.2)⟩
  have hli : LinearIndependent ℂ f := LinearIndependent.of_comp (U^M : Submodule ℂ F).subtype
    (linearIndependent_smul li ind)
  have : Module.Finite ℂ (U^M : Submodule ℂ F) := Module.Finite.of_fg ((fg_span (Set.finite_range x)).pow M)
  simpa [I,Fintype.card_prod,Nat.mul_comm] using hli.fintype_card_le_finrank

end
end SquareFreeQuintic
