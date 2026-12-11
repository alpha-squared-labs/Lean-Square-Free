/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertCount
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertGrowth
import Mathlib.Tactic

/-! Uniformity in the parameter twist from the bigraded Hilbert polynomial. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Polynomial Submodule
noncomputable section

private theorem commonGenerators {R : Type*} [CommRing R] [Algebra ℂ R] (U V : Submodule ℂ R)
    (hu : U.FG) (hv : V.FG) : ∃ d, ∃ x y : Fin d → R,span ℂ (Set.range x)=U ∧ span ℂ (Set.range y)=V := by
  obtain ⟨m,a,ra⟩ := fg_iff_exists_fin_generating_family.mp hu
  obtain ⟨n,b,rb⟩ := fg_iff_exists_fin_generating_family.mp hv
  let e := (Fintype.equivFin (Fin m ⊕ Fin n)).symm
  let x := Sum.elim a (fun _ : Fin n => (0:R)) ∘ e
  let y := Sum.elim (fun _ : Fin m => (0:R)) b ∘ e
  refine ⟨_,x,y,le_antisymm (span_le.mpr ?_) ?_,le_antisymm (span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    change Sum.elim _ _ (e i)∈U
    rcases e i with j|j
    · exact ra ▸ subset_span ⟨j,rfl⟩
    · exact U.zero_mem
  · rw [←ra]
    apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm (.inl j),by simp [x]⟩
  · rintro _ ⟨i,rfl⟩
    change Sum.elim _ _ (e i)∈V
    rcases e i with j|j
    · exact V.zero_mem
    · exact rb ▸ subset_span ⟨j,rfl⟩
  · rw [←rb]
    apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm (.inr j),by simp [y]⟩

/-- Above one threshold for both degrees, a fixed column of the bigraded
Hilbert function is a rational polynomial in the twist. -/
theorem hilbertTwistPolynomial {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (U V : Submodule ℂ R) (hu : U.FG) (hv : V.FG) :
    ∃ M : ℕ,∀ k≥M,∃ P : ℚ[X],∀ h≥M,
      P.eval (h:ℚ)=(Module.finrank ℂ (U^h*V^k : Submodule ℂ R) : ℚ) := by
  classical
  obtain ⟨d,x,y,hx,hy⟩ := commonGenerators U V hu hv
  let K := FractionRing R
  let f := IsScalarTower.toAlgHom ℂ R K
  let a := f ∘ x
  let b := f ∘ y
  have eqn (h k : ℕ) : biHilbert a b h k=Module.finrank ℂ (U^h*V^k : Submodule ℂ R) := by
    have eqn := biHilbertScaledImage f (IsFractionRing.injective R K) x y a b 1 1 one_ne_zero one_ne_zero
      (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm) h k
    rw [←eqn,biHilbert,biMonomialSpanPowers,hx,hy]
  obtain ⟨L,N,p,q,u,v,cells⟩ := coneHilbertCells a b
  let M := max (L+1) (univ.sup u)
  refine ⟨M,?_⟩
  intro k hk
  refine ⟨∑ i,preHilbertPoly ℚ (p i) (u i)*C (((k-v i+q i).choose (q i):ℕ):ℚ),?_⟩
  intro h hh
  have cl := cells h k (by dsimp [M] at hh; omega) (by dsimp [M] at hk; omega)
  have dim : Module.finrank ℂ (coneQuotientPiece (RingHom.ker (coneScaleEval a b)) (h,k))=biHilbert a b h k := by
    exact_mod_cast (show (Module.finrank ℂ (coneQuotientPiece (RingHom.ker (coneScaleEval a b)) (h,k)):ℝ)=_ from coneScaleKernelDimension a b h k)
  rw [←eqn,←dim,cl,Nat.cast_sum,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  have ui : u i≤h := (le_sup (f := u) (mem_univ i)).trans ((le_max_right _ _).trans hh)
  rw [eval_mul,eval_C,preHilbertPoly_eq_choose_add_sub _ _ (by omega : u i≤h+p i),
    show h+p i-u i=h-u i+p i by omega,Nat.cast_mul]

/-- A defect eventually bounded in each column is already bounded at one
common twist for every sufficiently large column. -/
theorem hilbertFixedTwist {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (U V : Submodule ℂ R) (hu : U.FG) (hv : V.FG) (p q : ℕ) (D : ℕ → ℕ)
    (bound : ∀ k,∀ᶠ h : ℕ in atTop,
      let H := Module.finrank ℂ (U^h*V^k : Submodule ℂ R)
      H ≤ (p*k+h+1)*(q*k+h+1) ∧ (p*k+h+1)*(q*k+h+1) ≤ H+D k) :
    ∃ M : ℕ,∀ k≥M,(p*k+M+1)*(q*k+M+1) ≤
      Module.finrank ℂ (U^M*V^k : Submodule ℂ R)+D k := by
  obtain ⟨M,polys⟩ := hilbertTwistPolynomial U V hu hv
  refine ⟨M,?_⟩
  intro k hk
  obtain ⟨P,eval⟩ := polys k hk
  let E : ℚ[X] := (C ((p*k:ℕ):ℚ)+X+1)*(C ((q*k:ℕ):ℚ)+X+1)-P
  have value (h : ℕ) (hh : M≤h) : E.eval (h:ℚ)=
      (((p*k+h+1)*(q*k+h+1):ℕ):ℚ)-Module.finrank ℂ (U^h*V^k : Submodule ℂ R) := by
    simp [E,eval h hh]
  have growth : ∀ᶠ h : ℕ in atTop, 0≤E.eval (h:ℚ) ∧ E.eval (h:ℚ)≤D k := by
    filter_upwards [bound k,eventually_ge_atTop M] with h b hh
    rw [value h hh]
    exact ⟨sub_nonneg.mpr (by exact_mod_cast b.1),sub_le_iff_le_add'.mpr (by exact_mod_cast b.2)⟩
  have deg := OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds E (C (D k:ℚ))
    (growth.mono fun _ h => h.1) (growth.mono fun _ h => by simpa using h.2)
  rw [natDegree_C] at deg
  have cmp : E.eval (M:ℚ)≤D k := by
    obtain ⟨h,hh⟩ := growth.exists
    have same : E.eval (M:ℚ)=E.eval (h:ℚ) := by
      conv_lhs => rw [eq_C_of_natDegree_le_zero deg,eval_C]
      conv_rhs => rw [eq_C_of_natDegree_le_zero deg,eval_C]
    exact same.le.trans hh.2
  rw [value M le_rfl] at cmp
  exact_mod_cast sub_le_iff_le_add'.mp cmp

end
end SquareFreeQuintic
