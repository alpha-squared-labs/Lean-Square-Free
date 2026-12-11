/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ProjectionDegrees
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.MvPolynomial.GenericShear
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-! Linear normalization of the affine parent coordinate ring. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial

private theorem integralAfterShear {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {n : ℕ} {x : Fin (n+1) → A} {p : MvPolynomial (Fin (n+1)) k}
    (van : aeval x p = 0) {i : Fin (n+1)} (a : Fin n → k)
    (good : eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p) ≠ 0)
    (integral : (aeval (R := k) x).toRingHom.IsIntegral) :
    (aeval (R := k) (fun j => x (i.succAbove j) - a j • x i)).toRingHom.IsIntegral := by
  let y : Fin n → A := fun j => x (i.succAbove j) - a j • x i
  let f := (aeval (R := k) y).toRingHom
  let c := eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)
  let q := Polynomial.C (C c⁻¹) * shearToPolynomial i a p
  have monic : q.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one p.totalDegree
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (p.natDegree_shearToPolynomial_le i a)
    · rw [Polynomial.coeff_C_mul, p.coeff_shearToPolynomial_totalDegree, ← map_mul]
      change C (c⁻¹ * c) = 1
      rw [inv_mul_cancel₀ good, map_one]
  have axis : f.IsIntegralElem (x i) := by
    refine ⟨q, monic, ?_⟩
    dsimp only [q, f]
    rw [Polynomial.eval₂_mul, AlgHom.toRingHom_eq_coe, p.eval₂_aeval_shearToPolynomial i a _ (x i)]
    have subst : (i.insertNth (x i) (fun j => y j + a j • x i)) = x := by
      funext j
      refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [y]
    rw [subst, van, mul_zero]
  have coord (j : Fin (n+1)) : f.IsIntegralElem (x j) := by
    refine Fin.succAboveCases i axis (fun l => ?_) j
    have base : f.IsIntegralElem (y l) := by
      simpa [f] using f.isIntegralElem_map (x := X l)
    have coeff : f.IsIntegralElem (algebraMap k A (a l)) := by
      simpa [f] using f.isIntegralElem_map (x := C (a l))
    simpa [y, Algebra.smul_def] using base.add f (coeff.mul f axis)
  let g := (aeval (R := k) x).toRingHom
  let := f.toAlgebra
  let := g.toAlgebra
  have image (s : MvPolynomial (Fin (n+1)) k) : f.IsIntegralElem (g s) := by
    induction s using MvPolynomial.induction_on with
    | C a => simpa [f, g] using f.isIntegralElem_map (x := C a)
    | add p q hp hq => rw [map_add]; exact hp.add f hq
    | mul_X p j hp => rw [map_mul]; exact hp.mul f (by simpa [g] using coord j)
  exact fun t => TauCeti.isIntegral_trans_common image (integral t)

/-- An integral coordinate algebra over an infinite field admits an integral,
algebraically independent family of linear forms in the given coordinates. -/
theorem chartLinearNormalization {k A : Type*} [Field k] [Infinite k] [CommRing A] [IsDomain A]
    [Algebra k A] {n : ℕ} (x : Fin n → A) (integral : (aeval (R := k) x).toRingHom.IsIntegral) :
    ∃ (r : ℕ) (y : Fin r → A), (∀ j, y j ∈ Submodule.span k (Set.range x)) ∧
      AlgebraicIndependent k y ∧ (aeval (R := k) y).toRingHom.IsIntegral := by
  have keep {m : ℕ} (z : Fin m → A) (ind : AlgebraicIndependent k z)
      (integ : (aeval (R := k) z).toRingHom.IsIntegral) :
      ∃ (r : ℕ) (y : Fin r → A), (∀ j, y j ∈ Submodule.span k (Set.range z)) ∧
        AlgebraicIndependent k y ∧ (aeval (R := k) y).toRingHom.IsIntegral :=
    ⟨m,z,fun j => Submodule.subset_span (Set.mem_range_self j),ind,integ⟩
  induction n with
  | zero => exact keep x (algebraicIndependent_empty_type_iff.mpr (algebraMap k A).injective) integral
  | succ n ih =>
    by_cases ind : AlgebraicIndependent k x
    · exact keep x ind integral
    rw [algebraicIndependent_iff] at ind
    push Not at ind
    obtain ⟨p,van,live⟩ := ind
    obtain ⟨a,good⟩ := TauCeti.exists_eval_insertNth_homogeneousComponent_ne_zero live (Fin.last n)
    let z : Fin n → A := fun j => x ((Fin.last n).succAbove j) - a j • x (Fin.last n)
    obtain ⟨r,y,hy,ind,integ⟩ := ih z (integralAfterShear van a good integral)
    refine ⟨r,y,fun j => ?_,ind,integ⟩
    apply (Submodule.span_le.mpr ?_) (hy j)
    rintro _ ⟨l,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self _))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

end SquareFreeQuintic
