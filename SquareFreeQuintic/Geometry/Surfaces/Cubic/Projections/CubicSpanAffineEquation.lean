/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanDirections
import Mathlib.Tactic

/-! The six centres of three-coordinate projections in one coordinate plane
of a putative three-space force the entire Hessian of its equation to vanish. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "A₃" => MvPolynomial (Fin 3) ℂ

private def form (c : Fin 3 → ℂ) := ∑ i,C (c i)*X i

private theorem formPartial (c : Fin 3 → ℂ) (i : Fin 3) : pderiv i (form c)=C (c i) := by
  simp [form,pderiv_X,Pi.single_apply]

/-- If each pair among the three coordinates and a fourth affine form
generates the function field, the primitive surface equation must be affine
linear. Every coefficient of the fourth form is required to be nonzero. -/
theorem cubicSpanAffineEquation {K : Type*} [Field K] [Algebra ℂ K] (z : Fin 3 → K) (nz : ∀ i,z i≠0)
    (c : Fin 3 → ℂ) (live : ∀ i,c i≠0) (b : ℂ)
    (F : A₃) (relation : ∀ P,aeval z P=0 → F∣P)
    (pairs : ∀ i j : Fin 3,i≠j → IntermediateField.adjoin ℂ (Set.range ![z i,z j])=⊤)
    (last : ∀ k,IntermediateField.adjoin ℂ (Set.range ![z k,aeval z (C b+∑ i,C (c i)*X i)])=⊤) :
    ∃ (a : ℂ) (s : Fin 3 → ℂ),F=C a+∑ j,C (s j)*X j := by
  let L := C b+form c
  have pL i : pderiv i L=C (c i) := by simp [L,formPartial]
  have axis (i : Fin 3) : pderiv i (pderiv i F)=0 := by
    let j := i.succAbove 0
    let k := i.succAbove 1
    have ji : j≠i := Fin.succAbove_ne i 0
    have ki : k≠i := Fin.succAbove_ne i 1
    have jk : j≠k := i.succAbove_right_injective.ne (by decide)
    let B : Fin 2 → A₃ := ![X j,X k]
    have vals : (fun r => aeval z (B r))=![z j,z k] := by funext r; fin_cases r <;> simp [B]
    apply cubicSpanProjectionDirection z F relation B (vals ▸ pairs j k jk) (Pi.single i 1) (pderiv i) _ _ i _ (nz i)
    · intro r; by_cases h : r=i <;> simp [pderiv_X,h]
    · intro r; fin_cases r <;> simp [B,pderiv_X,ji,ki]
    · simp
  have cross (i j : Fin 3) (ij : i≠j) : pderiv i (pderiv j F)=0 := by
    have third : ∀ i j : Fin 3,i≠j → ∃ k,k≠i ∧ k≠j := by decide
    obtain ⟨k,ki,kj⟩ := third i j ij
    let v (t : Fin 3) := c j*(Pi.single (M := fun _ : Fin 3 => ℂ) i 1 t)-c i*(Pi.single (M := fun _ : Fin 3 => ℂ) j 1 t)
    let δ : Derivation ℂ A₃ A₃ := (C (c j) : A₃) • (pderiv i : Derivation ℂ A₃ A₃)-(C (c i) : A₃) • (pderiv j : Derivation ℂ A₃ A₃)
    have deriv (p) : δ p=C (c j)*pderiv i p-C (c i)*pderiv j p := rfl
    let B : Fin 2 → A₃ := ![X k,L]
    have vals : (fun r => aeval z (B r))=![z k,aeval z L] := by funext r; fin_cases r <;> simp [B]
    have P := cubicSpanProjectionDirection z F relation B (vals ▸ last k) v δ (fun t => by
      by_cases h : t=i <;> by_cases g : t=j <;> simp [deriv,pderiv_X,v,Pi.single_apply,h,g,ij,ij.symm]) (by
      intro t
      fin_cases t
      · simp [B,deriv,pderiv_X,ki,kj]
      · change δ L=0; rw [deriv,pL,pL]; ring) i (by simpa [v,Pi.single_apply,ij] using live j) (nz i)
    rw [deriv,deriv] at P
    simp only [map_sub,pderiv_C_mul,axis,pderiv_comm j i F,mul_zero,zero_sub,sub_zero,mul_neg] at P
    have nzprod : (2:A₃)*C (c i)*C (c j)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (C_ne_zero.mpr (live i))) (C_ne_zero.mpr (live j))
    exact (mul_eq_zero.mp (show (2:A₃)*C (c i)*C (c j)*pderiv i (pderiv j F)=0 by linear_combination -P)).resolve_left nzprod
  have constant (i : Fin 3) : ∃ t : ℂ,pderiv i F=C t := forall_pderiv_eq_zero_iff.mp
    (fun j => by
      by_cases h : j=i
      · subst j; exact axis i
      · exact cross j i h)
  choose s hs using constant
  have equal := sub_eq_C_of_forall_pderiv_eq (φ := F) (ψ := form s) (fun i => (hs i).trans (formPartial s i).symm)
  exact ⟨_,s,sub_eq_iff_eq_add.mp equal⟩

end
end SquareFreeQuintic
