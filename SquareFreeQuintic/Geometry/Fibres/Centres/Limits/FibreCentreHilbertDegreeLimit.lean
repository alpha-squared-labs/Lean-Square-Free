/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreSurfaceChowDegree
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertLimit
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.GenericCuts
import Mathlib.Tactic

/-! Conservation of the projective degree at the simultaneous Hilbert limit of integral surfaces. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ

private theorem degreeFromDifference (P : Polynomial ℚ) {e : ℕ} (pos : 0<e)
    (D : Polynomial ℚ) (diff : D=P-Polynomial.taylor (-1) P) (small : D.natDegree≤2)
    (lead : D.coeff 2=(e:ℚ)/2) : P.natDegree=3 ∧ 6*P.coeff 3=(e:ℚ) := by
  have bound : P.natDegree≤3 := by
    by_contra! large
    let m := P.natDegree-1
    have top : P.natDegree=m+1 := by dsimp only [m]; omega
    have nz : P.coeff (m+1)≠0 := by
      rw [←top,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at large)
    have coeff := hilbert_difference_coeff P 1 m top.le
    have vanish : D.coeff m=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [←diff,vanish] at coeff
    exact (mul_ne_zero (by positivity : (1:ℚ)*(m+1)≠0) nz) coeff.symm
  have coeff := hilbert_difference_coeff P 1 2 bound
  rw [←diff,lead] at coeff
  have value : 6*P.coeff 3=(e:ℚ) := by linarith
  have nz : P.coeff 3≠0 := by intro hz; rw [hz,mul_zero] at value; exact (by exact_mod_cast pos.ne' : (e:ℚ)≠0) value.symm
  exact ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero bound nz,value⟩

/-- For integral surfaces of common positive degree e, stability of the Hilbert
functions in each separate cutoff suffices to preserve the cone dimension
and the projective degree, with no postulation bound assumed on the input sequence. -/
theorem fibreCentreHilbertDegreeLimit (I : ℕ → Ideal A) [∀ j,(I j).IsPrime]
    (hom : ∀ j f,f∈I j → ∀ n,homogeneousComponent n f∈I j)
    (e : ℕ) (pos : 0<e) (dim : ∀ j,affineDimension (I j)=3) (deg : ∀ j,affineDegree (I j)=(e:ℚ))
    (J : Ideal A) (stable : ∀ b,∀ᶠ j in atTop,fibreCentreHilbert (I j) b=fibreCentreHilbert J b) :
    affineDimension J=3 ∧ affineDegree J=(e:ℚ) := by
  let P := coordinateHilbert J
  let D := P-Polynomial.taylor (-1) P
  let L := hypersurfaceHilbertPolynomial 2 e
  let k := 4*e^2
  let U := Polynomial.taylor (k:ℚ) L
  have hj : ∀ᶠ n : ℕ in atTop,(fibreCentreHilbert J n:ℚ)=P.eval (n:ℚ) := coordinateHilbert_eventually J
  obtain ⟨N,beyond⟩ := eventually_atTop.mp hj
  have bounds : ∀ᶠ n : ℕ in atTop,0≤D.eval (n:ℚ) ∧ L.eval (n:ℚ)≤D.eval (n:ℚ) ∧ D.eval (n:ℚ)≤U.eval (n:ℚ) := by
    filter_upwards [eventually_ge_atTop (N+e+1)] with n hn
    obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
    obtain ⟨j,h0,h1⟩ := ((stable m).and (stable (m+1))).exists
    obtain ⟨_,h,dh,_,_,_,_,bounds⟩ := fibreCentreSurfaceChowBounds (I j) (dim j) (hom j)
    have he : h=e := by exact_mod_cast dh.trans (deg j)
    subst h
    let r := Module.finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ (m+1)).map (Ideal.Quotient.mkₐ ℂ (I j)).toLinearMap)
    have ranks : fibreCentreHilbert J m+r=fibreCentreHilbert J (m+1) := by
      rw [←h0,←h1]; exact fibreCentreGradedIncrement (I j) (hom j) m
    have equation : D.eval ((m+1:ℕ):ℚ)=(r:ℚ) := by
      have hq : (fibreCentreHilbert J m:ℚ)+r=fibreCentreHilbert J (m+1) := by exact_mod_cast ranks
      rw [beyond m (by omega),beyond (m+1) (by omega)] at hq
      simp only [D,Polynomial.eval_sub,Polynomial.taylor_eval,Nat.cast_add,Nat.cast_one] at hq ⊢
      ring_nf at hq ⊢
      linarith
    rw [equation]
    obtain ⟨lo,hi⟩ := bounds pos (m+1) (by omega)
    refine ⟨Nat.cast_nonneg _,lo,?_⟩
    simpa only [U,Polynomial.taylor_eval,L,k,Nat.cast_add,add_comm (k:ℚ)] using hi
  have dL : L.natDegree≤2 := hypersurfaceHilbertPolynomial_degree .. 
  have dU : U.natDegree≤2 := by simpa only [U,Polynomial.natDegree_taylor] using dL
  have dD : D.natDegree≤2 := (natDegree_le_of_eventually_nat_eval_bounds D U (bounds.mono fun _ a => a.1)
    (bounds.mono fun _ a => a.2.2)).trans dU
  have lo := coeff_le_of_eventually_nat_eval_le L D 2 dL dD (bounds.mono fun _ a => a.2.1)
  have hi := coeff_le_of_eventually_nat_eval_le D U 2 dD dU (bounds.mono fun _ a => a.2.2)
  rw [show U.coeff 2=L.coeff 2 from coeff_taylor_high L _ 2 dL] at hi
  have lead : D.coeff 2=(e:ℚ)/2 := (le_antisymm hi lo).trans (by simp [L,hypersurfaceHilbertPolynomial_coeff,Nat.factorial])
  obtain ⟨dimension,value⟩ := degreeFromDifference P pos D rfl dD lead
  refine ⟨dimension,?_⟩
  rw [affineDegree,show affineDimension J=3 from dimension]
  simpa only [P,show Nat.factorial 3=6 from rfl,Nat.cast_ofNat] using value

end
end SquareFreeQuintic
