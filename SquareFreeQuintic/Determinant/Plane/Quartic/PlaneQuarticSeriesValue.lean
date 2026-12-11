/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticSeries
import Mathlib.Data.Finsupp.Option
import TauCeti.Analysis.SpecificLimits.Normed

/-! Evaluation of the three-variable Taylor series at points in
the common box. This supplies the analytic zero equation. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

private theorem sumSpatial (p : Fin 5 → Fin 2 → ℂ) (c : Fin 5 → ℂ) (y : Fin 2 → ℂ)
    (α : ℂ) (small : ∀ i, ‖∑ j,p i j*y j‖<1) :
    let P := planeInverseSquareTerm p c
    let f (m : Fin 2 →₀ ℕ) := α*((P m.degree).coeff m*∏ j, y j^(m j))
    Summable f → ∑' m,f m=α*∑ i,c i/(1+∑ j,p i j*y j)^2 := by
  intro P f summ
  classical
  let t (i) := ∑ j,p i j*y j
  have hs (d) : (P d).IsHomogeneous d := by
    apply MvPolynomial.IsHomogeneous.C_mul
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    apply MvPolynomial.IsHomogeneous.C_mul
    have h : (∑ j,p i j • (X j : MvPolynomial (Fin 2) ℂ)).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun j _ => by rw [smul_eq_C_mul]; exact (isHomogeneous_X ℂ j).C_mul _)
    simpa using h.pow d
  have fiber (d : ℕ) : ∑' m : ((fun a : Fin 2 →₀ ℕ => a.degree) ⁻¹' {d}), f m=α*eval y (P d) := by
    let g (m : Fin 2 →₀ ℕ) := α*((P d).coeff m*∏ j,y j^(m j))
    have supp : Function.support g ⊆ (fun a : Fin 2 →₀ ℕ => a.degree) ⁻¹' {d} := by
      intro m hm
      by_contra ne
      exact hm (by simp [g,(hs d).coeff_eq_zero (show m.degree≠d from ne)])
    calc
      _ = ∑' m : ((fun a : Fin 2 →₀ ℕ => a.degree) ⁻¹' {d}), g m := by
        apply tsum_congr
        intro m
        simp only [f,g,show m.val.degree=d from m.property]
      _ = ∑' m,g m := tsum_subtype_eq_of_support_subset supp
      _ = _ := by
        rw [tsum_eq_sum (s := (P d).support) (fun m hm => by simp [g,notMem_support_iff.mp hm]),
          eval_eq',mul_sum]
  have grouped := summ.hasSum.tsum_fiberwise (fun m : Fin 2 →₀ ℕ => m.degree)
  simp only [fiber] at grouped
  apply grouped.unique
  have one (i) : HasSum (fun d : ℕ => c i*((d+1)*(-t i)^d)) (c i/(1+t i)^2) := by
    have h := (TauCeti.hasSum_affine_mul_geometric_of_norm_lt_one
      (x := -t i) (by rw [norm_neg]; exact small i) 1 1).mul_left (c i)
    simpa [div_eq_mul_inv] using h
  have all := (hasSum_sum (s := univ) (fun i _ => one i)).mul_left α
  convert all using 1
  funext d
  simp only [P,planeInverseSquareTerm,map_mul,eval_C,map_sum,map_pow,smul_eq_C_mul,eval_X,t,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [neg_eq_neg_one_mul,mul_pow]
  ring

/-- The common spatial polydisc keeps all five inverse-square
denominators away from zero. -/
theorem planeQuarticPolydisc (R : ℝ) (rn : 0≤R) (u v : Fin 2 → ℂ)
    (hu : ∀ j,‖u j‖≤R) (hv : ∀ j,‖v j‖≤R) (y : Fin 2 → ℂ) :
    let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
    let r := 1/(8*(1+4*R+2*R^2))
    (∀ j,‖y j‖≤r) → ∀ i, ‖∑ j,p i j*y j‖<1 := by
  intro p r hy i
  have pb (i j) : ‖p i j‖≤1+R := by
    fin_cases i <;> fin_cases j <;> simp [p] <;> linarith [hu 0,hu 1,hv 0,hv 1]
  have term (j) : ‖p i j*y j‖≤(1+R)*r := by
    rw [norm_mul]; exact mul_le_mul (pb _ _) (hy _) (norm_nonneg _) (by positivity)
  rw [Fin.sum_univ_two]
  apply (norm_add_le ..).trans_lt
  apply (add_le_add (term 0) (term 1)).trans_lt
  dsimp only [r]
  have h : 0<8*(1+4*R+2*R^2) := by positivity
  rw [← two_mul,← mul_assoc,mul_one_div,div_lt_one h]
  nlinarith [sq_nonneg R]

/-- On the common polydisc the full Taylor array sums to the two
moment-normalized inverse-square sums, at the actual scaled time. -/
theorem planeQuarticTaylorValue (R : ℝ) (rn : 0≤R) (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ)
    (hu : ∀ j,‖u j‖≤R) (hv : ∀ j,‖v j‖≤R) :
    let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
    let M := planeQuarticMomentScale p κ
    let r := 1/(8*(1+4*R+2*R^2))
    Function.Injective p → (∃ b,κ b≠0) → ∀ (y : Fin 2 → ℂ) (time : ℂ),
      (∀ j,‖y j‖≤r) → ‖time‖≤1/2 →
      ∑' m, taylorTerm (jetSeries (planeQuarticTaylorArray p κ)) (Option.elim' time y) m =
        (∑ i,(κ false i/(M:ℂ))/(1+∑ j,p i j*y j)^2) +
          time*∑ i,(κ true i/(M:ℂ))/(1+∑ j,p i j*y j)^2 := by
  classical
  intro p M r inj live y time hy ht
  let F := jetSeries (planeQuarticTaylorArray p κ)
  let rad : Option (Fin 2) → ℝ := Option.elim' (1/2) (fun _ => r)
  let z := Option.elim' time y
  have vals (j) : ‖z j‖≤rad j := by cases j <;> first | exact ht | exact hy _
  obtain ⟨rp,size⟩ := planeQuarticTaylorMass R rn
  obtain ⟨major,mass⟩ := size u v κ hu hv inj live
  have sum : Summable (taylorTerm F z) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ major
    intro m
    simp only [taylorTerm,norm_mul,norm_prod,norm_pow,taylorMajorant]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
      (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (vals j) _)) (norm_nonneg _)
  have small := planeQuarticPolydisc R rn u v hu hv y hy
  let E : (Option (Fin 2) →₀ ℕ) ≃ ℕ × (Fin 2 →₀ ℕ) := Finsupp.optionEquiv
  let term (d : ℕ) (m : Fin 2 →₀ ℕ) := taylorTerm F z (E.symm (d,m))
  have total : Summable (fun x : ℕ × (Fin 2 →₀ ℕ) => term x.1 x.2) := E.symm.summable_iff.mpr sum
  let c (b : Bool) (i) := κ b i/(M:ℂ)
  have atTime (d : ℕ) (m : Fin 2 →₀ ℕ) :
      term d m =
        (match d with
        | 0 => (planeInverseSquareTerm p (c false) m.degree).coeff m
        | 1 => (planeInverseSquareTerm p (c true) m.degree).coeff m
        | _+2 => 0) * (time^d*∏ j,y j^(m j)) := by
    let a := E.symm (d,m)
    have none : a none=d := Finsupp.optionElim_apply_none _ _
    have some (i) : a (some i)=m i := Finsupp.optionElim_apply_some _ _ _
    have sp : (Finsupp.equivFunOnFinite.symm fun j => a (.some j))=m := by ext j; exact some j
    change planeQuarticTaylorArray p κ a * (∏ j,z j^(a j))=_
    simp only [planeQuarticTaylorArray,sp,none]
    simp only [Fintype.prod_option,none,some]
    rfl
  have level (b : Bool) :
      (∑' m,term (if b then 1 else 0) m) =
        (if b then time else 1)*∑ i,c b i/(1+∑ j,p i j*y j)^2 := by
    let d : ℕ := if b then 1 else 0
    let α : ℂ := if b then time else 1
    have row : term d = fun m => α*((planeInverseSquareTerm p (c b) m.degree).coeff m*∏ j,y j^(m j)) := by
      funext m
      cases b <;> simp [d,α,atTime]; ring
    have s := total.prod_factor d
    change Summable (term d) at s
    rw [row] at s
    change (∑' m,term d m)=_
    rw [row]
    exact sumSpatial p (c b) y α small s
  change (∑' m,taylorTerm F z m)=_
  rw [← E.symm.tsum_eq,total.tsum_prod]
  rw [tsum_eq_sum (s := ({0,1} : Finset ℕ)) (fun d hd => by
    have next : 2≤d := by simp at hd; omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le next
    simp [atTime,Nat.add_comm 2 n])]
  simpa [c] using congrArg₂ (·+·) (level false) (level true)

end
end SquareFreeQuintic
