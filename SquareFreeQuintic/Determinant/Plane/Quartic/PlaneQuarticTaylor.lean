/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticMoments
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Taylor coefficients of the normalized inverse-square sums. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

private abbrev Poly := MvPolynomial (Fin 2) ℂ

/-- The degree-d homogeneous term of the inverse-square sum. -/
def planeInverseSquareTerm (p : Fin 5 → Fin 2 → ℂ) (c : Fin 5 → ℂ) (d : ℕ) :
    MvPolynomial (Fin 2) ℂ :=
  C (((-1 : ℂ)^d)*(d+1)) * ∑ i, C (c i) * (∑ j, p i j • X j)^d

private def counts (w : List (Fin 2)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => w.count j

private theorem wordDegree (w : List (Fin 2)) : (counts w).sum (fun _ m => m)=w.length := by
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  change w.count 0+w.count 1=w.length
  induction w with
  | nil => simp
  | cons j w ih => fin_cases j <;> simp <;> omega

private theorem wordProduct (w : List (Fin 2)) (a : Fin 2 → ℂ) :
    (counts w).prod (fun j m => a j^m)=(w.map a).prod := by
  rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  change a 0^(w.count 0)*a 1^(w.count 1) = _
  induction w with
  | nil => simp
  | cons j w ih =>
    fin_cases j <;> simp [pow_succ,← ih] <;> ring

/-- The coefficient indexed by the two letter counts is the corresponding
actual moment multiplied by the nonzero binomial and inverse-square factors. -/
theorem planeInverseSquareMomentCoefficient (p : Fin 5 → Fin 2 → ℂ) (c : Fin 5 → ℂ)
    (w : List (Fin 2)) :
    let m := Finsupp.equivFunOnFinite.symm (fun j => w.count j)
    (planeInverseSquareTerm p c w.length).coeff m =
      ((-1:ℂ)^w.length*(w.length+1)*m.multinomial)*planeDirectionMoment p c w := by
  intro m
  change (planeInverseSquareTerm p c w.length).coeff (counts w) = _
  simp only [planeInverseSquareTerm,coeff_C_mul,coeff_sum,coeff_linearCombination_X_pow_of_fintype,
    wordDegree,ite_true,wordProduct,planeDirectionMoment]
  change _ = ((-1:ℂ)^w.length*(w.length+1)*(counts w).multinomial)*_
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem vanishingLow {H A : Poly} (hom : H.IsHomogeneous 1) (m : Fin 2 →₀ ℕ) {d : ℕ}
    (low : m.degree<d) : (H^d*A).coeff m=0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ mem
  have le : i.degree≤m.degree := by
    have eqn := mem_antidiagonal.mp mem
    have h := congrArg Finsupp.degree eqn
    simp only [map_add] at h
    omega
  have hd : (H^d).IsHomogeneous d := by simpa using hom.pow d
  rw [hd.coeff_eq_zero (le.trans_lt low).ne,zero_mul]

/-- After clearing the actual five denominators, the polynomial numerator
agrees through total degree four with their product times the first
five terms of the inverse-square expansion. -/
theorem planeInverseSquareTaylorJet (p : Fin 5 → Fin 2 → ℂ) (c : Fin 5 → ℂ)
    (m : Fin 2 →₀ ℕ) (low : m.degree≤4) :
    let L i : MvPolynomial (Fin 2) ℂ := ∑ j,p i j • X j
    let den := ∏ j,(1+L j)^2
    let num := ∑ i, C (c i)*∏ j ∈ univ.erase i,(1+L j)^2
    num.coeff m = (den*(∑ d ∈ range 5,planeInverseSquareTerm p c d)).coeff m := by
  intro L den num
  let trunc (i) : Poly := 1-2*L i+3*(L i)^2-4*(L i)^3+5*(L i)^4
  have expansion : (∑ d ∈ range 5,planeInverseSquareTerm p c d) = ∑ i,C (c i)*trunc i := by
    simp only [planeInverseSquareTerm,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [Finset.sum_range_succ,trunc,L]
    ring
  rw [expansion,Finset.mul_sum,coeff_sum]
  change (∑ i,C (c i)*∏ j ∈ univ.erase i,(1+L j)^2).coeff m=_
  simp only [coeff_sum]
  apply sum_congr rfl
  intro i _
  let others := ∏ j ∈ univ.erase i,(1+L j)^2
  have denEq : den=(1+L i)^2*others := (mul_prod_erase univ _ (mem_univ i)).symm
  have remEq : den*(C (c i)*trunc i)-C (c i)*others =
      L i^5*(C (c i)*others*(6+5*L i)) := by rw [denEq]; dsimp only [trunc]; ring
  have li : (L i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ => by rw [smul_eq_C_mul]; exact (isHomogeneous_X ℂ j).C_mul _)
  have zero := vanishingLow (A := C (c i)*others*(6+5*L i)) li m (show m.degree<5 by omega)
  rw [← remEq] at zero
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero] at zero
  exact zero.symm

/-- For G₀+zG₁, normalize the two moment arrays together in degrees
through four. In the closure of the actual spatial Taylor coefficients,
a nonzero time-zero or time-one coefficient has weight at most z+3w.
This allows the two coefficient points to collide in the limit. -/
theorem planeQuarticWeightedContact (R w z : ℝ) (bound : 0≤R) (spatial : 0≤w) (time : 0≤z)
    (S : Set (Bool → (Fin 2 →₀ ℕ) → ℂ))
    (family : ∀ f ∈ S, ∃ (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ),
      let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
      (∀ j, ‖u j‖≤R) ∧ (∀ j, ‖v j‖≤R) ∧
      (∀ (b : Bool) (a : List (Fin 2)), a.length≤4 → f b (Finsupp.equivFunOnFinite.symm (fun j => a.count j)) =
        (planeInverseSquareTerm p (κ b) a.length).coeff (Finsupp.equivFunOnFinite.symm (fun j => a.count j))) ∧
      ∃ (b : Bool) (a : List (Fin 2)), a.length≤4 ∧ 1≤‖planeDirectionMoment p (κ b) a‖) :
    ∀ f ∈ closure S, ∃ (b : Bool) (m : Fin 2 →₀ ℕ), m.degree≤3 ∧
      (if b then z else 0)+(m.degree : ℝ)*w≤z+3*w ∧ f b m≠0 := by
  let C := 1+4*R+2*R^2
  have cp : 0<C := by dsimp [C]; positivity
  let T (b : Bool) (n : Fin 4) (v : Fin n.val → Fin 2) :=
    {f : Bool → (Fin 2 →₀ ℕ) → ℂ | 1/C ≤ ‖f b (counts (List.ofFn v))‖}
  let target := ⋃ b, ⋃ n, ⋃ v, T b n v
  have closed : IsClosed target := isClosed_iUnion_of_finite (fun b => isClosed_iUnion_of_finite
    (fun n => isClosed_iUnion_of_finite (fun v => isClosed_le continuous_const
      (((continuous_apply _).comp (continuous_apply b)).norm))))
  have incl : S ⊆ target := by
    intro f hf
    obtain ⟨u,v,κ,hu,hv,coeff,b₀,a₀,h₀,large⟩ := family f hf
    let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
    obtain ⟨a,deg,lower⟩ := planeQuarticLimitCubicMoment R bound (planeDirectionMoment p (κ b₀))
      (subset_closure ⟨u,v,κ b₀,hu,hv,rfl,a₀,h₀,large⟩)
    change f ∈ ⋃ b, ⋃ n, ⋃ v, T b n v
    simp only [Set.mem_iUnion]
    refine ⟨b₀,⟨a.length,by omega⟩,a.get,?_⟩
    change 1/C≤‖f b₀ (counts (List.ofFn a.get))‖
    rw [List.ofFn_get,show f b₀ (counts a) = _ from coeff b₀ a (by omega),planeInverseSquareMomentCoefficient]
    have multi : 0<(counts a).multinomial := Nat.multinomial_pos _ _
    have fac : 1≤‖(-1:ℂ)^a.length*(a.length+1)*(counts a).multinomial‖ := by
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      have hreal : (a.length : ℂ)+1 = ((a.length+1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hreal,Complex.norm_natCast,Complex.norm_natCast]
      have hm : (1:ℝ)≤((counts a).multinomial : ℝ) := by exact_mod_cast multi
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 a.length) hm
    rw [norm_mul]
    exact lower.trans (le_mul_of_one_le_left (norm_nonneg _) fac)
  intro f hf
  obtain ⟨b,n,v,hv⟩ : ∃ b n v, f ∈ T b n v := by
    simpa only [target,Set.mem_iUnion] using closure_minimal incl closed hf
  let a := List.ofFn v
  have deg : (counts a).degree=n.val := by
    change (counts a).sum (fun _ m => m) = _
    rw [wordDegree,List.length_ofFn]
  refine ⟨b,counts a,by omega,?_,norm_pos_iff.mp ((one_div_pos.mpr cp).trans_le hv)⟩
  have nd : (n.val : ℝ)≤3 := by exact_mod_cast (show n.val≤3 by omega)
  rw [deg]
  cases b <;> simp <;> nlinarith [mul_le_mul_of_nonneg_right nd spatial]

/-- The normalized family of spatial Taylor arrays of G₀+zG₁ has a
surviving cubic spatial moment in one of its two time slices, uniformly
through all collisions of the five original coefficient points. -/
theorem planeNormalizedQuarticContact (R w z : ℝ) (bound : 0≤R) (spatial : 0≤w) (time : 0≤z) :
    let S := {f : Bool → (Fin 2 →₀ ℕ) → ℂ | ∃ (u v : Fin 2 → ℂ) (c : Bool → Fin 5 → ℂ),
      let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
      (∀ j, ‖u j‖≤R) ∧ (∀ j, ‖v j‖≤R) ∧ Function.Injective p ∧ (∃ b, c b≠0) ∧
      ∀ (b : Bool) (m : Fin 2 →₀ ℕ), f b m=(planeInverseSquareTerm p (fun i => c b i/(planeQuarticMomentScale p c : ℂ)) m.degree).coeff m}
    ∀ f ∈ closure S, ∃ (b : Bool) (m : Fin 2 →₀ ℕ), m.degree≤3 ∧
      (if b then z else 0)+(m.degree : ℝ)*w≤z+3*w ∧ f b m≠0 := by
  intro S
  apply planeQuarticWeightedContact R w z bound spatial time S
  rintro f ⟨u,v,c,hu,hv,distinct,live,coeff⟩
  let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
  let N := planeQuarticMomentScale p c
  obtain ⟨pos,_,b,a,deg,atMax⟩ := planeQuarticMomentNormalization p distinct c live
  refine ⟨u,v,fun j i => c j i/(N:ℂ),hu,hv,?_,b,a,deg,?_⟩
  · intro j a _
    have d : (counts a).degree=a.length := wordDegree a
    simpa only [show (Finsupp.equivFunOnFinite.symm fun k => a.count k)=counts a from rfl,d] using coeff j (counts a)
  · have scale : planeDirectionMoment p (fun i => c b i/(N:ℂ)) a =
        planeDirectionMoment p (c b) a/(N:ℂ) := by
      unfold planeDirectionMoment
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    change 1≤‖planeDirectionMoment p (fun i => c b i/(N:ℂ)) a‖
    rw [scale,norm_div,show ‖planeDirectionMoment p (c b) a‖=N from atMax,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos pos,div_self pos.ne']

end
end SquareFreeQuintic
