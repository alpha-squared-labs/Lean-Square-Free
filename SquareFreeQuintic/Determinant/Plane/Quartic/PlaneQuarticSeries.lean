/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticCenter
public import SquareFreeQuintic.Determinant.Taylor.Jets.JetFamilyDeterminant
import TauCeti.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-! A common absolutely summable Taylor majorant for the normalized
inverse-square relations, in the two directions and time. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

private def spatial (m : Option (Fin 2) →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => m (some j)

private def withTime (b : Bool) (a : Fin 2 →₀ ℕ) : Option (Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Option.elim' (if b then 1 else 0) a)

private theorem deg2 (m : Fin 2 →₀ ℕ) : m.degree=m 0+m 1 := by
  change m.sum (fun _ n => n)=_
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]

/-- The full three-variable array of the two normalized inverse-square
series. The scale in the time-one layer is part of its input weights. -/
def planeQuarticTaylorArray (p : Fin 5 → Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ)
    (m : Option (Fin 2) →₀ ℕ) : ℂ :=
  let a : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => m (some j)
  let M := planeQuarticMomentScale p κ
  let term b := (planeInverseSquareTerm p (fun i => κ b i/(M:ℂ)) a.degree).coeff a
  match m none with
  | 0 => term false
  | 1 => term true
  | _+2 => 0

private theorem slice (p : Fin 5 → Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ) (b : Bool) (a : Fin 2 →₀ ℕ) :
    planeQuarticTaylorArray p κ (withTime b a) =
      (planeInverseSquareTerm p (fun i => κ b i/(planeQuarticMomentScale p κ:ℂ)) a.degree).coeff a := by
  have sp : spatial (withTime b a)=a := by ext j; rfl
  cases b <;> change (planeInverseSquareTerm _ _ (spatial (withTime _ a)).degree).coeff (spatial (withTime _ a))=_ <;> rw [sp]

private theorem spatialBound (R : ℝ) (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ)
    (hu : ∀ j, ‖u j‖≤R) (hv : ∀ j, ‖v j‖≤R) (m : Fin 2 →₀ ℕ) (b : Bool) :
    let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
    let M := planeQuarticMomentScale p κ
    Function.Injective p → (∃ t,κ t≠0) →
    ‖(planeInverseSquareTerm p (fun i => κ b i/(M:ℂ)) m.degree).coeff m‖≤
      (4*(1+4*R+2*R^2))^m.degree := by
  intro p M inj live
  let c := fun i => κ b i/(M:ℂ)
  let K := 1+4*R+2*R^2
  obtain ⟨pos,maximal,_,_,_,_⟩ := planeQuarticMomentNormalization p inj κ live
  have init (a : List (Fin 2)) (ha : a.length≤3) : ‖planeDirectionMoment p c a‖≤1 := by
    have eqn : planeDirectionMoment p c a=planeDirectionMoment p (κ b) a/(M:ℂ) := by
      simp only [c,planeDirectionMoment,div_eq_mul_inv,Finset.sum_mul]
      apply sum_congr rfl
      intro i _; ring
    rw [eqn,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_le_one₀ pos]
    exact maximal b a (by omega)
  let w : List (Fin 2) := List.replicate (m 0) 0 ++ List.replicate (m 1) 1
  have len : w.length=m.degree := by simp [w,deg2]
  have counts : (Finsupp.equivFunOnFinite.symm fun j => w.count j)=m := by
    ext j
    fin_cases j <;> simp [w,List.count_replicate]
  have coeff := planeInverseSquareMomentCoefficient p c w
  dsimp only at coeff
  rw [counts,len] at coeff
  change ‖(planeInverseSquareTerm p c m.degree).coeff m‖≤_
  rw [coeff,norm_mul,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    show (m.degree:ℂ)+1=((m.degree+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast,Complex.norm_natCast]
  have mu : m.multinomial≤2^m.degree := by
    rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _),
      show (univ : Finset (Fin 2))=insert 0 {1} by decide,Nat.multinomial_insert (by decide)]
    simp [deg2,Nat.choose_le_two_pow]
  have h1 : ((m.degree+1:ℕ):ℝ)≤(2:ℝ)^m.degree := by exact_mod_cast (show m.degree+1≤2^m.degree from m.degree.lt_two_pow_self)
  have h2 : (m.multinomial:ℝ)≤(2:ℝ)^m.degree := by exact_mod_cast mu
  have growth := planeQuarticMomentGrowth u v c R 1 hu hv init w
  change ‖planeDirectionMoment p c w‖≤1*K^w.length at growth
  rw [one_mul,len] at growth
  calc
    _ ≤ ((2:ℝ)^m.degree*2^m.degree)*K^m.degree := by gcongr
    _ = _ := by rw [←mul_pow,←mul_pow]; norm_num [K]

/-- At one radius fixed before the plane or pencil, the sum of all
absolute coefficients in both time layers is at most eight. -/
theorem planeQuarticTaylorMass (R : ℝ) (rn : 0≤R) :
    let r := 1/(8*(1+4*R+2*R^2))
    0<r ∧ ∀ (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ),
      let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
      (∀ j,‖u j‖≤R) → (∀ j,‖v j‖≤R) → Function.Injective p → (∃ b,κ b≠0) →
      let F := jetSeries (planeQuarticTaylorArray p κ)
      let radii : Option (Fin 2) → ℝ := Option.elim' (1/2) (fun _ => r)
      Summable (taylorMajorant F radii) ∧ (∑' m,taylorMajorant F radii m)≤8 := by
  intro r
  let K := 1+4*R+2*R^2
  have kp : 0<K := by dsimp [K]; positivity
  have rp : 0<r := by dsimp [r]; positivity
  refine ⟨rp,?_⟩
  intro u v κ p hu hv inj live F radii
  let major (m : Option (Fin 2) →₀ ℕ) := ∏ j,(1/2:ℝ)^(m j)
  have geom : HasSum major 8 := by
    have g := TauCeti.hasSum_prod_geometric_of_norm_lt_one
      (r := fun _ : Option (Fin 2) => (1/2:ℝ)) (by intro j; norm_num)
    have h := (Finsupp.equivFunOnFinite : (Option (Fin 2) →₀ ℕ) ≃ (Option (Fin 2) → ℕ)).hasSum_iff.mpr g
    change HasSum major (∏ i : Option (Fin 2), (1-(1/2:ℝ))⁻¹) at h
    simpa using (show (∏ i : Option (Fin 2), (1-(1/2:ℝ))⁻¹)=8 by norm_num [Fintype.prod_option,Fin.prod_univ_two]) ▸ h
  have bound (m) : taylorMajorant F radii m≤ major m := by
    have localBound (b) := spatialBound R u v κ hu hv (spatial m) b inj live
    have ub : ‖planeQuarticTaylorArray p κ m‖≤(4*K)^(spatial m).degree := by
      unfold planeQuarticTaylorArray
      split
      · exact localBound false
      · exact localBound true
      · simp; positivity
    change ‖planeQuarticTaylorArray p κ m‖*(∏ j,radii j^(m j))≤ major m
    rw [show (∏ j,radii j^(m j))=(1/2:ℝ)^(m none)*r^(spatial m).degree by
      rw [Fintype.prod_option,Fin.prod_univ_two,deg2,pow_add]; rfl]
    change _≤∏ j,(1/2:ℝ)^(m j)
    rw [Fintype.prod_option,Fin.prod_univ_two]
    calc
      _ ≤ (4*K)^(spatial m).degree*((1/2:ℝ)^(m none)*r^(spatial m).degree) := by gcongr
      _ = (1/2:ℝ)^(m none)*((4*K*r)^(spatial m).degree) := by simp only [mul_pow]; ring
      _ = _ := by
        rw [show 4*K*r=1/2 by change 4*K*(1/(8*K))=1/2; field_simp [kp.ne']; norm_num,deg2,pow_add]; rfl
  have sm := Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _)
    (prod_nonneg fun j _ => pow_nonneg (show 0≤radii j by cases j <;> simp [radii,rp.le]) _)) bound geom.summable
  exact ⟨sm,(sm.tsum_le_tsum bound geom.summable).trans_eq geom.tsum_eq⟩

/-- The low-weight term survives in the coefficientwise closure of the
three-variable series actually used by the determinant estimate. -/
theorem planeQuarticSeriesContact (R w z : ℝ) (rn : 0≤R) (sw : 0≤w) (tz : 0≤z) :
    let S := {f : (Option (Fin 2) →₀ ℕ) → ℂ | ∃ (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ),
      let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
      (∀ j,‖u j‖≤R) ∧ (∀ j,‖v j‖≤R) ∧ Function.Injective p ∧ (∃ b,κ b≠0) ∧
        f=planeQuarticTaylorArray p κ}
    ∀ f ∈ closure S, ∃ m, Finsupp.weight (Option.elim' z (fun _ : Fin 2 => w)) m≤z+3*w ∧ f m≠0 := by
  intro S
  let extract (f : (Option (Fin 2) →₀ ℕ) → ℂ) (b : Bool) (m : Fin 2 →₀ ℕ) := f (withTime b m)
  have cont : Continuous extract := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  let T := {f : Bool → (Fin 2 →₀ ℕ) → ℂ | ∃ (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ),
    let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
    (∀ j,‖u j‖≤R) ∧ (∀ j,‖v j‖≤R) ∧ Function.Injective p ∧ (∃ b,κ b≠0) ∧ ∀ b m,
      f b m=(planeInverseSquareTerm p (fun i => κ b i/(planeQuarticMomentScale p κ:ℂ)) m.degree).coeff m}
  have subset : S ⊆ extract ⁻¹' closure T := by
    rintro f ⟨u,v,κ,hu,hv,inj,live,rfl⟩
    exact subset_closure ⟨u,v,κ,hu,hv,inj,live,fun b m => slice _ κ b m⟩
  intro f hf
  have hit : extract f ∈ closure T := closure_minimal subset (isClosed_closure.preimage cont) hf
  obtain ⟨b,a,_,bound,nz⟩ := planeNormalizedQuarticContact R w z rn sw tz (extract f) hit
  refine ⟨withTime b a,?_,nz⟩
  apply le_trans _ bound
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Fin.sum_univ_two,deg2]
  cases b <;> simp [withTime,add_mul]

end
end SquareFreeQuintic
