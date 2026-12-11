/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionPostulation
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import all SquareFreeQuintic.Geometry.Projections.PairedRightProjectionRank
import Mathlib.Tactic

/-! A birational left triple of a quartic image has a centre point. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Module MvPolynomial OAI.QuarticPowerFree Submodule
open scoped Pointwise Topology
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem centreFreePowers {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (I : Fin 3 ↪ Fin 5)
    (free : ∀ z : Fin 5 → ℂ, fibreCentreOnProjectedSurface x z → (∀ i, z (I i)=0) → z=0) :
    let U := span ℂ (Set.range x)
    let V := span ℂ (Set.range (x ∘ I))
    ∃ b : ℕ, ∀ n : ℕ, U^(n+b)=U^b*V^n := by
  intro U V
  let S := fibreCentreSurfaceIdeal x
  let J : Ideal (MvPolynomial (Fin 5) ℂ) := Ideal.span (Set.range (fun i => X (I i)))
  let H := S ⊔ J
  have origin (z : Fin 5 → ℂ) (hz : z ∈ zeroLocus ℂ H) : z=0 := by
    apply free z ((surfaceConePoints x z).mp (zeroLocus_anti_mono le_sup_left hz))
    intro i
    simpa only [aeval_X] using hz (X (I i)) (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))
  let _ := finiteOrigin H origin
  let b := finrank ℂ (MvPolynomial (Fin 5) ℂ ⧸ H)
  have hom := (graded H).mpr (((graded S).mp (fibreCentreSurfaceHomogeneous x)).sup
    (Ideal.homogeneous_span _ _ (by rintro _ ⟨i,rfl⟩; exact ⟨1,isHomogeneous_X ..⟩) :
      J.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ)))
  have high (n : ℕ) (large : b≤n) (P : MvPolynomial (Fin 5) ℂ) (hp : P.IsHomogeneous (n+1)) : P∈H := by
    obtain ⟨A,eq⟩ := fibreCentreFiniteCutoff H b le_rfl (Ideal.Quotient.mk H P)
    have eq' : Ideal.Quotient.mk H P = Ideal.Quotient.mk H A.val := eq.symm
    have mem : P-A.val∈H := Ideal.Quotient.eq.mp eq'
    have vanish : homogeneousComponent (n+1) A.val=0 := homogeneousComponent_eq_zero _ _
      ((mem_totalSpace.mp A.property).trans_lt (Nat.lt_succ_of_le large))
    simpa only [map_sub,homogeneousComponent_eq_self hp,vanish,sub_zero] using hom _ mem (n+1)
  have step (n : ℕ) (large : b≤n) : U^(n+1)=U^n*V := by
    refine le_antisymm ?_ ?_
    · rw [show U^(n+1) = _ from (TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow x (n+1)).symm]
      rintro _ ⟨P,hP,rfl⟩
      have degree := (mem_homogeneousSubmodule ..).mp hP
      obtain ⟨A,hA,T,hT,e⟩ := Submodule.mem_sup.mp (high n large P degree)
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hT
      have part (i : Fin 3) : homogeneousComponent (n+1) (c i*X (I i)) =
          homogeneousComponent n (c i)*X (I i) := by
        rw [(isHomogeneous_X ℂ (I i)).homogeneousComponent_mul_right,ite_eq_left (by omega : 1≤n+1),Nat.add_sub_cancel]
      rw [←hc] at e
      have eq := congrArg (homogeneousComponent (n+1)) e
      simp only [map_add,map_sum,part,homogeneousComponent_eq_self degree] at eq
      let R (i : Fin 3) := homogeneousComponent n (c i)
      have vanish : aeval x (homogeneousComponent (n+1) A)=0 :=
        (fibreCentreSurfaceEquation x _ (homogeneousComponent_isHomogeneous ..)).mp
          (fibreCentreSurfaceHomogeneous x A hA _)
      have val := congrArg (aeval (R := ℂ) x) eq
      simp only [map_add,map_sum,map_mul,aeval_X,vanish,zero_add] at val
      change aeval x P ∈ U^n*V
      rw [←val]
      apply Submodule.sum_mem
      intro i _
      apply mul_mem_mul _ (show x (I i)∈V from subset_span (Set.mem_range_self i))
      rw [show U^n = _ from (TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow x n).symm]
      exact ⟨R i,homogeneousComponent_isHomogeneous ..,rfl⟩
    · rw [pow_succ]
      exact mul_le_mul_right (span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨I i,rfl⟩) : V ≤ U) _
  refine ⟨b,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+b=n+b+1 by omega,step (n+b) (Nat.le_add_left ..),ih,pow_succ,mul_assoc]

/-- A generically one-to-one projection to three coordinates of a
surface of degree greater than one meets the centre of projection. -/
theorem birationalTripleCentrePoint {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) {e : ℕ} (degree : projectedDegree x 2 e) (large : 1<e)
    (I : Fin 3 ↪ Fin 5) (pivot : x (I 0)≠0)
    (gen : IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => x (I j.succ)/x (I 0)))=⊤) :
    ∃ z : Fin 5 → ℂ,z≠0 ∧ fibreCentreOnProjectedSurface x z ∧ ∀ i,z (I i)=0 := by
  classical
  by_contra! absent
  let x' (i : Fin 5) := x i/x (I 0)
  let y := x' ∘ I
  let U := span ℂ (Set.range x')
  let V := span ℂ (Set.range y)
  have free (z : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface x' z) (zero : ∀ i,z (I i)=0) : z=0 := by
    by_contra live
    have pt : fibreCentreOnProjectedSurface x z := by
      intro P n hp hP
      apply point P n hp
      have scale : x' = (x (I 0))⁻¹ • x := funext fun i => div_eq_inv_mul _ _
      rw [scale,hp.aeval_smul_of_algebra,hP,smul_zero]
    obtain ⟨i,hi⟩ := absent z live pt
    exact hi (zero i)
  obtain ⟨b,powers⟩ := centreFreePowers x' I free
  have genY : IntermediateField.adjoin ℂ (Set.range y)=⊤ :=
    top_unique (gen ▸ (IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i,rfl⟩; exact ⟨i.succ,rfl⟩) :
      IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => x (I j.succ)/x (I 0))) ≤ _))
  obtain ⟨c,bound⟩ := finiteBlockHilbertUpper (E := K) (U^b) ((fg_span (Set.finite_range x')).pow b)
    y 0 (div_self pivot) genY
  have card (n : ℕ) : finrank ℂ (V^n : Submodule ℂ K)≤(n+2).choose 2 := by
    rw [show V^n=_ from (TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow y n).symm]
    have upper := LinearMap.finrank_range_le ((aeval (R := ℂ) y).toLinearMap.domRestrict (homogeneousSubmodule (Fin 3) ℂ n))
    rw [LinearMap.range_domRestrict,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,
      Nat.multichoose_eq,show 3+n-1=n+2 by omega,Nat.choose_symm_of_eq_add (show n+2=n+2 from rfl)] at upper
    exact upper
  have comp (n : ℕ) : biHilbert x (fun _ => 1) (n+b) 0 ≤ (c+n+2).choose 2 := by
    rw [biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id x (fun _ => 1) x' (fun _ => 1) (x (I 0)) 1
      pivot one_ne_zero (fun i => (mul_div_cancel₀ _ pivot).symm) (fun _ => by simp)]
    rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
    change finrank ℂ (U^(n+b) : Submodule ℂ K) ≤ _
    rw [powers]
    have eq (k : ℕ) : (V^k : Submodule ℂ K).map (IsScalarTower.toAlgHom ℂ K K).toLinearMap=V^k := by
      change (V^k : Submodule ℂ K).map LinearMap.id=V^k
      exact Submodule.map_id _
    have h := bound n
    rw [eq,Module.finrank_self,one_mul] at h
    exact h.trans (card (c+n))
  have lim := degree.2.comp (tendsto_add_atTop_nat b)
  have lim' : Tendsto (fun n : ℕ => 2*(biHilbert x (fun _ => 1) (n+b) 0:ℝ)/((n+b:ℕ):ℝ)^2)
      atTop (𝓝 (e:ℝ)) := by simpa only [Function.comp_def,Nat.factorial_two,Nat.cast_ofNat] using lim
  have upper := chooseRightLimit 1 (c+2)
  have le := le_of_tendsto_of_tendsto lim' upper (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [one_mul,show n+(c+2)=c+n+2 by omega]
    have num : 2*(biHilbert x (fun _ => 1) (n+b) 0:ℝ) ≤ 2*((c+n+2).choose 2:ℝ) := by gcongr; exact comp n
    exact (div_le_div_of_nonneg_right num (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; omega)))
  have small : e≤1 := by exact_mod_cast (show (e:ℝ)≤1 by simpa using le)
  omega

/-- In the quartic double orbit every left projection centre contains
an actual projective point of the original left image. -/
theorem quarticLeftCentreNonempty {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (leftFour : d 0=4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (I : Fin 3 ↪ Fin 5) :
    ∃ z : Fin 5 → ℂ,z≠0 ∧ fibreCentreOnProjectedSurface D.a z ∧ ∀ i,z (I i)=0 := by
  obtain ⟨left,degree⟩ := doubleOrbitLeftProjection D full mixed rows
  exact birationalTripleCentrePoint D.a degree (by omega) I (D.unitCoords (I 0)).1 (left I)

end
end SquareFreeQuintic
