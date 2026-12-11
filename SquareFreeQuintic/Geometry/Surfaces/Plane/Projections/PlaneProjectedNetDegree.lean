/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneProjectedMinors
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section
private abbrev Ternary := MvPolynomial (Fin 3) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem primitivePivot (F : Fin 3 → Ternary) (proper : ∀ q, (∀ i,q∣F i) → IsUnit q)
    (b c : Ternary) (div : ∀ i,b∣c*F i) : b∣c := by
  let : StrongNormalizationMonoid Ternary := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid Ternary := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have u := proper (univ.gcd F) (fun i => Finset.gcd_dvd (mem_univ i))
  have sub := Finset.dvd_gcd (s := univ) (fun i _ => div i)
  exact u.dvd_mul_right.mp (sub.trans (Finset.gcd_mul_left' univ F c).dvd)

private theorem atGeneric (D : Branch K) (I : Fin 3 ↪ Fin 5) (H : Fin 3 → Ternary)
    (mem : planeRightEquation H ∈ imageIdeal D I) :
    (∑ i, aeval (D.a ∘ I) (H i)*D.b (I i)) = 0 := by
  let P := planeRightEquation H
  change eval₂Hom _ _ P = 0 at mem
  have h := congrArg (eval (fun _ : Bool => (1:K))) mem
  rw [map_zero,map_eval₂Hom] at h
  have van : aeval (Sum.elim (D.a ∘ I) (D.b ∘ I)) P=0 := by
    refine Eq.trans ?_ h
    rw [aeval_eq_eval₂Hom]
    apply eval₂Hom_congr
    · ext z; simp
    · funext t; cases t <;> simp
    · rfl
  simpa only [P,planeRightEquation,map_sum,map_mul,aeval_rename,aeval_X,Function.comp_def,Sum.elim_inl,Sum.elim_inr] using van

/-- The primitive three-coordinate cofactor map of an actual surface with a
right-linear projected equation has net degree λ + 2. The scale and polynomial
coordinates are tested at the generic point of the original branch. -/
theorem planeBranchProjectedNetDegree (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    {P : BiPoly 3} {l : ℕ} (hp : sectionEquation D I P l 1)
    (B : Fin 3 → MvPolynomial (Fin 3) ℂ) {h : ℕ} (deg : ∀ i,(B i).IsHomogeneous h)
    (proper : ∀ q, (∀ i,q∣B i) → IsUnit q) (s : K) (sn : s ≠ 0)
    (coords : ∀ i,aeval (D.a ∘ I) (B i)=s*D.b (I i)) : (B 0).totalDegree=l+2 := by
  classical
  obtain ⟨c,H,cn,sum,dh,row,ideal⟩ := planeProjectedEquationRows D I hp
  let F (i : Fin 3) : Ternary := C (c i)*X i^2
  let M := F ⨯₃ H
  have primitive := planeProjectedNetPrimitive D full I hp c H cn sum row ideal
  have df (i) : (F i).IsHomogeneous 2 := (isHomogeneous_X_pow i 2).C_mul _
  have dm (i : Fin 3) : (M i).IsHomogeneous (l+2) := by
    have term (i j) := (df i).mul (dh j)
    rw [Nat.add_comm]
    fin_cases i <;> exact (term _ _).sub (term _ _)
  have dot {u : Fin 3 → Ternary} {k : ℕ} (d : ∀ i,(u i).IsHomogeneous k)
      (mem : planeRightEquation u ∈ imageIdeal D I) : u ⬝ᵥ B=0 := by
    apply planeBranchHomogeneousFaithful D full I (IsHomogeneous.sum univ _ (k+h) (fun i _ => (d i).mul (deg i)))
    change aeval (D.a ∘ I) (∑ i,u i*B i)=0
    simp only [map_sum,map_mul,coords]
    simp_rw [mul_left_comm _ s,← mul_sum,atGeneric D I u mem,mul_zero]
  have fz := dot df (ideal ▸ Ideal.subset_span (by simp [F]))
  have hz := dot dh (row ▸ (ideal ▸ Ideal.subset_span (by simp) : P ∈ imageIdeal D I))
  have cross : M ⨯₃ B = 0 := by rw [show M = _ from rfl,cross_cross_eq_smul_sub_smul,fz,hz]; simp
  have parallel (i : Fin 3) : M 0*B i=B 0*M i := by
    fin_cases i
    · exact mul_comm ..
    · exact (sub_eq_zero.mp (show M 0*B 1-M 1*B 0=0 from congrFun cross 2)).trans (mul_comm ..)
    · exact (sub_eq_zero.mp (show M 2*B 0-M 0*B 2=0 from congrFun cross 1)).symm.trans (mul_comm ..)
  have bn : B 0 ≠ 0 := fun z => (mul_ne_zero sn (D.unitCoords _).2)
    ((coords 0).symm.trans (by rw [z,map_zero]))
  have mn : M 0 ≠ 0 := by
    intro z
    have every (i) : M i=0 := (mul_eq_zero.mp (by rw [← parallel,z,zero_mul] : B 0*M i=0)).resolve_left bn
    exact (prime_X (i := (0:Fin 3)) (R := ℂ)).not_isUnit
      (primitive (X 0) (fun i => by change X 0 ∣ M i; rw [every]; exact dvd_zero _))
  have associ : Associated (B 0) (M 0) := by
    apply associated_of_dvd_dvd
    · exact primitivePivot B proper (B 0) (M 0) (fun i => parallel i ▸ dvd_mul_right ..)
    · exact primitivePivot M primitive (M 0) (B 0) (fun i => (parallel i).symm ▸ dvd_mul_right ..)
  exact (le_antisymm (totalDegree_le_of_dvd_of_isDomain associ.dvd mn)
    (totalDegree_le_of_dvd_of_isDomain associ.symm.dvd bn)).trans ((dm 0).totalDegree mn)

end
end SquareFreeQuintic
