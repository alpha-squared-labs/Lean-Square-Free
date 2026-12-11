/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryIncidenceEuler
public import SquareFreeQuintic.Geometry.Fibres.Boundary.FibreBoundary
public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorSurfaceDegree
import SquareFreeQuintic.Geometry.Fibres.Direction.DirectionFibreDegree

/-! Two integral-ray cycle identities suffice for the real surface-fibre bounds. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset
open scoped Topology
noncomputable section

/-- The contribution of all boundary components to the Euler degree after
subtracting the original branch. The two orientations use the original
(a,b) order for the integral ray (1,j). -/
def fibreBoundaryRayContribution {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (left : Bool) (μ lines j : ℕ) : Prop :=
  let H (n : ℕ) := if left then
    coneCutDifference (fibreBoundaryShiftedProduct D.a n (n*j)) [(2,1),(2,1),(2,1)] 0 0
    else coneCutDifference (fibreBoundaryShiftedProduct D.b (n*j) n) [(1,2),(1,2),(1,2)] 0 0
  Tendsto (fun n : ℕ => 6*(H n-biHilbert D.a D.b n (n*j))/(n:ℝ)^3) atTop
    (𝓝 (if left then 20*(μ:ℝ)*j^3+6*(lines:ℝ)*j^2 else 10*(μ:ℝ)+12*(lines:ℝ)*j))

private theorem cubic (d : ℕ → ℕ) (t : ℝ) : mixedVolume 3 d 1 t=
    d 0+3*(d 1:ℝ)*t+3*(d 2:ℝ)*t^2+(d 3:ℝ)*t^3 := by
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose]

/-- The two integral rays determine the complete real
volume polynomial, including the vertex and line terms. -/
theorem fibreBoundaryTwoRayVolume {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=3) (hm : MixedDegrees D 3 d)
    (μ lines : ℕ) (t : ℝ) :
    (projectedDegree D.a 2 e → fibreBoundaryRayContribution D true μ lines 1 →
      fibreBoundaryRayContribution D true μ lines 2 → (e:ℝ)*(12*t^3+18*t^2+3*t)-20*μ*t^3-6*t^2*lines = mixedVolume 3 d 1 t) ∧
    (projectedDegree D.b 2 e → fibreBoundaryRayContribution D false μ lines 1 →
      fibreBoundaryRayContribution D false μ lines 2 → (e:ℝ)*(6+36*t+24*t^2)-10*μ-12*t*lines = mixedVolume 3 d 1 t) := by
  have point (j : ℕ) (hj : 0<j) : Tendsto (fun n : ℕ => 6*biHilbert D.a D.b n (n*j)/(n:ℝ)^3)
      atTop (𝓝 (mixedVolume 3 d 1 j)) := by
    simpa only [show (3:ℕ).factorial=6 from rfl, Nat.cast_ofNat,one_mul,Nat.cast_one,mul_comm j] using hm 1 j (by decide) hj
  have numeric {H : ℕ → ℝ} {j : ℕ} (hj : 0<j) {a b : ℝ}
      (total : Tendsto (fun n : ℕ => 6*H n/(n:ℝ)^3) atTop (𝓝 a))
      (diff : Tendsto (fun n : ℕ => 6*(H n-biHilbert D.a D.b n (n*j))/(n:ℝ)^3) atTop (𝓝 b)) :
      a-mixedVolume 3 d 1 j=b := by
    apply tendsto_nhds_unique _ diff
    simpa only [mul_sub,sub_div] using total.sub (point j hj)
  constructor
  · intro surface first second
    have ⟨zero,one⟩ := directionFibreMixedDegrees D 2 e d dim surface hm
    have row (j : ℕ) (hj : 0<j) (diff : fibreBoundaryRayContribution D true μ lines j) :
        (e:ℝ)*(12*(j:ℝ)^3+18*j^2+3*j)-mixedVolume 3 d 1 j=20*(μ:ℝ)*j^3+6*(lines:ℝ)*j^2 := by
      apply numeric hj _ diff
      simpa using (fibreBoundaryBranchIncidenceEuler D e 1 j (by decide) hj).1 surface
    have r1 := row 1 (by decide) first
    have r2 := row 2 (by decide) second
    norm_num [cubic,zero,one] at r1 r2 ⊢
    linear_combination (2*t^2-t^3)*r1 + ((t^3-t^2)/4)*r2
  · intro surface first second
    have ⟨three,two⟩ := cofactorFibreMixedDegrees D 3 e d (Or.inr rfl) dim surface hm
    change d 2=8*e at two
    have row (j : ℕ) (hj : 0<j) (diff : fibreBoundaryRayContribution D false μ lines j) :
        (e:ℝ)*(6+36*j+24*j^2)-mixedVolume 3 d 1 j=10*(μ:ℝ)+12*(lines:ℝ)*j := by
      apply numeric hj _ diff
      simpa using (fibreBoundaryBranchIncidenceEuler D e 1 j (by decide) hj).2 surface
    have r1 := row 1 (by decide) first
    have r2 := row 2 (by decide) second
    norm_num [cubic,three,two] at r1 r2 ⊢
    linear_combination (2-t)*r1+(t-1)*r2

/-- The limits at (1,1) and (1,2), the fixed fibre
mixed degrees, and the bounds on vertex and
line weights give the real-slope volume bounds. -/
theorem fibreBoundaryTwoRayBounds {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=3) (hm : MixedDegrees D 3 d)
    (μ lines : ℕ) (vertex : μ≤e/2) (line : 3*lines≤5*e) (t : ℝ) (ht : 0≤t) :
    (projectedDegree D.a 2 e → fibreBoundaryRayContribution D true μ lines 1 →
      fibreBoundaryRayContribution D true μ lines 2 → (e:ℝ)*(2*t^3+8*t^2+3*t)≤ mixedVolume 3 d 1 t) ∧
    (projectedDegree D.b 2 e → fibreBoundaryRayContribution D false μ lines 1 →
      fibreBoundaryRayContribution D false μ lines 2 → (e:ℝ)*(1+16*t+24*t^2)≤ mixedVolume 3 d 1 t) := by
  have corrected := fibreBoundaryTwoRayVolume D e d dim hm μ lines t
  have bounds := fibreVolumeOfBoundary e μ lines t (mixedVolume 3 d 1 t) ht vertex line
  exact ⟨fun base one two => bounds.1 (corrected.1 base one two).le,
    fun base one two => bounds.2 (corrected.2 base one two).le⟩

/-- Reduction of the entire fibre-volume assertion used in the determinant
cuts to the two integral-ray identities for each actual surface
base. The curve-base alternative uses the independently proved. -/
theorem fibreVolumesOfBoundaryRays {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (r e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=r) (hm : MixedDegrees D r d)
    (cycles : r=3 → ∀ side : Bool,projectedDegree (if side then D.a else D.b) 2 e →
      ∃ μ L : ℕ, μ≤e/2 ∧ 3*L≤5*e ∧ fibreBoundaryRayContribution D side μ L 1 ∧
        fibreBoundaryRayContribution D side μ L 2) (t : ℝ) (ht : 0<t) :
    (r=3 → projectedDegree D.a 2 e → (e:ℝ)*(2*t^3+8*t^2+3*t)≤ mixedVolume r d 1 t) ∧
    (r=3 → projectedDegree D.b 2 e → (e:ℝ)*(1+16*t+24*t^2)≤ mixedVolume r d 1 t) ∧
    (r=2 → projectedDegree D.b 1 e → 2*e≤d 0) := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl surface
    obtain ⟨μ,L,vertex,line,first,second⟩ := cycles rfl true surface
    exact (fibreBoundaryTwoRayBounds D e d dim hm μ L vertex line t ht.le).1 surface first second
  · rintro rfl surface
    obtain ⟨μ,L,vertex,line,first,second⟩ := cycles rfl false surface
    exact (fibreBoundaryTwoRayBounds D e d dim hm μ L vertex line t ht.le).2 surface first second
  · rintro rfl surface
    exact (cofactorSurfaceVolumeLower D e d dim surface hm).1

end
end SquareFreeQuintic
