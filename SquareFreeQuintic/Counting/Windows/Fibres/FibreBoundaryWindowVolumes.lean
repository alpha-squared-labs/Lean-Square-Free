/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySplitWeights
import Mathlib.Tactic

/-! The two surface-base threshold rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Fin.NatCast
noncomputable section

/-- The vertex multiplicity and ten line weights give the direction-surface volume.
The threshold uses `0 < mo ≤ e` at the moving centre, strengthened to `mo ≤ e - 1`
when the total line weight exceeds `e`. -/
theorem directionBranchFibreWindow {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=3) (mixed : MixedDegrees D 3 d)
    (surface : projectedDegree D.a 2 e) (he : 0<e) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (μ : ℕ) (m : Fin 5 → Fin 2 → ℕ),
      let M := ∑ j : Fin 2, ∑ i : Fin 5, m i j
      (∀ p, fibreBoundaryPivotWeight D.a p Set.univ 2 μ) ∧
      (∀ i j, fibreBoundaryPivotWeight D.a (ρ i)
        {k : Fin 4 | (ρ i).succAbove k ≠ ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ t : ℝ, (e:ℝ)*(12*t^3+18*t^2+3*t)-20*μ*t^3-6*t^2*M = mixedVolume 3 d 1 t) ∧
      ∀ mo α : ℝ, 0 < mo → mo≤e → (e<M → mo≤(e:ℝ)-1) →
        let H (t : ℝ) := (α+(5-2*α)*t)/5
        let T (t : ℝ) := (4/3)*H t/(mixedVolume 3 d 1 t)^(1/3:ℝ) - (0.15605^2/mo)^(1/3:ℝ)
        T (1/2) < (if e=6 ∧ M=10 then 0.06725 else 0.0652) ∧
          (e=6 → M=10 → 1.33≤α → T (3/5)<0.0652) := by
  obtain ⟨ρ,μ,m,v,l,cyclic,bv,bl,_⟩ := fibreBoundaryBranchIncidenceWeights D D.a 2 (Or.inl ⟨rfl,rfl⟩) e surface
  have side : (D.a=D.a ∧ (2:ℕ)=2 ∧ (1:ℕ)=1) ∨ (D.a=D.b ∧ (2:ℕ)=1 ∧ (1:ℕ)=2) := Or.inl ⟨rfl,rfl,rfl⟩
  have diff : ∀ (i : Fin 5) (j : Fin 2),i≠i+((j.val+1:ℕ):Fin 5) := by decide
  have rays := fibreBoundaryRayOfSupportWeights D d mixed dim true e μ ρ m surface
    (fun p => fibreBoundaryVertexSignedWeight D D.a 2 1 e side surface p _ (v p).2)
    (fun i j => fibreBoundaryLineSignedWeight D D.a 2 1 e side surface _ _ (ρ.injective.ne (diff i j)) _ (l i j).2)
  let M := ∑ j : Fin 2, ∑ i : Fin 5, m i j
  have volume (t : ℝ) := (fibreBoundaryTwoRayVolume D e d dim mixed μ M t).1 surface
    (rays 1 (by decide)) (rays 2 (by decide))
  refine ⟨ρ,μ,m,fun p => (v p).1,fun i j => (l i j).1,volume,?_⟩
  intro mo α pos centre sharp
  obtain ⟨total,slices⟩ := fibreBoundaryOrbitSums m cyclic
  apply directionFibreWindowThreshold e μ m mo α (mixedVolume 3 d 1) he pos centre cyclic (by omega)
  · intro a
    rw [slices a]
    omega
  · exact sharp
  · exact fun t _ => (volume t).le

/-- At slope one half the cofactor-surface branch supplies its own volume
bound in both windows. -/
theorem cofactorBranchFibreWindow {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=3) (mixed : MixedDegrees D 3 d)
    (surface : projectedDegree D.b 2 e) (he : 0<e) (mo : ℝ) (pos : 0 < mo) (centre : mo≤e) :
    (2/3:ℝ)/(mixedVolume 3 d 1 (1/2))^(1/3:ℝ) - (0.15605^2/mo)^(1/3:ℝ) < 0.0652 := by
  apply cofactorHalfFibreThreshold e _ mo he pos centre
  have bound := (fibreBoundarySurfaceVolumeBounds D e d dim mixed (1/2) (by norm_num)).2 surface
  norm_num at bound
  linarith only [bound]

end
end SquareFreeQuintic
