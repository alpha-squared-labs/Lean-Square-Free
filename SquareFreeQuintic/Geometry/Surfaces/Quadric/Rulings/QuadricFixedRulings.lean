/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricSplitCoordinate
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreRuling
import Mathlib.Tactic

/-! One Segre coordinate system for all five coordinate sections with unit fixed contribution. -/

@[expose] public section
namespace SquareFreeQuintic

open Module MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ

/-- In the branch (c=1), the five actual coordinate sections split
simultaneously into one line from each ruling of a smooth quadric. -/
theorem quadricTimeFixedRulingFactors {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (bad : Set ℂ) (finite : bad.Finite)
    (fixed : ∀ z ∉ bad, ∀ i : Fin 5, branchTimeCoordinateLeft D z i = 1)
    (e : Equiv.Perm (Fin 5)) :
    ∃ (c : Fin 5 → ℂ) (F : MvPolynomial (Fin 4) ℂ) (Q : QuadraticForm ℂ W)
      (f : Q.IsometryEquiv quadricSegreForm) (A B : Fin 5 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ),
      (∀ i, c i ≠ 0) ∧ (∑ i,c i • D.a i = 0) ∧ F.IsHomogeneous 2 ∧ Irreducible F ∧
      (∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G) ∧
      (∀ v, Q v = aeval v F) ∧ (∀ i, A i ≠ 0 ∧ B i ≠ 0) ∧
      ∀ i x y, cubicCommonSpaceLift e c (f.symm (quadricSegreVector x y)) i = A i x * B i y := by
  obtain ⟨_,c,live,relation⟩ := quadricLeftSpan D full degree
  let U := cubicCommonPlaneCoordinates e
  obtain ⟨F,hom,irr,kernel⟩ := quadricLeftEquation D full degree U
  obtain ⟨Q,form⟩ := homogeneousQuadricForm F hom
  obtain ⟨other,finite',components⟩ := quadricTimeSingleFixedComponent D full degree mixed
  obtain ⟨z,hz⟩ := (finite.union finite').exists_notMem
  have hfixed := fixed z (fun h => hz (Or.inl h))
  have line (i : Fin 5) : Q.polarBilin.Nondegenerate ∧
      ∃ u v : W, LinearIndependent ℂ (![u,v] : Fin 2 → W) ∧
        (∀ s t : ℂ, Q (s • u+t • v) = 0) ∧
        quadricLeftLinearCoordinate e c i u = 0 ∧ quadricLeftLinearCoordinate e c i v = 0 := by
    obtain ⟨p,hp,_,_,_,support,_,rank,_⟩ := components z (fun h => hz (Or.inr h)) i (hfixed i)
    have min : p.asIdeal ∈ (branchTimeSectionIdeal D z).minimalPrimes :=
      by simpa [coneMinimalComponents] using hp
    obtain ⟨nd,j,k,u,v,w,_,_,ind,spanEq,_,_,_,_,factor⟩ := quadricFixedPrimeSplitsCoordinate D full
      degree e c live relation F hom irr kernel Q form p.asIdeal (le_sup_left.trans min.le) i
      ((support i).mpr rfl) rank
    let a := u ∘ U
    let b := v ∘ U
    let x : Fin 3 → W := ![w,a,b]
    have same : (![a,b] : Fin 2 → W) = x ∘ Fin.succ := by
      funext j
      fin_cases j <;> rfl
    have ind' : LinearIndependent ℂ (![a,b] : Fin 2 → W) := by
      rw [same]
      exact ind.comp Fin.succ (Fin.succ_injective _)
    have one : a ∈ Submodule.span ℂ (Set.range x) := Submodule.subset_span ⟨1,rfl⟩
    have two : b ∈ Submodule.span ℂ (Set.range x) := Submodule.subset_span ⟨2,rfl⟩
    have ha : a ∈ (quadricLeftLinearCoordinate e c i).ker := by rwa [← spanEq]
    have hb : b ∈ (quadricLeftLinearCoordinate e c i).ker := by rwa [← spanEq]
    exact ⟨nd,a,b,ind',fun s t => by simpa using factor s t 0,ha,hb⟩
  obtain ⟨f⟩ := quadricSegreIsometry Q (line 0).1
  have factors (i : Fin 5) : ∃ A B : (Fin 2 → ℂ) →ₗ[ℂ] ℂ, A ≠ 0 ∧ B ≠ 0 ∧
      ∀ x y, cubicCommonSpaceLift e c (f.symm (quadricSegreVector x y)) i = A x * B y := by
    obtain ⟨_,u,v,ind,on,hu,hv⟩ := line i
    exact quadricSegreSectionFactors Q f _ (quadricLeftLinearCoordinateNonzero e c live i) u v ind on hu hv
  choose A B aLive bLive product using factors
  exact ⟨c,F,Q,f,A,B,live,relation,hom,irr,kernel,form,fun i => ⟨aLive i,bLive i⟩,product⟩

end
end SquareFreeQuintic
