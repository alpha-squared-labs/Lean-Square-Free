/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySurfaceOmitted
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryIncidenceWeights

/-! Vertex and line multiplicities for the two surface projections of a branch. -/

@[expose] public section
namespace SquareFreeQuintic
open IsLocalRing Finset
open Fin.NatCast
noncomputable section

/-- The original three-equation multiplicity on the p-th vertex, including
weight zero for an absent vertex. All opposite affine pivots are covered. -/
def fibreBoundaryVertexComponentWeight {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (θ : Fin 5 → ℂ) (p : Fin 5) (d N : ℕ) : Prop :=
  let s : Set (Fin 4) := Set.univ
  let coords := (Equiv.Set.univ (Fin 4)).symm
  (∀ contains : fibreBoundaryContainsAt x p s, ∀ v : Fin 4,
    fibreBoundaryParameterWeight (fibreBoundaryVertexIncidenceIdeal θ (fibreBoundaryOmittedEmbedding p coords)
      (fibreBoundaryBaseTuple x p s contains 3) (fibreBoundaryRatioTuple x p s contains v) d) 3 N) ∧
    (¬ fibreBoundaryContainsAt x p s → N=0)

/-- The original three-equation weight on the generic point of the pq
coordinate line, including an actual labelling of its three complementary
coordinates and all choices of opposite projective pivot. -/
def fibreBoundaryLineComponentWeight {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (θ : Fin 5 → ℂ) (p q : Fin 5) (d N : ℕ) : Prop :=
  let s := {i : Fin 4 | p.succAbove i ≠ q}
  (∃ coords : Fin 3 ≃ s, ∀ contains : fibreBoundaryContainsAt x p s, ∀ v : Fin 3,
    fibreBoundaryParameterWeight (fibreBoundaryLineIncidenceIdeal θ (fibreBoundaryOmittedEmbedding p coords)
      (fibreBoundaryBaseTuple x p s contains 2) (fibreBoundaryRatioTuple x p s contains v) p d) 3 N) ∧
    (¬ fibreBoundaryContainsAt x p s → N=0)

private theorem vertexWeight {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (θ : Fin 5 → ℂ) (distinct : Function.Injective θ) (p : Fin 5) (e : ℕ) (surface : projectedDegree x 2 e)
    (d h μ : ℕ) (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2))
    (weight : fibreBoundaryPivotWeight x p Set.univ 2 μ) :
    fibreBoundaryVertexComponentWeight x θ p d (h*(d^2*μ)) := by
  let s : Set (Fin 4) := Set.univ
  let coords := (Equiv.Set.univ (Fin 4)).symm
  let ι := fibreBoundaryOmittedEmbedding p coords
  refine ⟨fun contains v => ?_,fun absent => by rw [weight.2 absent]; simp⟩
  let u := fibreBoundaryBaseTuple x p s contains 3
  let b := fibreBoundaryRatioTuple x p s contains v
  have hd : 0<d := by rcases orientation with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hh : 0<h := by rcases orientation with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  obtain ⟨small,units,primary,old⟩ := fibreBoundarySurfaceOmittedWeight x p e surface θ distinct s coords contains
    μ d h weight hd hh (0:Fin 4) 1 v (by decide)
  have off : p ∉ Set.range ι := fun ⟨k,hk⟩ => Fin.succAbove_ne p (coords k).val hk
  have support (z : Fin 5) (hz : z ∉ Set.range ι) : z=p := by
    by_contra neq
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq neq
    exact hz ⟨coords.symm ⟨k,Set.mem_univ _⟩,by simp [ι,fibreBoundaryOmittedEmbedding]⟩
  exact fibreBoundaryVertexIncidenceWeight θ ι 0 1 (distinct.ne (ι.injective.ne (by decide))) u b p off support
    small units d h μ orientation primary old

private theorem lineWeight {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (θ : Fin 5 → ℂ) (distinct : Function.Injective θ) (p q : Fin 5) (pq : p≠q) (e : ℕ) (surface : projectedDegree x 2 e)
    (d h μ : ℕ) (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2))
    (weight : fibreBoundaryPivotWeight x p {i : Fin 4 | p.succAbove i ≠ q} 1 μ) :
    fibreBoundaryLineComponentWeight x θ p q d (h^2*d*μ) := by
  let s := {i : Fin 4 | p.succAbove i ≠ q}
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq pq.symm
  let lab (i : Fin 3) : s := ⟨t.succAbove i,by
    change p.succAbove (t.succAbove i) ≠ q
    rw [←ht]; exact p.succAbove_right_injective.ne (Fin.succAbove_ne t i)⟩
  have onto : Function.Surjective lab := by
    intro k
    have neq : k.val ≠ t := fun eqn => k.property (eqn ▸ ht)
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq neq
    exact ⟨i,Subtype.ext hi⟩
  let coords : Fin 3 ≃ s := Equiv.ofBijective lab ⟨fun _ _ eqn => t.succAbove_right_injective (congrArg Subtype.val eqn),onto⟩
  let ι := fibreBoundaryOmittedEmbedding p coords
  refine ⟨⟨coords,fun contains v => ?_⟩,fun absent => by rw [weight.2 absent]; simp⟩
  let u := fibreBoundaryBaseTuple x p s contains 2
  let b := fibreBoundaryRatioTuple x p s contains v
  have hd : 0<d := by rcases orientation with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hh : 0<h := by rcases orientation with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  obtain ⟨small,units,primary,old⟩ := fibreBoundarySurfaceOmittedWeight x p e surface θ distinct s coords contains
    μ d h weight hd hh (0:Fin 3) 1 v (by decide)
  have off : p ∉ Set.range ι := fun ⟨k,hk⟩ => Fin.succAbove_ne p (coords k).val hk
  have off' : q ∉ Set.range ι := fun ⟨k,hk⟩ => (coords k).property hk
  have support (z : Fin 5) (hz : z ∉ Set.range ι) : z=p ∨ z=q := by
    by_contra! neither
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq neither.1
    exact hz ⟨coords.symm ⟨k,neither.2⟩,by simp [ι,fibreBoundaryOmittedEmbedding]⟩
  change fibreBoundaryParameterWeight (fibreBoundaryOmittedIdeal θ ι 0 1 u b d h) 1 (d^1*μ) at old
  rw [pow_one] at old
  exact fibreBoundaryLineIncidenceWeight θ ι 0 1 (distinct.ne (ι.injective.ne (by decide))) u b p q pq off off' support
    small units d h μ orientation primary old

/-- For either projected surface, the vertex and line
weights determine the corresponding incidence
multiplicities at the generic boundary points. -/
theorem fibreBoundaryBranchIncidenceWeights {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (d : ℕ) (side : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1))
    (e : ℕ) (surface : projectedDegree x 2 e) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (μ : ℕ) (m : Fin 5 → Fin 2 → ℕ),
      let endpt (i : Fin 5) (j : Fin 2) := ρ (i+((j.val+1:ℕ):Fin 5))
      let total := ∑ j : Fin 2,∑ i : Fin 5,m i j
      (∀ p,fibreBoundaryPivotWeight x p Set.univ 2 μ ∧
        fibreBoundaryVertexComponentWeight x D.θ p d ((if d=2 then 4 else 2)*μ)) ∧
      (∀ i j,fibreBoundaryPivotWeight x (ρ i) {k : Fin 4 | (ρ i).succAbove k ≠ endpt i j} 1 (m i j) ∧
        fibreBoundaryLineComponentWeight x D.θ (ρ i) (endpt i j) d ((if d=2 then 2 else 4)*m i j)) ∧
      (∀ i j,m (i+1) j=m i j) ∧ μ ≤ e/2 ∧ 3*total ≤ 5*e ∧ total ≤ 5*(e/3) := by
  obtain ⟨ρ,μ,m,vertices,lines,cyclic,bounds⟩ := fibreBoundaryBranchPivotWeights D x (side.imp And.left And.left) e surface
  have diff : ∀ (i : Fin 5) (j : Fin 2),i ≠ i+((j.val+1:ℕ):Fin 5) := by decide
  refine ⟨ρ,μ,m,fun p => ⟨vertices p,?_⟩,fun i j => ⟨lines i j,?_⟩,cyclic,bounds⟩
  · rcases side with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · simpa using vertexWeight x D.θ D.distinct p e surface 2 1 μ (Or.inl ⟨rfl,rfl⟩) (vertices p)
    · simpa using vertexWeight x D.θ D.distinct p e surface 1 2 μ (Or.inr ⟨rfl,rfl⟩) (vertices p)
  · rcases side with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · simpa using lineWeight x D.θ D.distinct _ _ (ρ.injective.ne (diff i j)) e surface 2 1 (m i j) (Or.inl ⟨rfl,rfl⟩) (lines i j)
    · simpa using lineWeight x D.θ D.distinct _ _ (ρ.injective.ne (diff i j)) e surface 1 2 (m i j) (Or.inr ⟨rfl,rfl⟩) (lines i j)

end
end SquareFreeQuintic
