/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryConeDimension

/-! The tangent equations from the base chart on the generic opposite chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

attribute [local instance] Ideal.Quotient.field

private theorem tangentKernelPresentation {R σ : Type} [CommRing R] (m : Ideal R)
    (u : σ → R) (inside : ∀ i, u i ∈ m) :
    let φ := Ideal.AssociatedGraded.mvPolynomialHom m inside
    let K := RingHom.ker φ.toRingHom
    let g (i : K × ℕ) := homogeneousComponent i.2 (i.1 : MvPolynomial σ (R ⧸ m))
    Ideal.span (Set.range g) = K := by
  intro φ K g
  have component (x : K) (n : ℕ) : g (x,n) ∈ K := by
    change φ (homogeneousComponent n (x : MvPolynomial σ (R ⧸ m))) = 0
    have zero : φ x = 0 := x.property
    rw [Ideal.AssociatedGraded.mvPolynomialHom_homogeneousComponent]
    change DirectSum.of m.GradedPiece n (φ x n) = 0
    rw [zero,DirectSum.zero_apply,map_zero]
  apply le_antisymm (Ideal.span_le.mpr ?_)
  · intro p hp
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun n _ => Ideal.subset_span (Set.mem_range_self (f := g) (⟨p,hp⟩,n))
  · rintro _ ⟨⟨x,n⟩,rfl⟩
    exact component x n

/-- The homogeneous equations over the original residue field continue to
vanish after passage to the opposite local chart. Its independent ratios
therefore give the reduction of the pivot equations using only the tangent
rank of the original base. -/
theorem fibreBoundaryLocalConeReduction {S R : Type} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (f : S →+* R) (localMap : maximalIdeal S ≤ (maximalIdeal R).comap f)
    {n : ℕ} (u : Fin (n+1) → S) (θ b : Fin (n+1) → R)
    (d s : ℕ) (hd : 0<d) (hs : 0<s) (o j p : Fin (n+1)) (oj : o≠j)
    (inside : ∀ i,u i∈maximalIdeal S)
    (source : maximalIdeal S≤Ideal.span (Set.range u))
    (target : maximalIdeal R≤Ideal.span (Set.range (f ∘ u)))
    (rank : fibreBoundaryTangentRank S + 1 < (n+1 : ℕ)) :
    let m := maximalIdeal R
    let k := S ⧸ maximalIdeal S
    letI : Algebra k (R ⧸ m) := (Ideal.quotientMap m f localMap).toAlgebra
    let L := AlgebraicClosure (R ⧸ m)
    let red := (algebraMap (R ⧸ m) L).comp (Ideal.Quotient.mk m)
    let Q := Ideal.span (Set.range fun i => (fibreBoundaryPivotForm θ (fun j => b j^s) d o j i).eval (f ∘ u))
    (∀ i,red (θ i)∈Set.range (algebraMap k L)) →
    Function.Injective (red ∘ θ) → red (b p)=1 → AlgebraicIndependent k ((red ∘ b) ∘ p.succAbove) →
    ∃ c : ℕ,m^(c+d)=Q*m^c := by
  intro m k L red Q roots distinct pivot independent
  let : Algebra k (R ⧸ m) := (Ideal.quotientMap m f localMap).toAlgebra
  let M := maximalIdeal S
  let φ := Ideal.AssociatedGraded.mvPolynomialHom M inside
  let K := RingHom.ker φ.toRingHom
  let g (i : K × ℕ) := homogeneousComponent i.2 (i.1 : MvPolynomial (Fin (n+1)) k)
  have eqn : Ideal.span (Set.range g) = K := tangentKernelPresentation M u inside
  have iso := Ideal.quotientKerAlgEquivOfSurjective (f := φ)
    (Ideal.AssociatedGraded.mvPolynomialHom_surjective inside source)
  have size : Algebra.trdeg k (MvPolynomial (Fin (n+1)) k ⧸ Ideal.span (Set.range g)) =
      fibreBoundaryTangentRank S :=
    ((Ideal.quotientEquivAlgOfEq k eqn).trans iso).trdeg_eq
  have hit (i) : (f ∘ u) i ∈ m := localMap (inside i)
  apply fibreBoundaryReductionOfCone (f ∘ u) θ b d s hd hs o j p oj hit target g Prod.snd
    (fun i => homogeneousComponent_isHomogeneous _ _) (size ▸ rank) _ roots distinct pivot independent
  intro i
  have mem : g i ∈ K := eqn ▸ Ideal.subset_span (Set.mem_range_self i)
  have vanish : φ (g i) = 0 := mem
  change Ideal.AssociatedGraded.mvPolynomialHom m hit ((g i).map (Ideal.quotientMap m f localMap)) = 0
  rw [← Ideal.AssociatedGraded.map_mvPolynomialHom f localMap inside]
  exact (congrArg (Ideal.AssociatedGraded.map f localMap) vanish).trans (map_zero _)

end
end SquareFreeQuintic
