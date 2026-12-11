/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryProjective
public import SquareFreeQuintic.Geometry.Branches.CoordinateRank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.FieldTheory.FinTrdeg

/-! Bounding a projective tangent direction over its original field of definition. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- Over any field extension, normalizing a nonzero point of an affine
homogeneous cone removes one transcendence degree. The quotient is taken
over the original field, before adjoining the generic opposite coordinates. -/
theorem fibreBoundaryConeRatioField {k L ι : Type} [Field k] [Field L] [Algebra k L] {m : ℕ}
    (g : ι → MvPolynomial (Fin m) k) (deg : ι → ℕ) (hom : ∀ i,(g i).IsHomogeneous (deg i))
    (z : Fin m → L) (van : ∀ i,aeval z (g i)=0) (h : Fin m) (nh : z h≠0) :
    let F := IntermediateField.adjoin k (Set.range fun i => z i/z h)
    Algebra.trdeg k F+1≤Algebra.trdeg k (MvPolynomial (Fin m) k ⧸ Ideal.span (Set.range g)) := by
  classical
  let w (i : Fin m) := z i/z h
  let F := IntermediateField.adjoin k (Set.range w)
  have : Algebra.EssFiniteType k F := IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite (Set.finite_range w))
  let d := (Algebra.trdeg k F).toNat
  have rank : Algebra.trdeg k F=d := (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k F)).symm
  obtain ⟨s,ind,card⟩ := (normalizedConeRank (F := k) w h (div_self nh) d rank).1
  let I := Ideal.span (Set.range g)
  let q := Ideal.Quotient.mkₐ k I
  let ev := aeval (R := k) (fun i => Polynomial.C (w i)*Polynomial.X)
  have kill : I≤RingHom.ker ev.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ev (g i)=0
    have coords : w=(z h)⁻¹ • z := funext fun j => by simp [w,div_eq_inv_mul]
    have v : aeval w (g i)=0 := by rw [coords,(hom i).aeval_smul_of_algebra,van,smul_zero]
    simp only [ev,(hom i).aeval_C_mul_X,v,map_zero,zero_mul]
  let f := Ideal.Quotient.liftₐ I ev kill
  let x (i : s) := q (X i.val)
  have values : (f ∘ x)=fun i : s => Polynomial.C (w i.val)*Polynomial.X := by
    funext i; change ev (X i.val)=_; exact aeval_X _ _
  have indep : AlgebraicIndependent k x := AlgebraicIndependent.of_comp f (values.symm ▸ ind)
  have bound := indep.cardinalMk_le_trdeg
  change Algebra.trdeg k F+1≤_
  simpa only [rank,Cardinal.mk_fintype,Fintype.card_coe,card,Nat.cast_add_one] using bound


attribute [local instance] Ideal.Quotient.field

/-- A cone of dimension at most two at a vertex, or at most one at a line,
supplies the direction-field bound on the normalized opposite chart. The
homogeneous equations are defined over the base residue field k before
extending the residue field to incorporate the opposite coordinates. -/
theorem fibreBoundaryReductionOfCone {R k ι : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field k] [Algebra k (R ⧸ maximalIdeal R)]
    {n : ℕ} (u θ b : Fin (n+1) → R) (d s : ℕ) (hd : 0<d) (hs : 0<s) (o j p : Fin (n+1)) (oj : o≠j)
    (inside : ∀ i,u i∈maximalIdeal R) (gen : maximalIdeal R≤Ideal.span (Set.range u))
    (g : ι → MvPolynomial (Fin (n+1)) k) (deg : ι → ℕ) (hom : ∀ i,(g i).IsHomogeneous (deg i))
    (rank : Algebra.trdeg k (MvPolynomial (Fin (n+1)) k ⧸ Ideal.span (Set.range g))+1<(n+1:ℕ)) :
    let m := maximalIdeal R
    let L := AlgebraicClosure (R ⧸ maximalIdeal R)
    let red := (algebraMap (R ⧸ maximalIdeal R) L).comp (Ideal.Quotient.mk m)
    let φ := Ideal.AssociatedGraded.mvPolynomialHom m inside
    let Q := Ideal.span (Set.range fun i => (fibreBoundaryPivotForm θ (fun j => b j^s) d o j i).eval u)
    (∀ i,(g i).map (algebraMap k (R ⧸ m))∈RingHom.ker φ.toRingHom) →
    (∀ i,red (θ i)∈Set.range (algebraMap k L)) →
    Function.Injective (red ∘ θ) → red (b p)=1 → AlgebraicIndependent k ((red ∘ b) ∘ p.succAbove) →
    ∃ c : ℕ,m^(c+d)=Q*m^c := by
  classical
  intro m L red φ Q eqns roots distinct pivot independent
  apply fibreBoundaryProjectiveReduction u θ b d s hd hs o j p oj inside gen distinct pivot independent
  intro z hz nz
  obtain ⟨h,nh⟩ : ∃ h,z h≠0 := by simpa only [ne_eq,funext_iff,Pi.zero_apply,not_forall] using nz
  let F := IntermediateField.adjoin k (Set.range fun i => z i/z h)
  have limit := fibreBoundaryConeRatioField g deg hom z (fun i => by
    have van := hz _ (eqns i)
    rw [aeval_def,eval₂_map] at van
    exact van) h nh
  refine ⟨h,F,nh,?_,?_,fun i => IntermediateField.subset_adjoin k _ ⟨i,rfl⟩⟩
  · exact lt_of_le_of_lt (by simpa only [add_assoc,one_add_one_eq_two] using add_le_add limit (le_refl (1:Cardinal))) rank
  · intro i; obtain ⟨c,eqn⟩ := roots i
    exact eqn ▸ F.algebraMap_mem c

end
end SquareFreeQuintic
