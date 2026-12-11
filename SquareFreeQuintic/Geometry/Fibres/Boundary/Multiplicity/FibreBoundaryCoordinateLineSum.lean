/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryLineSection
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryWeightedLine
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryCoordinateVertices
import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionDegree

/-! The contribution of distinct coordinate lines in one coordinate hyperplane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

private theorem lineCutLower {A : Type} [CommRing A] (x : A)
    (p : PrimeSpectrum (A ⧸ Ideal.span {x})) (m : ℕ) :
    let F := Ideal.span {x}
    let P := PrimeSpectrum.comap (Ideal.Quotient.mk F) p
    let L := Localization.AtPrime p.asIdeal
    fibreBoundaryLinePointLimit P m → Module.length L L ≠ ⊤ → (m:ℕ∞) ≤ Module.length L L := by
  intro F P L base proper
  let S := Localization.AtPrime P.asIdeal
  let a := algebraMap A S x
  have eqn := planeLocalizedIdealLength F p
  have mapped : F.map (algebraMap A S) = Ideal.span {a} := by rw [show F = Ideal.span {x} from rfl,Ideal.map_span,Set.image_singleton]
  change Module.length S (S ⧸ F.map (algebraMap A S)) = Module.length L L at eqn
  rw [mapped] at eqn
  have hx : x ∈ P.asIdeal := by
    change Ideal.Quotient.mk F x ∈ p.asIdeal
    rw [show Ideal.Quotient.mk F x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))]
    exact p.asIdeal.zero_mem
  have len := ENat.natCast_toNat proper
  have lower := fibreBoundaryLineSlice a ((IsLocalization.AtPrime.to_map_mem_maximal_iff S P.asIdeal x).mpr hx)
    m (Module.length L L).toNat base (eqn.trans len.symm)
  exact (Nat.cast_le.mpr lower).trans len.le

private theorem weightsOnSection {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι]
    (x t : A) (p : ι ↪ PrimeSpectrum A) (m : ι → ℕ) (e : ℕ)
    (center : ∀ i, x ∈ (p i).asIdeal) (limits : ∀ i, fibreBoundaryLinePointLimit (p i) (m i))
    (dominates : ∀ i (U : Polynomial ℂ), U ≠ 0 → Polynomial.aeval t U ∉ (p i).asIdeal)
    (budget : fibreBoundaryPencilLengthBound (Ideal.Quotient.mk (Ideal.span {x}) t) e) : ∑ i, m i ≤ e := by
  classical
  let J := Ideal.span {x}
  let H := A ⧸ J
  let π : A →ₐ[ℂ] H := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨g,centres⟩ := liftVertexCentres x p center
  let pts := Finset.univ.map g
  have dom (r) (hr : r ∈ pts) (U : Polynomial ℂ) (nz : U ≠ 0) : Polynomial.aeval (π t) U ∉ r.asIdeal := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [Polynomial.aeval_algHom_apply]
    change Polynomial.aeval t U ∉ (PrimeSpectrum.comap (Ideal.Quotient.mk J) (g i)).asIdeal
    rw [centres]
    exact dominates i U nz
  have total := budget pts dom
  let len (r : PrimeSpectrum H) := Module.length (Localization.AtPrime r.asIdeal) (Localization.AtPrime r.asIdeal)
  have lower (i : ι) : (m i : ℕ∞) ≤ len (g i) := by
    have hi : g i ∈ pts := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have bounded : len (g i) ≤ (e:ℕ∞) := (Finset.single_le_sum (f := len) (fun _ _ => bot_le) hi).trans total
    refine lineCutLower x (g i) (m i) ?_ (bounded.trans_lt (WithTop.coe_lt_top e)).ne
    rw [centres]
    exact limits i
  have subtotal : ∑ i, (m i : ℕ∞) ≤ e := by
    apply (Finset.sum_le_sum fun i _ => lower i).trans
    simpa only [pts,Finset.sum_map,Function.comp_apply] using total
  exact_mod_cast subtotal

/-- Sum the actual surface weights on any collection of distinct coordinate
lines in X_a=0. Missing lines contribute zero. Both the affine pencil and
the distinct generic points are constructed from the five coordinates. -/
theorem fibreBoundaryCoordinateLineSum {K ι : Type} [Field K] [Algebra ℂ K] [Fintype ι]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ) (units : ∀ i, c i ≠ 0)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) (a : Fin 5) (va : v a ≠ 0)
    (u w : ι → Fin 5) (apart : ∀ i, u i ≠ w i) (off : ∀ i, a ≠ u i ∧ a ≠ w i)
    (distinct : Function.Injective (fun i => ({u i,w i} : Finset (Fin 5)))) (m : ι → ℕ)
    (weights : ∀ i, fibreBoundaryLineWeight (fun j => v j / ∑ k, algebraMap ℂ K (c k)*v k) c (u i) (w i) (m i)) :
    ∑ i, m i ≤ e := by
  classical
  let s := ∑ k, algebraMap ℂ K (c k)*v k
  let ev := aeval (R := ℂ) (fun j => v j / s)
  let I := RingHom.ker ev.toRingHom
  let A := MvPolynomial (Fin 5) ℂ ⧸ I
  let q : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  let x := q (X a)
  let J := Ideal.span {x}
  let H := A ⧸ J
  let π : A →ₐ[ℂ] H := Ideal.Quotient.mkₐ ℂ J
  let V := Submodule.span ℂ (Set.range fun j : Fin 5 => q (X j))
  let label (i : Fin 5) : ℂ := i.val
  let W := ∑ j, C (label j*c j)*X j
  let t := q W
  have hx : x ∈ V := Submodule.subset_span (Set.mem_range_self a)
  have ht : t ∈ V := by
    change q (∑ j, _) ∈ V
    rw [map_sum]
    apply V.sum_mem
    intro i _
    rw [map_mul,show q (C (label i*c i)) = algebraMap ℂ A (label i*c i) from q.commutes _,←Algebra.smul_def]
    exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have nx : x ≠ 0 := fun h => div_ne_zero va nonzero (by
    have z : ev (X a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mp h
    simpa [ev] using z)
  let L (i : ι) := aeval (R := ℂ) (fibreBoundaryLineCoordinates c (u i) (w i))
  let good (i : ι) := I ≤ RingHom.ker (L i).toRingHom
  let lives := Finset.univ.filter good
  have hgood (i : lives) : good i.val := (Finset.mem_filter.mp i.property).2
  let p (i : lives) := fibreBoundaryLinePoint I c (u i.val) (w i.val) (hgood i)
  have supp (i : lives) (j : Fin 5) : q (X j) ∉ (p i).asIdeal ↔ j ∈ ({u i.val,w i.val} : Finset (Fin 5)) := by
    change (L i.val) (X j) ≠ 0 ↔ _
    rw [show (L i.val) (X j) = _ from aeval_X (fibreBoundaryLineCoordinates c (u i.val) (w i.val)) j]
    exact fibreBoundaryLineCoordinateSupport c units _ _ _
  have inject : Function.Injective p := by
    intro i j same
    apply Subtype.ext
    apply distinct
    ext h
    rw [←supp i,←supp j,same]
  have center (i : lives) : x ∈ (p i).asIdeal := by
    by_contra no
    simpa [(off i.val).1,(off i.val).2] using (supp i a).mp no
  have zero : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
  have sectionBound := fibreBoundarySurfaceLineSum (H := H) v e surface c nonzero
  change ∀ (φ : A →ₐ[ℂ] H), Function.Surjective φ → ∀ b y : A,
    b ∈ V → y ∈ V → b ≠ 0 → φ b = 0 → fibreBoundaryPencilLengthBound (φ y) e at sectionBound
  have onto : Function.Surjective π := Ideal.Quotient.mk_surjective
  have budget := sectionBound π onto x t hx ht nx zero
  have dom (i : lives) (U : Polynomial ℂ) (nz : U ≠ 0) : Polynomial.aeval t U ∉ (p i).asIdeal := by
    let f := Ideal.Quotient.liftₐ I (L i.val) (hgood i)
    change f (Polynomial.aeval t U) ≠ 0
    rw [←Polynomial.aeval_algHom_apply f]
    have ht' : Transcendental ℂ (f t) := (fibreBoundaryCommonLinePencil c label units
      (Nat.cast_injective.comp Fin.val_injective) _ _ (apart i.val)).2
    exact (map_ne_zero_iff _ (transcendental_iff_injective.mp ht')).mpr nz
  have subtotal := weightsOnSection x t ⟨p,inject⟩ (fun i => m i.val) e center
    (fun i => (weights i.val).1 (hgood i)) dom budget
  have all : ∑ i, m i = ∑ i : lives, m i.val := by
    refine Eq.trans ?_ (Finset.sum_attach lives m).symm
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ no
    exact (weights i).2 (fun h => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  exact all.symm ▸ subtotal

end
end SquareFreeQuintic
