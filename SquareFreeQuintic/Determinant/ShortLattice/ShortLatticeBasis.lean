/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeColumns
public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeMargin
public import SquareFreeQuintic.Determinant.Plane.PlaneBranchColumns

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Submodule Filter Module
noncomputable section

/-- Change from conjugate coordinates to short coordinates at the generic point. -/
def shortConjugateMatrix {K : Type} [Field K] [NumberField K] (T : OAI.QuarticPowerFree.IntegralEmbeddingChart K 5)
    (axis : Fin 5) (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) : Matrix (Fin 5) (Fin 5) ℂ :=
  (shortBasisMatrix b).map (Int.castRingHom ℂ)*(integralGridMatrix T axis)⁻¹

theorem shortConjugateMatrixUnit {K : Type} [Field K] [NumberField K] (T : OAI.QuarticPowerFree.IntegralEmbeddingChart K 5)
    (axis : Fin 5) (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) : IsUnit (shortConjugateMatrix T axis b).det := by
  let _ : Invertible (shortBasisMatrix b) := b.invertibleToMatrix (Pi.basisFun ℤ (Fin 5))
  rw [shortConjugateMatrix, det_mul,det_nonsing_inv,Ring.inverse_eq_inv']
  change IsUnit (((Int.castRingHom ℂ).mapMatrix (shortBasisMatrix b)).det * _)
  rw [←RingHom.map_det]
  exact ((Matrix.isUnit_det_of_invertible (shortBasisMatrix b)).map _).mul (integralGridMatrixUnit T axis).inv

private theorem spanMatrixRows {F : Type*} [Field F] [Algebra ℂ F]
    (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det) (x : Fin 5 → F) :
    span ℂ (Set.range ((U.map (algebraMap ℂ F)).mulVec x))=span ℂ (Set.range x) := by
  have sub (M : Matrix (Fin 5) (Fin 5) ℂ) (z : Fin 5 → F) :
      span ℂ (Set.range ((M.map (algebraMap ℂ F)).mulVec z))≤ span ℂ (Set.range z) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (∑ k,algebraMap ℂ F (M i k)*z k)∈_
    exact sum_mem fun k _ => by simpa only [Algebra.smul_def] using (span ℂ (Set.range z)).smul_mem (M i k) (subset_span (Set.mem_range_self k))
  refine le_antisymm (sub U x) ?_
  have back := sub U⁻¹ ((U.map (algebraMap ℂ F)).mulVec x)
  have cancel : U⁻¹.map (algebraMap ℂ F)*U.map (algebraMap ℂ F)=1 := by
    change (algebraMap ℂ F).mapMatrix U⁻¹*(algebraMap ℂ F).mapMatrix U = _
    rw [←map_mul,U.nonsing_inv_mul unit,map_one]
  rwa [mulVec_mulVec,cancel,one_mulVec] at back

/-- One finite list of short-coordinate columns and its exact numerical budget.
The same label may be applied after any two invertible changes of coordinates. -/
structure HorizontalSurfaceMenu where
  degree : ℕ
  count : ℕ
  positive : 0<count
  columns : Fin count → FilteredSectionIndex 5 (degree*2) degree
  admissible : ∀ j,columns j ∈ filteredSectionMenu 5 (degree*2) degree
  margin : (count:ℝ)*degree-(∑ j,((columns j).1.val:ℝ)) < 0.1337*monomialWeight 2 count

/-- The basis of short-coordinate columns realizes the actual Hilbert
number in each layer of the filtered section space. -/
theorem shortLatticeFilteredColumnSet {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (hu : IsUnit U.det) (hv : IsUnit V.det) (A B : ℕ) :
    ∃ S ⊆ filteredSectionMenu 5 A B,
      LinearIndepOn ℂ (fun e : FilteredSectionIndex 5 A B =>
        aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V e)) (S : Set _) ∧
      S.card = biHilbert D.a D.b A B ∧
      (∀ k ≤ min (A/2) B, (S.filter (fun e => k ≤ e.1.val)).card = biHilbert D.a D.b (A-2*k) (B-k)) ∧
      (∑ e ∈ S, e.1.val) = ∑ k ∈ Icc 1 (min (A/2) B), biHilbert D.a D.b (A-2*k) (B-k) := by
  classical
  let φ := algebraMap ℂ F
  let a := (U.map φ).mulVec D.a
  let b := (V.map φ).mulVec D.b
  let c := D.a 1^2*D.b 1-D.a 0^2*D.b 0
  have same (l s : ℕ) : span ℂ (biMonomialValues a b l s)=span ℂ (biMonomialValues D.a D.b l s) := by
    rw [biMonomialSpanPowers,biMonomialSpanPowers,spanMatrixRows U hu D.a,spanMatrixRows V hv D.b]
  have hilb (l s : ℕ) : biHilbert a b l s=biHilbert D.a D.b l s :=
    by unfold biHilbert; rw [same]
  have live : c≠0 := by
    intro zero
    have eqn := congrArg (fun t => (D.n-φ (D.θ 0))*t) (sub_eq_zero.mp zero)
    change _*((D.a 1)^2*D.b 1)=_*((D.a 0)^2*D.b 0) at eqn
    simp only [←mul_assoc,φ,D.incidence] at eqn
    exact D.distinct.ne (by decide : (1:Fin 5)≠0) (φ.injective (by linear_combination -eqn))
  have mem : c∈span ℂ (biMonomialValues a b 2 1) := by
    rw [same,biMonomialSpanPowers,pow_one]
    let A := span ℂ (Set.range D.a)
    let B := span ℂ (Set.range D.b)
    have each (i) : D.a i^2*D.b i∈A^2*B := Submodule.mul_mem_mul (A.pow_mem_pow (subset_span ⟨i,rfl⟩) _)
      (show D.b i∈B from subset_span ⟨i,rfl⟩)
    exact (A^2*B).sub_mem (each 1) (each 0)
  obtain ⟨S,sub,ind,card,_,layers,orders⟩ := filteredSectionBasis a b c live mem A B
  simp only [hilb] at card layers orders
  have ev (e : FilteredSectionIndex 5 A B) : aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V e) =
      filteredSectionValue a b c e := by
    rw [aeval_eq_eval₂Hom]
    change eval₂ φ _ _ = _
    rw [shortFilteredPolynomialEval]
    simp only [map_one,one_mulVec]; rfl
  exact ⟨S,sub,by simpa only [ev] using ind,card,layers,orders⟩

/-- The full short-coordinate basis at any bidegree retains the actual
Hilbert cardinality and every order of the boundary filtration. -/
theorem shortLatticeFilteredBasis {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (hu : IsUnit U.det) (hv : IsUnit V.det) (A B : ℕ) :
    let L := biHilbert D.a D.b A B
    ∃ e : Fin L → FilteredSectionIndex 5 A B, (∀ j, e j ∈ filteredSectionMenu 5 A B) ∧
      LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (e j))) ∧
      (∑ j,((e j).1.val:ℝ)) =
        ∑ k ∈ Icc 1 (min (A/2) B),(biHilbert D.a D.b (A-2*k) (B-k):ℝ) := by
  classical
  obtain ⟨S,sub,ind,card,_,orders⟩ := shortLatticeFilteredColumnSet D U V hu hv A B
  let eqv := (Fintype.equivFinOfCardEq (show Fintype.card ↥S=S.card by simp)).symm
  let e := fun i => (eqv i).val
  have sum : (∑ j,((e j).1.val:ℝ))= ∑ k ∈ Icc 1 (min (A/2) B),(biHilbert D.a D.b (A-2*k) (B-k):ℝ) := by
    have ident := (Fintype.sum_equiv eqv (fun i => (e i).1.val) _ (fun _ => rfl)).trans
      (S.sum_coe_sort (fun t => t.1.val))
    exact_mod_cast ident.trans orders

  dsimp only
  rw [← card]
  exact ⟨e,fun j => sub (eqv j).property,ind.comp eqv eqv.injective,sum⟩

/-- The actual branch supplies such a list at every sufficiently large degree.
Its Hilbert counts and all filtration dimensions are invariant under the two
basis changes, although the selected monomials may depend on them. -/
theorem horizontalSurfaceMenus {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (degree : 56≤ mixedVolume 2 d 2 1) :
    ∀ᶠ m : ℕ in atTop, ∀ (U V : Matrix (Fin 5) (Fin 5) ℂ), IsUnit U.det → IsUnit V.det →
      ∃ E : HorizontalSurfaceMenu, E.degree=m ∧ LinearIndependent ℂ (fun j =>
        aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns j))) := by
  filter_upwards [horizontalSurfaceMargin D mixed degree] with m budget U V hu hv
  obtain ⟨e,menu,ind,orders⟩ := shortLatticeFilteredBasis D U V hu hv (m*2) m
  simp only [Nat.mul_div_cancel _ (by decide : 0<2),min_self] at orders
  let L := biHilbert D.a D.b (m*2) m
  have base : biHilbert D.a D.b 0 0 = 1 := by
    rw [biHilbert,biMonomialSpanPowers,pow_zero,pow_zero,one_mul,Submodule.one_eq_span,finrank_span_singleton one_ne_zero]
  have pos : 0 < L := (show 0 < biHilbert D.a D.b 0 0 by rw [base]; decide).trans_le
    (branchBiHilbertMono D (Nat.zero_le _) (Nat.zero_le _))
  have cut : (L:ℝ)*m-(∑ j,((e j).1.val:ℝ)) < 0.1337*monomialWeight 2 L := by
    rw [orders]
    exact budget
  let E : HorizontalSurfaceMenu := ⟨m,L,pos,e,menu,cut⟩
  exact ⟨E,rfl,ind⟩

end
end SquareFreeQuintic
