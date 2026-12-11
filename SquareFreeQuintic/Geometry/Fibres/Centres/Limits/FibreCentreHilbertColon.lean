/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbert
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.Ideal.Quotient.Colon
import Mathlib.Tactic

/-! The ordinary degree filtration of a homogeneous quotient under a colon cut. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset Filter
noncomputable section
variable {k : Type*} [Field k] {r : ℕ}
private abbrev A (r : ℕ) (k : Type*) [Field k] := MvPolynomial (Fin r) k

private theorem truncatedFactor (I : Ideal (A r k)) (hom : ∀ a∈I, ∀ j, homogeneousComponent j a∈I)
    {f : A r k} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) {p : A r k}
    (deg : p.totalDegree≤n+d) (mem : p∈Ideal.span {f}⊔I) :
    ∃ s : A r k, s.totalDegree≤n ∧ Ideal.Quotient.mk I (f*s)=Ideal.Quotient.mk I p := by
  classical
  obtain ⟨a,b,hb,eqn⟩ := Ideal.mem_span_singleton_sup.mp mem
  let q := Ideal.Quotient.mk I
  let U := range (a.totalDegree+1)
  let V := U.filter (·≤n)
  let s := ∑ j∈V,homogeneousComponent j a
  refine ⟨s,totalDegree_finsetSum_le (fun j hj =>
    (homogeneousComponent_isHomogeneous j a).totalDegree_le.trans (mem_filter.mp hj).2),?_⟩
  have high (j : ℕ) (hj : n<j) : q (homogeneousComponent j a*f)=0 := by
    have eqv := congrArg (homogeneousComponent (j+d)) eqn
    rw [map_add,hf.homogeneousComponent_mul_right,ite_eq_left (Nat.le_add_left d j),
      Nat.add_sub_cancel,homogeneousComponent_eq_zero (j+d) p (by omega)] at eqv
    have van : q (homogeneousComponent (j+d) b)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hom b hb _)
    have v := congrArg q eqv
    simpa only [map_add,van,add_zero,map_zero] using v
  have same : q (s*f) = q (a*f) := by
    conv_rhs => rw [←sum_homogeneousComponent a]
    simp only [s,sum_mul,map_sum]
    exact sum_subset (filter_subset ..) (fun j hj out => (high j (by
      by_contra! small
      exact out (mem_filter.mpr ⟨hj,small⟩))))
  have orig := congrArg q eqn
  rw [map_add,show q b=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero] at orig
  exact (congrArg q (mul_comm f s)).trans (same.trans orig)

/-- The filtered Hilbert functions in the colon exact sequence are additive at every
cutoff at least the degree of the homogeneous multiplier, even for a nonreduced ideal. -/
theorem fibreCentreFilteredColon (I : Ideal (MvPolynomial (Fin r) k))
    (hom : ∀ a∈I, ∀ j, homogeneousComponent j a∈I) {f : MvPolynomial (Fin r) k} {d : ℕ}
    (hf : f.IsHomogeneous d) (n : ℕ) : fibreCentreHilbert I (n+d) =
      fibreCentreHilbert (I⊔Ideal.span {f}) (n+d) + fibreCentreHilbert (I.colon {f}) n := by
  let J := I⊔Ideal.span {f}
  let C := I.colon {f}
  let V (T : Ideal (A r k)) (j : ℕ) := (totalSpace j).map (Ideal.Quotient.mkₐ k T).toLinearMap
  let φ := Ideal.Quotient.factorₐ k (show I≤J from le_sup_left)
  let π := φ.toLinearMap.domRestrict (V I (n+d))
  have rangeπ : LinearMap.range π=V J (n+d) := by
    change LinearMap.range (φ.toLinearMap.domRestrict _) = _
    rw [LinearMap.range_domRestrict]
    dsimp only [V]
    rw [←Submodule.map_comp]; rfl
  let μ := TauCeti.ColonQuotient.mulColon k I f
  let m := μ.domRestrict (V C n)
  have into (z : V C n) : m z∈V I (n+d) := by
    obtain ⟨a,ha,eqn⟩ := z.property
    refine ⟨f*a,mem_totalSpace.mpr ((totalDegree_mul ..).trans
      (by have := hf.totalDegree_le; have := mem_totalSpace.mp ha; omega)),?_⟩
    change Ideal.Quotient.mk I (f*a)=μ z.val
    rw [←eqn]
    exact (TauCeti.ColonQuotient.mulColon_mk k I f a).symm
  let g := m.codRestrict _ into
  have inj : Function.Injective g := fun x y e => Subtype.ext
    (TauCeti.ColonQuotient.mulColon_injective k I f (congrArg Subtype.val e))
  have exactness : LinearMap.range g=LinearMap.ker π := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact (TauCeti.ColonQuotient.exact_mulColon_factorₐ k I f _).mpr ⟨z.val,rfl⟩
    · intro hv
      obtain ⟨p,hp,ep⟩ := v.property
      have pj : p∈J := Ideal.Quotient.eq_zero_iff_mem.mp (show φ (Ideal.Quotient.mk I p)=0 by
        rw [show Ideal.Quotient.mk I p=v.val from ep]; exact hv)
      rw [show J=Ideal.span {f}⊔I from sup_comm ..] at pj
      obtain ⟨s,hs,eqn⟩ := truncatedFactor I hom hf n (mem_totalSpace.mp hp) pj
      refine ⟨⟨_,s,mem_totalSpace.mpr hs,rfl⟩,Subtype.ext ?_⟩
      change μ (Ideal.Quotient.mk C s)=v.val
      exact (TauCeti.ColonQuotient.mulColon_mk k I f s).trans (eqn.trans ep)
  let _ : Module.Finite k (totalSpace (σ := Fin r) (K := k) (n+d)) := totalSpace_finite _
  let _ : Module.Finite k (totalSpace (σ := Fin r) (K := k) n) := totalSpace_finite _
  have ker := LinearMap.finrank_range_of_inj inj
  rw [exactness] at ker
  have dims := LinearMap.finrank_range_add_finrank_ker π
  rw [rangeπ,ker] at dims
  exact dims.symm

/-- Translation by the generator degree accounts for the shift in the polynomial identity. -/
theorem fibreCentreHilbertColonPolynomial (I : Ideal (MvPolynomial (Fin r) k))
    (hom : ∀ a∈I, ∀ j, homogeneousComponent j a∈I) {f : MvPolynomial (Fin r) k} {d : ℕ}
    (hf : f.IsHomogeneous d) : Polynomial.taylor (d:ℚ) (coordinateHilbert I) =
      Polynomial.taylor (d:ℚ) (coordinateHilbert (I⊔Ideal.span {f})) + coordinateHilbert (I.colon {f}) := by
  apply polynomial_eq_of_eventually_nat_eval_eq
  have shift : Tendsto (fun n : ℕ => n+d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n d) tendsto_id
  filter_upwards [shift.eventually (coordinateHilbert_eventually I),
    shift.eventually (coordinateHilbert_eventually (I⊔Ideal.span {f})),coordinateHilbert_eventually (I.colon {f})]
    with n hi hj hc
  rw [Polynomial.eval_add,Polynomial.taylor_eval,Polynomial.taylor_eval,←Nat.cast_add,←hi,←hj,←hc]
  exact_mod_cast fibreCentreFilteredColon I hom hf n

end
end SquareFreeQuintic
