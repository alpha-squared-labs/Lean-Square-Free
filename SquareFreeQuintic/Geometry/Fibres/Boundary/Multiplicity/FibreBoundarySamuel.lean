/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundarySurfaceChart
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertGrowth
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Group.ForwardDiff
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay

/-! Computing the base Hilbert–Samuel growth from the original tangent cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing OAI.QuarticPowerFree
noncomputable section

attribute [local instance] Ideal.Quotient.field

private theorem lengthPowerLayers {R : Type} [CommRing R] (m : Ideal R) (t : ℕ) :
    Module.length R (R ⧸ m^t) = ∑ i ∈ Finset.range t, Module.length R (m.GradedPiece i) := by
  induction t with
  | zero =>
    have : Subsingleton (R ⧸ m^0) := by rw [pow_zero,Ideal.one_eq_top]; infer_instance
    simp [Module.length_eq_zero]
  | succ t ih =>
    let P := m^(t+1)
    let N := m^t
    have incl : P ≤ N := Ideal.pow_le_pow_right (by omega)
    let g := Submodule.factor incl
    let l := P.mkQ.comp N.subtype
    have ker : l.ker = Submodule.comap N.subtype P := by rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    have range : l.range = g.ker := by
      ext x
      obtain ⟨z,rfl⟩ := P.mkQ_surjective x
      change (∃ y : N,P.mkQ y = P.mkQ z) ↔ N.mkQ z = 0
      constructor
      · rintro ⟨y,hy⟩
        have diff : (z:R)-y.val ∈ P := (Submodule.Quotient.eq P).mp hy.symm
        exact (Submodule.Quotient.mk_eq_zero N).mpr (by simpa using (N.add_mem (incl diff) y.property))
      · intro hz
        exact ⟨⟨z,(Submodule.Quotient.mk_eq_zero N).mp hz⟩,rfl⟩
    have piece : Module.length R (m.GradedPiece t) = Module.length R g.ker :=
      ((Submodule.quotEquivOfEq _ _ ker.symm).trans (l.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ range))).length_eq
    rw [Finset.sum_range_succ,←ih,add_comm (Module.length R (R ⧸ m^t)) _,piece]
    exact Module.length_eq_add_of_exact g.ker.subtype g (Submodule.subtype_injective _)
      (Submodule.factor_surjective incl) (LinearMap.exact_subtype_ker_map g)

/-- The finite degree filtration of the tangent cone has the same dimension
as the corresponding colength in the local ring. Degree at most t uses the
power t+1. -/
theorem fibreBoundaryTangentHilbert {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}
    (u : Fin n → R) (inside : ∀ i,u i ∈ maximalIdeal R)
    (gen : maximalIdeal R ≤ Ideal.span (Set.range u)) (t : ℕ) :
    let m := maximalIdeal R
    let k := R ⧸ m
    let φ := Ideal.AssociatedGraded.mvPolynomialHom m inside
    let H := (totalSpace t).map φ.toLinearMap
    Module.length R (R ⧸ m^(t+1)) = (Module.finrank k H : ℕ∞) := by
  intro m k φ H
  classical
  have surj := Ideal.AssociatedGraded.mvPolynomialHom_surjective inside gen
  have allowed (j : Fin (t+1)) (x : m.GradedPiece j.val) :
      DirectSum.of m.GradedPiece j.val x ∈ H := by
    obtain ⟨p,hp⟩ := surj (DirectSum.of m.GradedPiece j.val x)
    refine ⟨homogeneousComponent j.val p,mem_totalSpace.mpr ((homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans (by omega)),?_⟩
    change φ (homogeneousComponent j.val p) = _
    rw [Ideal.AssociatedGraded.mvPolynomialHom_homogeneousComponent,hp,DirectSum.of_eq_same]
  have vanish (z : H) (i : ℕ) (hi : t < i) : z.val i = 0 := by
    obtain ⟨p,hp,eqn⟩ := z.property
    have zero : homogeneousComponent i p = 0 := homogeneousComponent_eq_zero _ _ ((mem_totalSpace.mp hp).trans_lt hi)
    have comp := Ideal.AssociatedGraded.mvPolynomialHom_homogeneousComponent inside i p
    rw [zero,map_zero] at comp
    change φ p=z.val at eqn
    simpa only [← eqn,DirectSum.zero_apply,DirectSum.of_eq_same] using
      congrArg (fun y : m.AssociatedGraded => y i) comp.symm
  let _ : AddCommGroup H := Submodule.addCommGroup (R := k) (M := m.AssociatedGraded) H
  let proj : H →ₗ[R] (∀ i : Fin (t+1),m.GradedPiece i.val) :=
    LinearMap.pi fun i => (DirectSum.component R ℕ m.GradedPiece i.val).comp (H.restrictScalars R).subtype
  have inj : Function.Injective proj := by
    intro x y h
    apply Subtype.ext
    apply DFinsupp.ext
    intro i
    by_cases hi : i < t+1
    · exact congrFun h ⟨i,hi⟩
    · rw [vanish x i (by omega),vanish y i (by omega)]
  have onto : Function.Surjective proj := by
    intro x
    let piece (i : Fin (t+1)) : H := ⟨DirectSum.of m.GradedPiece i.val (x i),allowed i _⟩
    refine ⟨∑ i,piece i,?_⟩
    funext j
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j]
    · exact DirectSum.of_eq_same ..
    · intro i _ ne
      exact DirectSum.of_eq_of_ne _ _ _ (fun eqn => ne (Fin.ext eqn.symm))
    · simp
  have len : Module.length R H = Module.length R (∀ i : Fin (t+1), m.GradedPiece i.val) :=
    LinearEquiv.length_eq (R := R) (LinearEquiv.ofBijective proj ⟨inj,onto⟩)
  have finite : Module.Finite k H := by
    let := totalSpace_finite (n := n) (K := k) t
    exact Module.Finite.map _ _
  rw [Module.length_pi_of_fintype,Fin.sum_univ_eq_sum_range (fun i => Module.length R (m.GradedPiece i)) (t+1),
    ← lengthPowerLayers m (t+1)] at len
  rw [←len,Module.length_eq_of_surjective (R := k) Ideal.Quotient.mk_surjective,Module.length_eq_finrank]

open Filter
open scoped Topology

/-- The polynomial giving the local colength in power t+1 has degree at
most the transcendence degree of the tangent cone, including singular bases. -/
theorem fibreBoundarySamuelPolynomial {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}
    (u : Fin n → R) (inside : ∀ i,u i ∈ maximalIdeal R)
    (gen : maximalIdeal R ≤ Ideal.span (Set.range u)) :
    ∃ P : Polynomial ℚ, (P.natDegree : Cardinal) ≤ fibreBoundaryTangentRank R ∧
      ∀ᶠ t : ℕ in atTop, ((Module.length R (R ⧸ (maximalIdeal R)^(t+1))).toNat : ℚ) = P.eval (t : ℚ) := by
  let m := maximalIdeal R
  let k := R ⧸ m
  let φ := Ideal.AssociatedGraded.mvPolynomialHom m inside
  let I := RingHom.ker φ.toRingHom
  have surj : Function.Surjective φ := Ideal.AssociatedGraded.mvPolynomialHom_surjective inside gen
  let E := Ideal.quotientKerAlgEquivOfSurjective surj
  have proper : I ≠ ⊤ := by
    intro full
    have one : (1 : MvPolynomial (Fin n) k) ∈ I := full ▸ Submodule.mem_top
    have eqn : (1 : m.AssociatedGraded) = 0 := (map_one φ).symm.trans one
    exact one_ne_zero ((Ideal.AssociatedGraded.algebraMap_quotient_injective (I := m))
      ((map_one _).trans (eqn.trans (map_zero _).symm)))
  obtain ⟨P,j,_,indep,_,T,bound⟩ := coordinate_hilbert_degree_independent I proper
  refine ⟨P,?_,eventually_atTop.mpr ⟨T,fun t ht => ?_⟩⟩
  · have dim : Algebra.trdeg k (MvPolynomial (Fin n) k ⧸ I) = fibreBoundaryTangentRank R := E.trdeg_eq
    simpa only [Cardinal.mk_fintype,Fintype.card_fin] using indep.cardinalMk_le_trdeg.trans dim.le
  · have rank := E.toLinearEquiv.finrank_map_eq ((totalSpace t).map (Ideal.Quotient.mkₐ k I).toLinearMap)
    have maps := Submodule.map_comp (Ideal.Quotient.mkₐ k I).toLinearMap E.toLinearMap (totalSpace t)
    have ranks := (congrArg (fun H : Submodule k m.AssociatedGraded => Module.finrank k H) maps).trans rank
    have len := congrArg ENat.toNat (fibreBoundaryTangentHilbert u inside gen t)
    simp only [ENat.toNat_natCast] at len
    exact (congrArg Nat.cast (len.trans ranks)).trans (bound t ht)

private theorem normalizedCoefficient (P : Polynomial ℚ) (r : ℕ) (deg : P.natDegree ≤ r)
    (f : ℕ → ℕ) (values : ∀ᶠ t : ℕ in atTop, P.eval (t : ℚ) = f t) :
    ∃ μ : ℕ, P.coeff r = (μ : ℚ)/r.factorial := by
  rcases deg.eq_or_lt with eqn | lt
  · subst r
    obtain ⟨T,later⟩ := eventually_atTop.mp values
    let d := P.natDegree
    let z : ℤ := ∑ i ∈ Finset.range (d+1), (-1 : ℤ)^(d-i) * d.choose i * (f (T+i) : ℤ)
    have diff := congrFun P.fwdDiff_iter_degree_eq_factorial (T : ℚ)
    rw [fwdDiff_iter_eq_sum_shift] at diff
    have coeff : (z : ℚ) = P.coeff d * d.factorial := by
      calc
        _ = ∑ i ∈ Finset.range (d+1), ((-1 : ℤ)^(d-i) * d.choose i) • P.eval ((T : ℚ) + i • (1 : ℚ)) := by
          dsimp only [z]
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [nsmul_eq_mul,mul_one,←Nat.cast_add,later (T+i) (by omega),zsmul_eq_mul]
          push_cast
          rfl
        _ = _ := by simpa only [d,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,Polynomial.leadingCoeff] using diff
    have nonneg : 0 ≤ P.coeff d := le_of_tendsto_of_tendsto tendsto_const_nhds
      (polynomial_coefficient_limit P d le_rfl) (by
        filter_upwards [values] with t ht
        rw [ht]
        positivity)
    have hz : 0 ≤ z := by
      exact_mod_cast (coeff.symm ▸ mul_nonneg nonneg (Nat.cast_nonneg d.factorial) : (0 : ℚ) ≤ z)
    refine ⟨z.toNat,(eq_div_iff (by positivity : (d.factorial : ℚ) ≠ 0)).mpr ?_⟩
    exact coeff.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg hz).symm)
  · exact ⟨0,by simp [Polynomial.coeff_eq_zero_of_natDegree_lt lt]⟩

/-- The normalized colength has a nonnegative integral Samuel multiplicity
in each integer degree bounding the tangent cone. It is zero in exponents
above the degree of the local Hilbert polynomial. -/
theorem fibreBoundarySamuelLimit {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}
    (u : Fin n → R) (inside : ∀ i,u i ∈ maximalIdeal R)
    (gen : maximalIdeal R ≤ Ideal.span (Set.range u)) (r : ℕ)
    (dim : fibreBoundaryTangentRank R ≤ r) :
    ∃ μ : ℕ, Tendsto (fun l : ℕ => ((Module.length R (R ⧸ (maximalIdeal R)^l)).toNat : ℝ)/(l:ℝ)^r)
      atTop (𝓝 ((μ : ℝ)/r.factorial)) := by
  obtain ⟨P,degree,eventually⟩ := fibreBoundarySamuelPolynomial u inside gen
  let Q := P.comp (Polynomial.X-1)
  have bound : P.natDegree ≤ r := by exact_mod_cast degree.trans dim
  have linear : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : ℚ)
  have degQ : Q.natDegree ≤ r := (Polynomial.natDegree_comp_le ..).trans (by simpa only [linear,mul_one] using bound)
  have values : ∀ᶠ l : ℕ in atTop, Q.eval (l : ℚ) = (Module.length R (R ⧸ (maximalIdeal R)^l)).toNat := by
    obtain ⟨T,hT⟩ := eventually_atTop.mp eventually
    filter_upwards [eventually_ge_atTop (T+1)] with l hl
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    simpa only [Q,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one,
      Nat.cast_succ,add_sub_cancel_right] using (hT l (by omega)).symm
  obtain ⟨μ,coeff⟩ := normalizedCoefficient Q r degQ _ values
  have limit := polynomial_coefficient_limit Q r degQ
  rw [coeff] at limit
  have cont := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  refine ⟨μ,?_⟩
  have realLimit := cont.continuousAt.tendsto.comp limit
  simp only [Rat.cast_div,Rat.cast_natCast] at realLimit
  apply realLimit.congr'
  filter_upwards [values] with l hl
  simp [Function.comp_apply,hl]

/-- On the actual surface chart the base and the pivot parameter colengths
have leading limits in degree two at a vertex and degree one at the generic
point of a coordinate line. Both lengths use the same normalization. -/
theorem fibreBoundarySurfaceSamuel {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (e : ℕ) (surface : projectedDegree x 2 e)
    (roots : Fin 5 → ℂ) (distinct : Function.Injective roots)
    (s : Set (Fin 4)) {n : ℕ} (coords : Fin (n+1) ≃ s)
    (contains : RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom ≤
      Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s))
    (d h : ℕ) (hd : 0<d) (hh : 0<h) (o j v : Fin (n+1)) (oj : o≠j) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let A := MvPolynomial (Fin 4) ℂ ⧸ I
    let P := (Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let S := Localization.AtPrime P
    let u (i : Fin (n+1)) := algebraMap A S (Ideal.Quotient.mk I (X (coords i).val))
    let t (i : Fin (n+1)) := algebraMap ℂ S (roots (p.succAbove (coords i).val))
    let B := MvPolynomial (Fin n) S
    let R := Localization.AtPrime (fibreBoundaryOppositePrime S (Fin n))
    let f := algebraMap S R
    let b := v.insertNth (1:R) (fun i : Fin n => algebraMap B R (X i))
    let Q := Ideal.span (Set.range fun i =>
      (fibreBoundaryPivotForm (f ∘ t) (fun i => b i^h) d o j i).eval (f ∘ u))
    ∃ μ : ℕ,
      Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ)^(n-1)) atTop (𝓝 ((μ : ℝ)/(n-1).factorial)) ∧
      Tendsto (fun l : ℕ => ((Module.length R (R ⧸ Q^l)).toNat : ℝ)/(l:ℝ)^(n-1)) atTop (𝓝 (((μ : ℝ)/(n-1).factorial)*(d:ℝ)^(n-1))) := by
  intro I A P S u t B R f b Q
  have inst : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  obtain ⟨gen,rank⟩ := fibreBoundarySurfaceChartRank x p e surface s coords contains
  have inside (i) : u i ∈ maximalIdeal S := gen ▸ Ideal.subset_span (Set.mem_range_self i)
  have dim : fibreBoundaryTangentRank S ≤ (n-1 : ℕ) := by
    have below : fibreBoundaryTangentRank S < n := by
      by_contra! h
      exact rank.not_ge (by simpa only [Nat.cast_add_one] using add_le_add h (le_refl (1 : Cardinal)))
    cases n with
    | zero => simpa using below.le
    | succ k => simpa using Cardinal.lt_natCast_add_one_iff.mp (by simpa only [Nat.cast_succ] using below)
  obtain ⟨a,limit⟩ := fibreBoundarySamuelLimit u inside gen.le (n-1) dim
  exact ⟨a,limit,(fibreBoundarySurfaceParameters x p e surface roots distinct s coords contains d h hd hh o j v oj).2
    (n-1) ((a : ℝ)/(n-1).factorial) limit⟩

end
end SquareFreeQuintic
