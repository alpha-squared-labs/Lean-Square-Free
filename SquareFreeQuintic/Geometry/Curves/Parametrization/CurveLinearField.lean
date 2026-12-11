/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveConstantProjection
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraTower
import all SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis

/-! The degree-one projection generates the full curve function field. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Submodule IntermediateField
open scoped Pointwise Topology
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem ratioLower (a b : Fin 5 → K) (ha : a 0=1) (hb : b 0=1)
    (u v z : K) (hu : u∈span ℂ (Set.range a)) (hv : v∈span ℂ (Set.range a)) (nv : v≠0)
    (tr : Transcendental ℂ (u/v)) (outside : z∉adjoin ℂ {u/v})
    (hz : z∈span ℂ (Set.range a)*span ℂ (Set.range b)) (l s : ℕ) :
    2*(l+1)≤biHilbert a b (l+1) (s+1) := by
  classical
  let E := adjoin ℂ {u/v}
  let x : E := ⟨u/v,IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)⟩
  let U := span ℂ (Set.range a)
  let V := span ℂ (Set.range b)
  let W := U^(l+1)*V^(s+1)
  have ua : 1∈U := ha ▸ (subset_span (Set.mem_range_self 0) : a 0∈U)
  have vb : 1∈V := hb ▸ (subset_span (Set.mem_range_self 0) : b 0∈V)
  let pair : Fin 2 → K := ![z,1]
  have ind : LinearIndependent E pair := by
    apply linearIndependent_fin2.mpr
    refine ⟨one_ne_zero,fun c eqn => ?_⟩
    have val : (c:K)=z := by simpa [pair,Algebra.smul_def] using eqn
    exact outside (val ▸ c.property)
  have tx : Transcendental ℂ x := fun alg => tr (alg.algHom E.val)
  have inj := transcendental_iff_injective.mp tx
  let power (j : Fin (l+1)) := x^j.val
  have independent : LinearIndependent ℂ power := by
    have h := ((Polynomial.basisMonomials ℂ).linearIndependent.map' (Polynomial.aeval (R := ℂ) x).toLinearMap
      (LinearMap.ker_eq_bot.mpr inj)).comp (fun j : Fin (l+1) => j.val) Fin.val_injective
    simpa only [power,Function.comp_def,Polynomial.coe_basisMonomials,Polynomial.monomial_one_right_eq_X_pow,
      AlgHom.toLinearMap_apply,map_pow,Polynomial.aeval_X] using h
  let f := LinearMap.mulLeft ℂ (v^l)
  let column (j : Fin (l+1) × Fin 2) := f (power j.1 • pair j.2)
  have cols : LinearIndependent ℂ column := (linearIndependent_smul independent ind).map' f
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (pow_ne_zero _ nv)))
  have entry (j : Fin (l+1)) : v^l*(x:K)^j.val=u^j.val*v^(l-j.val) := by
    change v^l*(u/v)^j.val=_
    have split : v^l=v^j.val*v^(l-j.val) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [split,div_pow]; field_simp
  have mem (j : Fin (l+1) × Fin 2) : column j∈W := by
    have h : u^j.1.val*v^(l-j.1.val)∈U^l := by
      have m := mul_mem_mul (U.pow_mem_pow hu j.1.val) (U.pow_mem_pow hv (l-j.1.val))
      rwa [←pow_add,Nat.add_sub_of_le (by omega)] at m
    have p : pair j.2∈U*V := by
      rcases j with ⟨j,k⟩; fin_cases k
      · exact hz
      · change (1:K)∈U*V
        simpa only [one_mul] using mul_mem_mul ua vb
    have m := mul_mem_mul (mul_mem_mul h p) (V.pow_mem_pow vb s)
    change v^l*((x:K)^j.1.val*pair j.2)∈W
    rw [←mul_assoc,entry]
    simpa only [W,pow_succ,pow_succ',mul_assoc,mul_left_comm,mul_comm,one_pow,mul_one,one_mul] using m
  let g (j) : W := ⟨column j,mem j⟩
  have li : LinearIndependent ℂ g := LinearIndependent.of_comp W.subtype cols
  let : Module.Finite ℂ W := Module.Finite.of_fg
    (((fg_span (Set.finite_range a)).pow (l+1)).mul ((fg_span (Set.finite_range b)).pow (s+1)))
  rw [biHilbert,biMonomialSpanPowers]
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using li.fintype_card_le_finrank

private theorem fieldOfSlope (a b : Fin 5 → K) (ha : a 0=1) (hb : b 0=1)
    (gen : adjoin ℂ (Set.range a ∪ Set.range b)=⊤) (B : ℕ)
    (lim : Tendsto (fun k : ℕ => (biHilbert a b ((B+1)*k) k:ℝ)/(k:ℝ)) atTop (𝓝 (2*(B:ℝ)+1)))
    (u v : K) (hu : u∈span ℂ (Set.range a)) (hv : v∈span ℂ (Set.range a)) (nv : v≠0)
    (tr : Transcendental ℂ (u/v)) : adjoin ℂ {u/v}=⊤ := by
  apply top_unique
  rw [←gen,adjoin_le_iff]
  intro z hz
  by_contra outside
  have ua : (1:K)∈span ℂ (Set.range a) := ha ▸ subset_span (Set.mem_range_self 0)
  have vb : (1:K)∈span ℂ (Set.range b) := hb ▸ subset_span (Set.mem_range_self 0)
  have prod : z∈span ℂ (Set.range a)*span ℂ (Set.range b) := by
    rcases hz with left | right
    · simpa only [mul_one] using mul_mem_mul (subset_span left) vb
    · simpa only [one_mul] using mul_mem_mul ua (subset_span right)
  have squeeze : 2*((B:ℝ)+1)≤2*B+1 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    apply (le_div_iff₀ (by exact_mod_cast hk : 0<(k:ℝ))).mpr
    have pos : 0<(B+1)*k := Nat.mul_pos (Nat.succ_pos _) hk
    have h := ratioLower a b ha hb u v z hu hv nv tr outside prod ((B+1)*k-1) (k-1)
    rw [Nat.sub_add_cancel pos,Nat.sub_add_cancel hk] at h
    rw [mul_assoc]
    exact_mod_cast h
  linarith

/-- Every nonconstant quotient of linear coordinates of the degree-one
block is a parameter for the entire branch, including the other block. -/
theorem curveLinearProjectionField (D : Branch K) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (u v : K) (nv : v≠0) (tr : Transcendental ℂ (u/v))
    (side : (d 0=1 ∧ u∈span ℂ (Set.range D.a) ∧ v∈span ℂ (Set.range D.a)) ∨
      (d 1=1 ∧ u∈span ℂ (Set.range D.b) ∧ v∈span ℂ (Set.range D.b))) :
    adjoin ℂ {u/v}=⊤ := by
  rcases side with ⟨one,hu,hv⟩ | ⟨one,hu,hv⟩
  · apply fieldOfSlope D.a D.b D.normalized.1 D.normalized.2 D.generated (d 1) _ u v hu hv nv tr
    convert mixed (d 1+1) 1 (by omega) one_pos using 1 <;> simp [mixedVolume,Finset.sum_range_succ,one]; ring
  · have swap (l s) : biHilbert D.b D.a l s=biHilbert D.a D.b s l := by
      rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,mul_comm]
    apply fieldOfSlope D.b D.a D.normalized.2 D.normalized.1 (Set.union_comm .. ▸ D.generated) (d 0) _ u v hu hv nv tr
    convert mixed 1 (d 0+1) one_pos (by omega) using 1 <;> simp [swap,mixedVolume,Finset.sum_range_succ,one]; ring

private theorem varyingCoordinate (a b : Fin 5 → K) (ha : a 0=1) (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (side : (a=D.a ∧ b=D.b ∧ 0<d 0) ∨ (a=D.b ∧ b=D.a ∧ 0<d 1)) :
    ∃ i,Transcendental ℂ (a i) := by
  by_contra! all
  have only : span ℂ (Set.range a)=1 := by
    apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (ha ▸ subset_span (Set.mem_range_self 0)))
    rintro _ ⟨i,rfl⟩
    have mem : a i∈algebraicClosure ℂ K := mem_algebraicClosure_iff.mpr (not_not.mp (all i))
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at mem
    exact Submodule.mem_one.mpr (IntermediateField.mem_bot.mp mem)
  have stable (k) : biHilbert a b (2*k) k=biHilbert a b k k := by
    rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,only,one_pow,one_pow]
  have swap (l s) : biHilbert D.b D.a l s=biHilbert D.a D.b s l := by
    rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,mul_comm]
  rcases side with ⟨rfl,rfl,pos⟩ | ⟨rfl,rfl,pos⟩
  · have h := mixed 2 1 (by decide) one_pos
    simp only [one_mul,stable] at h
    have eqn := tendsto_nhds_unique h (by simpa only [one_mul] using mixed 1 1 one_pos one_pos)
    simp [mixedVolume,Finset.sum_range_succ] at eqn
    linarith [show (0:ℝ)<d 0 by exact_mod_cast pos]
  · simp only [swap] at stable
    have h := mixed 1 2 one_pos (by decide)
    simp only [one_mul,stable] at h
    have eqn := tendsto_nhds_unique h (by simpa only [one_mul] using mixed 1 1 one_pos one_pos)
    simp [mixedVolume,Finset.sum_range_succ] at eqn
    linarith [show (0:ℝ)<d 1 by exact_mod_cast pos]

/-- The degree-one alternative itself gives a nonconstant coordinate and an
isomorphism from the rational function field sending X to that coordinate. -/
theorem curveLinearRationalParameter (D : Branch K) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (a : Fin 5 → K) (side : (d 0=1 ∧ a=D.a) ∨ (d 1=1 ∧ a=D.b)) :
    ∃ (i : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] K), e RatFunc.X=a i := by
  have make (i : Fin 5) (tr : Transcendental ℂ (a i)) (unit : a 0=1) :
      ∃ e : RatFunc ℂ ≃ₐ[ℂ] K,e RatFunc.X=a i := by
    have nv : a 0≠0 := unit ▸ one_ne_zero
    have ratio : Transcendental ℂ (a i / a 0) := by simpa [unit] using tr
    have field := curveLinearProjectionField D d mixed (a i) (a 0) nv ratio (by
      rcases side with ⟨deg,rfl⟩ | ⟨deg,rfl⟩
      · exact Or.inl ⟨deg,subset_span (Set.mem_range_self _),subset_span (Set.mem_range_self _)⟩
      · exact Or.inr ⟨deg,subset_span (Set.mem_range_self _),subset_span (Set.mem_range_self _)⟩)
    rw [unit,div_one] at field
    let e := (RatFunc.algEquivOfTranscendental (a i) tr).trans ((IntermediateField.equivOfEq field).trans IntermediateField.topEquiv)
    exact ⟨e,by simp [e,IntermediateField.equivOfEq_apply]⟩
  rcases side with ⟨deg,rfl⟩ | ⟨deg,rfl⟩
  · obtain ⟨i,hi⟩ := varyingCoordinate D.a D.b D.normalized.1 D d mixed (Or.inl ⟨rfl,rfl,by omega⟩)
    exact ⟨i,make i hi D.normalized.1⟩
  · obtain ⟨i,hi⟩ := varyingCoordinate D.b D.a D.normalized.2 D d mixed (Or.inr ⟨rfl,rfl,by omega⟩)
    exact ⟨i,make i hi D.normalized.2⟩

/-- In particular the parameter may be chosen as a ratio of two coordinates
after the change from the conjugate block to the original integral basis. -/
theorem curveLinearBasisParameter (D : Branch K) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (a : Fin 5 → K) (side : (d 0=1 ∧ a=D.a) ∨ (d 1=1 ∧ a=D.b))
    (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det) :
    let z := (U.map (algebraMap ℂ K)).mulVec a
    ∃ (i j : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] K),z j≠0 ∧ e RatFunc.X=z i/z j := by
  classical
  intro z
  obtain ⟨k,g,hg⟩ := curveLinearRationalParameter D d mixed a side
  have varies : Transcendental ℂ (a k) := hg ▸ fun alg =>
    RatFunc.transcendental_X ((isAlgebraic_algHom_iff g.toAlgHom g.injective).mp alg)
  have normalized : a 0=1 := by rcases side with ⟨_,rfl⟩ | ⟨_,rfl⟩; exacts [D.normalized.1,D.normalized.2]
  have spans : span ℂ (Set.range z)=span ℂ (Set.range a) := spanMatrixRows U unit a
  have inZ (i) : a i∈span ℂ (Set.range z) := spans ▸ subset_span (Set.mem_range_self i)
  obtain ⟨j,nz⟩ : ∃ j,z j≠0 := by
    by_contra! zero
    have bot : span ℂ (Set.range z)≤⊥ := span_le.mpr (by rintro _ ⟨i,rfl⟩; simp [zero])
    have h := bot (inZ 0)
    rw [Submodule.mem_bot,normalized] at h
    exact one_ne_zero h
  obtain ⟨i,tr⟩ : ∃ i,Transcendental ℂ (z i/z j) := by
    by_contra! alg
    have line : span ℂ (Set.range z)≤ℂ ∙ z j := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      have mem : z i/z j∈algebraicClosure ℂ K := mem_algebraicClosure_iff.mpr (not_not.mp (alg i))
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at mem
      obtain ⟨c,eqn⟩ := IntermediateField.mem_bot.mp mem
      exact Submodule.mem_span_singleton.mpr ⟨c,by simpa only [Algebra.smul_def] using (eq_div_iff nz).mp eqn⟩
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (line (inZ 0))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line (inZ k))
    rw [Algebra.smul_def,normalized] at hb
    rw [Algebra.smul_def] at hc
    have scalar : algebraMap ℂ K (c/b)=a k := by
      rw [map_div₀,←hc,div_eq_mul_inv,inv_eq_of_mul_eq_one_right hb]
    exact varies (scalar ▸ isAlgebraic_algebraMap (c/b))
  have member (r) : z r∈span ℂ (Set.range a) := spans ▸ (subset_span (Set.mem_range_self r) : z r∈span ℂ (Set.range z))
  have field := curveLinearProjectionField D d mixed (z i) (z j) nz tr (by
    rcases side with ⟨deg,rfl⟩ | ⟨deg,rfl⟩
    · exact Or.inl ⟨deg,member i,member j⟩
    · exact Or.inr ⟨deg,member i,member j⟩)
  let e := (RatFunc.algEquivOfTranscendental (z i/z j) tr).trans ((IntermediateField.equivOfEq field).trans IntermediateField.topEquiv)
  exact ⟨i,j,e,nz,by simp [e,IntermediateField.equivOfEq_apply]⟩

end
end SquareFreeQuintic
