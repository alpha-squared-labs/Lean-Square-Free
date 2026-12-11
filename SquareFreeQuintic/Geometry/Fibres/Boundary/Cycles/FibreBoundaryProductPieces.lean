/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySurfaceProduct

/-! Hilbert functions of a base times a coordinate projective space. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Submodule
open scoped Pointwise
noncomputable section

/-- The coordinate projective subspace supported on the specified
indices, with all surviving homogeneous coordinates independent. -/
def fibreBoundaryCoordinateBlock (R : Type) [CommRing R] {p : ℕ} (ι : Fin (p+1) ↪ Fin 5) :
    Fin 5 → MvPolynomial (Fin (p+1)) R := Function.extend ι X (fun _ => 0)

private theorem coordinateSpan {R : Type} [CommRing R] [Algebra ℂ R] {p : ℕ} (ι : Fin (p+1) ↪ Fin 5) :
    span ℂ (Set.range (fibreBoundaryCoordinateBlock R ι)) = span ℂ (Set.range (X : Fin (p+1) → MvPolynomial _ R)) := by
  apply le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := hi
      rw [fibreBoundaryCoordinateBlock,ι.injective.extend_apply]
      exact subset_span (Set.mem_range_self _)
    · rw [fibreBoundaryCoordinateBlock,Function.extend_apply' _ _ _ hi]
      exact zero_mem _
  · rintro _ ⟨j,rfl⟩
    exact subset_span ⟨ι j,ι.injective.extend_apply ..⟩

private theorem monomialBlockRank {R : Type} [CommRing R] [Algebra ℂ R] {σ ι : Type} [Fintype ι]
    (W : Submodule ℂ R) [Module.Finite ℂ W] (m : ι → (σ →₀ ℕ)) (inj : Function.Injective m) :
    let c := Algebra.algHom ℂ R (MvPolynomial σ R)
    let T := span ℂ (Set.range fun i => monomial (m i) (1:R))
    Module.finrank ℂ (W.map c.toLinearMap * T : Submodule ℂ (MvPolynomial σ R)) =
      Module.finrank ℂ W * Fintype.card ι := by
  classical
  intro c T
  let f : (ι → W) →ₗ[ℂ] MvPolynomial σ R :=
    ∑ i, ((monomial (m i)).restrictScalars ℂ).comp (W.subtype.comp (LinearMap.proj i))
  have value (w : ι → W) : f w = ∑ i,monomial (m i) (w i).val := by simp [f]
  have read (w : ι → W) (i : ι) : (f w).coeff (m i) = w i := by
    rw [value,coeff_sum,Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [coeff_monomial,inj.ne ne]
    · simp
  have inject : Function.Injective f := by
    intro w w' eqn
    exact funext fun i => Subtype.ext ((read w i).symm.trans ((congrArg (fun z : MvPolynomial σ R => z.coeff (m i)) eqn).trans (read w' i)))
  have term (i : ι) (w : W) : monomial (m i) w.val ∈ f.range := by
    refine ⟨Pi.single i w,?_⟩
    rw [value,Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [Pi.single_eq_of_ne ne]
    · simp
  have space : W.map c.toLinearMap * T = f.range := by
    refine le_antisymm (Submodule.mul_le.mpr ?_) ?_
    · rintro _ ⟨w,hw,rfl⟩ z hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i,rfl⟩ := hz; simpa only [show c.toLinearMap w = C w from rfl,C_mul_monomial,mul_one] using term i ⟨w,hw⟩
      | zero => simp
      | add z z' _ _ hz hz' => simpa only [mul_add] using add_mem hz hz'
      | smul a z _ hz => simpa only [mul_smul_comm] using f.range.smul_mem a hz
    · rintro _ ⟨w,rfl⟩
      rw [value]
      apply sum_mem
      intro i _
      have mem := Submodule.mul_mem_mul (show C (w i).val ∈ W.map c.toLinearMap from ⟨_,(w i).property,rfl⟩)
        (show monomial (m i) (1:R) ∈ T from subset_span (Set.mem_range_self i))
      simpa only [C_mul_monomial,mul_one] using mem
  rw [space,LinearMap.finrank_range_of_inj inject,Module.finrank_pi_fintype]
  simp [mul_comm]

/-- The actual bihomogeneous piece with the opposite coordinate block
free on p+1 indices has rank H(a) times the number of degree-b monomials. -/
theorem fibreBoundaryCoordinateProductHilbert {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 5 → R) {p : ℕ} (ι : Fin (p+1) ↪ Fin 5) (a b : ℕ) :
    biHilbert (C ∘ x) (fibreBoundaryCoordinateBlock R ι) a b =
      biHilbert x (fun _ => 1) a 0 * (b+p).choose p := by
  classical
  let σ := Fin (p+1)
  let E := {z : σ → ℕ // ∑ i,z i=b}
  let enum := Sym.equivNatSumOfFintype σ b
  let : Fintype E := Fintype.ofEquiv (Sym σ b) enum
  let m (q : E) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm q.val
  have inj : Function.Injective m := fun _ _ eqn => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective eqn)
  have deg (z : σ →₀ ℕ) : z.degree = ∑ i,z i := by
    change z.sum (fun _ e => e) = _
    rw [Finsupp.sum_fintype]; simp
  have powers : (Set.range (X : σ → MvPolynomial σ R))^b = Set.range (fun i : E => monomial (m i) (1:R)) := by
    rw [←Set.image_univ,Finsupp.image_pow_eq_finsuppProd_image]
    ext v
    constructor
    · rintro ⟨z,⟨hz,_⟩,rfl⟩
      refine ⟨⟨z, (deg z).symm.trans hz⟩,?_⟩
      simp [monomial_eq,m]
    · rintro ⟨i,rfl⟩
      refine ⟨m i,⟨(deg _).trans i.property,Set.subset_univ _⟩,?_⟩
      simp [monomial_eq]
  let W := (span ℂ (Set.range x))^a
  have : Module.Finite ℂ W := Module.Finite.of_fg ((Submodule.fg_span (Set.finite_range x)).pow a)
  let c := Algebra.algHom ℂ R (MvPolynomial σ R)
  have base : (span ℂ (Set.range (C ∘ x : Fin 5 → MvPolynomial σ R)))^a = W.map c.toLinearMap := by
    rw [show W = (span ℂ (Set.range x))^a from rfl,Submodule.map_pow,Submodule.map_span,←Set.range_comp]
    rfl
  have card : Fintype.card E = (b+p).choose p := by
    rw [←Fintype.card_congr enum,Sym.card_sym_eq_choose,Fintype.card_fin]
    rw [show p+1+b-1=b+p by omega,Nat.choose_symm_add]
  unfold biHilbert
  rw [biMonomialSpanPowers,biMonomialSpanPowers x,coordinateSpan,base,Submodule.span_pow,powers,pow_zero,mul_one]
  exact (monomialBlockRank W m inj).trans (by rw [card])

end
end SquareFreeQuintic
