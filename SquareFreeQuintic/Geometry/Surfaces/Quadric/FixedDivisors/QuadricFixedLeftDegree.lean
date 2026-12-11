/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeGeneric
import SquareFreeQuintic.Geometry.Cones.Sections.ConeLinearConjugate
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import Mathlib.Tactic

/-! The common left multiplicity of the five coordinates. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem timeConjugateProduct (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 5)) (i : Fin 5) :
    conjugateBiSection σ π.symm (productCoordinate i) = productCoordinate (π i) := by
  simp [conjugateBiSection,productCoordinate]

private theorem timeConjugateScalar (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 5)) (c : ℂ) :
    conjugateBiSection σ π.symm (C c) = C (σ c) := by
  simp [conjugateBiSection]

private theorem timeConjugateLeft (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 5)) (i : Fin 5) :
    conjugateBiSection σ π.symm (X (.inl i)) = X (.inl (π i)) := by
  simp [conjugateBiSection]

private theorem timeConjugateFormValue (D : Branch K) (time : Transcendental ℂ D.n)
    (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 5)) (roots : ∀ i, σ (D.θ i) = D.θ (π i)) (z : ℂ) :
    let g := conjugateBiSection σ π.symm
    coneScaleEval D.a D.b (g (branchTimeSection D.θ z)) =
      coneScaleEval D.a D.b (branchTimeSection D.θ (σ z)) := by
  intro g
  let E := coneScaleEval D.a D.b
  let N := (branchTimePencil D.θ).1
  let L := (branchTimePencil D.θ).2
  have row (i : Fin 5) : E (productCoordinate i) = E N-E (C (D.θ i))*E L := by
    have eq := branchTimeSectionAtRoot D time i
    change E _ = 0 at eq
    rw [map_sub,sub_eq_zero] at eq
    exact eq.symm.trans (by change E (N-C (D.θ i)*L) = _; rw [map_sub,map_mul])
  have diff (i j : Fin 5) : E (productCoordinate i-productCoordinate j) =
      E (C (D.θ j-D.θ i))*E L := by
    rw [map_sub,row,row,map_sub C,map_sub E]
    ring
  have slope : E (g L) = E L := by
    let δ := D.θ (π 1)-D.θ (π 0)
    have live : δ ≠ 0 := sub_ne_zero.mpr (D.distinct.ne (π.injective.ne (by decide)))
    have coeff : σ ((D.θ 1-D.θ 0)⁻¹) = δ⁻¹ := by simp [δ,map_sub,roots,map_inv₀]
    have gL : g L = C δ⁻¹*(productCoordinate (π 0)-productCoordinate (π 1)) := by
      change conjugateBiSection σ π.symm (C (D.θ 1-D.θ 0)⁻¹*(productCoordinate 0-productCoordinate 1)) = _
      rw [map_mul,map_sub,timeConjugateScalar,coeff,timeConjugateProduct,timeConjugateProduct]
    rw [gL,map_mul,diff,←mul_assoc,←map_mul E,←map_mul E,show D.θ (π 1)-D.θ (π 0)=δ from rfl,←map_mul C,
      inv_mul_cancel₀ live,map_one,one_mul]
  have numer : E (g N) = E N := by
    change E (g (productCoordinate 0+C (D.θ 0)*L)) = _
    rw [map_add,map_mul,show g (productCoordinate 0) = _ from timeConjugateProduct σ π 0,
      show g (C (D.θ 0)) = _ from timeConjugateScalar σ π (D.θ 0),roots,
      map_add,map_mul,slope,row,sub_add_cancel]
  change E (g (N-C z*L)) = E (N-C (σ z)*L)
  rw [map_sub,map_mul,show g (C z) = _ from timeConjugateScalar σ π z,map_sub,map_mul,numer,slope,
    map_sub,map_mul]

/-- Semilinear descent transports the whole time section to the member
at the conjugate time value. It uses the actual branch and both scales. -/
theorem branchTimeSectionIdealConjugate (D : Branch K) (time : Transcendental ℂ D.n) (z : ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 5)) (τ : K ≃+* K)
    (hc : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (rows : ∀ i, σ (D.θ i) = D.θ (π i) ∧ τ (D.a i) = D.a (π i)/D.a (π 0) ∧
      τ (D.b i) = D.b (π i)/D.b (π 0)) :
    (branchTimeSectionIdeal D z).map (conjugateBiSection σ.toRingEquiv π.symm).toRingHom =
      branchTimeSectionIdeal D (σ z) := by
  let g := conjugateBiSection σ.toRingEquiv π.symm
  let I := RingHom.ker (coneScaleEval D.a D.b)
  let r := Function.Embedding.refl (Fin 5)
  have same : π.symm.toEmbedding.trans (r.trans π.toEmbedding) = r := by ext i; simp [r]
  have move := branchImageIdealTransport D r π σ τ π.symm hc (fun i => (rows i).2.1)
    (fun i => (rows i).2.2)
  have inv : I.map g.toRingHom = I := by rwa [same] at move
  let f := g (branchTimeSection D.θ z)
  let q := branchTimeSection D.θ (σ z)
  have diff : f-q ∈ I := by
    change coneScaleEval D.a D.b (f-q) = 0
    rw [map_sub,sub_eq_zero]
    exact timeConjugateFormValue D time σ.toRingEquiv π (fun i => (rows i).1) z
  change (I ⊔ Ideal.span {branchTimeSection D.θ z}).map g.toRingHom = I ⊔ Ideal.span {q}
  rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton,inv]
  change I ⊔ Ideal.span {f} = I ⊔ Ideal.span {q}
  have right : q ∈ I ⊔ Ideal.span {q} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self q)
  have left : f ∈ I ⊔ Ideal.span {f} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  apply le_antisymm <;> apply sup_le le_sup_left <;> apply Ideal.span_le.mpr
  · exact Set.singleton_subset_iff.mpr (by
      change f ∈ I ⊔ Ideal.span {q}
      simpa only [sub_add_cancel] using (I ⊔ Ideal.span {q}).add_mem (Ideal.mem_sup_left diff) right)
  · exact Set.singleton_subset_iff.mpr (by
      change q ∈ I ⊔ Ideal.span {f}
      simpa only [sub_sub_cancel] using (I ⊔ Ideal.span {f}).sub_mem left (Ideal.mem_sup_left diff))

private theorem timeIdealHomogeneous (D : Branch K) (z : ℂ) :
    (branchTimeSectionIdeal D z).IsHomogeneous (coneDegreeSpace 5) :=
  (coneScaleKernelHomogeneous D.a D.b).sup (Ideal.homogeneous_span _ _
    (by rintro _ ⟨rfl⟩; exact ⟨_,branchTimeSectionHomogeneous D.θ z⟩))

private theorem leftVariableHomogeneous (i : Fin 5) :
    (X (.inl i) : BiPoly 5) ∈ coneDegreeSpace 5 (1,0) :=
  isWeightedHomogeneous_X ℂ coneBlockWeight _

/-- The coordinate contribution is preserved by descent, with the
coordinate and the time value transformed by the same automorphism. -/
theorem branchTimeCoordinateConjugate (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) (i : Fin 5)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 5)) (τ : K ≃+* K)
    (hc : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (rows : ∀ i, σ (D.θ i) = D.θ (π i) ∧ τ (D.a i) = D.a (π i)/D.a (π 0) ∧
      τ (D.b i) = D.b (π i)/D.b (π 0)) :
    branchTimeCoordinateLeft D z i = branchTimeCoordinateLeft D (σ z) (π i) := by
  have lin (s : ℂ) := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 _
    (branchTimeSectionHomogeneous D.θ s) (branchTimeSectionLive D full.2.2.2 s)
  obtain ⟨u,hu⟩ := coneSectionLeftDegreeAlong (timeIdealHomogeneous D z) (lin z) (X (.inl i))
    (leftVariableHomogeneous i)
  obtain ⟨v,hv⟩ := coneSectionLeftDegreeAlong (timeIdealHomogeneous D (σ z)) (lin (σ z)) (X (.inl (π i)))
    (leftVariableHomogeneous (π i))
  let n := max u v
  let J := branchTimeSectionIdeal D z ⊔ Ideal.span {X (.inl i)^n}
  let Q := branchTimeSectionIdeal D (σ z) ⊔ Ideal.span {X (.inl (π i))^n}
  have hJ : J.IsHomogeneous (coneDegreeSpace 5) := (timeIdealHomogeneous D z).sup
    (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,(leftVariableHomogeneous i).pow n⟩))
  obtain ⟨M,D₀,bound⟩ := coneLinearHilbertBound (lin z)
  have jlin := coneLinearHilbertOfBound J hJ M D₀ (fun k hk =>
    (dimensionAntitone (show branchTimeSectionIdeal D z ≤ J from le_sup_left) (k,k)).trans (bound k hk))
  let g := conjugateBiSection σ.toRingEquiv π.symm
  have pow : g.toRingHom (X (.inl i)^n) = X (.inl (π i))^n :=
    (map_pow g _ n).trans (congrArg (fun F : BiPoly 5 => F^n) (timeConjugateLeft σ.toRingEquiv π i))
  have gJ : J.map g.toRingHom = Q := by
    change (branchTimeSectionIdeal D z ⊔ Ideal.span {X (.inl i)^n}).map g.toRingHom = _
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton,
      show (branchTimeSectionIdeal D z).map g.toRingHom = _ from
        branchTimeSectionIdealConjugate D full.2.2.2 z σ π τ hc rows,
      pow]
  have coef := congrArg Prod.fst (coneLinearDegreesConjugate J jlin σ.toRingEquiv π.symm)
  change (coneLinearDegrees (J.map g.toRingHom)).1 = (coneLinearDegrees J).1 at coef
  rw [gJ] at coef
  exact (hu n (le_max_left u v)).symm.trans (coef.symm.trans (hv n (le_max_right u v)))

set_option maxHeartbeats 1200000 in
open Classical in
/-- The five coordinate components of the fixed divisor
have equal left degree. The remaining curve cycle
of a general time member has left degree `4+h-5c`. -/
theorem branchTimeFixedAndMovingDegrees {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (full : fullProjections D 2) (oneZero : branchSectionAtMostOneLeftZero D)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (endPoint : d 0 = 2) :
    ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧ ∀ z ∉ bad,
      (∀ i : Fin 5, branchTimeCoordinateLeft D z i = c) ∧
      let J := branchTimeSectionIdeal D z
      let e (p : PrimeSpectrum (BiPoly 5)) :=
        (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
      let fixed := ∑ p ∈ coneMinimalComponents J with branchTimeBase D ≤ p.asIdeal, e p
      let moving := ∑ p ∈ coneMinimalComponents J with ¬branchTimeBase D ≤ p.asIdeal, e p
      fixed = 5*c ∧ 5*c + moving = 4+d 1 ∧ moving = 4+d 1-5*c := by
  obtain ⟨bad,fin,good⟩ := branchTimeCoordinateGeneric D full.2.2.2
  obtain ⟨ρ,σ,τ,π,rotate,hc,_,rows⟩ := branchFiveCycle D
  obtain ⟨t,ht⟩ := (fin.union (fin.image σ.symm)).exists_notMem
  have ht₀ : t ∉ bad := fun h => ht (Or.inl h)
  have ht₁ : σ t ∉ bad := fun h => ht (Or.inr ⟨σ t,h,σ.symm_apply_apply t⟩)
  let C := branchTimeCoordinateLeft D t
  let c := C (ρ 0)
  have invariant (z : ℂ) (hz : z ∉ bad) (i : Fin 5) : branchTimeCoordinateLeft D z i = C i :=
    ((good z hz i).1 t).antisymm ((good t ht₀ i).1 z)
  have step (i : Fin 5) : C (ρ i) = C (ρ (i+1)) := by
    have eq := branchTimeCoordinateConjugate D full mixed t (ρ i) σ π τ hc rows
    rw [rotate i,invariant (σ t) ht₁] at eq
    exact eq
  have all (i : Fin 5) : C i = c := by
    obtain ⟨j,rfl⟩ := ρ.surjective i
    have s₀ : C (ρ 0) = C (ρ 1) := by exact step 0
    have s₁ : C (ρ 1) = C (ρ 2) := by exact step 1
    have s₂ : C (ρ 2) = C (ρ 3) := by exact step 2
    have s₃ : C (ρ 3) = C (ρ 4) := by exact step 3
    fin_cases j
    · rfl
    · exact s₀.symm
    · exact (s₀.trans s₁).symm
    · exact (s₀.trans (s₁.trans s₂)).symm
    · exact (s₀.trans (s₁.trans (s₂.trans s₃))).symm
  refine ⟨bad,c,fin,fun z hz => ⟨fun i => (invariant z hz i).trans (all i),?_⟩⟩
  dsimp only
  let J := branchTimeSectionIdeal D z
  let T := coneMinimalComponents J
  let e (p : PrimeSpectrum (BiPoly 5)) :=
    (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
  let a (i : Fin 5) := ∑ p ∈ T with branchTimeBase D ≤ p.asIdeal ∧ X (.inl i) ∈ p.asIdeal, e p
  have aC (i : Fin 5) : a i = c := by
    have eq : T.filter (fun p => branchTimeBase D ≤ p.asIdeal ∧ X (.inl i) ∈ p.asIdeal) =
        T.filter (fun p => X (.inl i) ∈ p.asIdeal) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(good z hz i).2.1 p h.1 h.2,h.2⟩⟩
    change (∑ p ∈ T.filter _, e p) = _
    rw [eq]
    exact (invariant z hz i).trans (all i)
  have sum : (∑ i, a i) = 5*c := by simp [aC]
  obtain ⟨partition,cycle⟩ := branchTimeSectionLeftCycle D full oneZero mixed endPoint z
  change (∑ p ∈ T with branchTimeBase D ≤ p.asIdeal, e p) = (∑ i, a i) at partition
  change 4+d 1 = (∑ i, a i) + (∑ p ∈ T with ¬branchTimeBase D ≤ p.asIdeal, e p) at cycle
  rw [sum] at cycle
  have remaining := congrArg (fun n : ℕ => n-5*c) cycle.symm
  rw [Nat.add_sub_cancel_left] at remaining
  exact ⟨partition.trans sum,cycle.symm,remaining⟩

open Classical in
theorem quadricTimeFixedAndMovingDegrees {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (endPoint : d 0 = 2) :
    ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧ ∀ z ∉ bad,
      (∀ i : Fin 5, branchTimeCoordinateLeft D z i = c) ∧
      let J := branchTimeSectionIdeal D z
      let e (p : PrimeSpectrum (BiPoly 5)) :=
        (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
      let fixed := ∑ p ∈ coneMinimalComponents J with branchTimeBase D ≤ p.asIdeal, e p
      let moving := ∑ p ∈ coneMinimalComponents J with ¬branchTimeBase D ≤ p.asIdeal, e p
      fixed = 5*c ∧ 5*c + moving = 4+d 1 ∧ moving = 4+d 1-5*c :=
  branchTimeFixedAndMovingDegrees D full (quadricSectionNoSecondLeftZero D full degree) mixed endPoint


end
end SquareFreeQuintic
