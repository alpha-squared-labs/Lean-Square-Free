/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Rank and descent for normalized projective coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- Restoring the projective scale gives a coordinate matroid of rank d+1.
This also applies when the coordinates generate a proper subfield of K. -/
theorem normalizedConeRank {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}
    (x : Fin m → K) (o : Fin m) (ho : x o = 1) (d : ℕ)
    (hd : Algebra.trdeg F (IntermediateField.adjoin F (Set.range x)) = d) :
    let P (s : Finset (Fin m)) := AlgebraicIndependent F (fun i : s => C (x i)*X)
    (∃ s, P s ∧ s.card = d+1) ∧ ∀ s, P s → s.card ≤ d+1 := by
  classical
  intro P
  let E := IntermediateField.adjoin F (Set.range x)
  let a (i : Fin m) : E := ⟨x i,IntermediateField.subset_adjoin F _ ⟨i,rfl⟩⟩
  let L := RatFunc E
  let y (i : Fin m) : L := RatFunc.C (a i)*RatFunc.X
  let S := IntermediateField.adjoin F (Set.range y)
  have ym (i) : y i ∈ S := IntermediateField.subset_adjoin F _ ⟨i,rfl⟩
  have ao : a o = 1 := Subtype.ext ho
  have xm : (RatFunc.X : L) ∈ S := by simpa [y,ao] using ym o
  have cm (i) : RatFunc.C (a i) ∈ S := by
    have h := S.div_mem (ym i) xm
    change RatFunc.C (a i)*RatFunc.X/RatFunc.X ∈ S at h
    rwa [mul_div_cancel_right₀ _ (RatFunc.X_ne_zero (K := E))] at h
  have constants (v : E) : RatFunc.C v ∈ S := by
    let T : IntermediateField F E := S.comap (IsScalarTower.toAlgHom F E L)
    have incl : E ≤ T.map E.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨a i,cm i,rfl⟩
    obtain ⟨b,hb,eqn⟩ := incl v.property
    exact (show b = v from Subtype.ext eqn) ▸ hb
  have top : S = ⊤ := by
    let T : IntermediateField E L := { S.toSubfield with algebraMap_mem' := constants }
    have le : IntermediateField.adjoin E {RatFunc.X} ≤ T := IntermediateField.adjoin_simple_le_iff.mpr xm
    rw [RatFunc.adjoin_X] at le
    exact top_unique fun p hp => le hp
  have alg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range y)) L := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    change Algebra.IsAlgebraic S L
    rw [top]
    exact ⟨fun v => isAlgebraic_algebraMap (R := (⊤ : IntermediateField F L)) ⟨v,trivial⟩⟩
  have rank : Algebra.trdeg F L = (d:Cardinal)+1 := by
    have : Algebra.IsAlgebraic E[X] L := IsLocalization.isAlgebraic L (nonZeroDivisors E[X])
    have h := (IsTranscendenceBasis.polynomial Unit E).algebraMap_comp (A := L)
    have r : Algebra.trdeg E L = 1 := by simpa using h.lift_cardinalMk_eq_trdeg.symm
    rw [← trdeg_add_eq F E (A := L),r,hd]
  have equiv (s : Finset (Fin m)) : P s ↔ AlgebraicIndependent F (fun i : s => y i) := by
    let vals (i : s) := C (a i)*X
    let f := (Polynomial.mapAlgHom E.val : E[X] →ₐ[F] K[X])
    let g := IsScalarTower.toAlgHom F E[X] L
    have fi : Function.Injective f := Polynomial.map_injective E.val.toRingHom Subtype.val_injective
    have gi : Function.Injective g := IsFractionRing.injective _ _
    have eqf (i : s) : f (vals i) = C (x i)*X := by simp [f,vals,a]
    have eqg (i : s) : g (vals i) = y i := by
      change algebraMap E[X] L (C (a i)*X) = _
      rw [map_mul,RatFunc.algebraMap_C]; rfl
    change AlgebraicIndependent F (fun i : s => C (x i)*X) ↔ _
    simpa only [Function.comp_def,eqf,eqg] using
      (AlgHom.algebraicIndependent_iff (x := vals) f fi).trans (AlgHom.algebraicIndependent_iff g gi).symm
  obtain ⟨t,ht,bt⟩ := exists_isTranscendenceBasis_subset (R := F) (A := L) (Set.range y)
  choose j hj using fun v : t => ht v.property
  have ji : Function.Injective j := fun i l e => Subtype.ext ((hj i).symm.trans ((congrArg y e).trans (hj l)))
  let : Fintype t := ((Set.finite_range y).subset ht).fintype
  let e : t ↪ Fin m := ⟨j,ji⟩
  let s := Finset.univ.map e
  let b : t ≃ s := (Equiv.subtypeUnivEquiv (fun i : t => Finset.mem_univ i)).symm.trans (Finset.equivMap e Finset.univ)
  have bi (i : t) : y (b i) = i := hj i
  have independent : AlgebraicIndependent F (fun i : s => y i) :=
    (algebraicIndependent_equiv b).mp (by simpa only [Function.comp_def,bi] using bt.1)
  constructor
  · refine ⟨s,(equiv s).mpr independent,?_⟩
    have hc := bt.cardinalMk_eq_trdeg
    rw [rank,Cardinal.mk_fintype] at hc
    simpa [s] using (show Fintype.card t = d+1 by exact_mod_cast hc)
  · intro s hs
    have hc := ((equiv s).mp hs).lift_cardinalMk_le_trdeg
    simp only [rank,Cardinal.mk_fintype,Fintype.card_coe,Cardinal.lift_natCast,Cardinal.lift_add,Cardinal.lift_one] at hc
    exact_mod_cast hc

/-- The rank of a finite family for the linear matroid. -/
theorem finiteLinearCoordinateRank {F K : Type*} [Field F] [Field K] [Algebra F K] (x : Fin 5 → K) :
    let d := Module.finrank F (Submodule.span F (Set.range x))
    let P (s : Finset (Fin 5)) := LinearIndependent F (fun i : s => x i)
    (∃ s, P s ∧ s.card = d) ∧ ∀ s, P s → s.card ≤ d := by
  classical
  intro d P
  obtain ⟨t,j,ji,hspan,hi⟩ := exists_linearIndependent' F x
  let : Finite t := Finite.of_injective j ji
  let : Fintype t := Fintype.ofFinite t
  let e : t ↪ Fin 5 := ⟨j,ji⟩
  let s := Finset.univ.map e
  let b : t ≃ s := (Equiv.subtypeUnivEquiv (fun i : t => Finset.mem_univ i)).symm.trans
    (Finset.equivMap e Finset.univ)
  constructor
  · refine ⟨s,(linearIndependent_equiv b).mp hi,?_⟩
    change s.card = Module.finrank F _
    rw [← hspan,finrank_span_eq_card hi]
    simp [s]
  · intro s hs
    have le : Submodule.span F (Set.range fun i : s => x i) ≤ Submodule.span F (Set.range x) :=
      Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
    let : Module.Finite F (Submodule.span F (Set.range x)) := Module.Finite.span_of_finite _ (Set.finite_range x)
    simpa only [finrank_span_eq_card hs,Fintype.card_coe] using Submodule.finrank_mono le

/-- Semilinear transport followed by a common nonzero scale preserves the
linear relations and, on the affine cone, the algebraic relations. -/
theorem projectiveCoordinateTransport {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (v w : ι → K) (σ : F ≃+* F) (τ : K ≃+* K)
    (hσ : ∀ x, τ (algebraMap F K x) = algebraMap F K (σ x)) (c : K) (hc : c ≠ 0)
    (h : ∀ i, τ (v i) = w i / c) :
    (AlgebraicIndependent F (fun i => C (v i)*X) ↔ AlgebraicIndependent F (fun i => C (w i)*X)) ∧
    (LinearIndependent F v ↔ LinearIndependent F w) := by
  let f := eval₂RingHom (C.comp τ.toRingHom) (C c*X)
  let g := eval₂RingHom (C.comp τ.symm.toRingHom) (C ((τ.symm c)⁻¹)*X)
  have left : g.comp f = RingHom.id K[X] := by
    ext <;> simp [f,g,← mul_assoc,← C_mul,(map_ne_zero τ.symm).mpr hc]
  have fi : Function.Injective f := Function.Injective.of_comp (f := g)
    (show Function.Injective (g.comp f) by rw [left]; exact Function.injective_id)
  have comp : (algebraMap F K[X]).comp σ.toRingHom = f.comp (algebraMap F K[X]) := by
    apply RingHom.ext; intro b
    change C (algebraMap F K (σ b)) = eval₂ (C.comp τ.toRingHom) (C c*X) (C (algebraMap F K b))
    rw [eval₂_C]; exact congrArg C (hσ b).symm
  have vals (i : ι) : f (C (v i)*X) = C (w i)*X := by
    simp [f,h,← mul_assoc,← C_mul,hc]
  constructor
  · have ht := (algebraicIndependent_ringHom_iff_of_comp_eq (x := fun i => C (v i)*X) σ f fi comp).symm
    have eqv : (⇑f ∘ fun i => C (v i)*X) = (fun i => C (w i)*X) := funext vals
    rw [eqv] at ht
    exact ht
  · have rel (b : ι → F) : τ (∑ i, b i • v i) = (∑ i, (σ (b i)) • w i)/c := by
      simp only [map_sum,Algebra.smul_def,map_mul,hσ,h,Finset.sum_div,mul_div_assoc]
    rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
    constructor
    · intro hv b hb i
      have e := rel (fun i => σ.symm (b i))
      simp only [σ.apply_symm_apply,hb,zero_div] at e
      exact σ.symm.injective ((hv _ ((map_eq_zero τ).mp e) i).trans (map_zero _).symm)
    · intro hw b hb i
      have e := rel b
      rw [hb,map_zero] at e
      have e := (div_eq_zero_iff.mp e.symm).resolve_right hc
      exact (map_eq_zero σ).mp (hw _ e i)

/-- In an independent triple of cone coordinates, the added direction
a₁/a₂ is transcendental over the shared direction field F(a₀/a₂).
The cone coordinate a₂T is retained when passing to ratios. -/
theorem surfaceConeRatios {F K : Type*} [Field F] [Field K] [Algebra F K] (a : Fin 3 → K)
    (ha : AlgebraicIndependent F (fun i => C (a i)*X)) (nz : a 2 ≠ 0) :
    Transcendental (IntermediateField.adjoin F {a 0/a 2}) (a 1/a 2) := by
  let E := IntermediateField.adjoin F {a 0/a 2}
  let L := RatFunc K
  let α := IsScalarTower.toAlgHom F K L
  let z (i : Fin 3) := α (a i)*RatFunc.X
  let T := IntermediateField.adjoin F (z '' ({0,2} : Set (Fin 3)))
  have independent : AlgebraicIndependent F z := by
    let h := IsScalarTower.toAlgHom F K[X] L
    have ind := ha.map' (f := h) (IsFractionRing.injective _ _)
    have eqn (i : Fin 3) : h (C (a i)*X) = z i := by
      change algebraMap K[X] L (C _*X) = _
      rw [map_mul,RatFunc.algebraMap_C]; rfl
    simpa only [Function.comp_def,eqn] using ind
  have t₁ : Transcendental T (z 1) :=
    IntermediateField.transcendental_adjoin_iff.mpr (independent.transcendental_adjoin (by decide : (1 : Fin 3) ∉ ({0,2} : Set (Fin 3))))
  have m₀ : z 0 ∈ T := IntermediateField.subset_adjoin F _ ⟨0,by simp,rfl⟩
  have m₂ : z 2 ∈ T := IntermediateField.subset_adjoin F _ ⟨2,by simp,rfl⟩
  have incl : E ≤ T.comap α := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    change α (a 0/a 2) ∈ T
    simpa only [z,mul_div_mul_right _ _ (RatFunc.X_ne_zero (K := K)),map_div₀] using T.div_mem m₀ m₂
  let f : E →+* T := (α.toRingHom.comp E.subtype).codRestrict T.toSubring (fun v => incl v.property)
  intro alg
  obtain ⟨p,hp,hpy⟩ := alg
  have ay : IsAlgebraic T (α (a 1/a 2)) := by
    refine ⟨p.map f,map_ne_zero hp,?_⟩
    change eval₂ T.subtype (α (a 1/a 2)) (p.map f) = 0
    rw [eval₂_map]
    change eval₂ (α.toRingHom.comp E.subtype) _ p = 0
    exact (hom_eval₂ (g := α.toRingHom) (f := E.subtype) (p := p) (a 1/a 2)).symm.trans
      ((congrArg α (show eval₂ E.subtype (a 1/a 2) p = 0 from hpy)).trans (map_zero α))
  have ref : IsAlgebraic T (z 2) := isAlgebraic_algebraMap (R := T) ⟨z 2,m₂⟩
  apply t₁
  have eqn : α (a 1/a 2) * z 2 = z 1 := by
    simp only [z,map_div₀,← mul_assoc,div_mul_cancel₀ _ ((map_ne_zero α).mpr nz)]
  exact eqn ▸ ay.mul ref

/-- A semilinear automorphism transports a two-generator subfield and
preserves the degree of the common overfield. Its restriction to the
constant field may act nontrivially. -/
theorem semilinearPairDegree {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : F ≃+* F) (τ : K ≃+* K) (hc : ∀ c, τ (algebraMap F K c) = algebraMap F K (σ c))
    (n x : K) : Module.finrank (IntermediateField.adjoin F {n,x}) K =
      Module.finrank (IntermediateField.adjoin F {τ n,τ x}) K := by
  let E := IntermediateField.adjoin F {n,x}
  let T := IntermediateField.adjoin F {τ n,τ x}
  have incl (s : F ≃+* F) (t : K ≃+* K)
      (hs : ∀ c, t (algebraMap F K c) = algebraMap F K (s c)) (a b : K) :
      ∀ y ∈ IntermediateField.adjoin F {a,b}, t y ∈ IntermediateField.adjoin F {t a,t b} := by
    let V := IntermediateField.adjoin F {t a,t b}
    let U : IntermediateField F K := {
      V.toSubfield.comap t.toRingHom with
      algebraMap_mem' := fun c => show t (algebraMap F K c) ∈ V from hs c ▸ V.algebraMap_mem _ }
    have sub : IntermediateField.adjoin F {a,b} ≤ U := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (rfl | h)
      · exact IntermediateField.subset_adjoin F _ (Set.mem_insert _ _)
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem _ rfl)
    exact fun _ hy => sub hy
  have rev (c : F) : τ.symm (algebraMap F K c) = algebraMap F K (σ.symm c) := by
    apply τ.injective
    rw [τ.apply_symm_apply,hc,σ.apply_symm_apply]
  let f : E →+* T := (τ.toRingHom.comp E.subtype).codRestrict T.toSubring (fun y => incl σ τ hc n x _ y.property)
  have surj (y : T) : ∃ z, f z = y := by
    have mem := incl σ.symm τ.symm rev (τ n) (τ x) y.val y.property
    simp only [τ.symm_apply_apply] at mem
    exact ⟨⟨τ.symm y.val,mem⟩,Subtype.ext (τ.apply_symm_apply _)⟩
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f ⟨f.injective,surj⟩) τ rfl

end
end SquareFreeQuintic
