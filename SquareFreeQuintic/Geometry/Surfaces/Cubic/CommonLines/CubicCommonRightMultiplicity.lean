/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineDegrees
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineDegrees
import Mathlib.Tactic

/-! Exhaustion of the left degree of a right-coordinate section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing Module OAI.QuarticPowerFree
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem leftVanishingAt (D : Branch K) (e : Equiv.Perm (Fin 5)) (p t : Fin 5)
    (C : CubicCommonLineChart D (cubicCommonRotation e p)) :
    C.left (e t) ∈ maximalIdeal C.R ↔ p = t-1 ∨ p = t := by
  rw [cyclicLineSupport D e p t C]
  constructor
  · rintro (h|h)
    · exact Or.inr h.symm
    · exact Or.inl (eq_sub_iff_add_eq.mpr h.symm)
  · rintro (h|h)
    · exact Or.inr (eq_sub_iff_add_eq.mp h).symm
    · exact Or.inl h.symm

private theorem rightLineEvalKernel (D : Branch K) {r : Equiv.Perm (Fin 5)}
    (C : CubicCommonLineChart D r) (q : Fin 5) (y : Fin 5 → C.R)
    (ratios : ∀ i,algebraMap C.R K (y i) = D.b i/D.b q) :
    RingHom.ker (coneScaleEval D.a D.b) ≤ (RingHom.ker (aeval (Sum.elim C.left y)).toRingHom) :=
  coneScaleKernelLePairedEvaluation D (r 4) q (IsScalarTower.toAlgHom ℂ C.R K)
    (IsFractionRing.injective _ _) C.left y C.ratios ratios

set_option maxHeartbeats 1900000 in
/-- A third normal layer in a counted common line consumes another
unit of left degree. The separator has exactly order two on that line,
so the colon quotient retains its residue curve. -/
theorem cubicCommonRightSectionThirdLayer (D : Branch K) (dim : Algebra.trdeg ℂ K = 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (e : Equiv.Perm (Fin 5))
    (known : CubicCommonRightSectionLayers D e)
    (t p : Fin 5) (before : p ≠ t-1) (here : p ≠ t)
    (C : CubicCommonLineChart D (cubicCommonRotation e p)) (q : Fin 5) (y : Fin 5 → C.R)
    (pivot : y q = 1) (ratios : ∀ i,algebraMap C.R K (y i) = D.b i/D.b q)
    (high : y (e t) ∈ (maximalIdeal C.R)^3) : 7 ≤ d 1 := by
  classical
  let T := offCommonLine (t-1)
  have hp : p ∈ T := (offCommonLineMem _ _).mpr ⟨before,by rwa [sub_add_cancel]⟩
  let pick (k : Fin 5) := if k = p then p else if k ∈ offCommonLine p then k else k+1
  have picked (k : Fin 5) : pick k = k ∨ pick k = k+1 := by
    by_cases eq : k = p
    · simp [pick,eq]
    · by_cases off : k ∈ offCommonLine p <;> simp [pick,eq,off]
  have away (k : Fin 5) (ne : k ≠ p) : pick k ∈ offCommonLine p := by
    by_cases off : k ∈ offCommonLine p
    · simpa only [pick,ite_eq_right ne,ite_eq_left off] using off
    · simpa only [pick,ite_eq_right ne,ite_eq_right off] using
        (commonLineApart k p ne).resolve_left off
  let S : BiPoly 5 := ∏ k ∈ T, X (.inl (e (pick k)))^2
  have sd : S ∈ coneDegreeSpace 5 (6,0) :=
    squareCoordinateProductDegree T (offCommonLineCard _) (e ∘ pick)
  have sep (k : Fin 5) (h₁ : k ≠ t-1) (h₂ : k ≠ t) :
      ∃ j, (j = k ∨ j = k+1) ∧ (X (.inl (e j)))^2 ∣ S := by
    have hk : k ∈ T := (offCommonLineMem _ _).mpr ⟨h₁,by rwa [sub_add_cancel]⟩
    exact ⟨pick k,picked k,dvd_prod_of_mem _ hk⟩
  let ev : BiPoly 5 →ₐ[ℂ] C.R := aeval (Sum.elim C.left y)
  let red : C.R →ₐ[ℂ] ResidueField C.R := IsScalarTower.toAlgHom ℂ C.R _
  let evR := red.comp ev
  let u := C.left (e p)
  let m := maximalIdeal C.R
  have uniform : Ideal.span {u} = m := by
    simpa only [u,m,cubicCommonRotation,Equiv.coe_fn_mk,add_zero] using C.uniformizer
  have unz : u ≠ 0 := by
    intro h
    have val := C.ratios (e p)
    change C.left (e p) = 0 at h
    rw [h,map_zero] at val
    exact div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1 val.symm
  let U := ∏ k ∈ T.erase p, (C.left (e (pick k)))^2
  have Uunit : IsUnit U := by
    apply IsUnit.prod_iff.mpr
    intro k hk
    obtain ⟨a,b⟩ := (offCommonLineMem p (pick k)).mp (away k (mem_erase.mp hk).1)
    exact (notMem_maximalIdeal.mp (fun h => ((cyclicLineSupport D e p _ C).mp h).elim a b)).pow 2
  have value : ev S = u^2*U := by
    simp only [S,ev,map_prod,map_pow,aeval_X,Sum.elim_inl]
    rw [←mul_prod_erase _ _ hp]
    simp [pick,u,U]
  let f : BiPoly 5 := X (.inr (e t))
  let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {f}
  have killJ : J ≤ (m^3).comap ev.toRingHom := by
    apply sup_le
    · intro g hg
      have hg' : ev g = 0 := rightLineEvalKernel D C q y ratios hg
      change ev g ∈ m^3
      rw [hg']
      exact Ideal.zero_mem _
    · apply Ideal.span_le.mpr
      intro g hg
      rcases Set.mem_singleton_iff.mp hg with rfl
      change ev f ∈ m^3
      simpa only [ev,f,aeval_X,Sum.elim_inr,m] using high
  have kill : J.colon {S} ≤ RingHom.ker evR.toRingHom := by
    intro g hg
    have mem : ev (g*S) ∈ m^3 := killJ (Submodule.mem_colon_singleton.mp hg)
    rw [map_mul,value,←uniform,Ideal.span_singleton_pow] at mem
    obtain ⟨h,hh⟩ := Ideal.mem_span_singleton.mp mem
    have cancelled : ev g*U = u*h := by
      apply mul_left_cancel₀ (pow_ne_zero 2 unz)
      calc
        u^2*(ev g*U) = ev g*(u^2*U) := by ring
        _ = u^3*h := hh
        _ = u^2*(u*h) := by ring
    have inIdeal : ev g ∈ m := (m.mul_unit_mem_iff_mem Uunit).mp (by
      rw [cancelled]
      exact m.mul_mem_right _ (uniform ▸ Ideal.mem_span_singleton_self u))
    exact (residue_eq_zero_iff _).mpr inIdeal
  have left : evR (X (.inl ((cubicCommonRotation e p) 4))) = 1 := by
    simp only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inl,C.pivot,map_one]
  have right : evR (X (.inr q)) = 1 := by
    simp only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inr,pivot,map_one]
  have tr : Transcendental ℂ (evR (X (.inl ((cubicCommonRotation e p) 2)))) := by
    simpa only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inl,red,
      IsScalarTower.toAlgHom_apply,ResidueField.algebraMap_eq] using C.parameter
  have fdeg : f ∈ coneDegreeSpace 5 (0,1) := isWeightedHomogeneous_X ..
  have fnz : coneScaleEval D.a D.b f ≠ 0 := by
    simp [f,coneScaleEval,(D.unitCoords (e t)).2,MvPolynomial.X_ne_zero]
  have lower := surfaceSectionExtraLeftDegree D dim mixed 0 1 f fdeg fnz S 6 sd 8 6
    evR _ q _ left right tr (known t S sep) kill
  rw [Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,one_mul] at lower
  exact_mod_cast lower

/-- On a left residue curve separated from the three counted lines, a
right coordinate is a unit once those lines exhaust the mixed degree. -/
theorem cubicCommonRightUnitOnSeparatedCurve (D : Branch K) (dim : Algebra.trdeg ℂ K = 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (six : d 1 = 6)
    (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    (f : R →ₐ[ℂ] K) (inj : Function.Injective f) (x y : Fin 5 → R) (p q z t : Fin 5)
    (left : ∀ i,f (x i) = D.a i/D.a p) (right : ∀ i,f (y i) = D.b i/D.b q)
    (xp : x p = 1) (yq : y q = 1) (tr : Transcendental ℂ (residue R (x z)))
    (separates : ∀ k, k ≠ t-1 → k ≠ t →
      x (e k) ∉ maximalIdeal R ∨ x (e (k+1)) ∉ maximalIdeal R) : IsUnit (y (e t)) := by
  apply notMem_maximalIdeal.mp
  intro small
  let ev : BiPoly 5 →ₐ[ℂ] R := aeval (Sum.elim x y)
  let red : R →ₐ[ℂ] ResidueField R := IsScalarTower.toAlgHom ℂ R _
  let evR := red.comp ev
  have l : evR (X (.inl p)) = 1 := by
    simp only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inl,xp,map_one]
  have r : evR (X (.inr q)) = 1 := by
    simp only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inr,yq,map_one]
  have trR : Transcendental ℂ (evR (X (.inl z))) := by
    simpa only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inl,red,
      IsScalarTower.toAlgHom_apply,ResidueField.algebraMap_eq] using tr
  have ker : RingHom.ker (coneScaleEval D.a D.b) ≤ RingHom.ker evR.toRingHom := by
    intro g hg
    have eq : ev g = 0 := coneScaleKernelLePairedEvaluation D p q f inj x y left right hg
    change red (ev g) = 0
    rw [eq,map_zero]
  have zero : evR (X (.inr (e t))) = 0 := by
    simp only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inr]
    exact (residue_eq_zero_iff _).mpr small
  have sep (k : Fin 5) (h₁ : k ≠ t-1) (h₂ : k ≠ t) :
      evR (X (.inl (e k))) ≠ 0 ∨ evR (X (.inl (e (k+1)))) ≠ 0 := by
    simp only [evR,AlgHom.comp_apply,ev,aeval_X,Sum.elim_inl]
    exact (separates k h₁ h₂).imp ((residue_eq_zero_iff _).not.mpr) ((residue_eq_zero_iff _).not.mpr)
  have bound := cubicCommonRightSectionExtraDegreeAt D dim mixed e known t
    evR p q z l r trR ker zero sep
  omega

set_option maxHeartbeats 1850000 in
/-- At mixed degree six each right coordinate generates the square of the
maximal ideal on its three counted lines and is a unit on the other two. -/
theorem cubicCommonRightCoordinateIdeal (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (six : d 1 = 6)
    (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    (t p : Fin 5) (C : CubicCommonLineChart D (cubicCommonRotation e p)) (q : Fin 5) (y : Fin 5 → C.R)
    (pivot : y q = 1) (ratios : ∀ i,algebraMap C.R K (y i) = D.b i/D.b q) :
    Ideal.span {y (e t)} = if p = t-1 ∨ p = t then ⊤ else (maximalIdeal C.R)^2 := by
  classical
  let m := maximalIdeal C.R
  by_cases counted : p = t-1 ∨ p = t
  · rw [ite_eq_left counted,Ideal.span_singleton_eq_top]
    let r := cubicCommonRotation e p
    apply cubicCommonRightUnitOnSeparatedCurve D full.1 mixed six e known
      (IsScalarTower.toAlgHom ℂ C.R K) (IsFractionRing.injective _ _) C.left y (r 4) q (r 2) t
      C.ratios ratios C.pivot pivot C.parameter
    intro k h₁ h₂
    have ne : k ≠ p := fun h => counted.elim (h₁ ∘ h.trans) (h₂ ∘ h.trans)
    have live (l : Fin 5) (hl : l ∈ offCommonLine p) : C.left (e l) ∉ m := by
      obtain ⟨a,b⟩ := (offCommonLineMem p l).mp hl
      exact fun h => ((cyclicLineSupport D e p l C).mp h).elim a b
    exact (commonLineApart k p ne).imp (live k) (live (k+1))
  · rw [ite_eq_right counted]
    push Not at counted
    have notHigh : y (e t) ∉ m^3 := fun high => by
      have bound := cubicCommonRightSectionThirdLayer D full.1 mixed e known t p
        counted.1 counted.2 C q y pivot ratios high
      omega
    have unitLeft : IsUnit (C.left (e t)) :=
      notMem_maximalIdeal.mp ((leftVanishingAt D e p t C).not.mpr (fun h => h.elim counted.1 counted.2))
    have low : y (e t) ∈ m^2 :=
      ((m^2).unit_mul_mem_iff_mem (unitLeft.pow 2)).mp
        (cubicCommonLineProductSquare D full.2.2.2 C q y ratios (e t))
    let u := C.left (e p)
    have uniform : Ideal.span {u} = m := by
      simpa only [u,m,cubicCommonRotation,Equiv.coe_fn_mk,add_zero] using C.uniformizer
    rw [←uniform,Ideal.span_singleton_pow] at low
    obtain ⟨w,wVal⟩ := Ideal.mem_span_singleton.mp low
    have unit : IsUnit w := notMem_maximalIdeal.mp (fun wm => by
      apply notHigh
      have um : u ∈ m := uniform ▸ Ideal.mem_span_singleton_self u
      rw [wVal, show m^3 = m^2*m from pow_succ m 2]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow um 2) wm)
    rw [wVal,Ideal.span_singleton_mul_right_unit unit,←Ideal.span_singleton_pow,uniform]

/-- At mixed degree six the three counted divisors have multiplicity
exactly two in the actual right cut, for one numbering of the five lines. -/
theorem cubicCommonRightSectionsAtSix (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3) (six : d 1 = 6)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2)
    (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    ∃ e : Equiv.Perm (Fin 5), ∀ p,
      ∃ (C : CubicCommonLineChart D (cubicCommonRotation e p)) (q : Fin 5) (y : Fin 5 → C.R),
        y q = 1 ∧ (∀ i,algebraMap C.R K (y i) = D.b i/D.b q) ∧
        ∀ t,Ideal.span {y (e t)} = if p = t-1 ∨ p = t then ⊤ else (maximalIdeal C.R)^2 := by
  classical
  obtain ⟨e,charts⟩ := cubicCommonLineCharts D full mixed three rows i j ne curve
  have known := (cubicCommonLineSectionLayersAt D full.2.2.2 e charts).2
  refine ⟨e,fun p => ?_⟩
  obtain ⟨C⟩ := charts p
  obtain ⟨q,y,pivot,ratios⟩ := cubicCommonLineRightRatios D C
  exact ⟨C,q,y,pivot,ratios,fun t => cubicCommonRightCoordinateIdeal D full mixed six e known t p C q y pivot ratios⟩

end
end SquareFreeQuintic
