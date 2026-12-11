/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLinePaired
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceSectionSaturation
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceSectionLocalLayers
import Mathlib.Tactic

/-! Left-degree contributions from the actual five common lines. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing Module OAI.QuarticPowerFree
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

private def offCommonLine (p : Fin 5) : Finset (Fin 5) := (univ.erase p).erase (p+1)

private theorem offCommonLineMem (p j : Fin 5) :
    j ∈ offCommonLine p ↔ j ≠ p ∧ j ≠ p+1 := by
  simp [offCommonLine,and_comm]

private theorem offCommonLineCard (p : Fin 5) : (offCommonLine p).card = 3 := by
  fin_cases p <;> decide

private theorem commonLineApart (p q : Fin 5) (ne : p ≠ q) :
    p ∈ offCommonLine q ∨ p+1 ∈ offCommonLine q := by
  revert p q
  decide

private theorem cyclicLineSupport (D : Branch K) (e : Equiv.Perm (Fin 5)) (p k : Fin 5)
    (C : CubicCommonLineChart D (cubicCommonRotation e p)) :
    C.left (e k) ∈ maximalIdeal C.R ↔ k = p ∨ k = p+1 := by
  simpa only [cubicCommonRotation,Equiv.coe_fn_mk,add_zero,e.injective.eq_iff] using C.support (e k)

private def commonLineSeparator (e : Equiv.Perm (Fin 5)) (p : Fin 5) : BiPoly 5 :=
  ∏ j ∈ offCommonLine p, X (.inl (e j))^2

private theorem squareCoordinateProductDegree (T : Finset (Fin 5)) (card : T.card = 3)
    (idx : Fin 5 → Fin 5) : (∏ j ∈ T, X (.inl (idx j))^2) ∈ coneDegreeSpace 5 (6,0) := by
  let Y (j : Fin 5) : BiPoly 5 := X (.inl (idx j))^2
  have hY (j : Fin 5) : IsWeightedHomogeneous coneBlockWeight (Y j) ((2:ℤ),(0:ℤ)) := by
    have hx : IsWeightedHomogeneous coneBlockWeight (X (.inl (idx j)) : BiPoly 5) ((1:ℤ),(0:ℤ)) :=
      isWeightedHomogeneous_X ℂ coneBlockWeight (.inl (idx j))
    have h := hx.pow 2
    rw [show (2:ℕ) • ((1:ℤ),(0:ℤ)) = (2,0) by decide] at h
    exact h
  have hw := IsWeightedHomogeneous.prod T Y (fun _ => ((2:ℤ),(0:ℤ))) (fun j _ => hY j)
  have degree : (∑ _j ∈ T, ((2:ℤ),(0:ℤ))) = (6,0) := by
    rw [sum_const,card]; decide
  rw [degree] at hw
  exact hw

private theorem actualLineChartsDegree (D : Branch K) (e : Equiv.Perm (Fin 5))
    (C : ∀ p, CubicCommonLineChart D (cubicCommonRotation e p))
    (q : Fin 5 → Fin 5) (y : ∀ p, Fin 5 → (C p).R)
    (unitY : ∀ p,y p (q p) = 1)
    (T : Finset (Fin 5)) (J : Ideal (BiPoly 5))
    (vanish : ∀ p ∈ T, J ≤ ((maximalIdeal (C p).R)^2).comap
      (aeval (Sum.elim (C p).left (y p))).toRingHom) :
    ∀ n b : ℕ, ((2*T.card : ℕ):ℝ)*(n+1) ≤
      conePieceDimension J (((n+8 : ℕ):ℤ),b) := by
  classical
  intro n b
  let R (p : T) := (C p).R
  let ev (p : T) : BiPoly 5 →ₐ[ℂ] R p := aeval (Sum.elim (C p).left (y p))
  let x (p : T) (i : Fin 5) := (C p).left (e i)
  have evalX (p : T) (i : Fin 5) : ev p (X (.inl i)) = (C p).left i := aeval_X ..
  have support (p : T) (i : Fin 5) : x p i ∈ maximalIdeal (R p) ↔ i = (p : Fin 5) ∨ i = (p : Fin 5)+1 := by
    exact cyclicLineSupport D e p i (C p)
  have uniform (p : T) : Ideal.span {x p p^2} = (maximalIdeal (R p))^2 := by
    rw [←Ideal.span_singleton_pow]
    have h := congrArg (fun A : Ideal (R p) => A^2) (C p).uniformizer
    simpa only [cubicCommonRotation,Equiv.coe_fn_mk,add_zero,x] using h
  have separator (p r : T) : ev p (commonLineSeparator e r) = ∏ i ∈ offCommonLine r,x p i ^ 2 := by
    simp only [commonLineSeparator,map_prod,map_pow,evalX,x]
  have kills (p : T) : J ≤ (Ideal.span {x p p^2}).comap (ev p).toRingHom := by
    rw [uniform]
    exact vanish p p.property
  have lower := surfaceSectionLocalLayers J R ev (fun p => e (p+4)) (fun p => q p)
    (fun p => e p) (fun p => e (p+2)) (fun p => (evalX ..).trans (C p).pivot)
    (fun p => (aeval_X ..).trans (unitY p)) 2 n 6 b (fun p => commonLineSeparator e p)
    (fun p => squareCoordinateProductDegree _ (offCommonLineCard p) e)
    (fun p => by
      rw [separator]
      apply IsUnit.prod_iff.mpr
      intro j hj
      exact (notMem_maximalIdeal.mp (fun h =>
        ((offCommonLineMem p j).mp hj).elim (fun l r => ((support p j).mp h).elim l r))).pow 2)
    (fun p h => by
      have value := (C p).ratios (e p)
      change ev p (X (.inl (e p))) = 0 at h
      rw [evalX] at h
      rw [h,map_zero] at value
      exact div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1 value.symm)
    (fun p => by simpa only [evalX] using (support p p).mpr (Or.inl rfl))
    (fun p => by
      change Transcendental ℂ (residue (R p) (ev p (X (.inl (e (p+2))))))
      rw [evalX]
      simpa only [R,cubicCommonRotation,Equiv.coe_fn_mk] using (C p).parameter)
    (fun p => by simpa only [evalX] using kills p)
    (fun p r ne => by
      change ev p (commonLineSeparator e r) ∈ Ideal.span {(ev p (X (.inl (e p))))^2}
      rw [evalX,show (C p).left (e p) = x p p from rfl,uniform,separator]
      have apart : (p : Fin 5) ≠ r := fun h => ne (Subtype.ext h)
      obtain hp | hp := commonLineApart p r apart
      · rw [←mul_prod_erase _ _ hp]
        exact ((maximalIdeal (R p))^2).mul_mem_right _
          (Ideal.pow_mem_pow ((support p p).mpr (Or.inl rfl)) 2)
      · rw [←mul_prod_erase _ _ hp]
        exact ((maximalIdeal (R p))^2).mul_mem_right _
          (Ideal.pow_mem_pow ((support p (p+1)).mpr (Or.inr rfl)) 2))
  simpa only [Fintype.card_coe,Nat.mul_comm T.card 2,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    show 6+(n+2) = n+8 by omega] using lower

/-- Six layers in each right-coordinate cut survive any additional left
equation containing a vanishing coordinate square from each counted line. -/
def CubicCommonRightSectionLayers (D : Branch K) (e : Equiv.Perm (Fin 5)) : Prop :=
  let I := RingHom.ker (coneScaleEval D.a D.b)
  ∀ (t : Fin 5) (S : BiPoly 5),
    (∀ p, p ≠ t-1 → p ≠ t → ∃ j, (j = p ∨ j = p+1) ∧ (X (.inl (e j)))^2 ∣ S) →
    ∀ n b : ℕ, (6:ℝ)*(n+1) ≤
      conePieceDimension (I ⊔ Ideal.span {X (.inr (e t))} ⊔ Ideal.span {S}) (((n+8 : ℕ):ℤ),b)

set_option maxHeartbeats 1800000 in
/-- On the actual paired cuts, the five common lines contribute two
layers each to a time section. Every right coordinate has two layers
on each of the three common lines where its left coordinate is a unit.
The same numbering is used for the supplied charts and both bounds. -/
theorem cubicCommonLineSectionLayersAt (D : Branch K) (time : Transcendental ℂ D.n)
    (e : Equiv.Perm (Fin 5))
    (charts : ∀ p, Nonempty (CubicCommonLineChart D (cubicCommonRotation e p))) :
    let I := RingHom.ker (coneScaleEval D.a D.b)
    (∀ (coeff : Fin 5 → ℂ) (n b : ℕ), (10:ℝ)*(n+1) ≤
      conePieceDimension (I ⊔ Ideal.span {∑ k,C (coeff k)*productCoordinate k}) (((n+8 : ℕ):ℤ),b)) ∧
    CubicCommonRightSectionLayers D e := by
  classical
  intro I
  let C (p : Fin 5) := (charts p).some
  choose q y unitY right using fun p => cubicCommonLineRightRatios D (C p)
  let ev (p : Fin 5) := aeval (R := ℂ) (Sum.elim (C p).left (y p))
  let M (p : Fin 5) := (maximalIdeal (C p).R)^2
  have kernel (p : Fin 5) : I ≤ (M p).comap (ev p).toRingHom := by
    let g : (C p).R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ (C p).R K
    have ker := coneScaleKernelLePairedEvaluation D ((cubicCommonRotation e p) 4) (q p) g
      (IsFractionRing.injective _ _) (C p).left (y p) (C p).ratios (right p)
    exact ker.trans (fun s hs => by
      change ev p s = 0 at hs
      change ev p s ∈ M p
      rw [hs]
      exact Ideal.zero_mem _)
  have twice (p : Fin 5) (k : Fin 5) :
      ((C p).left k)^2*y p k ∈ (maximalIdeal (C p).R)^2 :=
    cubicCommonLineProductSquare D time (C p) (q p) (y p) (right p) k
  constructor
  · intro coeff n b
    let f : BiPoly 5 := ∑ k,MvPolynomial.C (coeff k)*productCoordinate k
    have vanish (p : Fin 5) : ev p f ∈ M p := by
      simp only [ev,f,map_sum,map_mul,aeval_C,productCoordinate,map_pow,aeval_X,Sum.elim_inl,Sum.elim_inr]
      exact (M p).sum_mem (fun k _ => (M p).mul_mem_left _ (twice p k))
    have lower := actualLineChartsDegree D e C q y unitY univ (I ⊔ Ideal.span {f})
      (fun p _ => sup_le (kernel p) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (vanish p)))) n b
    simpa only [f,card_univ,Fintype.card_fin,Nat.reduceMul,Nat.cast_ofNat] using lower
  · intro t S sep n b
    let f : BiPoly 5 := X (.inr (e t))
    let T := offCommonLine (t-1)
    have vanish (p : Fin 5) (hp : p ∈ T) : ev p f ∈ M p := by
      have unitX : IsUnit ((C p).left (e t)) := by
        apply notMem_maximalIdeal.mp
        intro mem
        have eq := (cyclicLineSupport D e p t (C p)).mp mem
        obtain ⟨hPred,hHere⟩ := (offCommonLineMem (t-1) p).mp hp
        rcases eq with h | h
        · exact hHere (h.symm.trans (sub_add_cancel t 1).symm)
        · exact hPred (eq_sub_iff_add_eq.mpr h.symm)
      simp only [ev,f,aeval_X,Sum.elim_inr]
      exact (M p).unit_mul_mem_iff_mem (unitX.pow 2) |>.mp (twice p (e t))
    have vanishSep (p : Fin 5) (hp : p ∈ T) : ev p S ∈ M p := by
      obtain ⟨before,here⟩ := (offCommonLineMem (t-1) p).mp hp
      rw [sub_add_cancel] at here
      obtain ⟨j,hj,G,rfl⟩ := sep p before here
      have small := (cyclicLineSupport D e p j (C p)).mpr hj
      simp only [ev,map_mul,map_pow,aeval_X,Sum.elim_inl]
      exact (M p).mul_mem_right _ (Ideal.pow_mem_pow small 2)
    have lower := actualLineChartsDegree D e C q y unitY T (I ⊔ Ideal.span {f} ⊔ Ideal.span {S})
      (fun p hp => sup_le (sup_le (kernel p) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (vanish p hp))))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (vanishSep p hp)))) n b
    simpa only [f,T,offCommonLineCard,Nat.reduceMul,Nat.cast_ofNat] using lower

/-- The common-curve hypotheses supply the charts and hence the two
left-degree estimates with a single cyclic numbering. -/
theorem cubicCommonLineSectionLayers (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2)
    (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    let I := RingHom.ker (coneScaleEval D.a D.b)
    ∃ e : Equiv.Perm (Fin 5),
      (∀ (coeff : Fin 5 → ℂ) (n b : ℕ), (10:ℝ)*(n+1) ≤
        conePieceDimension (I ⊔ Ideal.span {∑ k,C (coeff k)*productCoordinate k}) (((n+8 : ℕ):ℤ),b)) ∧
      CubicCommonRightSectionLayers D e := by
  obtain ⟨e,charts⟩ := cubicCommonLineCharts D full mixed three rows i j ne curve
  exact ⟨e,cubicCommonLineSectionLayersAt D full.2.2.2 e charts⟩

/-- The Hilbert left coefficients account for ten units on a time cut
and at least six units on any right-coordinate cut. -/
theorem cubicCommonLineSectionDegrees (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2)
    (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    10 ≤ 2*d 0+d 1 ∧ 6 ≤ d 1 := by
  classical
  obtain ⟨e,time,right⟩ := cubicCommonLineSectionLayers D full mixed three rows i j ne curve
  constructor
  · let f : BiPoly 5 := productCoordinate 0
    have degree : f ∈ coneDegreeSpace 5 (2,1) :=
      ((isWeightedHomogeneous_X ℂ coneBlockWeight (.inl (0 : Fin 5))).pow 2).mul
        (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr (0 : Fin 5)))
    have nonzero : coneScaleEval D.a D.b f ≠ 0 := by
      simp [f,productCoordinate,coneScaleEval,D.normalized.1,D.normalized.2,MvPolynomial.X_ne_zero]
    have lower := surfaceSectionLeftDegree D full.1 mixed 2 1 f degree nonzero 8 10 (fun n b => by
      let coeff (k : Fin 5) : ℂ := if k = 0 then 1 else 0
      have eq : (∑ k,C (coeff k)*productCoordinate k : BiPoly 5) = f := by
        rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [coeff,hk]) (by simp)]
        simp [coeff,f]
      simpa only [eq,Nat.cast_ofNat] using time coeff n b)
    rw [Nat.cast_one,one_mul] at lower
    exact_mod_cast lower
  · let f : BiPoly 5 := X (.inr (e 0))
    have degree : f ∈ coneDegreeSpace 5 (0,1) := isWeightedHomogeneous_X ..
    have nonzero : coneScaleEval D.a D.b f ≠ 0 := by
      simp [f,coneScaleEval,(D.unitCoords (e 0)).2,MvPolynomial.X_ne_zero]
    have lower := surfaceSectionLeftDegree D full.1 mixed 0 1 f degree nonzero 8 6 (fun n b => by
      have h := right 0 0 (fun p _ _ => ⟨p,Or.inl rfl,dvd_zero _⟩) n b
      simpa only [f,Ideal.span_singleton_zero,sup_bot_eq,Nat.cast_ofNat] using h)
    rw [Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,one_mul] at lower
    exact_mod_cast lower

set_option maxHeartbeats 1250000 in
/-- A further residue curve in a right-coordinate cut forces a seventh
unit of mixed degree. The test on the left ratios distinguishes it
from all three common lines already counted in that cut. -/
theorem cubicCommonRightSectionExtraDegreeAt (D : Branch K) (dim : Algebra.trdeg ℂ K = 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (e : Equiv.Perm (Fin 5))
    (known : CubicCommonRightSectionLayers D e) :
    ∀ (t : Fin 5) {E : Type} [Field E] [Algebra ℂ E]
      (ev : BiPoly 5 →ₐ[ℂ] E) (p q z : Fin 5),
      ev (X (.inl p)) = 1 → ev (X (.inr q)) = 1 → Transcendental ℂ (ev (X (.inl z))) →
      RingHom.ker (coneScaleEval D.a D.b) ≤ RingHom.ker ev.toRingHom →
      ev (X (.inr (e t))) = 0 →
      (∀ k, k ≠ t-1 → k ≠ t → ev (X (.inl (e k))) ≠ 0 ∨ ev (X (.inl (e (k+1)))) ≠ 0) →
      7 ≤ d 1 := by
  classical
  intro t E fieldE algE ev p q z left right tr on off separates
  let T := offCommonLine (t-1)
  let pick (k : Fin 5) := if ev (X (.inl (e k))) ≠ 0 then k else k+1
  let S : BiPoly 5 := ∏ k ∈ T, X (.inl (e (pick k)))^2
  have picked (k : Fin 5) : pick k = k ∨ pick k = k+1 := by
    by_cases live : ev (X (.inl (e k))) ≠ 0 <;> simp [pick,live]
  have live (k : Fin 5) (hk : k ∈ T) : ev (X (.inl (e (pick k)))) ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := (offCommonLineMem (t-1) k).mp hk
    rw [sub_add_cancel] at h₂
    by_cases ha : ev (X (.inl (e k))) ≠ 0
    · simpa only [pick,ite_eq_left ha] using ha
    · simpa only [pick,ite_eq_right ha] using (separates k h₁ h₂).resolve_left ha
  have nzS : ev S ≠ 0 := by
    simp only [S,map_prod,map_pow]
    exact prod_ne_zero_iff.mpr (fun k hk => pow_ne_zero 2 (live k hk))
  have sd : S ∈ coneDegreeSpace 5 (6,0) := squareCoordinateProductDegree T (offCommonLineCard _) (e ∘ pick)
  have sep (k : Fin 5) (h₁ : k ≠ t-1) (h₂ : k ≠ t) :
      ∃ j, (j = k ∨ j = k+1) ∧ (X (.inl (e j)))^2 ∣ S := by
    have hk : k ∈ T := (offCommonLineMem _ _).mpr ⟨h₁,by rwa [sub_add_cancel]⟩
    exact ⟨pick k,picked k,dvd_prod_of_mem _ hk⟩
  let f : BiPoly 5 := X (.inr (e t))
  let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {f}
  have kills : J.colon {S} ≤ RingHom.ker ev.toRingHom := by
    have zeroJ : J ≤ RingHom.ker ev.toRingHom :=
      sup_le on (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr off))
    intro P hp
    have hz := zeroJ (Submodule.mem_colon_singleton.mp hp)
    change ev (P*S) = 0 at hz
    rw [map_mul,mul_eq_zero] at hz
    exact hz.resolve_right nzS
  have fdeg : f ∈ coneDegreeSpace 5 (0,1) := isWeightedHomogeneous_X ..
  have fnz : coneScaleEval D.a D.b f ≠ 0 := by
    simp [f,coneScaleEval,(D.unitCoords (e t)).2,MvPolynomial.X_ne_zero]
  have lower := surfaceSectionExtraLeftDegree D dim mixed 0 1 f fdeg fnz S 6 sd 8 6
    ev p q z left right tr (known t S sep) kills
  rw [Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,one_mul] at lower
  exact_mod_cast lower

/-- An extra residue curve raises the right-cut degree in the cyclic
numbering furnished by the common-curve hypotheses. -/
theorem cubicCommonRightSectionExtraDegree (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2)
    (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    ∃ e : Equiv.Perm (Fin 5), ∀ (t : Fin 5) {E : Type} [Field E] [Algebra ℂ E]
      (ev : BiPoly 5 →ₐ[ℂ] E) (p q z : Fin 5),
      ev (X (.inl p)) = 1 → ev (X (.inr q)) = 1 → Transcendental ℂ (ev (X (.inl z))) →
      RingHom.ker (coneScaleEval D.a D.b) ≤ RingHom.ker ev.toRingHom →
      ev (X (.inr (e t))) = 0 →
      (∀ k, k ≠ t-1 → k ≠ t → ev (X (.inl (e k))) ≠ 0 ∨ ev (X (.inl (e (k+1)))) ≠ 0) →
      7 ≤ d 1 := by
  obtain ⟨e,_,known⟩ := cubicCommonLineSectionLayers D full mixed three rows i j ne curve
  exact ⟨e,cubicCommonRightSectionExtraDegreeAt D full.1 mixed e known⟩

end
end SquareFreeQuintic
