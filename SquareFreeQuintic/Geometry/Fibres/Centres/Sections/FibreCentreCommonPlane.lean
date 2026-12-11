/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreInfinityChart
import Mathlib.Tactic

/-! A single actual plane through a prescribed axis point cuts countably
many surfaces properly and has no intersection at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem pairOpens {P Q} (hp : fibreCentreSlopeOpens P) (hq : fibreCentreSlopeOpens Q) :
    fibreCentreSlopeOpens fun d b => P d b ∧ Q d b := by
  obtain ⟨D,nD,f⟩ := hp
  obtain ⟨E,nE,g⟩ := hq
  refine ⟨D*E,mul_ne_zero nD nE,fun d hd => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hd
  obtain ⟨A,nA,a⟩ := f d hd.1
  obtain ⟨B,nB,b⟩ := g d hd.2
  refine ⟨A*B,mul_ne_zero nA nB,fun u hu => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hu
  exact ⟨a u hu.1,b u hu.2⟩

/-- Countably many successive open conditions are compatible with
transversality to the marked plane, including an empty surface family. -/
theorem fibreCentreCommonSlopes {ι : Type} [Countable ι]
    (P : ι → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Prop) (opens : ∀ j,fibreCentreSlopeOpens (P j))
    (o : Fin 3 → ℂ) (h : Fin 3) (unit : o h ≠ 0) :
    ∃ d b, o h ≠ ∑ v,d v * o (h.succAbove v) ∧ ∀ j,P j d b := by
  classical
  choose D nz f using opens
  obtain ⟨E,nE,good⟩ := fibreCentreSlopePolynomial (o h) (fun v => o (h.succAbove v)) (Or.inl unit)
  let all : Option ι → A₂ := fun j => j.elim E D
  have live : ∀ j,all j ≠ 0 := by rintro (_|j); exact nE; exact nz j
  obtain ⟨d,nd⟩ := fibreCentreCountableSlopes 2 all live
  choose B nB g using fun j => f j d (nd (some j))
  obtain ⟨b,nb⟩ := fibreCentreCountableSlopes 3 B nB
  exact ⟨d,b,sub_ne_zero.mp (good d (nd none)),fun j => g j b (nb j)⟩

private theorem coordinateLive {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (unit : ∀ j,x j ≠ 0) (r : Fin 5) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom
    ∀ j, r.insertNth (α := fun _ => A₄ ⧸ I) 1 (fun v => Ideal.Quotient.mk I (X v)) j ≠ 0 := by
  intro I j
  have : I.IsPrime := RingHom.ker_isPrime _
  cases j using Fin.succAboveCases r with
  | x => simp
  | p j =>
    rw [Fin.insertNth_apply_succAbove,ne_eq,Ideal.Quotient.eq_zero_iff_mem]
    intro mem
    have zero : x (r.succAbove j) / x r = 0 := by
      simpa [fibreBoundaryBaseEvaluation] using congrArg Subtype.val (show fibreBoundaryBaseEvaluation x r (X j)=0 from mem)
    exact div_ne_zero (unit _) (unit _) zero

/-- Homogeneous equations for the plane's line at infinity.
Only the zero vector can satisfy these equations on the chosen surface. -/
def fibreCentreNoInfinity {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (d : Fin 2 → ℂ) (b : Fin 3 → ℂ) : Prop :=
  let n := fun a => i.succAbove (k.succAbove a)
  ∀ z, fibreCentreOnProjectedSurface x z → z i = 0 →
    z (n h) = ∑ v,d v*z (n (h.succAbove v)) → z (i.succAbove k) = ∑ v,b v*z (n v) → z=0

private theorem infinityOpens {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (unit : ∀ j,x j ≠ 0) (i : Fin 5) (k : Fin 4) (h : Fin 3) (v : Fin 2)
    (dim : ∀ r,Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom) ≤ 2) :
    let n := fun a => i.succAbove (k.succAbove a)
    let r := n (h.succAbove v)
    fibreCentreSlopeOpens fun d b => ∀ z, fibreCentreOnProjectedSurface x z → z r ≠ 0 → z i=0 →
      z (n h) = ∑ j,d j*z (n (h.succAbove j)) → z (i.succAbove k) ≠ ∑ j,b j*z (n j) := by
  intro n r
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  let C : Fin 5 → A₄ ⧸ I := r.insertNth 1 (fun j => Ideal.Quotient.mk I (X j))
  obtain ⟨D,nD,f⟩ := fibreCentreInfinityChart (dim r) (C i) (C (i.succAbove k))
    (coordinateLive x unit r i) (C ∘ n) h v (by change C r = 1; exact Fin.insertNth_apply_same ..)
  refine ⟨D,nD,fun d hd => ?_⟩
  obtain ⟨B,nB,g⟩ := f d hd
  refine ⟨B,nB,fun b hb z lies nz zero Y W => ?_⟩
  obtain ⟨φ,eqn⟩ := fibreCentreChartPoint x z r (unit r) nz lies
  change ∀ j,φ (C j) = z j / z r at eqn
  apply g b hb φ
  · rw [eqn,zero,zero_div]
  · simp only [Function.comp_apply,eqn,←mul_div_assoc,←Finset.sum_div,Y]
  · simp only [Function.comp_apply,eqn,←mul_div_assoc,←Finset.sum_div,W]

/-- The same two slopes give a finite algebra on the pivot chart and
exclude every projective point at infinity. Applies to arbitrary
generic points with nonzero coordinates and surface-dimensional charts. -/
theorem fibreCentreProjectiveProper {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (unit : ∀ j,x j ≠ 0) (dim : ∀ r,Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom) ≤ 2)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom
    fibreCentreSlopeOpens fun d b =>
      Module.Finite ℂ (A₂ ⧸ I.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom) ∧
      fibreCentreNoInfinity x i k h d b := by
  intro I
  have : I.IsPrime := RingHom.ker_isPrime _
  let n := fun a => i.succAbove (k.succAbove a)
  obtain ⟨D,nD,f⟩ := pairOpens (fibreCentreAffineProper I (dim i) k h c)
    (pairOpens (infinityOpens x unit i k h 0 dim) (infinityOpens x unit i k h 1 dim))
  refine ⟨D,nD,fun d hd => ?_⟩
  obtain ⟨B,nB,g⟩ := f d hd
  refine ⟨B,nB,fun b hb => ⟨(g b hb).1,?_⟩⟩
  intro z lies zero Y W
  change z (n h) = ∑ v,d v*z (n (h.succAbove v)) at Y
  change z (i.succAbove k) = ∑ v,b v*z (n v) at W
  have free (v) : z (n (h.succAbove v))=0 := by
    by_contra nz
    fin_cases v
    · exact (g b hb).2.1 z lies nz zero Y W
    · exact (g b hb).2.2 z lies nz zero Y W
  have normal (j) : z (n j)=0 := by
    cases j using Fin.succAboveCases h with
    | x => simpa only [free,mul_zero,Finset.sum_const_zero] using Y
    | p j => exact free j
  funext a
  change z a = 0
  cases a using Fin.succAboveCases i with
  | x => exact zero
  | p a =>
    cases a using Fin.succAboveCases k with
    | x => simpa only [normal,mul_zero,Finset.sum_const_zero] using W
    | p a => exact normal a

/-- Every normalized affine chart of an actual projected surface has
transcendence degree at most two over ℂ. -/
theorem fibreCentreBaseChartDimension {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    {e : ℕ} (surf : projectedDegree x 2 e) (r : Fin 5) :
    Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom) ≤ 2 :=
  (trdeg_le_of_injective (Ideal.kerLiftAlg (fibreBoundaryBaseEvaluation x r))
    (Ideal.kerLiftAlg_injective _)).trans (by simpa using surf.1.le)

/-- The point on the marked line may be chosen before any slopes.
One transverse plane then cuts all the actual projected
surfaces in finite schemes wholly contained in its pivot chart. -/
theorem fibreCentreCommonProjectedPlane {ι : Type} [Countable ι] (K : ι → Type)
    [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (unit : ∀ j a,x j a ≠ 0) (deg : ι → ℕ) (surf : ∀ j,projectedDegree (x j) 2 (deg j))
    (o : Fin 5 → ℂ) (ounit : ∀ a,o a ≠ 0) (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) :
    ∃ d b, o (i.succAbove (k.succAbove h)) ≠ ∑ v,d v*o (i.succAbove (k.succAbove (h.succAbove v))) ∧
      ∀ j, let I := RingHom.ker (fibreBoundaryBaseEvaluation (x j) i).toRingHom
           Module.Finite ℂ (A₂ ⧸ I.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom) ∧
           fibreCentreNoInfinity (x j) i k h d b := by
  apply fibreCentreCommonSlopes _ _ (fun a => o (i.succAbove (k.succAbove a))) h (ounit _)
  intro j
  apply fibreCentreProjectiveProper (x j) (unit j) _ i k h c
  exact fibreCentreBaseChartDimension (x j) (surf j)

end
end SquareFreeQuintic
