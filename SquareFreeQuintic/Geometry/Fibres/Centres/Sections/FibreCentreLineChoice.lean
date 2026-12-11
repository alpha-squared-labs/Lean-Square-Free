/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSliceBasis
public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreHypersurfaceAvoidance
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreTransversePlane
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-! Choosing the slicing point on the actual coordinate line, uniformly
in a countable family and independently of the subsequent plane slopes. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- Restrict homogeneous ambient equations to the dense affine chart
(1,t) of the marked coordinate line. -/
def fibreCentreCoordinateLine (i : Fin 5) (k : Fin 4) : A₅ →ₐ[ℂ] Polynomial ℂ :=
  aeval (i.insertNth 1 (k.insertNth Polynomial.X (fun _ => 0)))

/-- The distinguished affine plane point is exactly the point with
coordinate c on the original marked line for every pair of slopes. -/
theorem fibreCentreLinePointEval (i : Fin 5) (k : Fin 4) (c : ℂ) (h : Fin 3) (b : Fin 3 → ℂ)
    (d : Fin 2 → ℂ) (f : A₅) :
    eval (0 : Fin 2 → ℂ) (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d f) =
      (fibreCentreCoordinateLine i k f).eval c := by
  let B := fibreCentreAffineCut c b
  let D := fibreCentreLinearNormal d
  let Φ := fibreCentreProjectiveSection i k h B d
  have atZero (a : Fin 3) : eval (0 : Fin 2 → ℂ) (fibreCentrePivotSection h D (X a))=0 := by
    cases a using Fin.succAboveCases h with
    | x => simp [section_free,D,fibreCentreLinearNormal]
    | p a => simp [section_normal]
  have zero (a : Fin 3) : constantCoeff (fibreCentrePivotSection h (fibreCentreLinearNormal d) (X a))=0 := by
    simpa only [eval_zero] using atZero a
  have axis := section_axis i k h B d
  have eqn : (aeval (R := ℂ) (0 : Fin 2 → ℂ)).comp Φ =
      (Polynomial.aeval c).comp (fibreCentreCoordinateLine i k) := by
    apply algHom_ext
    intro s
    cases s using Fin.succAboveCases i with
    | x =>
      change eval (0 : Fin 2 → ℂ) (Φ (X i))=_
      simp [show Φ (X i)=1 from axis.1,fibreCentreCoordinateLine]
    | p j =>
      cases j using Fin.succAboveCases k with
      | x =>
        change eval (0 : Fin 2 → ℂ) (Φ (X (i.succAbove k)))=_
        rw [show Φ (X (i.succAbove k))=_ from axis.2.1]
        simp [B,fibreCentreAffineCut,show ∀ t : ℂ,fibreCentrePivotSection h D (C t)=C t from
          (fibreCentrePivotSection h D).commutes,zero,fibreCentreCoordinateLine,D]
      | p j =>
        change eval (0 : Fin 2 → ℂ) (Φ (X (normalIndex i k j)))=_
        rw [show Φ (X (normalIndex i k j))=fibreCentrePivotSection h D (X j) from axis.2.2 j,atZero]
        simp [fibreCentreCoordinateLine]
  exact DFunLike.congr_fun eqn f

/-- Countably many components which miss the generic point of the
coordinate line all miss a single point c on it. This choice works in
every subsequent transverse plane chart, independently of its slopes. -/
theorem fibreCentreChooseLinePoint {ι : Type} [Countable ι] (i : Fin 5) (k : Fin 4)
    (badPoints : Set ℂ) (count : badPoints.Countable)
    (I : ι → Ideal A₅) (miss : ∀ j, ¬I j ≤ RingHom.ker (fibreCentreCoordinateLine i k).toRingHom) :
    ∃ c : ℂ, c∉badPoints ∧ ∀ j h (b : Fin 3 → ℂ) (d : Fin 2 → ℂ),
      ¬ (I j).map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom ≤
        vanishingIdeal ℂ {(0 : Fin 2 → ℂ)} := by
  classical
  choose f mem nonzero using fun j => not_le_iff_exists_mem_notMem.mp (miss j)
  let g (j : ι) := fibreCentreCoordinateLine i k (f j)
  have live (j) : g j ≠ 0 := nonzero j
  let bad := ⋃ j, {t : ℂ | (g j).IsRoot t}
  have small : bad.Countable := Set.countable_iUnion fun j => (Polynomial.finite_setOfPred_isRoot (live j)).countable
  obtain ⟨c,hc⟩ := (Set.ne_univ_iff_exists_notMem (badPoints ∪ bad)).mp (fun eqn => not_countable_complex (eqn ▸ count.union small))
  refine ⟨c,fun hc' => hc (Or.inl hc'),fun j h b d contains => hc (Or.inr (Set.mem_iUnion.mpr ⟨j,?_⟩))⟩
  have v := contains (Ideal.mem_map_of_mem _ (mem j))
  have ev := (mem_vanishingIdeal_singleton_iff _ _).mp v
  exact (fibreCentreLinePointEval i k c h b d (f j)).symm.trans ev

/-- A homogeneous ideal vanishing on the generic affine chart of the
coordinate line vanishes on its complete projective line, including
the point omitted by the pivot. -/
theorem fibreCentreWholeLine (i : Fin 5) (k : Fin 4) (I : Ideal A₅)
    (hom : ∀ f∈I, ∀ n, homogeneousComponent n f∈I)
    (line : I≤RingHom.ker (fibreCentreCoordinateLine i k).toRingHom) (b c : ℂ) (f : A₅) (hf : f∈I) :
    aeval (fun a => (if a=i then b else 0)+(if a=i.succAbove k then c else 0)) f=0 := by
  classical
  let p (b c : ℂ) (a : Fin 5) := (if a=i then b else 0)+(if a=i.succAbove k then c else 0)
  have affine (t : ℂ) (g : A₅) (hg : g∈I) : eval (p 1 t) g = 0 := by
    have h : (aeval (R := ℂ) (p 1 t))=(Polynomial.aeval t).comp (fibreCentreCoordinateLine i k) := by
      apply algHom_ext
      intro a
      cases a using Fin.succAboveCases i with
      | x => simp [p,Ne.symm (i.succAbove_ne k),fibreCentreCoordinateLine]
      | p a => cases a using Fin.succAboveCases k with
               | x => simp [p,Fin.succAbove_ne,fibreCentreCoordinateLine]
               | p a => simp [p,Fin.succAbove_ne,fibreCentreCoordinateLine]
    have zero : fibreCentreCoordinateLine i k g=0 := line hg
    exact (DFunLike.congr_fun h g).trans (by simp [zero])
  have ok {t : ℂ} (ht : t≠0) : eval (p t c) f=0 := by
    have rescale : p t c=t • p 1 (c/t) := by
      funext a
      by_cases eq1 : a=i <;> by_cases eq2 : a=i.succAbove k <;>
        simp [p,eq1,eq2,Pi.smul_apply,smul_eq_mul]
      field_simp
    rw [rescale]
    conv_lhs => rw [←sum_homogeneousComponent f,map_sum]
    apply sum_eq_zero
    intro n _
    rw [(homogeneousComponent_isHomogeneous n f).eval_smul,affine _ _ (hom f hf n),mul_zero]
  have cont : Continuous (fun t => eval (p t c) f) := by
    apply (MvPolynomial.continuous_eval f).comp
    apply continuous_pi
    intro a
    by_cases eqn : a=i <;> simp [p,eqn] <;> fun_prop
  have equal : Set.EqOn (fun t => eval (p t c) f) (fun _ => 0) ({0}ᶜ : Set ℂ) := fun _ h => ok h
  exact equal.closure cont continuous_const ((dense_compl_singleton (0 : ℂ)) b)

/-- For a countable collection of irreducible surface cones with common
centre, only the plane spanned by the centre and marked line can meet
every point of that line. A single point avoids every other component. -/
theorem fibreCentreAvoidOtherCones {ι : Type} [Countable ι] (o : Fin 5 → ℂ) (unit : ∀ a,o a≠0)
    (i : Fin 5) (k : Fin 4) (badPoints : Set ℂ) (count : badPoints.Countable)
    (I : ι → Ideal A₅) [∀ a,(I a).IsPrime]
    (dim : ∀ a, OAI.QuarticPowerFree.affineDimension (I a)=3)
    (hom : ∀ a f, f∈I a → ∀ n, homogeneousComponent n f∈I a)
    (cone : ∀ a (x : Fin 5 → ℂ), (∀ f∈I a,aeval x f=0) → ∀ t : ℂ, ∀ f∈I a, aeval (fun j => t*o j+x j) f=0) :
    ∃ c : ℂ, c∉badPoints ∧ ∀ a, I a≠RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom →
      ∀ h (b : Fin 3 → ℂ) (d : Fin 2 → ℂ),
        ¬ (I a).map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom ≤
          vanishingIdeal ℂ {(0 : Fin 2 → ℂ)} := by
  let other := {a : ι // I a≠RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom}
  have miss (a : other) : ¬I a.val ≤ RingHom.ker (fibreCentreCoordinateLine i k).toRingHom := by
    intro line
    exact a.property (fibreCentreConeComponent o unit i _ (i.succAbove_ne k).symm (I a.val) (dim a.val)
      (fibreCentreWholeLine i k (I a.val) (hom a.val) line) (cone a.val))
  obtain ⟨c,good,avoid⟩ := fibreCentreChooseLinePoint i k badPoints count (fun a : other => I a.val) miss
  exact ⟨c,good,fun a ne => avoid ⟨a,ne⟩⟩

/-- At a fixed good point of the line, transversality to its marked plane
is compatible with countably many nonempty polynomial open conditions
in the five slope parameters of the two cutting hyperplanes. -/
theorem fibreCentreChoosePlaneSlopes (o : Fin 5 → ℂ) (unit : ∀ a,o a≠0) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (P : ℕ → MvPolynomial (Fin 5) ℂ) (nonzero : ∀ n,P n≠0) :
    ∃ (b : Fin 3 → ℂ) (d : Fin 2 → ℂ),
      o (i.succAbove (k.succAbove h)) ≠ ∑ v, d v*o (i.succAbove (k.succAbove (h.succAbove v))) ∧
      ∀ n, eval (Fin.addCases b d) (P n) ≠ 0 := by
  classical
  let n := normalIndex i k
  let Δ : A₅ := C (o (n h)) - ∑ v : Fin 2, X (Fin.natAdd 3 v)*C (o (n (h.succAbove v)))
  have live : Δ≠0 := by
    intro z
    have atZero := congrArg (eval (0 : Fin 5 → ℂ)) z
    exact unit _ (by simpa [Δ] using atZero)
  let : Uncountable ℂ := Set.not_countable_univ_iff.mp not_countable_complex
  obtain ⟨v,good⟩ := fibreCentreSimultaneousChoice 5 (fun j => Δ * P j) (fun j => mul_ne_zero live (nonzero j))
  let b (j : Fin 3) := v (j.castAdd 2)
  let d (j : Fin 2) := v (Fin.natAdd 3 j)
  have restore : (fun j : Fin (3+2) => (Fin.addCases b d j : ℂ))=v := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [b,d]
  have nz (j) : eval v Δ≠0 ∧ eval v (P j)≠0 := by simpa only [map_mul,ne_eq,mul_eq_zero,not_or] using good j
  refine ⟨b,d,?_,fun j => restore ▸ (nz j).2⟩
  have := (nz 0).1
  simpa [Δ,d,n,sub_ne_zero] using this

end
end SquareFreeQuintic
