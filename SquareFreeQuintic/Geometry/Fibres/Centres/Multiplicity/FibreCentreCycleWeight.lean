/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreSourceDivisor
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import Mathlib.Tactic

/-! The marked plane weight in the limit of actual projected surface forms. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree Finset
open scoped Topology
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The pencil characteristic divisor for the actual projected field
point, using exactly its original normalized pivot ideal. -/
theorem fibreCentreProjectedPencilDivisor {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (P : Pl) (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal x) P) (e : ℕ) (hom : P.IsHomogeneous e)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) (live : x i≠0)
    (away : fibreCentreNoInfinity x i k h d b) :
    let J := RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom
    let T := J.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom
    fibreCentreRegularCuts J k h c b d → ∀ fin : Module.Finite ℂ (A₂ ⧸ T),∃ bad : Set ℂ,bad.Finite ∧
      ∀ l∉bad,@fibreCentrePencilCharacteristic T fin l ∣ fibreCentrePencilRestriction (fibreCentreSliceBasis i k h c b d) l P := by
  let I := fibreCentreSurfaceIdeal x
  have point : genericPoint I i≠0 := by
    intro zero
    have mem : X i∈I := (aeval_genericPoint_eq_zero_iff I _).mp (by simpa using zero)
    exact live (by simpa using (fibreCentreSurfaceEquation x (X i) (isHomogeneous_X ℂ _)).mp mem)
  have div := fibreCentreSourcePencilDivisor I P inc e hom (fibreCentreSurfaceHomogeneous x) i k h c b d point
    (fibreCentreSurfaceInfinity x i k h b d away)
  dsimp only at div ⊢
  rw [show I.map (TauCeti.dehomogenize i).toRingHom=_ from fibreCentreSurfaceChart x i live] at div
  exact div

/-- For a countable moving sequence of projected surfaces and a finite
weighted cone cycle, the weight of the marked plane is at least the
eventual source pivot weight. The assumptions on the forms are their
homogeneity and Grassmannian incidence, convergence of the ambient
coefficients, and the weighted cycle product on decomposable coordinates. -/
theorem fibreCentreSurfaceCycleWeight {κ : Type} [Fintype κ] [DecidableEq κ]
    (K : ℕ → Type) [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (unit : ∀ n j,x n j≠0) (degrees : ℕ → ℕ) (surf : ∀ n,projectedDegree (x n) 2 (degrees n))
    (I : κ → Ideal A₅) [∀ a,(I a).IsPrime] (dim : ∀ a,affineDimension (I a)=3)
    (hom : ∀ a F,F∈I a → ∀ n,homogeneousComponent n F∈I a)
    (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0)
    (cone : ∀ a (z : Fin 5 → ℂ),(∀ F∈I a,aeval z F=0) → ∀ t : ℂ,∀ F∈I a,aeval (fun j => t*o j+z j) F=0)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (planes : Finset κ) (weight : κ → ℕ)
    (component : ∀ a,a∈planes ↔ I a=RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom)
    (m q : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ q) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ q)
    (degree : ∀ n,(P n).val.IsHomogeneous (degrees n))
    (source : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x n)) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (forms : κ → Pl) (inc : ∀ a,fibreCentreLineIncidence (I a) (forms a))
    (linear : ∀ a∈planes,(forms a).IsHomogeneous 1)
    (product : fibreCentreChowProduct Q.val forms weight)
    (pivot : ∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) i {a | a≠k} 1 m) : m≤∑ a∈planes,weight a := by
  obtain ⟨L,regular,_⟩ := fibreCentreChooseRegularSection K x unit degrees surf I dim hom o ou cone i k h ∅ Set.countable_empty
  choose cut finite div using fun n => fibreCentreProjectedPencilDivisor (x n) (P n).val (source n) (degrees n) (degree n)
    i k h L.c L.b L.d (unit n i) (L.sourceInfinity n) (regular n) (L.sourceFinite n)
  let bad := ⋃ n,cut n
  have count : bad.Countable := Set.countable_iUnion fun n => (finite n).countable
  apply fibreCentrePencilPlaneWeight K x I hom o i k h ∅ L planes weight bad count component m q P Q conv forms inc linear product pivot
  intro l good
  exact Eventually.of_forall fun n => div n l (fun hn => good (Set.mem_iUnion.mpr ⟨n,hn⟩))

end
end SquareFreeQuintic
