/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreCycleWeight
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySupportWeights
import Mathlib.Tactic

/-! Summation over distinct component ideals in a single projective limit cycle. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section

local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The homogeneous plane ideal remembers its two coordinate axes. -/
theorem fibreCentrePlaneIdealAxes (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0) (i j a : Fin 5) :
    (∀ P∈RingHom.ker (fibreCentrePlaneParam o i j).toRingHom,aeval (Pi.single a (1:ℂ)) P=0) ↔
      a∈({i,j} : Finset (Fin 5)) := by
  let π := fibreCentrePlaneParam o i j
  constructor
  · intro van
    by_contra outside
    simp only [mem_insert,mem_singleton,not_or] at outside
    have spare : ∀ i j a : Fin 5,∃ b : Fin 5,b≠i ∧ b≠j ∧ b≠a := by decide
    obtain ⟨b,bi,bj,ba⟩ := spare i j a
    let F : A₅ := C (o b)*X a-C (o a)*X b
    have zero : π F=0 := by
      simp [π,F,fibreCentrePlaneParam,outside.1,outside.2,bi,bj,algHom_C,algebraMap_eq]
      ring
    exact ou b (by simpa [F,Pi.single_eq_of_ne ba] using van F zero)
  · intro axis F mem
    have eqn : π F=0 := mem
    have coord (s t : ℂ) : (aeval ![0,s,t]).comp π = aeval (R := ℂ) (fun b =>
        (if b=i then s else 0)+(if b=j then t else 0)) := by
      apply algHom_ext
      intro b
      by_cases ij : i=j <;> by_cases bi : b=i <;> by_cases bj : b=j <;> simp_all [π,fibreCentrePlaneParam]
    have single : (Pi.single a 1 : Fin 5 → ℂ) = fun b => if b=a then 1 else 0 := by
      funext b
      by_cases h : b=a <;> simp [h]
    rw [single]
    rcases mem_insert.mp axis with rfl | last
    · simpa [coord,AlgHom.comp_apply,Pi.single_apply,eq_comm] using
        (show ((aeval (![0,1,0] : Fin 3 → ℂ)).comp π) F=0 by rw [AlgHom.comp_apply,eqn,map_zero])
    · obtain rfl := mem_singleton.mp last
      simpa [coord,AlgHom.comp_apply,Pi.single_apply,eq_comm] using
        (show ((aeval (![0,0,1] : Fin 3 → ℂ)).comp π) F=0 by rw [AlgHom.comp_apply,eqn,map_zero])

/-- A weighted top-dimensional cycle represented by its homogeneous
component ideals and incidence forms on the original Grassmannian. -/
structure FibreCentreSurfaceCycle (κ : Type) [Fintype κ] (Q : Pl) where
  ideal : κ → Ideal A₅
  prime : ∀ a,(ideal a).IsPrime
  dimension : ∀ a,affineDimension (ideal a)=3
  homogeneous : ∀ a F,F∈ideal a → ∀ n,homogeneousComponent n F∈ideal a
  weight : κ → ℕ
  degree : κ → ℕ
  degree_pos : ∀ a,0<degree a
  form : κ → Pl
  formDegree : ∀ a,(form a).IsHomogeneous (degree a)
  incidence : ∀ a,fibreCentreLineIncidence (ideal a) (form a)
  planeDegree : ∀ a (o : Fin 5 → ℂ) (i j : Fin 5),i≠j →
    ideal a=RingHom.ker (fibreCentrePlaneParam o i j).toRingHom → degree a=1
  product : fibreCentreChowProduct Q form weight

/-- For one common cone cycle all the source pivot weights together are
bounded by its total degree. Each plane is charged only once, including
when a component ideal occurs at several indices. -/
theorem fibreCentreCycleLineBudget {κ τ : Type} [Fintype κ] [Fintype τ]
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)] (x : ∀ n,Fin 5 → K n)
    (unit : ∀ n j,x n j≠0) (degrees : ℕ → ℕ) (surf : ∀ n,projectedDegree (x n) 2 (degrees n))
    (q : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ q) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ q)
    (deg : ∀ n,(P n).val.IsHomogeneous (degrees n)) (source : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x n)) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (Z : FibreCentreSurfaceCycle κ Q.val) (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0)
    (cone : ∀ a (z : Fin 5 → ℂ),(∀ F∈Z.ideal a,aeval z F=0) → ∀ t : ℂ,∀ F∈Z.ideal a,aeval (fun j => t*o j+z j) F=0)
    (i : τ → Fin 5) (k : τ → Fin 4) (distinct : Function.Injective (fun s => ({i s,(i s).succAbove (k s)} : Finset (Fin 5))))
    (m : τ → ℕ) (pivot : ∀ s : τ, 0 < m s → ∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) (i s) {a | a≠k s} 1 (m s)) :
    ∑ s,m s ≤ ∑ a,Z.weight a*Z.degree a := by
  classical
  let _ : ∀ a,(Z.ideal a).IsPrime := Z.prime
  let J (s : τ) := RingHom.ker (fibreCentrePlaneParam o (i s) ((i s).succAbove (k s))).toRingHom
  have inj : Function.Injective J := by
    intro s t eqn
    apply distinct
    ext a
    rw [←fibreCentrePlaneIdealAxes o ou,←fibreCentrePlaneIdealAxes o ou]
    change (∀ F∈J s,_) ↔ (∀ F∈J t,_)
    rw [eqn]
  let planes (s : τ) := univ.filter (fun a => Z.ideal a=J s)
  have bound (s : τ) : m s ≤ ∑ a∈planes s,Z.weight a := by
    by_cases pos : 0 < m s
    · have member (a) : a∈planes s ↔ Z.ideal a=J s := by simp [planes]
      apply fibreCentreSurfaceCycleWeight K x unit degrees surf Z.ideal Z.dimension Z.homogeneous o ou cone
        (i s) (k s) 0 (planes s) Z.weight member (m s) q P Q deg source conv Z.form Z.incidence _ Z.product (pivot s pos)
      intro a ha
      exact Z.planeDegree a o _ _ ((i s).succAbove_ne (k s)).symm ((member a).mp ha) ▸ Z.formDegree a
    · omega
  calc
    ∑ s,m s ≤ ∑ s,∑ a∈planes s,Z.weight a := sum_le_sum fun s _ => bound s
    _ = ∑ j∈univ.image J,∑ a∈univ with Z.ideal a=j,Z.weight a := by rw [sum_image inj.injOn]
    _ ≤ ∑ a,Z.weight a := sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun _ _ => Nat.zero_le _)
    _ ≤ ∑ a,Z.weight a*Z.degree a := sum_le_sum fun a _ => Nat.le_mul_of_pos_right _ (Z.degree_pos a)

end
end SquareFreeQuintic
