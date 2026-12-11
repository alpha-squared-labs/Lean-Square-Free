/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchResidualDegree
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlanePencilLineDegree
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Quartic.PlaneQuarticPencil

/-! A common plane chart and pencil for the actual branch. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- A single chart for the left plane, the projected equation, and the
primitive time pencil. The orders are exact along all five lines. -/
structure PlaneBranchPencilModel (D : Branch K) where
  idx : Fin 3 ↪ Fin 5
  chart : Matrix (Fin 5) (Fin 3) ℂ
  identity : chart.submatrix idx id=1
  bounded : ∀ i j, ‖chart i j‖≤1
  coordinates : ∀ i, aeval (D.a ∘ idx) (planeCoordinateForm chart i)=D.a i
  prime : ∀ i, Prime (planeCoordinateForm chart i)
  separate : Pairwise fun i j => ¬planeCoordinateForm chart i ∣ planeCoordinateForm chart j
  position : ∀ x : Fin 3 → ℂ, x≠0 → ∃ i j : Fin 5, i<j ∧
    ∀ t,t≠i → t≠j → eval x (planeCoordinateForm chart t)≠0
  l : ℕ
  P : BiPoly 3
  sectionEq : birationalSection D idx P l 1
  g : ℕ
  N : MvPolynomial (Fin 3) ℂ
  L : MvPolynomial (Fin 3) ℂ
  positive : 0<g
  numeratorDegree : N.IsHomogeneous g
  denominatorDegree : L.IsHomogeneous g
  primitive : IsRelPrime N L
  denominator : aeval (D.a ∘ idx) L≠0
  time : aeval (D.a ∘ idx) N=D.n*aeval (D.a ∘ idx) L
  v : ℕ
  Q : Fin 5 → MvPolynomial (Fin 3) ℂ
  root : ∀ i, (planeCoordinateForm chart i)^v*Q i=N-C (D.θ i)*L
  exactOrder : ∀ i, ¬(planeCoordinateForm chart i)∣Q i

/-- All data are constructed from the branch and its unit endpoint H². -/
theorem planeUnitBranchModel (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) : Nonempty (PlaneBranchPencilModel D) := by
  obtain ⟨I,A,ident,bounded,coords,_,prime,separate,position⟩ := planeBranchFiveLines D full mixed unit
  obtain ⟨l,P,_,hp,g,N,L,pos,_,dn,dl,cop,live,ratio⟩ := planeBranchPrimitivePencil D full mixed unit I
  have linear (i) : (planeCoordinateForm A i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
  obtain ⟨v,Q,root⟩ := planeBranchCommonLineOrder D full I _ linear prime coords dn dl cop live ratio
  exact ⟨⟨I,A,ident,bounded,coords,prime,separate,position,l,P,hp,g,N,L,pos,dn,dl,cop,live,ratio,
    v,Q,fun i => (root i).1,fun i => (root i).2⟩⟩

/-- The residual coordinate after removing the line order capped at two. -/
def planeBranchResidual {D : Branch K} (m : PlaneBranchPencilModel D) (i : Fin 5) :=
  (planeCoordinateForm m.chart i)^(m.v-min m.v 2)*m.Q i

/-- The unit-left-degree model gives the mixed Hilbert coefficient from the primitive
triple degree and the right net degree. It also gives 4v ≤ g and λ ≥ 3. -/
theorem planeUnitBranchDegrees (D : Branch K) (full : fullProjections D 2) (m : PlaneBranchPencilModel D) :
    let a := planeCoordinateForm m.chart
    let q := planeBranchResidual m
    let k := min m.v 2
    let h := (q 0*∏ j ∈ univ.erase (0:Fin 5),a j^(2-k)).totalDegree
    (q (m.idx 0)*∏ j ∈ univ.erase (0:Fin 3),a (m.idx j)^(2-k)).totalDegree=m.l+2 ∧
      m.g+2=m.l+3*k ∧ h+5*k=m.g+8 ∧ h+2*k=m.l+6 ∧ 4*m.v≤ m.g ∧ 3≤ m.l := by
  intro a q k h
  have linear (i) : (a i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
  have root (i) : a i^k*q i=m.N-C (D.θ i)*m.L := by
    change a i^k*(a i^(m.v-k)*m.Q i)=_
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (min_le_left ..)]
    exact m.root i
  have exactOrder (hv : m.v<2) (i) : ¬a i∣q i := by
    simpa [q,planeBranchResidual,min_eq_left hv.le] using m.exactOrder i
  have member (i) : m.N-C (D.θ i)*m.L≠0 := by
    intro z
    have val := congrArg (aeval (R := ℂ) (D.a ∘ m.idx)) z
    simp only [map_sub,map_mul,aeval_C,map_zero,m.time,sub_eq_zero] at val
    exact full.2.2.2 (mul_right_cancel₀ m.denominator val ▸ isAlgebraic_algebraMap _)
  have triple := planeBranchResidualDegree D full m.idx m.sectionEq.1 m.N m.L a q m.numeratorDegree
    m.denominatorDegree m.primitive m.denominator m.time linear m.prime m.separate m.coordinates root exactOrder
  obtain ⟨deg,all,net⟩ := planePencilNetIdentity a q D.θ m.N m.L m.g m.l m.v m.idx m.numeratorDegree
    m.denominatorDegree linear (fun i => (m.prime i).ne_zero) member root triple
  have four := planePencilLineDegree m.N m.L a m.Q D.θ m.denominatorDegree m.positive m.primitive
    D.distinct linear m.prime m.separate m.position m.root
  refine ⟨triple,deg,all,net,four,?_⟩
  have pos := m.positive
  by_cases small : m.v≤2
  · rw [min_eq_left small] at deg; omega
  · rw [min_eq_right (by omega : 2≤ m.v)] at deg; omega

/-- In the exceptional quartic row, the branch model itself yields, including
the cross-multiplied relation at any point with nonzero coordinates. -/
theorem planeUnitBranchQuartic (D : Branch K) (full : fullProjections D 2) (m : PlaneBranchPencilModel D)
    (quartic : m.l=4) (high : 2≤ m.v) :
    m.g=8 ∧ m.v=2 ∧ ∃ c : Fin 5 → ℂ, c≠0 ∧ ∀ x : Fin 3 → ℂ,
      (∀ i,eval x (planeCoordinateForm m.chart i)≠0) →
      let d := ∑ i,c i/(eval x (planeCoordinateForm m.chart i))^2
      let n := ∑ i,D.θ i*c i/(eval x (planeCoordinateForm m.chart i))^2
      (eval x m.L≠0 → d≠0 ∧ eval x m.N/eval x m.L=n/d) ∧
      ∀ z : ℂ, eval x m.L=z*eval x m.N ↔ d-z*n=0 := by
  have triple := (planeUnitBranchDegrees D full m).1
  have projected : ((planeCoordinateForm m.chart (m.idx 0))^(m.v-2)*m.Q (m.idx 0)).totalDegree=6 := by
    simpa [min_eq_right high,planeBranchResidual,quartic] using triple
  have linear (i) : (planeCoordinateForm m.chart i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
  obtain ⟨degree,order,c,live,eqn⟩ := planeExceptionalQuarticPencil _ m.Q D.θ m.N m.L m.idx m.numeratorDegree
    m.denominatorDegree m.primitive high linear m.prime m.separate D.distinct m.position m.root projected
  exact ⟨degree,order,c,live (fun z => m.denominator (by rw [z,map_zero])),eqn⟩

end
end SquareFreeQuintic
