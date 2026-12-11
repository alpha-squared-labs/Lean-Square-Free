/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneUnitBranch
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneProperSections
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal

/-! The full plane cofactor net computes the original branch Hilbert function
in every bidegree. The two projective scalings are restored at the generic point. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Submodule
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- All five homogeneous coordinates of the plane cofactor map, after
removing the complete fixed divisor. -/
def planeBranchNet {D : Branch K} (m : PlaneBranchPencilModel D) (i : Fin 5) :
    MvPolynomial (Fin 3) ℂ :=
  planeBranchResidual m i*∏ j ∈ univ.erase i,(planeCoordinateForm m.chart j)^(2-min m.v 2)

/-- Both projective coordinate blocks of the branch at its generic point.
The right block has a single nonzero scale common to all five forms. -/
theorem planeUnitBranchPresentation (D : Branch K) (full : fullProjections D 2) (m : PlaneBranchPencilModel D) :
    let h := (planeBranchNet m 0).totalDegree
    (∀ i,(planeCoordinateForm m.chart i).IsHomogeneous 1) ∧
    (∀ i,(planeBranchNet m i).IsHomogeneous h) ∧
    ∃ t : K, t≠0 ∧ ∀ i,aeval (D.a ∘ m.idx) (planeBranchNet m i)=t*D.b i := by
  classical
  intro h
  let B := planeBranchNet m
  let a := planeCoordinateForm m.chart
  let k := min m.v 2
  let x := D.a ∘ m.idx
  have linear (i) : (a i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
  have root (i) : a i^k*planeBranchResidual m i=m.N-C (D.θ i)*m.L := by
    change a i^k*(a i^(m.v-k)*m.Q i)=_
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (min_le_left ..)]
    exact m.root i
  obtain ⟨degree,t,tn,rep⟩ := planeResidualPresentation D full m.idx (Function.Embedding.refl _) m.N m.L a
    (planeBranchResidual m) m.numeratorDegree m.denominatorDegree m.denominator m.time linear m.prime
    m.coordinates root
  change ∀ i,aeval x (B i)=t*D.b i at rep
  have nz (i) : B i≠0 := fun z => mul_ne_zero tn (D.unitCoords i).2 (by rw [←rep,z,map_zero])
  have fixed (i) : (B i).IsHomogeneous h := by
    have eqn := (degree 0).totalDegree (nz 0)
    change h=_ at eqn
    exact eqn.symm ▸ degree i
  exact ⟨linear,fixed,t,tn,rep⟩

/-- The same net whose base loci occur computes all the original bigraded
pieces. It contains two coprime nonzero members of its full degree. -/
theorem planeUnitBranchHilbert (D : Branch K) (full : fullProjections D 2) (m : PlaneBranchPencilModel D) :
    let B := planeBranchNet m
    let h := (B 0).totalDegree
    let V := span ℂ (Set.range B)
    V ≤ homogeneousSubmodule (Fin 3) ℂ h ∧
      (∃ f ∈ V, ∃ g ∈ V, f≠0 ∧ g≠0 ∧ IsRelPrime f g) ∧
      ∀ n s, biHilbert D.a D.b n s = Module.finrank ℂ
        (homogeneousSubmodule (Fin 3) ℂ n * V^s : Submodule ℂ _) := by
  classical
  intro B h V
  let a := planeCoordinateForm m.chart
  let k := min m.v 2
  let x := D.a ∘ m.idx
  obtain ⟨linear,fixed,t,tn,rep⟩ := planeUnitBranchPresentation D full m
  have nz (i) : B i≠0 := fun z => mul_ne_zero tn (D.unitCoords i).2 (by rw [←rep]; change aeval x (B i)=0; rw [z,map_zero])
  have root (i) : a i^k*planeBranchResidual m i=m.N-C (D.θ i)*m.L := by
    change a i^k*(a i^(m.v-k)*m.Q i)=_
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (min_le_left ..)]
    exact m.root i
  have sub : V ≤ homogeneousSubmodule (Fin 3) ℂ h := span_le.mpr (Set.range_subset_iff.mpr fixed)
  have delta : IsUnit (C (D.θ 0)-C (D.θ 1) : MvPolynomial (Fin 3) ℂ) := by
    rw [←map_sub]
    exact (sub_ne_zero.mpr (D.distinct.ne (by decide : (0:Fin 5)≠1))).isUnit.map _
  have primitive := planeResidualCoordinatesPrimitive a (C ∘ D.θ) (planeBranchResidual m) m.N m.L k
    (2-k) 0 1 delta m.primitive m.prime m.separate
    (fun small i => by
      have hv : m.v<2 := by dsimp [k] at small; omega
      simpa only [planeBranchResidual,min_eq_left hv.le,Nat.sub_self,pow_zero,one_mul] using m.exactOrder i) root
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin 3) ℂ) := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨u,w,live,proper,_⟩ := planeProperPencilRows (k := ℂ) (P := Empty) B ⟨0,nz 0⟩ primitive
    (fun p => p.elim) (fun p => p.elim) (fun p => p.elim) (fun p => p.elim)
    (fun p => p.elim) (fun p => p.elim) (fun p => p.elim)
  have mem (u : Fin 5 → ℂ) : ∑ i,u i • B i ∈ V :=
    V.sum_mem (fun i _ => V.smul_mem _ (subset_span (Set.mem_range_self i)))
  have hp : 0<h := by
    obtain ⟨_,_,_,d,_,lo⟩ := planeUnitBranchDegrees D full m
    change h+2*k=m.l+6 at d
    have cap : k≤2 := min_le_right ..
    omega
  have live' : ∑ i,w i • B i≠0 := by
    intro z
    have unit := proper dvd_rfl (z ▸ dvd_zero _)
    have hh := (sub (mem u) : (∑ i,u i • B i).IsHomogeneous h).totalDegree live
    have zero := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp unit).2
    omega
  refine ⟨sub,⟨_,mem u,_,mem w,live,live',proper⟩,fun n s => ?_⟩
  let c := IsScalarTower.toAlgHom ℂ K (Polynomial K)
  let cone := aeval (R := ℂ) (fun i => Polynomial.C (x i)*Polynomial.X)
  have left (i) : cone (a i)=Polynomial.X*c (D.a i) := by
    rw [show cone (a i)=_ from (linear i).aeval_C_mul_X x,m.coordinates i,pow_one,mul_comm]
    rfl
  have right (i) : cone (B i)=(Polynomial.C t*Polynomial.X^h)*c (D.b i) := by
    rw [show cone (B i)=_ from (fixed i).aeval_C_mul_X x,rep, map_mul]
    change _=(_*_)*Polynomial.C (D.b i)
    ring
  have eqn := biHilbertScaledImage cone (planeBranchConeIndependent D full m.idx)
    a B (c ∘ D.a) (c ∘ D.b) Polynomial.X (Polynomial.C t*Polynomial.X^h)
    Polynomial.X_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr tn) (pow_ne_zero _ Polynomial.X_ne_zero)) left right n s
  have cval := biHilbertScaledImage c c.injective D.a D.b (c ∘ D.a) (c ∘ D.b) 1 1
    one_ne_zero one_ne_zero (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm) n s
  have spanLine : span ℂ (Set.range a) = homogeneousSubmodule (Fin 3) ℂ 1 := by
    refine le_antisymm (span_le.mpr (Set.range_subset_iff.mpr linear)) ?_
    rw [homogeneousSubmodule_one_eq_span_X]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have row (i j : Fin 3) : m.chart (m.idx i) j=if i=j then 1 else 0 := by
      simpa [Matrix.one_apply] using congrFun (congrFun m.identity i) j
    have sel : a (m.idx j)=X j := by simp [a,planeCoordinateForm,row,ite_mul,apply_ite]
    exact sel ▸ subset_span (Set.mem_range_self _)
  rw [cval,←eqn,biHilbert,biMonomialSpanPowers,spanLine,homogeneousSubmodule_one_pow]

end
end SquareFreeQuintic
