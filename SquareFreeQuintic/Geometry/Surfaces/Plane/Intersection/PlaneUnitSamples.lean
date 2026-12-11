/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneUnitBranch
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneNetMovingLength

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- On the plane model constructed from H² = 1. The moving length is
measured on the complement of the union of the two actual base loci. -/
theorem planeUnitBranchIntersectionData (D : Branch K) (full : fullProjections D 2) (m : PlaneBranchPencilModel D) :
    let a := planeCoordinateForm m.chart
    let k := min m.v 2
    let B (i) := planeBranchResidual m i*∏ j ∈ univ.erase i,a j^(2-k)
    ∃ c d : ℂ, ∃ u w : Fin 5 → ℂ, ∃ base moving : Finset (Fin 2 → ℂ),
      let φ := planeBezoutChart c d
      let U := φ (∑ i,u i • B i)
      let V := φ (∑ i,w i • B i)
      (∀ z : Fin 3 → ℂ, z≠0 → ((eval z m.N=0 ∧ eval z m.L=0) ∨
        (eval z (∑ i,u i • B i)=0 ∧ eval z (∑ i,w i • B i)=0)) → z 0+c*z 1+d*z 2≠0) ∧
      (∀ x, x∈base ↔ (eval x (φ m.N)=0 ∧ eval x (φ m.L)=0) ∨ ∀ i,eval x (φ (B i))=0) ∧
      (∀ x, x∈moving ↔ x∉base ∧ eval x U=0 ∧ eval x V=0) ∧ IsRelPrime U V ∧
      (∀ x ∈ base, let S := Localization.AtPrime (vanishingIdeal ℂ {x} : Ideal (MvPolynomial (Fin 2) ℂ))
        let I := Ideal.span (Set.range (fun t => algebraMap _ S (φ (B t))))
        Ideal.span {algebraMap _ S U,algebraMap _ S V}=I ∧
        ∀ s : ℕ, Module.length S (S ⧸ I^s)=(s+1).choose 2 • Module.length S (S ⧸ I)) ∧
      (∑ x ∈ moving,planeAffinePointLength x U V)+12*(k : ℕ)=((6*m.l+12 : ℕ) : ℕ∞) := by
  intro a k B
  have linear (i) : (a i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
  have nv : aeval (D.a ∘ m.idx) m.N ≠ 0 := m.time ▸ mul_ne_zero
    (fun z => full.2.2.2 (z ▸ isAlgebraic_zero)) m.denominator
  have root (i) : a i^k*planeBranchResidual m i=m.N-C (D.θ i)*m.L := by
    change a i^k*(a i^(m.v-k)*m.Q i)=_
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (min_le_left ..)]
    exact m.root i
  obtain ⟨c,d,u,w,base,moving,aff,bases,points,proper,generate,sum⟩ := planeNetMovingLength m.N m.L a
    (planeBranchResidual m) D.θ m.idx m.numeratorDegree m.denominatorDegree m.positive
    (fun z => nv (by rw [z,map_zero])) m.primitive D.distinct linear m.prime m.separate
    (fun hv i => by simpa [planeBranchResidual,min_eq_left hv.le] using m.exactOrder i)
    m.position root (planeUnitBranchDegrees D full m).1
  refine ⟨c,d,u,w,base,moving,aff,bases,points,proper,?_,sum⟩
  intro x hx S I
  refine ⟨generate x hx,fun s => ?_⟩
  exact planeLocalizedBasePowerLength _ _ _ proper I (generate x hx) s

/-- The moving part alone, in the same affine chart. -/
theorem planeUnitBranchMovingLength (D : Branch K) (full : fullProjections D 2) (m : PlaneBranchPencilModel D) :
    let a := planeCoordinateForm m.chart
    let k := min m.v 2
    let B (i) := planeBranchResidual m i*∏ j ∈ univ.erase i,a j^(2-k)
    ∃ c d : ℂ, ∃ u w : Fin 5 → ℂ, ∃ base moving : Finset (Fin 2 → ℂ),
      let φ := planeBezoutChart c d
      let U := φ (∑ i,u i • B i)
      let V := φ (∑ i,w i • B i)
      (∀ z : Fin 3 → ℂ, z≠0 → ((eval z m.N=0 ∧ eval z m.L=0) ∨
        (eval z (∑ i,u i • B i)=0 ∧ eval z (∑ i,w i • B i)=0)) → z 0+c*z 1+d*z 2≠0) ∧
      (∀ x, x∈base ↔ (eval x (φ m.N)=0 ∧ eval x (φ m.L)=0) ∨ ∀ i,eval x (φ (B i))=0) ∧
      (∀ x, x∈moving ↔ x∉base ∧ eval x U=0 ∧ eval x V=0) ∧ IsRelPrime U V ∧
      (∑ x ∈ moving,planeAffinePointLength x U V)+12*(k : ℕ)=((6*m.l+12 : ℕ) : ℕ∞) := by
  obtain ⟨c,d,u,w,base,moving,aff,bases,points,proper,_,sum⟩ := planeUnitBranchIntersectionData D full m
  exact ⟨c,d,u,w,base,moving,aff,bases,points,proper,sum⟩

/-- The bounded linear chart of the left image reconstructs both blocks of
an actual balanced sample by the incidence equations. -/
theorem planeChartSampleRatios (D : Branch K) (I : Fin 3 ↪ Fin 5) (A : Matrix (Fin 5) (Fin 3) ℂ)
    (expr : ∀ i, ∑ j,A i j • D.a (I j)=D.a i)
    {U V : Matrix (Fin 5) (Fin 5) ℂ} {M : ℝ} (bound : 1≤M)
    (p : PairedDirectionPoint U V D.θ M) :
    let a := U.mulVec (integralDirection p.left)
    let b := V.mulVec (integralDirection p.right)
    Sum.elim a b ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) →
      let t : Fin 3 → ℂ := ![a (I 1)/a (I 0),a (I 2)/a (I 0),(p.z : ℂ)]
      (∀ i,planeChartLinear A t i=a i/a (I 0)) ∧
      (∀ i,1/M^2≤‖planeChartLinear A t i‖ ∧ ‖planeChartLinear A t i‖≤M^2) ∧
      planeChartRatios A D.θ t = (directionRatios U (integralDirection p.left),
        directionRatios V (integralDirection p.right)) := by
  intro a b point t
  have pos := zero_lt_one.trans_le bound
  have ip : 0<1/M := by positivity
  have live (i) : a i≠0 := norm_pos_iff.mp (ip.trans_le (p.leftBalance.conjugate i).1)
  have b0 : b 0≠0 := norm_pos_iff.mp (ip.trans_le (p.rightBalance.conjugate 0).1)
  have den : 1-D.θ 0*(p.z : ℂ)≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le p.rootDenominator)
  have recover := planeBranchCoordinatePoint D A I expr a b point
  have row (i) : planeChartLinear A t i=a i/a (I 0) := by
    have h := congrFun recover i
    change ∑ j,A i j*a (I j)=a i at h
    rw [Fin.sum_univ_three] at h
    dsimp [t,planeChartLinear]
    field_simp [live]
    linear_combination h
  obtain ⟨s,inc⟩ := p.incidence
  refine ⟨row,?_,?_⟩
  · intro i
    rw [row,norm_div]
    constructor
    · rw [show 1/M^2=(1/M)/M by ring]
      exact div_le_div₀ (norm_nonneg _) (p.leftBalance.conjugate i).1
        (ip.trans_le (p.leftBalance.conjugate _).1) (p.leftBalance.conjugate _).2
    · calc
        _ ≤ M/(1/M) := div_le_div₀ pos.le (p.leftBalance.conjugate i).2 ip (p.leftBalance.conjugate _).1
        _ = M^2 := by simp [div_eq_mul_inv,sq]
  · apply Prod.ext <;> funext i
    · change planeChartLinear A t i/planeChartLinear A t 0 = a i/a 0
      rw [row,row]; field_simp [live]
    · change ((1-D.θ i*p.z)/(1-D.θ 0*p.z))*(planeChartLinear A t 0/planeChartLinear A t i)^2=b i/b 0
      rw [row,row,← directionIncidenceRatios (live 0) b0 den inc i]
      field_simp [live]

/-- Both complete coordinate blocks and the time-pencil equation specialize
in the very same bounded chart on every original balanced sample. -/
theorem planeUnitBranchSample (D : Branch K) (m : PlaneBranchPencilModel D)
    {U V : Matrix (Fin 5) (Fin 5) ℂ} {M : ℝ} (bound : 1≤M)
    (p : PairedDirectionPoint U V D.θ M) :
    let a := U.mulVec (integralDirection p.left)
    let b := V.mulVec (integralDirection p.right)
    Sum.elim a b ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) →
      let t : Fin 3 → ℂ := ![a (m.idx 1)/a (m.idx 0),a (m.idx 2)/a (m.idx 0),(p.z : ℂ)]
      (∀ i,planeChartLinear m.chart t i=a i/a (m.idx 0)) ∧
      (∀ i,1/M^2≤‖planeChartLinear m.chart t i‖ ∧ ‖planeChartLinear m.chart t i‖≤M^2) ∧
      planeChartRatios m.chart D.θ t = (directionRatios U (integralDirection p.left),
        directionRatios V (integralDirection p.right)) ∧
      eval ![1,t 0,t 1] m.L=t 2*eval ![1,t 0,t 1] m.N := by
  intro a b point t
  have expr (i) : ∑ j,m.chart i j • D.a (m.idx j)=D.a i := by
    simpa [planeCoordinateForm,Algebra.smul_def] using m.coordinates i
  have ratios := planeChartSampleRatios D m.idx m.chart expr bound p point
  refine ⟨ratios.1,ratios.2.1,ratios.2.2,?_⟩
  have ip : 0<1/M := one_div_pos.mpr (zero_lt_one.trans_le bound)
  have live (i) : a i≠0 := norm_pos_iff.mp (ip.trans_le (p.leftBalance.conjugate i).1)
  have eqn := planeBranchPencilSample D m.idx m.numeratorDegree m.denominatorDegree m.time bound p point
  have vector : (fun i => a (m.idx i)/a (m.idx 0))=![1,t 0,t 1] := by
    funext i
    fin_cases i <;> simp [t,live,Fin.reduceFinMk]
  rw [← vector]
  exact eqn

end
end SquareFreeQuintic
