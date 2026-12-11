/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Quartic.PlaneQuarticPencil
public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticTaylor
public import SquareFreeQuintic.Determinant.Plane.PlaneAnalyticCoordinates
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! The five coefficient points in the relative coordinates
of a balanced box centered on the selected plane chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset
noncomputable section

/-- The homogeneous linear form given by one row of the plane chart. -/
def planeCoordinateForm (A : Matrix (Fin 5) (Fin 3) ℂ) (i : Fin 5) : MvPolynomial (Fin 3) ℂ :=
  ∑ j,C (A i j)*X j

private theorem formVal (A : Matrix (Fin 5) (Fin 3) ℂ) (i : Fin 5) (x y : ℂ) :
    eval ![1,x,y] (planeCoordinateForm A i)=A i 0+A i 1*x+A i 2*y := by
  simp [planeCoordinateForm,Fin.sum_univ_three]

/-- In relative offsets around the box center the selected triple has
coefficient points (0,0), (1,0), (0,1). All five are distinct, even
when the two mobile ones approach the others in a sequence of charts. -/
theorem planeQuarticCenteredDirections (A : Matrix (Fin 5) (Fin 3) ℂ) (idx : Fin 3 ↪ Fin 5)
    (identity : A.submatrix idx id=1) (chart : ∀ i j, ‖A i j‖≤1)
    (separate : Pairwise fun i j => ¬ planeCoordinateForm A i∣planeCoordinateForm A j)
    (s : Fin 2 → ℂ) (δ B : ℝ) (positive : 0<δ) (upper : ∀ j,‖s j‖≤B)
    (lower : ∀ i, δ≤‖planeChartLinear A ![s 0,s 1,0] i‖) :
    ∃ (e : Equiv.Perm (Fin 5)) (u v : Fin 2 → ℂ),
      let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
      (∀ j : Fin 3, e (Fin.castLE (by decide) j)=idx j) ∧
      (∀ j, ‖u j‖≤B/δ) ∧ (∀ j, ‖v j‖≤B/δ) ∧ Function.Injective p ∧
      ∀ i (y : Fin 2 → ℂ),
        planeChartLinear A ![s 0,s 1,0] (e i)*(1+∑ j,p i j*y j)=
          eval ![1,s 0*(1+y 0),s 1*(1+y 1)] (planeCoordinateForm A (e i)) := by
  let h (i) := planeChartLinear A ![s 0,s 1,0] i
  let q (i : Fin 5) (j : Fin 2) := A i j.succ*s j/h i
  have live (i) : h i≠0 := norm_pos_iff.mp (positive.trans_le (lower i))
  have row (i j : Fin 3) : A (idx i) j=if i=j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrFun (congrFun identity i) j
  have hs (j : Fin 2) : h (idx j.succ)=s j := by
    fin_cases j <;> simp [h,planeChartLinear,row]
  have sn (j) : s j≠0 := hs j ▸ live (idx j.succ)
  have bound (i j) : ‖q i j‖≤B/δ := by
    rw [show q i j=A i j.succ*s j/h i from rfl,norm_div,norm_mul]
    apply div_le_div₀ (le_trans (norm_nonneg _) (upper j)) _ positive (lower i)
    exact (mul_le_of_le_one_left (norm_nonneg _) (chart i j.succ)).trans (upper j)
  have inj : Function.Injective q := by
    intro i l equal
    by_contra ne
    have slope (j : Fin 2) : A l j.succ=(h l/h i)*A i j.succ := by
      have same := congrFun equal j
      change A i j.succ*s j/h i=A l j.succ*s j/h l at same
      field_simp [live,sn] at same ⊢
      linear_combination -same
    have shift : A l 0=(h l/h i)*A i 0 := by
      have hl : h l=A l 0+A l 1*s 0+A l 2*s 1 := rfl
      have hi : h i=A i 0+A i 1*s 0+A i 2*s 1 := rfl
      have eqn : h l=(h l/h i)*h i := by field_simp [live]
      have s1 : A l 1=(h l/h i)*A i 1 := slope 0
      have s2 : A l 2=(h l/h i)*A i 2 := slope 1
      conv_lhs at eqn => rw [hl,s1,s2]
      conv_rhs at eqn => rhs; rw [hi]
      linear_combination eqn
    apply separate ne
    refine ⟨C (h l/h i),?_⟩
    rw [planeCoordinateForm,planeCoordinateForm,sum_mul]
    apply sum_congr rfl
    intro j _
    have entry : A l j=(h l/h i)*A i j := by
      refine Fin.cases shift (fun k => slope k) j
    rw [entry,map_mul]; ring
  let first := Fin.castLEEmb (n := 3) (m := 5) (by decide)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair first idx first.injective idx.injective
  let u := q (e 3)
  let v := q (e 4)
  let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
  have ep (j : Fin 3) : e (Fin.castLE (by decide) j)=idx j := he j
  have e0 : e 0=idx 0 := ep 0
  have e1 : e 1=idx 1 := ep 1
  have e2 : e 2=idx 2 := ep 2
  have eqp : p=q ∘ e := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [p,u,v,e0,e1,e2,q,h,planeChartLinear,row,sn]
  refine ⟨e,u,v,ep,bound _,bound _,(show Function.Injective p by rw [eqp]; exact inj.comp e.injective),?_⟩
  intro i y
  change h (e i)*(1+∑ j,p i j*y j)=_
  rw [eqp,formVal,Fin.sum_univ_two]
  change h (e i)*(1+((A (e i) 1*s 0/h (e i))*y 0+(A (e i) 2*s 1/h (e i))*y 1)) = _
  field_simp [live]
  simp [h,planeChartLinear]
  ring

/-- In a centered chart the equation L = (scale*time) N is precisely a
moment-normalized two-slice inverse-square relation. The coefficient
points and their bounds are those in the moving-limit contact theorem. -/
theorem planeQuarticBoxRelation (A : Matrix (Fin 5) (Fin 3) ℂ) (idx : Fin 3 ↪ Fin 5)
    (identity : A.submatrix idx id=1) (chart : ∀ i j, ‖A i j‖≤1)
    (N L : MvPolynomial (Fin 3) ℂ) (θ : Fin 5 → ℂ) (nDeg : N.IsHomogeneous 8)
    (lDeg : L.IsHomogeneous 8) (nonzero : L≠0) (distinct : Function.Injective θ)
    (prime : ∀ i, Prime (planeCoordinateForm A i))
    (separate : Pairwise fun i j => ¬planeCoordinateForm A i ∣ planeCoordinateForm A j)
    (position : ∀ x : Fin 3 → ℂ, x≠0 → ∃ i j : Fin 5, i<j ∧
      ∀ t,t≠i → t≠j → eval x (planeCoordinateForm A t)≠0)
    (root : ∀ i,planeCoordinateForm A i^2∣N-C (θ i)*L)
    (s : Fin 2 → ℂ) (δ B : ℝ) (positive : 0<δ) (upper : ∀ j,‖s j‖≤B)
    (lower : ∀ i, δ≤‖planeChartLinear A ![s 0,s 1,0] i‖) (scale : ℂ) :
    ∃ (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ),
      let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
      let M := planeQuarticMomentScale p κ
      (∀ j, ‖u j‖≤B/δ) ∧ (∀ j, ‖v j‖≤B/δ) ∧ Function.Injective p ∧
      (∃ b, κ b≠0) ∧ 0<M ∧ ∀ (y : Fin 2 → ℂ) (time : ℂ),
        let lin (i : Fin 5) := 1+∑ j,p i j*y j
        let x : Fin 3 → ℂ := ![1,s 0*(1+y 0),s 1*(1+y 1)]
        (∀ i,lin i≠0) →
          (eval x L=(scale*time)*eval x N ↔
            (∑ i,(κ false i/(M : ℂ))/lin i^2)+time*(∑ i,(κ true i/(M : ℂ))/lin i^2)=0) := by
  have linear (i) : (planeCoordinateForm A i).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
  obtain ⟨c,clive,formula⟩ := planeQuarticInverseSquarePencil (planeCoordinateForm A) θ N L
    nDeg lDeg linear prime separate distinct position root
  obtain ⟨e,u,v,_,ub,vb,pinj,forms⟩ := planeQuarticCenteredDirections A idx identity chart separate
    s δ B positive upper lower
  let h (i) := planeChartLinear A ![s 0,s 1,0] (e i)
  have hn (i) : h i≠0 := norm_pos_iff.mp (positive.trans_le (lower _))
  let p : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
  let κ : Bool → Fin 5 → ℂ := fun b i => if b then -scale*θ (e i)*c (e i)/(h i)^2 else c (e i)/(h i)^2
  have live : ∃ b, κ b≠0 := by
    refine ⟨false,fun zero => clive nonzero ?_⟩
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simpa [κ,hn] using congrFun zero i
  let M := planeQuarticMomentScale p κ
  have pos := (planeQuarticMomentNormalization p pinj κ live).1
  have mNe : (M : ℂ)≠0 := by exact_mod_cast (show M≠0 from pos.ne')
  refine ⟨u,v,κ,ub,vb,pinj,live,pos,?_⟩
  intro y time lin x nz
  have fact (i) : eval x (planeCoordinateForm A (e i))=h i*lin i := (forms i y).symm
  have allNZ (i) : eval x (planeCoordinateForm A i)≠0 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [fact]; exact mul_ne_zero (hn _) (nz _)
  rw [(formula x allNZ).2 (scale*time)]
  let D := ∑ i,c i/(eval x (planeCoordinateForm A i))^2
  let T := ∑ i,θ i*c i/(eval x (planeCoordinateForm A i))^2
  have den : (∑ i,(κ false i/(M : ℂ))/lin i^2)=D/(M : ℂ) := by
    rw [show D=∑ i,c (e i)/(eval x (planeCoordinateForm A (e i)))^2 from
      (Equiv.sum_comp e (fun i => c i/(eval x (planeCoordinateForm A i))^2)).symm,sum_div]
    apply sum_congr rfl
    intro i _
    simp only [κ,Bool.false_eq_true,ite_false,fact]
    field_simp [hn,nz,mNe]
  have num : (∑ i,(κ true i/(M : ℂ))/lin i^2)=-scale*T/(M : ℂ) := by
    rw [show T=∑ i,θ (e i)*c (e i)/(eval x (planeCoordinateForm A (e i)))^2 from
      (Equiv.sum_comp e (fun i => θ i*c i/(eval x (planeCoordinateForm A i))^2)).symm,mul_sum,sum_div]
    apply sum_congr rfl
    intro i _
    simp only [κ,ite_true,fact]
    field_simp [hn,nz,mNe]
  change D-(scale*time)*T=0 ↔ _+time*_=0
  rw [den,num,show D/(M:ℂ)+time*(-scale*T/(M:ℂ))=(D-(scale*time)*T)/(M:ℂ) by ring]
  simp [mNe]


end
end SquareFreeQuintic
