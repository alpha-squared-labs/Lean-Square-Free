/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import Mathlib.Tactic

/-! The three actual centre lengths on each coordinate conic. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Finset
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "U" => Polynomial ℂ

/-- The normalized vector of the occupied centre between successive coordinates. -/
def quadricTangentCentreVector (i : Fin 5) : V :=
  fun j => (if j=i then 1 else 0)-(if j=i+1 then 1 else 0)

private theorem centreSum (i : Fin 5) : (∑ j,quadricTangentCentreVector i j)=0 := by
  simp [quadricTangentCentreVector,Finset.sum_sub_distrib]

private theorem centreRotate (i j : Fin 5) :
    quadricTangentCentreVector j ∘ Equiv.addRight (3-i)=quadricTangentCentreVector (j+(i-3)) := by
  funext k
  have shift (v : Fin 5) : k+(3-i)=v ↔ k=v+(i-3) := by
    constructor
    · intro eq
      have h := congrArg (fun z : Fin 5 => z+(i-3)) eq
      simpa only [show k+(3-i)+(i-3)=k by abel] using h
    · intro eq
      have h := congrArg (fun z : Fin 5 => z+(3-i)) eq
      simpa only [show v+(i-3)+(3-i)=v by abel] using h
  change (if k+(3-i)=j then (1:ℂ) else 0)-(if k+(3-i)=j+1 then 1 else 0)=_
  simp only [shift,quadricTangentCentreVector,show j+1+(i-3)=j+(i-3)+1 by abel]

private theorem conicCentreOfBase (i j : Fin 5) (t s : ℂ)
    (h : quadricTangentConicBase t ((1-t)*(1/2))=s • quadricTangentCentreVector j) :
    quadricTangentConicParameter false i (1/2:ℂ) t=s • quadricTangentCentreVector (j+(i-3)) := by
  change quadricTangentConicBase t ((1-t)*(1/2)) ∘ Equiv.addRight (3-i)=_
  rw [h]
  change s • (quadricTangentCentreVector j ∘ Equiv.addRight (3-i))=_
  rw [centreRotate]

private theorem conicCentreParameters (i : Fin 5) :
    quadricTangentConicParameter false i (1/2:ℂ) (-1)=quadricTangentCentreVector (i+1) ∧
    quadricTangentConicParameter false i (1/2:ℂ) 0=(-1/4:ℂ) • quadricTangentCentreVector (i+2) ∧
    quadricTangentConicParameter false i (1/2:ℂ) 1=quadricTangentCentreVector (i+3) := by
  have neg := conicCentreOfBase i 4 (-1) 1 (by
    funext j
    fin_cases j <;> norm_num [quadricTangentConicBase,quadricTangentCentreVector,Pi.smul_apply,smul_eq_mul])
  have middle := conicCentreOfBase i 0 0 (-1/4) (by
    funext j
    fin_cases j <;> norm_num [quadricTangentConicBase,quadricTangentCentreVector,Pi.smul_apply,smul_eq_mul])
  have pos := conicCentreOfBase i 1 1 1 (by
    funext j
    fin_cases j <;> norm_num [quadricTangentConicBase,quadricTangentCentreVector,Pi.smul_apply,smul_eq_mul])
  simpa only [show (4:Fin 5)+(i-3)=i+1 by fin_cases i <;> decide,
    show (0:Fin 5)+(i-3)=i+2 by fin_cases i <;> decide,
    show (1:Fin 5)+(i-3)=i+3 by fin_cases i <;> decide,one_smul] using And.intro neg (And.intro middle pos)

/-- The five centres in the common two-coordinate affine chart. -/
def quadricTangentCentrePoint (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (i : Fin 5) : Fin 2 → ℂ :=
  let z := E (quadricTangentLeftVector ρ c (quadricTangentCentreVector i))
  ![z 1/z 3,z 2/z 3]

private theorem centreSegrePivot (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (ηn : η≠0) (rn : r≠0)
    (coords : quadricTangentChartCoordinates ρ c E η r δ) (i : Fin 5) :
    E (quadricTangentLeftVector ρ c (quadricTangentCentreVector i)) 3≠0 := by
  let v := quadricTangentCentreVector i
  let w := quadricTangentLeftVector ρ c v
  have eq := (coords w).2.2
  change E w 3=η*r⁻¹*((quadricTangentNormalize ρ c w) 0+(quadricTangentNormalize ρ c w) 3/2+
    3*(quadricTangentNormalize ρ c w) 4/4+(quadricTangentNormalize ρ c w) 2/4) at eq
  rw [quadricTangentNormalizeLeftVector ρ c live v (centreSum i)] at eq
  change E w 3≠0
  rw [eq]
  apply mul_ne_zero (mul_ne_zero ηn (inv_ne_zero rn))
  dsimp only [v]
  fin_cases i <;> norm_num [quadricTangentCentreVector]

private theorem projectiveCentrePoint (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (i j : Fin 5) (t s : ℂ) (sn : s≠0)
    (pivot : E (quadricTangentLeftVector ρ c (quadricTangentCentreVector j)) 3≠0)
    (point : quadricTangentConicParameter false i (1/2:ℂ) t=s • quadricTangentCentreVector j) :
    let z := quadricTangentConicSegre ρ c E false i t
    z 3≠0 ∧ (![z 1/z 3,z 2/z 3] : Fin 2 → ℂ)=quadricTangentCentrePoint ρ c E j := by
  unfold quadricTangentConicSegre quadricTangentCentrePoint
  rw [point,map_smul,map_smul]
  refine ⟨mul_ne_zero sn pivot,?_⟩
  funext k
  fin_cases k <;> exact mul_div_mul_left _ _ sn

private theorem conicCentreRootBounds {θ : V} (distinct : Function.Injective θ)
    (P₁ : QuadricTangentHomogeneousPencil θ 6) (i : Fin 5) :
    let p := quadricTangentConicRestriction i P₁.denominator
    4≤p.rootMultiplicity (-1) ∧ 2≤p.rootMultiplicity 0 ∧ 4≤p.rootMultiplicity 1 ∧
      p.rootMultiplicity (-1)+p.rootMultiplicity 0+p.rootMultiplicity 1≤12 := by
  classical
  intro p
  obtain ⟨G,_,_,eq⟩ := quadricTangentDegreeSixConicRestriction distinct P₁ i
  have nonzero : p≠0 := P₁.restrictionLive i
  change p=(Polynomial.X:U)^2*(Polynomial.X-1)^4*(Polynomial.X+1)^4*G at eq
  have neg : 4≤p.rootMultiplicity (-1) := by
    rw [Polynomial.le_rootMultiplicity_iff nonzero,eq,map_neg,Polynomial.C_1,sub_neg_eq_add]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have mid : 2≤p.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff nonzero,eq,Polynomial.C_0,sub_zero]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have pos : 4≤p.rootMultiplicity 1 := by
    rw [Polynomial.le_rootMultiplicity_iff nonzero,eq,Polynomial.C_1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  refine ⟨neg,mid,pos,?_⟩
  let S : Finset ℂ := {-1,0,1}
  have count : (∑ x ∈ S,p.rootMultiplicity x)≤p.roots.card := by
    simp only [←Polynomial.count_roots]
    calc
      _ ≤ ∑ x ∈ (S ∪ p.roots.toFinset),p.roots.count x :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
      _ = _ := Multiset.sum_count_eq_card (fun x hx => mem_union_right _ (Multiset.mem_toFinset.mpr hx))
  have degree : p.roots.card≤12 := by
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact quadricTangentConicRestrictionDegree i P₁.denominatorHom
  simpa [S,Finset.sum_insert,show (-1:ℂ)≠0 by norm_num,show (-1:ℂ)≠1 by norm_num,add_assoc]
    using count.trans degree

/-- The three multiplicities on each actual coordinate conic are the
orders at `-1,0,1`. Their lower bounds are `4,2,4` and their sum is at
most twelve. The same homogeneous time pencil supplies all five rows. -/
theorem quadricTangentSmallPencilCentreLengths {K : Type} [Field K] [Algebra ℂ K] {D : Branch K} {c : V} {h : ℕ}
    (m : QuadricTangentSmallPencil D c h) (live : ∀ i,c i≠0) :
    ∃ P₁ : QuadricTangentHomogeneousPencil (D.θ ∘ m.numbering) 6,
      (∀ q : Fin 2 → ℂ,
        let x := quadricTangentNormalize m.numbering c (m.chart.symm (quadricAffineSegrePoint q))
        aeval x P₁.numerator=aeval q m.numerator ∧ aeval x P₁.denominator=aeval q m.denominator) ∧
      ∀ i,
        let p := quadricTangentConicRestriction i P₁.denominator
        let ℓ (j : Fin 5) := planeAffinePointLength (quadricTangentCentrePoint m.numbering c m.chart j)
          (quadricChartCoordinate 1 (quadricTangentCoordinateFrame m.numbering) c m.chart (m.numbering i)) m.denominator
        ℓ (i+1)=(p.rootMultiplicity (-1):ℕ∞) ∧ ℓ (i+2)=(p.rootMultiplicity 0:ℕ∞) ∧
          ℓ (i+3)=(p.rootMultiplicity 1:ℕ∞) ∧
          4≤ℓ (i+1) ∧ 2≤ℓ (i+2) ∧ 4≤ℓ (i+3) ∧ ℓ (i+1)+ℓ (i+2)+ℓ (i+3)≤12 := by
  obtain ⟨P₁,agreement,lengths⟩ := quadricTangentSmallPencilConicLengths m live
  obtain ⟨η,r,δ,ηn,rn,_,coords⟩ := m.normalizedChart
  refine ⟨P₁,agreement,fun i => ?_⟩
  intro p ℓ
  have comparison (j : Fin 5) (t s : ℂ) (sn : s≠0)
      (eq : quadricTangentConicParameter false i (1/2:ℂ) t=s • quadricTangentCentreVector j) :
      ℓ j=(p.rootMultiplicity t:ℕ∞) := by
    obtain ⟨nz,same⟩ := projectiveCentrePoint m.numbering c m.chart i j t s sn
      (centreSegrePivot m.numbering c live m.chart η r δ ηn rn coords j) eq
    have atPoint := lengths false i t nz
    rw [same] at atPoint
    exact atPoint
  have ⟨left,mid,right⟩ := conicCentreParameters i
  have low := comparison (i+1) (-1) 1 one_ne_zero (by simpa only [one_smul] using left)
  have middle := comparison (i+2) 0 (-1/4) (by norm_num) mid
  have up := comparison (i+3) 1 1 one_ne_zero (by simpa only [one_smul] using right)
  have ⟨a,b,c₀,total⟩ := conicCentreRootBounds (D.distinct.comp m.numbering.injective) P₁ i
  refine ⟨low,middle,up,?_,?_,?_,?_⟩
  · rw [low]; exact_mod_cast a
  · rw [middle]; exact_mod_cast b
  · rw [up]; exact_mod_cast c₀
  · rw [low,middle,up]; exact_mod_cast total

end
end SquareFreeQuintic
