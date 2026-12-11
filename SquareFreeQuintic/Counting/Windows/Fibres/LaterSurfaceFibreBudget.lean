/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySplitWeights
public import SquareFreeQuintic.Counting.Windows.Fivefolds.LaterAmbientWindowParent
import Mathlib.Tactic

/-! The two surface-base comparisons. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
open scoped Fin.NatCast
noncomputable section

/-- The dimension-three part of each later budget before the layer allowance. -/
def laterThreefoldCutoff : LaterWindowRow → ℝ
  | .centralLeft => 0.063975
  | .centralRight => 0.06866
  | .rightEndpoint => 0.092

theorem laterThreefoldCutoff_le (row : LaterWindowRow) (η j : ℝ) (hj : 0 ≤ j) :
    laterThreefoldCutoff row ≤ laterWindowExponents row η j 2 := by
  cases row
  · change (0.063975:ℝ) ≤ 0.063975+j/2
    linarith only [hj]
  · change (0.06866:ℝ) ≤ 0.06866+j/2
    linarith only [hj]
  · change (0.092:ℝ) ≤ 0.092+j/2
    linarith only [hj]

/-- Retain the integer parts when evaluating at (t=3/2). -/
theorem directionSurfaceThreeHalvesVolume {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=3) (mixed : MixedDegrees D 3 d)
    (surface : projectedDegree D.a 2 e) :
    85.5*(e:ℝ)-67.5*((e/2:ℕ):ℝ)-67.5*((e/3:ℕ):ℝ) ≤ mixedVolume 3 d 1 (3/2) := by
  obtain ⟨ρ,μ,m,v,l,_,vertex,_,lines⟩ :=
    fibreBoundaryBranchIncidenceWeights D D.a 2 (Or.inl ⟨rfl,rfl⟩) e surface
  have side : (D.a=D.a ∧ (2:ℕ)=2 ∧ (1:ℕ)=1) ∨ (D.a=D.b ∧ (2:ℕ)=1 ∧ (1:ℕ)=2) :=
    Or.inl ⟨rfl,rfl,rfl⟩
  have diff : ∀ (i : Fin 5) (j : Fin 2),i≠i+((j.val+1:ℕ):Fin 5) := by decide
  have rays := fibreBoundaryRayOfSupportWeights D d mixed dim true e μ ρ m surface
    (fun p => fibreBoundaryVertexSignedWeight D D.a 2 1 e side surface p _ (v p).2)
    (fun i j => fibreBoundaryLineSignedWeight D D.a 2 1 e side surface _ _ (ρ.injective.ne (diff i j)) _ (l i j).2)
  have eq := (fibreBoundaryTwoRayVolume D e d dim mixed μ _ (3/2)).1 surface
    (rays 1 (by decide)) (rays 2 (by decide))
  have vertex' : (μ:ℝ) ≤ ((e/2:ℕ):ℝ) := by exact_mod_cast vertex
  have lines' : ((∑ j : Fin 2,∑ i : Fin 5,m i j : ℕ):ℝ) ≤ 5*((e/3:ℕ):ℝ) := by
    exact_mod_cast lines
  have formula : 85.5*(e:ℝ)-67.5*(μ:ℝ)-13.5*((∑ j : Fin 2,∑ i : Fin 5,m i j : ℕ):ℝ) =
      mixedVolume 3 d 1 (3/2) := by rw [←eq]; ring
  linarith only [formula,vertex',lines']

/-- Use slope 3/2 for the later surface bases and
slope 1 for the right-window cofactor base. -/
def laterSurfaceFibreRay : LaterWindowRow → Bool → ℕ × ℕ
  | .rightEndpoint, true => (1,1)
  | _, _ => (2,3)

/-- The padded height at the left endpoint of the appropriate range. -/
def laterSurfaceFibreHeight : LaterWindowRow → Bool → ℝ
  | .centralLeft, _ => (1.4851+(3/2)*2.0302)/5
  | .centralRight, _ => (1.5001+(3/2)*2.0002)/5
  | .rightEndpoint, false => ((5/3+0.001)+(3/2)*(5/3+0.002))/5
  | .rightEndpoint, true => ((5/3+0.001)+(5/3+0.002))/5

theorem laterSurfaceFibreRay_pos (row : LaterWindowRow) (right : Bool) :
    0 < (laterSurfaceFibreRay row right).1 ∧ 0 < (laterSurfaceFibreRay row right).2 := by
  cases row <;> cases right <;> decide

/-- The two original height bounds hold throughout
the closed interval for the chosen ray. -/
theorem laterSurfaceFibreHeight_le (row : LaterWindowRow) (right : Bool) (η : ℝ)
    (mem : η ∈ laterWindowInterval row) :
    let p := laterSurfaceFibreRay row right
    (η+((p.2:ℝ)/p.1)*(5-2*η))/5 ≤ laterSurfaceFibreHeight row right := by
  cases row <;> cases right <;> simp only [laterSurfaceFibreRay,laterSurfaceFibreHeight] <;>
    simp only [laterWindowInterval,Set.mem_Icc] at mem <;> norm_num <;> linarith only [mem.1]

private theorem surfaceFibreThresholdOfCubes (V h w ρ : ℝ) (mo : ℕ)
    (mp : 0 < mo) (v q : ℝ) (vp : 0 < v) (q0 : 0 ≤ q) (ρ0 : 0 ≤ ρ)
    (volume : v^3 ≤ V) (ratio : q^3*(mo:ℝ) ≤ w^2*V) (margin : (4/3)*h < ρ*v+q) :
    (1+1/(3:ℝ))*h/V^(1/3:ℝ)-(w^2/(mo:ℝ))^(1/3:ℝ) < ρ := by
  have Vp : 0 < V := (pow_pos vp _).trans_le volume
  have moPos : 0 < (mo:ℝ) := Nat.cast_pos.mpr mp
  have cube {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x^3 ≤ y) : x ≤ y^(1/3:ℝ) := by
    rwa [one_div,Real.le_rpow_inv_iff_of_pos x0 y0 (by norm_num : (0:ℝ) < 3),
      show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  have vBound := cube vp.le Vp.le volume
  have qBound : q ≤ (w^2/(mo:ℝ)*V)^(1/3:ℝ) := by
    apply cube q0 (by positivity)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ moPos).mpr ratio
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (Real.rpow_pos_of_pos Vp _)]
  calc
    _ = (4/3)*h := by ring
    _ < ρ*v+q := margin
    _ ≤ ρ*V^(1/3:ℝ)+(w^2/(mo:ℝ)*V)^(1/3:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left vBound ρ0) qBound
    _ = _ := by rw [Real.mul_rpow (by positivity) Vp.le,add_mul]

private theorem surfaceFibreThresholdOfReference (V h w ρ : ℝ) (e mo : ℕ)
    (mp : 0 < mo) (me : mo ≤ e) (v₀ e₀ v q : ℝ)
    (ep : 0 < e₀) (vp : 0 < v) (q0 : 0 ≤ q) (ρ0 : 0 ≤ ρ)
    (volume : v₀ ≤ V) (cross : (e:ℝ)*v₀ ≤ e₀*V)
    (cube : v^3 ≤ v₀) (ratio : q^3*e₀ ≤ w^2*v₀) (margin : (4/3)*h < ρ*v+q) :
    (1+1/(3:ℝ))*h/V^(1/3:ℝ)-(w^2/(mo:ℝ))^(1/3:ℝ) < ρ := by
  apply surfaceFibreThresholdOfCubes V h w ρ mo mp v q vp q0 ρ0 (cube.trans volume) _ margin
  apply le_of_mul_le_mul_right _ ep
  calc
    q^3*(mo:ℝ)*e₀ ≤ q^3*(e:ℝ)*e₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr me) (by positivity)) ep.le
    _ = (e:ℝ)*(q^3*e₀) := by ring
    _ ≤ (e:ℝ)*(w^2*v₀) := mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg _)
    _ = w^2*((e:ℝ)*v₀) := by ring
    _ ≤ w^2*(e₀*V) := mul_le_mul_of_nonneg_left cross (sq_nonneg _)
    _ = w^2*V*e₀ := by ring

private def centralSurfaceVolume : Fin 7 → ℝ := ![85.5,103.5,121.5,139.5,225,175.5,54]

private def centralSurfaceDegree : Fin 7 → ℝ := ![1,2,3,4,5,6,1]

private def centralSurfaceRoots (i : Fin 7) : ℝ × ℝ :=
  ![(4.40,1.24),(4.69,1.05),(4.95,0.96),(5.18,0.92),(6.08,1.00),(5.59,0.869),(3.77,1.06)] i

private theorem centralSurfaceReference {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (right : Bool) (e : ℕ) (he : 0 < e) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=3)
    (mixed : MixedDegrees D 3 d) (surface : projectedDegree (if right then D.b else D.a) 2 e) :
    ∃ i : Fin 7, centralSurfaceVolume i ≤ mixedVolume 3 d 1 (3/2) ∧
      (e:ℝ)*centralSurfaceVolume i ≤ centralSurfaceDegree i*mixedVolume 3 d 1 (3/2) := by
  have coarse := fibreBoundarySurfaceVolumeBounds D e d dim mixed (3/2) (by norm_num)
  have ep : (1:ℝ) ≤ e := by exact_mod_cast he
  cases right
  · have precise := directionSurfaceThreeHalvesVolume D e d dim mixed surface
    have large := coarse.1 surface
    norm_num at large
    by_cases high : 6 ≤ e
    · have e6 : (6:ℝ) ≤ e := by exact_mod_cast high
      refine ⟨5,?_,?_⟩ <;> norm_num [centralSurfaceVolume,centralSurfaceDegree] <;> linarith only [large,e6]
    interval_cases e
    · refine ⟨0,?_,?_⟩ <;> norm_num [centralSurfaceVolume,centralSurfaceDegree] at precise ⊢ <;>
        linarith only [precise]
    · refine ⟨1,?_,?_⟩ <;> norm_num [centralSurfaceVolume,centralSurfaceDegree] at precise ⊢ <;>
        linarith only [precise]
    · refine ⟨2,?_,?_⟩ <;> norm_num [centralSurfaceVolume,centralSurfaceDegree] at precise ⊢ <;>
        linarith only [precise]
    · refine ⟨3,?_,?_⟩ <;> norm_num [centralSurfaceVolume,centralSurfaceDegree] at precise ⊢ <;>
        linarith only [precise]
    · refine ⟨4,?_,?_⟩ <;> norm_num [centralSurfaceVolume,centralSurfaceDegree] at precise ⊢ <;>
        linarith only [precise]
  · have bound := coarse.2 surface
    norm_num at bound
    refine ⟨6,?_,?_⟩ <;> norm_num [centralSurfaceVolume,centralSurfaceDegree] <;> linarith only [bound,ep]

private theorem centralSurfacePowers (row : LaterWindowRow) (hr : row ≠ .rightEndpoint) (right : Bool) (i : Fin 7) :
    let (v,q) := centralSurfaceRoots i
    0 < centralSurfaceDegree i ∧ 0 < v ∧ 0 ≤ q ∧
      v^3 ≤ centralSurfaceVolume i ∧ q^3*centralSurfaceDegree i ≤ laterWindowGridWidth row^2*centralSurfaceVolume i ∧
      (4/3)*laterSurfaceFibreHeight row right < laterThreefoldCutoff row * v+q := by
  cases row
  · fin_cases i <;> norm_num [centralSurfaceRoots,centralSurfaceDegree,centralSurfaceVolume,
      laterWindowGridWidth,laterSurfaceFibreHeight,laterThreefoldCutoff]
  · fin_cases i <;> norm_num [centralSurfaceRoots,centralSurfaceDegree,centralSurfaceVolume,
      laterWindowGridWidth,laterSurfaceFibreHeight,laterThreefoldCutoff]
  · exact (hr rfl).elim

/-- Apply the strict comparison with the multiplicity of the common
scheme centre, which can take any value up to the base degree. -/
theorem laterSurfaceFibreRayBudget {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (row : LaterWindowRow) (right : Bool) (e : ℕ) (he : 0 < e) (d : ℕ → ℕ)
    (dim : Algebra.trdeg ℂ K=3) (mixed : MixedDegrees D 3 d)
    (surface : projectedDegree (if right then D.b else D.a) 2 e) (mo : ℕ) (me : mo ≤ e) :
    let p := laterSurfaceFibreRay row right
    let V := mixedVolume 3 d 1 ((p.2:ℝ)/p.1)
    mo=0 ∨ (1+1/(3:ℝ))*laterSurfaceFibreHeight row right/V^(1/3:ℝ)-
      ((laterWindowGridWidth row)^2/(mo:ℝ))^(1/3:ℝ) < laterThreefoldCutoff row := by
  by_cases zero : mo=0
  · exact Or.inl zero
  right
  have mp := Nat.pos_of_ne_zero zero
  have ρ0 : 0 ≤ laterThreefoldCutoff row := by cases row <;> norm_num [laterThreefoldCutoff]
  by_cases endpoint : row=.rightEndpoint
  · subst row
    have ep : (1:ℝ) ≤ e := by exact_mod_cast he
    cases right
    · change (1+1/(3:ℝ))*laterSurfaceFibreHeight .rightEndpoint false/(mixedVolume 3 d 1 (3/2))^(1/3:ℝ)-
        ((0.125:ℝ)^2/(mo:ℝ))^(1/3:ℝ) < 0.092
      by_cases small : e=1
      · subst e
        have bound := directionSurfaceThreeHalvesVolume D 1 d dim mixed surface
        norm_num at bound
        apply surfaceFibreThresholdOfReference _ _ _ _ 1 mo mp me 85.5 1 4.40 1.10
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        all_goals norm_num [laterSurfaceFibreHeight]
        all_goals linarith only [bound]
      · have e2 : (2:ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
        have bound := (fibreBoundarySurfaceVolumeBounds D e d dim mixed (3/2) (by norm_num)).1 surface
        norm_num at bound
        apply surfaceFibreThresholdOfReference _ _ _ _ e mo mp me 58.5 2 3.88 0.77
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        all_goals norm_num [laterSurfaceFibreHeight]
        all_goals linarith only [bound,e2]
    · simp only [laterSurfaceFibreRay,Nat.cast_one,div_one,
        laterWindowGridWidth,laterThreefoldCutoff]
      have bound := (fibreBoundarySurfaceVolumeBounds D e d dim mixed 1 (by norm_num)).2 surface
      norm_num at bound
      apply surfaceFibreThresholdOfReference _ _ _ _ e mo mp me 41 1 3.44 0.86
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      all_goals norm_num [laterSurfaceFibreHeight]
      all_goals linarith only [bound,ep]
  have ray : laterSurfaceFibreRay row right=(2,3) := by
    cases row <;> first | rfl | exact (endpoint rfl).elim
  simp only [ray, Nat.cast_ofNat]
  obtain ⟨i,vol,cross⟩ := centralSurfaceReference D right e he d dim mixed surface
  have powers := centralSurfacePowers row endpoint right i
  rcases roots : centralSurfaceRoots i with ⟨v,q⟩
  rw [roots] at powers
  obtain ⟨ep,vp,q0,cube,ratio,margin⟩ := powers
  exact surfaceFibreThresholdOfReference _ _ _ _ e mo mp me _ _ v q ep vp q0 ρ0 vol cross cube ratio margin

end
end SquareFreeQuintic
