/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicBranchLines
import Mathlib.Tactic

/-! Lines in the two determinantal models. -/

@[expose] public section
namespace SquareFreeQuintic
open Module Submodule
noncomputable section
local notation "V" => Fin 5 → ℂ
private abbrev lin (i : Fin 5) : V →ₗ[ℂ] ℂ := LinearMap.proj i

private abbrev plane (a b : V) := span ℂ ({a,b} : Set V)

private theorem planeEq {W : Submodule ℂ V} (rank : finrank ℂ W=2) (a b : V)
    (rep : ∀ z∈W,∃ s t : ℂ,s • a+t • b=z) : W=plane a b := by
  apply eq_of_le_of_finrank_le (fun z hz => mem_span_pair.mpr (rep z hz))
  rw [rank]
  have eqn : Set.range (![a,b] : Fin 2 → V)=({a,b} : Set V) := by
    rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union]
  have h := finrank_range_le_card (R := ℂ) (![a,b] : Fin 2 → V)
  change finrank ℂ (span ℂ (Set.range (![a,b] : Fin 2 → V)))≤2 at h
  rwa [eqn] at h

private theorem cancelOn (W : Submodule ℂ V) (f g : V →ₗ[ℂ] ℂ) (live : ∃ v∈W,f v≠0)
    (prod : ∀ z∈W,f z*g z=0) (w : V) (hw : w∈W) : g w=0 := by
  obtain ⟨v,hv,nv⟩ := live
  have gv := (mul_eq_zero.mp (prod v hv)).resolve_left nv
  have both := prod (v+w) (W.add_mem hv hw)
  rw [map_add,map_add,gv,zero_add,add_mul,prod w hw,add_zero] at both
  exact (mul_eq_zero.mp both).resolve_left nv

private theorem conicRatio (W : Submodule ℂ V) (f g h : V →ₗ[ℂ] ℂ) (live : ∃ v∈W,f v≠0)
    (conic : ∀ z∈W,f z*h z=g z^2) :
    ∃ t : ℂ,∀ w∈W,g w=t*f w ∧ h w=t*g w := by
  obtain ⟨v,hv,nv⟩ := live
  let t := g v/f v
  have first (w) (hw : w∈W) : g w=t*f w := by
    have p := conic (v+w) (W.add_mem hv hw)
    simp only [map_add] at p
    have cross : f v*h w+f w*h v=2*g v*g w := by linear_combination p-conic v hv-conic w hw
    have sq : (f v*g w-f w*g v)^2=0 := by
      linear_combination (f v*f w)*cross-(f w)^2*conic v hv-(f v)^2*conic w hw
    have zero := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp sq)
    dsimp [t]
    field_simp [nv]
    linear_combination zero
  refine ⟨t,fun w hw => ⟨first w hw,?_⟩⟩
  apply sub_eq_zero.mp
  apply cancelOn W f (h-t • g) ⟨v,hv,nv⟩ _ w hw
  intro z hz
  change f z*(h z-t*g z)=0
  linear_combination conic z hz+g z*(first z hz)

private def directrix := plane ![1,0,0,0,0] ![0,1,0,0,0]
private def scrollBase : Option ℂ → V
  | none => ![0,1,0,0,0]
  | some t => ![1,t,0,0,0]
private def scrollFibre : Option ℂ → V
  | none => ![0,0,0,0,1]
  | some t => ![0,0,1,t,t^2]

/-- Every line in the determinantal cubic scroll is its directrix or a ruling,
including the ruling at infinity. Coordinates are in the order (1,t,u,ut,ut²). -/
theorem minimalCubicScrollLines (W : Submodule ℂ V) (rank : finrank ℂ W=2)
    (onS : ∀ z∈W,z 2*z 4=z 3^2 ∧ z 2*z 1=z 3*z 0 ∧ z 0*z 4=z 1*z 3) :
    W=span ℂ ({![1,0,0,0,0],![0,1,0,0,0]} : Set V) ∨
    W=span ℂ ({![0,1,0,0,0],![0,0,0,0,1]} : Set V) ∨
    ∃ t : ℂ,W=span ℂ ({![1,t,0,0,0],![0,0,1,t,t^2]} : Set V) := by
  by_cases live : ∃ v∈W,v 2≠0
  · obtain ⟨t,ratio⟩ := conicRatio W (lin 2) (lin 3) (lin 4) live (fun z hz => (onS z hz).1)
    right; right; refine ⟨t,planeEq rank _ _ ?_⟩
    intro w hw
    obtain ⟨mid,last⟩ := ratio w hw
    change w 3=t*w 2 at mid
    change w 4=t*w 3 at last
    have small : w 1=t*w 0 := by
      apply sub_eq_zero.mp
      apply cancelOn W (lin 2) (lin 1-t • lin 0) live _ w hw
      intro z hz
      change z 2*(z 1-t*z 0)=0
      have h : z 3=t*z 2 := (ratio z hz).1
      linear_combination (onS z hz).2.1 + z 0*h
    refine ⟨w 0,w 2,?_⟩
    funext i
    fin_cases i <;> simp [smul_eq_mul,small,last,mid] <;> ring
  · push Not at live
    have mid (z) (hz : z∈W) : z 3=0 := by
      have h := (onS z hz).1
      rw [live z hz,zero_mul] at h
      exact (pow_eq_zero_iff (by decide : 2≠0)).mp h.symm
    by_cases high : ∃ z∈W,z 4≠0
    · right; left; apply planeEq rank
      intro w hw
      have first : w 0=0 := cancelOn W (lin 4) (lin 0) high (fun z hz => by
        change z 4*z 0=0
        rw [mul_comm,(onS z hz).2.2,mid z hz,mul_zero]) w hw
      refine ⟨w 1,w 4,?_⟩
      funext i
      fin_cases i <;> simp [smul_eq_mul,first,live w hw,mid w hw]
    · push Not at high
      left; apply planeEq rank
      intro w hw
      refine ⟨w 0,w 1,?_⟩
      funext i
      fin_cases i <;> simp [smul_eq_mul,live w hw,mid w hw,high w hw]

/-- All lines on the cone over the twisted cubic pass through its vertex. -/
theorem minimalCubicConeLines (W : Submodule ℂ V) (rank : finrank ℂ W=2)
    (onS : ∀ z∈W,z 0*z 2=z 1^2 ∧ z 0*z 3=z 1*z 2 ∧ z 1*z 3=z 2^2) :
    (![0,0,0,0,1] : V)∈W := by
  suffices h : ∃ v : V,W=plane v ![0,0,0,0,1] by
    obtain ⟨v,rfl⟩ := h
    exact subset_span (by simp)
  by_cases live : ∃ v∈W,v 0≠0
  · obtain ⟨t,ratio⟩ := conicRatio W (lin 0) (lin 1) (lin 2) live (fun z hz => (onS z hz).1)
    refine ⟨![1,t,t^2,t^3,0],planeEq rank _ _ ?_⟩
    intro w hw
    have second : w 1=t*w 0 := (ratio w hw).1
    have third : w 2=t*w 1 := (ratio w hw).2
    have fourth : w 3=t*w 2 := by
      apply sub_eq_zero.mp
      apply cancelOn W (lin 0) (lin 3-t • lin 2) live _ w hw
      intro z hz
      change z 0*(z 3-t*z 2)=0
      have h : z 1=t*z 0 := (ratio z hz).1
      linear_combination (onS z hz).2.1 + z 2*h
    refine ⟨w 0,w 4,?_⟩
    funext i
    fin_cases i <;> simp [smul_eq_mul,second,third,fourth] <;> ring
  · push Not at live
    refine ⟨![0,0,0,1,0],planeEq rank _ _ ?_⟩
    intro w hw
    obtain ⟨a,_,c⟩ := onS w hw
    rw [live w hw,zero_mul] at a
    have b := (pow_eq_zero_iff (by decide : 2≠0)).mp a.symm
    rw [b,zero_mul] at c
    have d := (pow_eq_zero_iff (by decide : 2≠0)).mp c.symm
    refine ⟨w 3,w 4,?_⟩
    funext i
    fin_cases i <;> simp [smul_eq_mul,live w hw,b,d]

end
end SquareFreeQuintic
