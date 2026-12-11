/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicFrame

/-! Selecting five projectively distinct parameters among the actual samples. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

private def tag (v : Fin 2 → ℂ) : Option ℂ := if v 1=0 then none else some (v 0/v 1)
private def point (t : Option ℂ) : Fin 2 → ℂ := t.elim ![1,0] (fun x => ![x,1])

private theorem tag_eq {u v : Fin 2 → ℂ} (nu : u≠0) (nv : v≠0) (eqn : curveConicBracket u v=0) :
    tag u=tag v := by
  have first (w : Fin 2 → ℂ) (live : w≠0) (zero : w 1=0) : w 0≠0 := by
    intro dead
    exact live (funext fun i => by fin_cases i <;> first | exact dead | exact zero)
  unfold curveConicBracket at eqn
  by_cases hu : u 1=0
  · have hv : v 1=0 := by
      rw [hu,zero_mul,zero_sub,neg_eq_zero] at eqn
      exact (mul_eq_zero.mp eqn).resolve_left (first u nu hu)
    simp [tag,hu,hv]
  · have hv : v 1≠0 := by
      intro dead
      rw [dead,mul_zero,sub_zero] at eqn
      exact (first v nv dead) ((mul_eq_zero.mp eqn).resolve_left hu)
    simp only [tag,hu,hv,ite_false,Option.some.injEq]
    apply (div_eq_div_iff hu hv).mpr
    linear_combination -eqn

private theorem normalize (u : Fin 2 → ℂ) (live : u≠0) :
    ∃ c : ℂ,c≠0 ∧ u=c • point (tag u) := by
  by_cases hu : u 1=0
  · refine ⟨u 0,fun bad => live (funext fun i => by fin_cases i <;> first | exact bad | exact hu),?_⟩
    funext i; fin_cases i <;> simp [point,tag,hu]
  · refine ⟨u 1,hu,?_⟩
    funext i; fin_cases i <;> simp [point,tag,hu]; field_simp

/-- Every finite family on the parameter line either contains five different
projective points or lies in at most four directions. -/
theorem curveConicFiveSamples {ι : Type*} [Fintype ι] (z : ι → Fin 2 → ℂ) (live : ∀ i,z i≠0) :
    (∃ pick : Fin 5 → ι,∀ i j,i≠j → curveConicBracket (z (pick i)) (z (pick j))≠0) ∨
      ∃ (k : ℕ) (v : Fin k → Fin 2 → ℂ),k≤4 ∧ ∀ i,∃ (j : Fin k) (c : ℂ),c≠0 ∧ z i=c • v j := by
  classical
  let vals := univ.image (tag ∘ z)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥vals=vals.card by simp)).symm
  have pick (v : ↥vals) : ∃ i,tag (z i)=v.val := by
    obtain ⟨i,_,hit⟩ := mem_image.mp v.property
    exact ⟨i,hit⟩
  choose sample hit using pick
  by_cases many : 5≤vals.card
  · let ix (j : Fin 5) := e (j.castLE many)
    refine Or.inl ⟨fun j => sample (ix j),fun i j ne bad => ne ?_⟩
    have same := tag_eq (live _) (live _) bad
    rw [hit,hit] at same
    exact Fin.ext (congrArg (Fin.val (n := vals.card)) (e.injective (Subtype.ext same)))
  · refine Or.inr ⟨vals.card,fun j => point (e j).val,by omega,fun i => ?_⟩
    let v : ↥vals := ⟨tag (z i),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    obtain ⟨c,nc,rep⟩ := normalize (z i) (live i)
    exact ⟨e.symm v,c,nc,by simpa only [Equiv.apply_symm_apply] using rep⟩

end
end SquareFreeQuintic
