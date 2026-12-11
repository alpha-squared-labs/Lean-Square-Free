/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreMatrixPlaneFrame
import Mathlib.Tactic

/-! Choosing affine plane frames inside prescribed opens of all three-column point matrices. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "Pairs" => MvPolynomial (Fin 5 ⊕ Fin 5) ℂ
local notation "Frames" => MvPolynomial (Fin 5 × Fin 3) ℂ
local notation "M₅" => Matrix (Fin 5) (Fin 5) ℂ
local notation "M₃" => Matrix (Fin 5) (Fin 3) ℂ

/-- The chosen pairs can meet a nonempty open for the first equation
and any subsequent nonempty open for the second. -/
def fibreCentrePairDense (S : V → V → Prop) : Prop :=
  ∀ D : A,D≠0 → ∀ E : V → A,(∀ z,eval z D≠0 → E z≠0) →
    ∃ z t,eval z D≠0 ∧ eval t (E z)≠0 ∧ S z t

private theorem openPair (S : V → V → Prop) (dense : fibreCentrePairDense S)
    (P : Pairs) (a b : V) (hit : eval (Sum.elim a b) P≠0) :
    ∃ z t,S z t ∧ eval (Sum.elim z t) P≠0 := by
  let left := aeval (R := ℂ) (Sum.elim (X : Fin 5 → A) (C ∘ b))
  let right (z : V) := aeval (R := ℂ) (Sum.elim (C ∘ z) (X : Fin 5 → A))
  have l (z : V) : eval z (left P)=eval (Sum.elim z b) P := by
    change aeval z (left P)=_
    rw [comp_aeval_apply]
    apply congrArg (fun w => aeval (R := ℂ) w P)
    funext k; cases k <;> simp [Function.comp_def]
  have r (z t : V) : eval t (right z P)=eval (Sum.elim z t) P := by
    change aeval t (right z P)=_
    rw [comp_aeval_apply]
    apply congrArg (fun w => aeval (R := ℂ) w P)
    funext k; cases k <;> simp [Function.comp_def]
  obtain ⟨z,t,_,nz,good⟩ := dense (left P) (fun zero => hit ((l a).symm.trans (zero ▸ map_zero _)))
    (fun z => right z P) (fun z hz zero => hz ((l z).trans ((r z b).symm.trans (zero ▸ map_zero _))))
  exact ⟨z,t,good,(r z t) ▸ nz⟩

private def selected : Fin 3 → Fin 5 := ![0,3,4]

private theorem anchor (i : Fin 5) (D : Frames) (nz : D≠0) :
    ∃ (F : M₅) (S : M₃),F 0=Pi.single i 1 ∧ IsUnit F.det ∧
      (∀ c,(F*S) 1 c=0 ∧ (F*S) 2 c=0) ∧ eval (fun s : Fin 5 × Fin 3 => S s.1 s.2) D≠0 := by
  classical
  let cols (p : Fin 5 × Fin 3) := (p.1,selected p.2)
  have inj : Function.Injective cols := by decide
  let U : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) ℂ) := fun j k => X (j,k)
  have ident : (eval (Function.uncurry (1 : M₅))).mapMatrix U=1 := by ext j k; change eval _ (X (j,k))=_; rw [eval_X]; rfl
  have nd : U.det≠0 := by
    intro dead
    have h := congrArg (eval (Function.uncurry (1 : M₅))) dead
    simp only [RingHom.map_det,ident,Matrix.det_one,map_zero,one_ne_zero] at h
  let P := U.det * X (i,0) * rename cols D
  have nP : P≠0 := mul_ne_zero (mul_ne_zero nd (X_ne_zero _)) (fun zero => nz (rename_injective _ inj (zero.trans (map_zero _).symm)))
  obtain ⟨z,hz⟩ : ∃ z,eval z P≠0 := by
    by_contra! none; exact nP (MvPolynomial.funext fun z => (none z).trans (map_zero _).symm)
  let H : M₅ := (eval z).mapMatrix U
  have ent (j k) : H j k=z (j,k) := by change eval z (X (j,k))=_; rw [eval_X]
  have det : IsUnit H.det := isUnit_iff_ne_zero.mpr (fun zero => hz (by dsimp only [P]; rw [map_mul,map_mul,RingHom.map_det,show (eval z).mapMatrix U=H from rfl,zero,zero_mul,zero_mul]))
  have nonzero : H i 0≠0 := fun zero => hz (by dsimp only [P]; rw [map_mul,map_mul,eval_X,←ent,zero,mul_zero,zero_mul])
  let F := H⁻¹.updateRow 0 (Pi.single i 1)
  let S := H.submatrix id selected
  have product : F*H=(1 : M₅).updateRow 0 (H i) := by
    dsimp only [F]; rw [Matrix.updateRow_mul,Matrix.nonsing_inv_mul H det,Matrix.single_one_vecMul]; rfl
  have detF : IsUnit F.det := by
    have row : ∑ j,H i j • (1 : M₅) j=H i := by ext k; simp [Matrix.one_apply,Finset.sum_apply]
    have eqn := Matrix.det_updateRow_sum (1 : M₅) 0 (H i)
    rw [row,Matrix.det_one,smul_eq_mul,mul_one,←product,Matrix.det_mul] at eqn
    exact isUnit_iff_ne_zero.mpr (fun zero => nonzero (by rw [←eqn,zero,zero_mul]))
  refine ⟨F,S,by funext k; simp [F],detF,?_,?_⟩
  · intro c
    have mul : F*S=(F*H).submatrix id selected := by ext j k; rfl
    rw [mul,product]
    fin_cases c <;> norm_num [Matrix.submatrix_apply,Matrix.updateRow,Function.update,selected,Matrix.one_apply]
  · intro bad
    have eqn : z ∘ cols=fun s : Fin 5 × Fin 3 => S s.1 s.2 := by funext ⟨j,k⟩; exact (ent j (selected k)).symm
    exact hz (by dsimp only [P]; rw [map_mul,eval_rename,eqn,bad,mul_zero])

/-- A dense choice of equation pairs gives three-column frames meeting
every nonempty polynomial open. The same two chosen equations annihilate
all three columns, and the chart row stays fixed. -/
theorem fibreCentreDensePlaneFrames (i : Fin 5) (good : V → V → Prop) (dense : fibreCentrePairDense good)
    (D : Frames) (nz : D≠0) :
    ∃ (F : M₅) (S : M₃),F 0=Pi.single i 1 ∧ IsUnit F.det ∧ good (F 1) (F 2) ∧
      (∀ c,(F*S) 1 c=0 ∧ (F*S) 2 c=0) ∧ eval (fun s : Fin 5 × Fin 3 => S s.1 s.2) D≠0 := by
  classical
  obtain ⟨H,T,pivot,inv,ker,hit⟩ := anchor i D nz
  let U := H.det⁻¹ • (H*T)
  let M : Matrix (Fin 5) (Fin 5) Pairs := fun a j => if a=1 then X (.inl j) else if a=2 then X (.inr j) else C (H a j)
  let Vals (s : Fin 5 × Fin 3) : Pairs := ∑ k,M.adjugate s.1 k * C (U k s.2)
  let P := M.det * aeval Vals D
  let ev (z t : Fin 5 → ℂ) := eval (Sum.elim z t)
  let F (z t : Fin 5 → ℂ) : M₅ := (ev z t).mapMatrix M
  have entry (z t : Fin 5 → ℂ) (a j) : F z t a j=if a=1 then z j else if a=2 then t j else H a j := by
    change eval (Sum.elim z t) (if a=1 then X (.inl j) else if a=2 then X (.inr j) else C (H a j))=_
    split_ifs <;> simp
  have spec (z t : Fin 5 → ℂ) : ev z t P=(F z t).det * eval (fun s : Fin 5 × Fin 3 => ((F z t).adjugate*U) s.1 s.2) D := by
    dsimp only [P]; rw [map_mul,RingHom.map_det]
    congr 1
    change aeval (Sum.elim z t) (aeval Vals D)=_
    rw [comp_aeval_apply]
    apply congrArg (fun v => aeval (R := ℂ) v D)
    funext ⟨j,c⟩
    have adj (k) : ev z t (M.adjugate j k)=(F z t).adjugate j k := congrFun (congrFun ((ev z t).map_adjugate M) j) k
    change ev z t (∑ k,M.adjugate j k * C (U k c))=_
    simp only [map_sum,map_mul,adj,ev,eval_C,Matrix.mul_apply]
  have start : F (H 1) (H 2)=H := by ext a j; rw [entry]; split_ifs <;> subst_vars <;> rfl
  have back : H.adjugate*U=T := by
    dsimp only [U]; rw [Matrix.mul_smul,←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ inv.ne_zero,one_smul]
  obtain ⟨z,t,ok,openD⟩ := openPair good dense P (H 1) (H 2) (by
    change ev _ _ P≠0; rw [spec,start,back]; exact mul_ne_zero inv.ne_zero hit)
  change ev z t P≠0 at openD
  rw [spec] at openD
  let H' := F z t
  let S := H'.adjugate*U
  have kill : H'*S=H'.det • U := by dsimp only [S]; rw [←Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
  refine ⟨H',S,(show F z t 0=H 0 by funext j; simp [entry]).trans pivot,isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul openD),?_,?_,right_ne_zero_of_mul openD⟩
  · change good (F z t 1) (F z t 2)
    simpa only [show F z t 1=z by funext j; simp [entry],show F z t 2=t by funext j; simp [entry]] using ok
  · intro c
    rw [kill]
    simp [U,Matrix.smul_apply,(ker c).1,(ker c).2]

end
end SquareFreeQuintic
