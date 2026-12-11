/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreBracketChart
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreCycleBudget
import Mathlib.Tactic

/-! Recovering one global Grassmannian scalar from ratios of adjacent lines in general planes. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
private abbrev Frames (n : ℕ) := MvPolynomial (Fin 5 × Fin n) ℂ

private def pairColumns {n : ℕ} (a b : Fin n) (p : Fin 5 × Fin 2) : Fin 5 × Fin n :=
  (p.1,![a,b] p.2)

private def bracketOn {n : ℕ} (a b : Fin n) (F : Pl) : Frames n :=
  rename (pairColumns a b) (fibreCentreBracketMap F)

private theorem evalColumns {n : ℕ} (z : Fin 5 × Fin n → ℂ) (a b : Fin n) (F : Pl) :
    eval z (bracketOn a b F)=eval (fibreCentreMinors (fun j => z (j,a)) (fun j => z (j,b))) F := by
  rw [bracketOn,eval_rename]
  exact fibreCentreBracketAt (z ∘ pairColumns a b) F

/-- It suffices to compare the two lines spanned by the first two and the last
two columns of frames meeting every nonempty polynomial open. Each comparison
may use its own plane scalar. If both bracket polynomials survive, these
comparisons determine one nonzero scalar in the Grassmann coordinate ring. -/
theorem fibreCentreDensePlaneIdentity (Q G : Pl) (qLive : fibreCentreBracketMap Q≠0) (gLive : fibreCentreBracketMap G≠0)
    (dense : ∀ D : MvPolynomial (Fin 5 × Fin 3) ℂ,D≠0 →
      ∃ z : Fin 5 × Fin 3 → ℂ,eval z D≠0 ∧
        let l := fibreCentreMinors (fun j => z (j,0)) (fun j => z (j,1))
        let m := fibreCentreMinors (fun j => z (j,1)) (fun j => z (j,2))
        eval l Q*eval m G=eval l G*eval m Q) :
    ∃ c : ℂ,c≠0 ∧ fibreCentreBracketMap Q=fibreCentreBracketMap (C c*G) := by
  classical
  let D : Frames 3 := bracketOn 0 1 Q * bracketOn 1 2 G - bracketOn 0 1 G * bracketOn 1 2 Q
  have zero : D=0 := by
    by_contra nz
    obtain ⟨z,ne,eqn⟩ := dense D nz
    apply ne
    simpa only [D,map_sub,map_mul,evalColumns,sub_eq_zero] using eqn
  have adj (a b c : Fin 4) :
      bracketOn a b Q * bracketOn b c G=bracketOn a b G * bracketOn b c Q := by
    apply MvPolynomial.funext
    intro z
    let t (p : Fin 5 × Fin 3) := z (p.1,![a,b,c] p.2)
    have h := congrArg (eval t) zero
    simpa only [D,map_sub,map_mul,map_zero,sub_eq_zero,evalColumns,t,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using h
  have inj : Function.Injective (pairColumns (1 : Fin 4) 2) := by decide
  have ne : bracketOn (1 : Fin 4) 2 G≠0 := fun h => gLive (rename_injective _ inj (h.trans (map_zero _).symm))
  have cross : bracketOn (0 : Fin 4) 1 Q * bracketOn 2 3 G=bracketOn 0 1 G * bracketOn 2 3 Q := by
    apply mul_right_cancel₀ ne
    linear_combination bracketOn (2 : Fin 4) 3 G * adj 0 1 2 + bracketOn (0 : Fin 4) 1 G * adj 1 2 3
  obtain ⟨z,hg⟩ : ∃ z : Fin 5 × Fin 2 → ℂ,eval z (fibreCentreBracketMap G)≠0 := by
    by_contra! none
    exact gLive (MvPolynomial.funext fun z => (none z).trans (map_zero _).symm)
  let c := eval z (fibreCentreBracketMap Q)/eval z (fibreCentreBracketMap G)
  have eqn : fibreCentreBracketMap Q=fibreCentreBracketMap (C c*G) := by
    apply MvPolynomial.funext
    intro s
    let t (p : Fin 5 × Fin 4) := ![s (p.1,0),s (p.1,1),z (p.1,0),z (p.1,1)] p.2
    have first : t ∘ pairColumns 0 1=s := by funext ⟨j,k⟩; fin_cases k <;> rfl
    have last : t ∘ pairColumns 2 3=z := by funext ⟨j,k⟩; fin_cases k <;> rfl
    have h := congrArg (eval t) cross
    simp only [map_mul,bracketOn,eval_rename,first,last] at h
    rw [map_mul,show fibreCentreBracketMap (C c)=C c from fibreCentreBracketMap.commutes c,map_mul,eval_C]
    dsimp only [c]
    field_simp [hg]
    linear_combination h
  refine ⟨c,fun hc => qLive ?_,eqn⟩
  simpa only [hc,map_zero,zero_mul] using eqn

/-- The nonzero global scalar transports the same component Chow forms and
the same generic weights to the coefficient limit. -/
theorem fibreCentreCycleOfBracketScalar {κ : Type} [Fintype κ] (Q G : Pl) (Z : FibreCentreSurfaceCycle κ G)
    (c : ℂ) (live : c≠0) (eqn : fibreCentreBracketMap Q=fibreCentreBracketMap (C c*G)) :
    ∃ Z' : FibreCentreSurfaceCycle κ Q,Z'.ideal=Z.ideal ∧ Z'.weight=Z.weight ∧ Z'.degree=Z.degree ∧ Z'.form=Z.form := by
  obtain ⟨b,nb,prod⟩ := Z.product
  have product : fibreCentreChowProduct Q Z.form Z.weight := by
    refine ⟨c*b,mul_ne_zero live nb,fun v w => ?_⟩
    let z (p : Fin 5 × Fin 2) := ![v p.1,w p.1] p.2
    have atLine := congrArg (aeval (R := ℂ) z) eqn
    simp only [fibreCentreBracketAt,map_mul,aeval_C,Algebra.algebraMap_self] at atLine
    change eval (fibreCentreMinors v w) Q=c*eval (fibreCentreMinors v w) G at atLine
    let m := fibreCentreMinors v w
    change eval m Q=c*b*∏ a,eval m (Z.form a)^(Z.weight a)
    have hg : eval m G=b*∏ a,eval m (Z.form a)^(Z.weight a) := prod v w
    exact atLine.trans (by change c*eval m G=_; rw [hg,mul_assoc])
  exact ⟨{Z with product := product},rfl,rfl,rfl,rfl⟩

end
end SquareFreeQuintic
