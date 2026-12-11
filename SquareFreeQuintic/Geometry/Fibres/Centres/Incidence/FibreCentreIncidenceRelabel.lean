/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreGlobalHypersurface
import Mathlib.Tactic

/-! Transport of the global equation, with oriented minors, under a change of labels. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- Pullback of an equation by a permutation of the ambient coordinates.
The order inside each two-by-two minor determines its sign. -/
def fibreCentreRelabel (σ : Equiv.Perm (Fin 5)) : Pl →ₐ[ℂ] Pl :=
  aeval (fun s => fibreCentreOrientedMinor (σ s.val.1) (σ s.val.2))

theorem fibreCentreRelabelDegree (σ : Equiv.Perm (Fin 5)) (P : Pl) {h : ℕ} (hom : P.IsHomogeneous h) :
    (fibreCentreRelabel σ P).IsHomogeneous h := by
  have linear (s : FibreCentrePluckerIndex) :
      (fibreCentreOrientedMinor (σ s.val.1) (σ s.val.2)).IsHomogeneous 1 := by
    unfold fibreCentreOrientedMinor
    split_ifs <;> first | exact isHomogeneous_X .. | exact (isHomogeneous_X ..).neg | exact isHomogeneous_zero ..
  simpa only [fibreCentreRelabel,one_mul] using hom.aeval _ linear

theorem fibreCentreRelabelValue (σ : Equiv.Perm (Fin 5)) (P : Pl) (v w : Fin 5 → ℂ) :
    eval (fibreCentreMinors v w) (fibreCentreRelabel σ P)=eval (fibreCentreMinors (v ∘ σ) (w ∘ σ)) P := by
  change aeval _ (aeval _ P)=aeval _ P
  rw [comp_aeval_apply]
  apply congrArg (fun y : FibreCentrePluckerIndex → ℂ => aeval y P)
  funext s
  exact fibreCentreOrientedValue v w _ _

/-- Polynomial equality in the bracket ring tests every complex frame. -/
theorem fibreCentreBracketFrameEq (P Q : Pl) :
    fibreCentreBracketMap P=fibreCentreBracketMap Q ↔
      ∀ v w : Fin 5 → ℂ, eval (fibreCentreMinors v w) P=eval (fibreCentreMinors v w) Q := by
  constructor
  · intro eqn v w
    let z (ij : Fin 5 × Fin 2) : ℂ := ![v ij.1,w ij.1] ij.2
    exact (fibreCentreBracketAt z P).symm.trans ((congrArg (aeval z) eqn).trans (fibreCentreBracketAt z Q))
  · intro all
    apply MvPolynomial.funext
    intro z
    simpa only [←aeval_eq_eval,fibreCentreBracketAt] using all (fun i => z (i,0)) (fun i => z (i,1))

private theorem composeBack {R : Type} (σ : Equiv.Perm (Fin 5)) (v : Fin 5 → R) :
    (v ∘ σ) ∘ σ.symm=v := funext fun i => congrArg v (σ.apply_symm_apply i)

private theorem composeForward {R : Type} (σ : Equiv.Perm (Fin 5)) (v : Fin 5 → R) :
    (v ∘ σ.symm) ∘ σ=v := funext fun i => congrArg v (σ.symm_apply_apply i)

private theorem memRelabel (I J : Ideal A₅) [I.IsPrime] [J.IsPrime] (σ : Equiv.Perm (Fin 5))
    (locus : ∀ z : Fin 5 → ℂ, z∈zeroLocus ℂ I ↔ z ∘ σ∈zeroLocus ℂ J) (P : Pl) :
    fibreCentreRelabel σ P∈fibreCentreIncidenceIdeal I ↔ P∈fibreCentreIncidenceIdeal J := by
  rw [fibreCentreIncidenceIdealIff,fibreCentreIncidenceIdealIff]
  constructor
  · intro on v hv w
    have hv' : v ∘ σ.symm∈zeroLocus ℂ I := (locus _).mpr (by simpa only [composeForward σ] using hv)
    simpa only [fibreCentreRelabelValue,composeForward σ] using on _ hv' (w ∘ σ.symm)
  · intro on v hv w
    rw [fibreCentreRelabelValue]
    exact on _ ((locus v).mp hv) _

/-- Pull the reduced global equation, including its generation of the full
incidence prime, back to the original labels of a surface. -/
theorem fibreCentreRelabelHypersurface (I J : Ideal A₅) [I.IsPrime] [J.IsPrime] (σ : Equiv.Perm (Fin 5))
    (locus : ∀ z : Fin 5 → ℂ, z∈zeroLocus ℂ I ↔ z ∘ σ∈zeroLocus ℂ J) (H : Pl)
    (inc : fibreCentreLineIncidence J H)
    (gen : ∀ P, P∈fibreCentreIncidenceIdeal J ↔ ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (H*B)) :
    fibreCentreLineIncidence I (fibreCentreRelabel σ H) ∧
      ∀ P, P∈fibreCentreIncidenceIdeal I ↔ ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (fibreCentreRelabel σ H*B) := by
  have back (z : Fin 5 → ℂ) : z∈zeroLocus ℂ J ↔ z ∘ σ.symm∈zeroLocus ℂ I := by
    rw [locus,composeForward σ]
  constructor
  · intro v w frame
    have ind (a b : ℂ) (z : a • (v ∘ σ)+b • (w ∘ σ)=0) : a=0 ∧ b=0 := by
      apply frame
      exact funext fun i => by simpa [Function.comp_def] using congrFun z (σ.symm i)
    change eval (fibreCentreMinors v w) (fibreCentreRelabel σ H)=0 ↔ _
    rw [fibreCentreRelabelValue]
    exact (inc _ _ ind).trans (exists_congr fun a => exists_congr fun b =>
      and_congr_right fun _ => (locus (a • v+b • w)).symm)
  · intro P
    constructor
    · intro member
      have mem := (memRelabel J I σ.symm back P).mpr member
      obtain ⟨B,eqn⟩ := (gen _).mp mem
      refine ⟨fibreCentreRelabel σ B,(fibreCentreBracketFrameEq ..).mpr ?_⟩
      intro v w
      simpa only [fibreCentreRelabelValue,composeBack,map_mul] using
        (fibreCentreBracketFrameEq ..).mp eqn (v ∘ σ) (w ∘ σ)
    · rintro ⟨B,eqn⟩
      have inH := (memRelabel I J σ locus H).mpr ((gen H).mpr ⟨1,by rw [mul_one]⟩)
      apply (fibreCentreIncidenceIdealIff I P).mpr
      intro v hv w
      rw [(fibreCentreBracketFrameEq ..).mp eqn v w,map_mul,
        (fibreCentreIncidenceIdealIff I _).mp inH v hv w,zero_mul]

end
end SquareFreeQuintic
