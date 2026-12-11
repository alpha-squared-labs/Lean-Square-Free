/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowDegree
import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidenceLimitIdeal
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! A uniform degree shift for a parallel projection of an integral surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

private theorem derivativeBound (H : Pl) {h : ℕ} (hom : H.IsHomogeneous h) (i : Fin 6) (c : Fin 3 → ℂ) :
    (fibreCentreParallelChart c (pderiv i (fibreCentreAffinePluckerMap H))).totalDegree≤2*h := by
  let v := fibreCentrePointFrame (0 : A₆) ![X 4,X 5,X 0]
  let w := fibreCentreSlopeFrame (![X 3,X 2,X 1] : Fin 3 → A₆)
  have dv (j : Fin 5) : (v j).totalDegree≤1 := by
    fin_cases j <;> simp [v,fibreCentrePointFrame]
  have dw (j : Fin 5) : (w j).totalDegree≤1 := by
    fin_cases j <;> simp [w,fibreCentreSlopeFrame]
  have dm (j : FibreCentrePluckerIndex) : (fibreCentreMinors v w j).totalDegree≤2 := by
    change (v j.val.1*w j.val.2-w j.val.1*v j.val.2).totalDegree≤2
    exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add (dv _) (dw _)))
      ((totalDegree_mul ..).trans (Nat.add_le_add (dw _) (dv _))))
  have degree : (fibreCentreAffinePluckerMap H).totalDegree≤2*h :=
    (totalDegree_aeval_le (f := fibreCentreMinors v w) H (fun j _ => dm j)).trans
      ((Nat.mul_le_mul_right 2 hom.totalDegree_le).trans_eq (Nat.mul_comm h 2))
  let a : Fin 6 → MvPolynomial (Fin 3) ℂ := ![X 2,C (c 2),C (c 1),C (c 0),X 0,X 1]
  have da (j : Fin 6) : (a j).totalDegree≤1 := by fin_cases j <;> simp [a]
  let q := fibreCentreAffinePluckerMap H
  exact (totalDegree_aeval_le (f := a) (pderiv i q) (fun j _ => da j)).trans
    ((mul_one _).trans_le ((totalDegree_pderiv_le i q).trans ((Nat.sub_le q.totalDegree 1).trans degree)))

private theorem boundedEquation {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (v w : Fin 5 → ℂ) (H : Pl) {h : ℕ} (hom : H.IsHomogeneous h) (positive : 0<h)
    (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal x) H) (away : eval (fibreCentreMinors v w) H≠0) :
    ∃ F : A₅,F.IsHomogeneous h ∧ aeval x F=0 ∧ eval w F≠0 := by
  let l := fibreCentreMinors (X : Fin 5 → A₅) (C ∘ v)
  let F := aeval l H
  have linear (s) : (l s).IsHomogeneous 1 := by
    change (X s.val.1*C (v s.val.2)-C (v s.val.1)*X s.val.2 : A₅).IsHomogeneous 1
    apply IsHomogeneous.sub
    · exact (isHomogeneous_X ℂ _).mul (isHomogeneous_C _ _)
    · exact (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)
  have hF : F.IsHomogeneous h := IsWeightedHomogeneous.aeval hom linear
  have value (z : Fin 5 → ℂ) : eval z F=eval (fibreCentreMinors z v) H := by
    change aeval z (aeval l H)=aeval _ H
    rw [comp_aeval_apply]
    apply congrArg (fun a : FibreCentrePluckerIndex → ℂ => aeval a H)
    funext s
    simp [l,fibreCentreMinors]
  refine ⟨F,hF,(fibreCentreSurfaceEquation x _ hF).mp ?_,?_⟩
  · rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (fibreCentreSurfaceIdeal x)]
    intro z hz
    rw [aeval_eq_eval,value]
    exact (fibreCentreIncidenceIdealIff _ H).mp (fibreCentreFormInIncidenceIdeal _ _ hom positive inc) z hz v
  · have flip : fibreCentreMinors w v=(-1:ℂ) • fibreCentreMinors v w := by
      funext s
      simp only [fibreCentreMinors,Pi.smul_apply,smul_eq_mul]
      ring
    rw [value,flip,hom.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) away

/-- A surface with a degree-h primitive Chow equation admits a parallel
hypersurface projection of the same degree. The Hilbert shift is at most
4h², independently of the coefficients of the surface. -/
theorem fibreCentreUniformProjection {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K)
    (dim : ∀ r,Algebra.trdeg ℂ (MvPolynomial (Fin 4) ℂ ⧸ RingHom.ker
      (fibreBoundaryBaseEvaluation (fibreCentrePointFrame t u) r).toRingHom)≤2)
    (q : A₆) (irr : Irreducible q) (pos : q.degreeOf 0≠0)
    (gen : ∀ P,aeval (fibreCentreAffineLineParameters t u) P=0 ↔ q∣P)
    (H : Pl) (h : ℕ) (positive : 0<h) (hom : H.IsHomogeneous h) (chart : fibreCentreAffinePluckerMap H=q)
    (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)) H) :
    ∀ n,h≤n →
      (hypersurfaceHilbertPolynomial 2 h).eval (n:ℚ)≤fibreCentreCoordinateRank (fibreCentrePointFrame t u) n ∧
      (fibreCentreCoordinateRank (fibreCentrePointFrame t u) n:ℚ)≤(hypersurfaceHilbertPolynomial 2 h).eval ((n+4*h^2:ℕ):ℚ) := by
  let x := fibreCentrePointFrame t u
  obtain ⟨s,T,nT,full⟩ := fibreCentreFullPencilOpen x (show (1:K)≠0 from one_ne_zero) dim H h hom inc (chart ▸ irr)
  obtain ⟨B,nB,inverse⟩ := fibreCentreParallelInverseOpen t u q pos gen
  obtain ⟨z,liveE,liveB⟩ := chooseSlope T B nT nB
  let c : Fin 3 → ℂ := ![z 2,z 1,z 0]
  let b := fun j => u j-t*algebraMap ℂ K (c j)
  let Q := fibreCentreParallelEquation c H
  obtain ⟨away,simple,deg,_,_⟩ := full z liveE
  obtain ⟨total,reduced⟩ := fibreCentreReducedParallelEquation s z H h hom deg simple
  have relation : aeval (fibreCentreAffineLineParameters t u) (fibreCentreAffinePluckerMap H)=0 := chart ▸ (gen q).mpr dvd_rfl
  have kernel := fibreCentreParallelKernel t u s c H inc away relation reduced
  obtain ⟨F,hF,rel,off⟩ := boundedEquation x _ _ H hom positive inc away
  obtain ⟨nz,ratio⟩ := inverse c liveB
  obtain ⟨k,small,bounds⟩ := fibreCentreParallelHilbertShift t u c F h hF rel off _ _ nz ratio
  have bound (i : Fin 6) : (fibreCentreParallelChart c (pderiv i q)).totalDegree≤2*h := chart ▸ derivativeBound H hom i c
  have hk : k≤4*h^2 := small.trans ((Nat.mul_le_mul_right h (Nat.add_le_add (bound 0) (bound 1))).trans_eq (by ring))
  have model (n : ℕ) (hn : h≤n) : (fibreCentreCoordinateRank (Fin.cons 1 b) n:ℚ)=(hypersurfaceHilbertPolynomial 2 h).eval (n:ℚ) := by
    rw [fibreCentreParallelImageHilbert,kernel,←total]
    exact hypersurface_hilbert_polynomial Q reduced.ne_zero n (total ▸ hn)
  intro n hn
  rw [←model n hn,←model (n+4*h^2) (by omega)]
  refine ⟨by exact_mod_cast (bounds n).1,?_⟩
  have mono : fibreCentreCoordinateRank (Fin.cons 1 b) (n+k)≤fibreCentreCoordinateRank (Fin.cons 1 b) (n+4*h^2) := by
    rw [fibreCentreParallelImageHilbert,fibreCentreParallelImageHilbert]
    let I := RingHom.ker (aeval (R := ℂ) b).toRingHom
    let d := n+4*h^2
    let _ : Module.Finite ℂ (totalSpace (σ := Fin 3) (K := ℂ) d) := totalSpace_finite d
    apply Submodule.finrank_mono (Submodule.map_mono (f := (Ideal.Quotient.mkₐ ℂ I).toLinearMap) ?_)
    exact fun f hf => mem_totalSpace.mpr ((mem_totalSpace.mp hf).trans (Nat.add_le_add_left hk n))
  exact_mod_cast (bounds n).2.trans mono

end
end SquareFreeQuintic
