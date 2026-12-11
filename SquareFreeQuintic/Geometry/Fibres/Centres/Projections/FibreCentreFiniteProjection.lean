/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowProjection
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
import Mathlib.Tactic

/-! Finiteness of the affine surface over both translating intercepts
of the actual common plane, as opposed to finiteness of a single fibre. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The two intercept functions on the entire affine pivot chart.
Their common zero fibre is the plane used for the marked section. -/
def fibreCentreInterceptMap (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) : A₂ →ₐ[ℂ] A₄ :=
  aeval ![X k - C c - ∑ j, C (b j)*X (k.succAbove j),
          X (k.succAbove h) - ∑ j, C (d j)*X (k.succAbove (h.succAbove j))]

private theorem finiteChart (J : Ideal A₄) (π : A₂ →ₐ[ℂ] A₄) (Z W : A₄)
    (G : Fin 4 → A₂) (v w : Fin 4 → ℂ) (chart : ∀ j,X j=π (G j)+Z*C (v j)+W*C (w j))
    (labels : ∀ l : ℂ,((Ideal.Quotient.mk J).comp π.toRingHom).IsIntegralElem (Ideal.Quotient.mk J (Z+C l*W))) :
    ((Ideal.Quotient.mk J).comp π.toRingHom).Finite := by
  let q := Ideal.Quotient.mk J
  let f := q.comp π.toRingHom
  have zi : f.IsIntegralElem (q Z) := by simpa [q,f] using labels 0
  have sum : f.IsIntegralElem (q Z+q W) := by simpa [q,f] using labels 1
  have wi : f.IsIntegralElem (q W) := by simpa using sum.sub f zi
  have constant (c : ℂ) : f.IsIntegralElem (q (C c)) := by
    have eqn : q (C c)=f (C c) := congrArg q (π.commutes c).symm
    rw [eqn]; exact f.isIntegralElem_map
  have integralX (j) : f.IsIntegralElem (q (X j)) := by
    rw [chart j,map_add,map_add,map_mul,map_mul]
    exact ((f.isIntegralElem_map (x := G j)).add f (zi.mul f (constant _))).add f (wi.mul f (constant _))
  apply RingHom.finite_iff_isIntegral_and_finiteType.mpr
  constructor
  · intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    change f.IsIntegralElem (q a)
    induction a using MvPolynomial.induction_on with
    | C c => exact constant c
    | add a b ha hb => rw [map_add]; exact ha.add f hb
    | mul_X a j ha => rw [map_mul]; exact ha.mul f (integralX j)
  · have eqn : f.comp (C : ℂ →+* A₂)=algebraMap ℂ (A₄ ⧸ J) := by ext c; exact congrArg q (π.commutes c)
    apply RingHom.FiniteType.of_comp_finiteType (f := (C : ℂ →+* A₂))
    rw [show (q.comp π.toRingHom)=f from rfl,eqn]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- Parallel translates in the original five coordinates. The two
intercepts vary polynomially, the two points at infinity stay fixed,
and the zero intercepts recover the actual marked plane. -/
theorem fibreCentreParallelCoordinates (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) :
    let π := fibreCentreInterceptMap k h c b d
    let Y : Fin 5 → A₄ := i.insertNth 1 X
    let z (r : Fin 2) : A₄ := X (k.succAbove (h.succAbove r))
    let B := fibreCentreSliceBasis i k h c b d
    ∃ (G : Fin 5 → A₂) (v w : Fin 5 → ℂ),
      (∀ j,Y j=π (G j)+z 0*C (v j)+z 1*C (w j)) ∧ v i=0 ∧ w i=0 ∧
      (∀ l : ℂ,w-l • v≠0) ∧ fibreCentreMinors v w=fibreCentrePlaneMinor B 1 2 ∧
      (∀ j,eval (0 : Fin 2 → ℂ) (G j)=B 0 j) ∧ (∀ j,B 1 j= -v j) ∧ (∀ j,B 2 j= -w j) := by
  intro π Y z basis
  let G : Fin 5 → A₂ := i.insertNth 1 (k.insertNth (X 0+C c+C (b h)*X 1) (h.insertNth (X 1) 0))
  let s (r : Fin 2) : Fin 5 → ℂ := i.insertNth 0 (k.insertNth (b (h.succAbove r)+b h*d r) (h.insertNth (d r) (Pi.single r 1)))
  have chart (j) : Y j=π (G j)+z 0*C (s 0 j)+z 1*C (s 1 j) := by
    cases j using Fin.succAboveCases i with
    | x => simp [Y,G,s]
    | p j =>
      cases j using Fin.succAboveCases k with
      | x =>
        simp only [Y,G,s,π,z,fibreCentreInterceptMap,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same,
          map_add,map_mul,aeval_X,aeval_C,MvPolynomial.algebraMap_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
        rw [Fin.sum_univ_succAbove _ h]
        simp [Fin.sum_univ_two]
        ring
      | p a =>
        cases a using Fin.succAboveCases h with
        | x => simp [Y,G,s,π,z,fibreCentreInterceptMap,Fin.sum_univ_two]; ring
        | p a => fin_cases a <;> simp [Y,G,s,z]
  have B (r : Fin 2) (j) : fibreCentreSliceBasis i k h c b d r.succ j= -s r j := by
    cases j using Fin.succAboveCases i with
    | x => simp [fibreCentreSliceBasis,fibreCentrePlaneEmbedding,s]
    | p j =>
      cases j using Fin.succAboveCases k with
      | x =>
        simp only [fibreCentreSliceBasis,fibreCentrePlaneEmbedding,s,LinearMap.pi_apply,Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_same,LinearMap.add_apply,LinearMap.proj_apply,LinearMap.smul_apply,LinearMap.sum_apply,
          smul_eq_mul,Pi.single_apply]
        rw [Fin.sum_univ_succAbove _ h]
        fin_cases r <;> simp [Fin.sum_univ_two,Pi.single_apply]
      | p a =>
        cases a using Fin.succAboveCases h with
        | x => fin_cases r <;> simp [fibreCentreSliceBasis,fibreCentrePlaneEmbedding,s,Fin.sum_univ_two]
        | p a => fin_cases a <;> fin_cases r <;> simp [fibreCentreSliceBasis,fibreCentrePlaneEmbedding,s]
  have eqMin : fibreCentreMinors (s 0) (s 1)=fibreCentrePlaneMinor (fibreCentreSliceBasis i k h c b d) 1 2 := by
    funext u
    change _=fibreCentreSliceBasis _ _ _ _ _ _ (0:Fin 2).succ u.val.1 * fibreCentreSliceBasis _ _ _ _ _ _ (1:Fin 2).succ u.val.2 - _
    simp only [show (1:Fin 3)=(0:Fin 2).succ from rfl,show (2:Fin 3)=(1:Fin 2).succ from rfl,B,neg_mul_neg,fibreCentreMinors]
  refine ⟨G,s 0,s 1,chart,by simp [s],by simp [s],?_,eqMin,?_,B 0,B 1⟩
  · intro l eqn
    have atOne := congrFun eqn (i.succAbove (k.succAbove (h.succAbove 1)))
    simp [s] at atOne
  · intro j
    cases j using Fin.succAboveCases i with
    | x => simp [G,basis,fibreCentreSliceBasis,fibreCentrePlaneEmbedding]
    | p j =>
      cases j using Fin.succAboveCases k with
      | x => simp [G,basis,fibreCentreSliceBasis,fibreCentrePlaneEmbedding,Fin.sum_univ_succAbove _ h]
      | p j =>
        cases j using Fin.succAboveCases h with
        | x => simp [G,basis,fibreCentreSliceBasis,fibreCentrePlaneEmbedding]
        | p j => simp [G,basis,fibreCentreSliceBasis,fibreCentrePlaneEmbedding]

/-- The common no-infinity condition and projective Chow incidence imply
that the whole affine chart is finite over the two intercepts. This
constructs the family containing the possibly nonreduced marked fibre. -/
theorem fibreCentreFiniteChowProjection (I : Ideal A₅) [I.IsPrime] (P : Pl) (inc : fibreCentreLineIncidence I P)
    (e : ℕ) (hom : P.IsHomogeneous e) (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (away : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b) :
    let J := I.map (TauCeti.dehomogenize i).toRingHom
    ((Ideal.Quotient.mk J).comp (fibreCentreInterceptMap k h c b d).toRingHom).Finite := by
  intro J
  let π := fibreCentreInterceptMap k h c b d
  let Y : Fin 5 → A₄ := i.insertNth 1 X
  let z (r : Fin 2) : A₄ := X (k.succAbove (h.succAbove r))
  obtain ⟨G,v,w,chart,vi,wi,ind,eqMin,_⟩ := fibreCentreParallelCoordinates i k h c b d
  apply finiteChart J π (z 0) (z 1) (fun j => G (i.succAbove j)) (fun j => v (i.succAbove j))
    (fun j => w (i.succAbove j)) (fun j => by simpa only [Y,Fin.insertNth_apply_succAbove] using chart (i.succAbove j))
  apply fibreCentreChowProjectionIntegral I J P inc e hom π G Y (z 0) (z 1) v w chart
    Ideal.le_comap_map (i := i) (by simp [Y]) vi wi ind
  rw [eqMin]
  exact fibreCentreInfinityChowValue I P inc i k h c b d away

end
end SquareFreeQuintic
