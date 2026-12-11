/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreQuotientCharpoly
public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreFiniteCutoff
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Tactic

/-! Specialization of the multiplication characteristic polynomial of an affine plane section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

/-- Under approximation of the affine equations in the same sufficiently
large cutoff, multiplication by any fixed polynomial specializes with its
whole characteristic polynomial. No reducedness of the special algebra is required. -/
theorem fibreCentreSliceCharpolyLimit (I : ℕ → Ideal A) (J : Ideal A)
    [∀ n,Module.Finite ℂ (A ⧸ I n)] [Module.Finite ℂ (A ⧸ J)]
    (size : ∀ n,Module.finrank ℂ (A ⧸ I n)=Module.finrank ℂ (A ⧸ J))
    (approx : ∀ᶠ d : ℕ in atTop,∀ p∈J,p.totalDegree≤d → ∃ u : ℕ → A,
      (∀ n,u n∈I n ∧ (u n).totalDegree≤d) ∧ ∀ j,Tendsto (fun n => (u n).coeff j) atTop (𝓝 (p.coeff j)))
    (h : A) (k : ℕ) :
    Tendsto (fun n => (Algebra.lmul ℂ (A ⧸ I n) (Ideal.Quotient.mk (I n) h)).charpoly.coeff k) atTop
      (𝓝 ((Algebra.lmul ℂ (A ⧸ J) (Ideal.Quotient.mk J h)).charpoly.coeff k)) := by
  classical
  let e := Module.finrank ℂ (A ⧸ J)
  obtain ⟨d,hd,ap⟩ := ((eventually_ge_atTop (h.totalDegree+e)).and approx).exists
  have ed : e≤d := (Nat.le_add_left ..).trans hd
  let E := ↥(totalSpace (σ := Fin r) (K := ℂ) d)
  let ι := {j : Fin r →₀ ℕ // j.degree≤d}
  let T : E ≃ₗ[ℂ] (ι → ℂ) := (LinearEquiv.ofEq _ _ (restrictTotalDegree_eq_restrictSupport (Fin r) ℂ d).symm).trans
    (basisRestrictTotalDegree (Fin r) ℂ d).equivFun
  have coord (p : E) (a : ι) : T p a=p.val.coeff a.val := basisRestrictTotalDegree_repr_apply .. 
  let π (K : Ideal A) := Ideal.Quotient.mkₐ ℂ K
  let fn (K : Ideal A) := ((π K).toLinearMap.domRestrict (totalSpace d)).comp T.symm.toLinearMap
  let B := Module.finBasis ℂ (A ⧸ J)
  let b := Pi.basisFun ℂ (Fin e)
  let q := B.equivFun.toLinearMap.comp (fn J)
  choose p rep using fun j => fibreCentreFiniteCutoff J e le_rfl (B j)
  let v (j : Fin e) : E := ⟨(p j).val,mem_totalSpace.mpr ((mem_totalSpace.mp (p j).property).trans ed)⟩
  let s := b.constr ℂ (fun j => T (v j))
  have sec : ∀ z,q (s z)=z := by
    have eqn : q.comp s=LinearMap.id := by
      apply b.ext
      intro j
      change q (s (b j))=b j
      rw [show s (b j)=T (v j) from b.constr_basis ..]
      change B.equivFun (π J ((T.symm (T (v j))).val))=b j
      rw [T.symm_apply_apply,show π J (v j).val=B j from rep j]
      funext i
      simp [b,Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
    exact fun z => DFunLike.congr_fun eqn z
  have ker (z : ι → ℂ) (hz : q z=0) :
      ∃ u : ℕ → (ι → ℂ),(∀ n,fn (I n) (u n)=0) ∧ Tendsto u atTop (𝓝 z) := by
    have mem : (T.symm z).val∈J := Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff B.equivFun B.equivFun.injective).mp hz)
    obtain ⟨u,rel,lim⟩ := ap _ mem (mem_totalSpace.mp (T.symm z).property)
    let U (n : ℕ) : E := ⟨u n,mem_totalSpace.mpr (rel n).2⟩
    refine ⟨fun n => T (U n),fun n => ?_,tendsto_pi_nhds.mpr fun j => ?_⟩
    · change π (I n) (T.symm (T (U n))).val=0
      rw [T.symm_apply_apply]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (rel n).1
    · have hj := (coord (T.symm z) j).symm.trans (congrFun (T.apply_symm_apply z) j)
      simpa only [coord,U,hj] using lim j.val
  let w (j : Fin e) : E := ⟨h*(p j).val,mem_totalSpace.mpr ((totalDegree_mul ..).trans
    ((Nat.add_le_add_left (mem_totalSpace.mp (p j).property) _).trans hd))⟩
  let op (K : Ideal A) := Algebra.lmul ℂ (A ⧸ K) (π K h)
  have act (K : Ideal A) (j : Fin e) : op K (fn K (s (b j)))=fn K (T (w j)) := by
    rw [show s (b j)=T (v j) from b.constr_basis ..]
    change π K h*π K ((T.symm (T (v j))).val)=π K ((T.symm (T (w j))).val)
    rw [T.symm_apply_apply,T.symm_apply_apply]; exact (map_mul ..).symm
  have out := fibreCentreQuotientCharpoly (fun n => A ⧸ I n) (fun n => fn (I n))
    (fun n => (fibreCentreFiniteCutoff (I n) d ((size n).le.trans ed)).comp T.symm.surjective)
    (fun n => (size n).trans (Fintype.card_fin e).symm) q s sec ker (fun n => op (I n))
    (fun j => T (w j)) (fun n => act (I n)) k
  have matrix : (Matrix.of fun i j => q (T (w j)) i)=LinearMap.toMatrix B B (op J) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (fn J (T (w j))) i=B.repr (op J (B j)) i
    rw [←act,show fn J (s (b j))=B j from by
      rw [show s (b j)=T (v j) from b.constr_basis ..]
      change π J ((T.symm (T (v j))).val)=_; rw [T.symm_apply_apply]; exact rep j]
  rwa [matrix,LinearMap.charpoly_toMatrix] at out

end
end SquareFreeQuintic
