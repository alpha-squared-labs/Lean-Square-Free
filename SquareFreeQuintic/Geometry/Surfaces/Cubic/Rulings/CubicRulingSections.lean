/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicRulingChart
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicRulingChart
import Mathlib.Tactic

/-! Specializing a ruling on the original cubic cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K] {x : Fin 5 → K}
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₂" => MvPolynomial (Fin 2) ℂ

/-- Every complex point on a specialized ruling lies on the original
projected surface, including the endpoint omitted from the affine chart. -/
theorem cubicRulingOnSurface (chart : CubicRulingChart x) (r s v : ℂ) :
    fibreCentreOnProjectedSurface x (fun i => s*(chart.A i).eval r+v*(chart.B i).eval r) := by
  intro F n hom zero
  let t := chart.t
  let u := chart.u
  let p (i : Fin 5) : A₂ :=
    Polynomial.aeval (X 0 : A₂) (chart.A i)+X 1*Polynomial.aeval (X 0 : A₂) (chart.B i)
  have gen : aeval (fun i => Polynomial.aeval t (chart.A i)+u*Polynomial.aeval t (chart.B i)) F=0 := by
    have h : x = chart.z • (fun i => Polynomial.aeval t (chart.A i)+u*Polynomial.aeval t (chart.B i)) :=
      funext chart.coordinates
    rw [h,hom.aeval_smul_of_algebra,smul_eq_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ chart.scale_ne)
  have val {E : Type} [CommRing E] [Algebra ℂ E] (b c : E) :
      aeval (![b,c] : Fin 2 → E) (aeval p F)=
        aeval (fun i => Polynomial.aeval b (chart.A i)+c*Polynomial.aeval b (chart.B i)) F := by
    rw [comp_aeval_apply]
    apply congrArg (fun y : Fin 5 → E => aeval y F)
    funext i
    simp [p,←Polynomial.aeval_algHom_apply]
  have atGeneric : aeval (![t,u] : Fin 2 → K) (aeval p F)=0 := (val t u).trans gen
  have ident : aeval p F=0 := chart.independent (atGeneric.trans (map_zero _).symm)
  have affine (w : ℂ) : aeval (fun i => (chart.A i).eval r+w*(chart.B i).eval r) F=0 := by
    have h := (val r w).symm.trans (congrArg (aeval (![r,w] : Fin 2 → ℂ)) ident)
    simpa [Polynomial.aeval_def] using h
  let G : Polynomial ℂ := aeval (fun i => Polynomial.C ((chart.A i).eval r)*Polynomial.X+
    Polynomial.C (v*(chart.B i).eval r)) F
  have ge (b : ℂ) : G.eval b=aeval (fun i => b*(chart.A i).eval r+v*(chart.B i).eval r) F := by
    change Polynomial.aeval b (aeval _ F)=_
    rw [comp_aeval_apply]
    simp only [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_self_apply,mul_comm]
  have all : G=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
    intro b hb
    have nz : b≠0 := hb
    have eqn : (fun i => b*(chart.A i).eval r+v*(chart.B i).eval r)=
        b • (fun i => (chart.A i).eval r+(v/b)*(chart.B i).eval r) := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp [nz]
    change G.eval b=0
    rw [ge,eqn,hom.aeval_smul_of_algebra,affine,smul_zero]
  rw [←ge,all,Polynomial.eval_zero]

/-- A coordinate pair with a zero-dimensional projective section cannot
annihilate both rows of any ruling. -/
theorem cubicRulingPairRowNonzero (chart : CubicRulingChart x)
    (i j : Fin 5) (h : affineDimension (fibreCentreSurfaceIdeal x⊔Ideal.span {X i,X j})≤1)
    (r : ℂ) :
    ((chart.A i).eval r≠0 ∨ (chart.B i).eval r≠0) ∨
      ((chart.A j).eval r≠0 ∨ (chart.B j).eval r≠0) := by
  by_contra! bad
  let a (k : Fin 5) := (chart.A k).eval r
  let b (k : Fin 5) := (chart.B k).eval r
  let f := (aeval (fun k => C (a k)*X 0+C (b k)*X 1) : A₅ →ₐ[ℂ] A₂)
  obtain ⟨l,m,nz⟩ := someMinor a b (chart.ruling_ne_zero r)
  let z := a l*b m-a m*b l
  let p : A₅ := C (z⁻¹)*(C (b m)*X l-C (b l)*X m)
  let q : A₅ := C (z⁻¹)*(C (a l)*X m-C (a m)*X l)
  have onP : f p=X 0 := by
    simp only [p,f,map_mul,map_sub,aeval_C,aeval_X,MvPolynomial.algebraMap_eq]
    have eqn : C (b m)*(C (a l)*X 0+C (b l)*X 1)-C (b l)*(C (a m)*X 0+C (b m)*X 1)=C z*(X 0 : A₂) := by
      simp only [z,map_sub,map_mul]
      ring
    rw [eqn,←mul_assoc,←map_mul,inv_mul_cancel₀ (show z≠0 from nz),map_one,one_mul]
  have onQ : f q=X 1 := by
    simp only [q,f,map_mul,map_sub,aeval_C,aeval_X,MvPolynomial.algebraMap_eq]
    have eqn : C (a l)*(C (a m)*X 0+C (b m)*X 1)-C (a m)*(C (a l)*X 0+C (b l)*X 1)=C z*(X 1 : A₂) := by
      simp only [z,map_sub,map_mul]
      ring
    rw [eqn,←mul_assoc,←map_mul,inv_mul_cancel₀ (show z≠0 from nz),map_one,one_mul]
  let g : A₂ →ₐ[ℂ] A₅ := aeval ![p,q]
  have comp : f.comp g=AlgHom.id ℂ A₂ := by
    apply algHom_ext
    intro k
    fin_cases k <;> simp [g,onP,onQ]
  have onto : Function.Surjective f := fun P => ⟨g P,DFunLike.congr_fun comp P⟩
  let J := RingHom.ker f
  let _ : J.IsPrime := RingHom.ker_isPrime _
  have dim : affineDimension J=2 := by
    let E := Ideal.quotientKerAlgEquivOfSurjective onto
    have rank : Algebra.trdeg ℂ (A₅ ⧸ J)=2 := by
      simpa only [J,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Cardinal.lift_id,
        Cardinal.lift_natCast,Fintype.card_fin,Nat.cast_ofNat] using E.trdeg_eq
    exact_mod_cast (hilbert_natDegree_eq_trdeg J _ (coordinateHilbert_eventually J)).trans rank
  have sub : fibreCentreSurfaceIdeal x≤J := by
    intro P hp
    change f P=0
    apply MvPolynomial.funext
    intro y
    change aeval y (f P)=aeval y 0
    rw [map_zero]
    have val : aeval y (f P)=aeval (fun k => y 0*a k+y 1*b k) P := by
      dsimp only [f]
      rw [comp_aeval_apply]
      simp only [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply,mul_comm]
    rw [val]
    conv_lhs => rw [←sum_homogeneousComponent P,map_sum]
    apply Finset.sum_eq_zero
    intro d _
    have hom := homogeneousComponent_isHomogeneous d P
    exact cubicRulingOnSurface chart r (y 0) (y 1) _ d hom
      ((fibreCentreSurfaceEquation x _ hom).mp (fibreCentreSurfaceHomogeneous x P hp d))
  have zi : f (X i)=0 := by simp [f,a,b,bad.1.1,bad.1.2]
  have zj : f (X j)=0 := by simp [f,a,b,bad.2.1,bad.2.2]
  have le : fibreCentreSurfaceIdeal x⊔Ideal.span {X i,X j}≤J := sup_le sub
    (Ideal.span_le.mpr (by rintro _ (rfl|⟨rfl⟩); exact zi; exact zj))
  have impossible := (fibreCentreQuotientDimension le).trans h
  omega

end
end SquareFreeQuintic
