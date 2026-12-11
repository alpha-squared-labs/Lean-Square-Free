/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Identification of a cone component containing a
fixed coordinate line in the moving surface limit. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section

/-- Pullback to the plane spanned by the point `o` and the axes `i,j`,
using three homogeneous parameters. -/
def fibreCentrePlaneParam (o : Fin 5 → ℂ) (i j : Fin 5) :
    MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  aeval fun a => C (o a)*X 0 + (if a=i then X 1 else 0) + (if a=j then X 2 else 0)

/-- The plane parameterization is a closed embedding: a coordinate outside
the given line recovers the parameter at the centre. -/
theorem fibreCentrePlaneParamSurjective (o : Fin 5 → ℂ) (unit : ∀ k,o k≠0)
    (i j : Fin 5) (ne : i≠j) : Function.Surjective (fibreCentrePlaneParam o i j) := by
  classical
  have spare : ∀ a b : Fin 5, ∃ c : Fin 5, c≠a ∧ c≠b := by decide
  obtain ⟨k,ki,kj⟩ := spare i j
  let f := fibreCentrePlaneParam o i j
  let U : MvPolynomial (Fin 5) ℂ := C ((o k)⁻¹)*X k
  have first : f U = X 0 := by
    have coord : f (X k) = C (o k)*X 0 := by simp [f,fibreCentrePlaneParam,ki,kj]
    rw [show U=C ((o k)⁻¹)*X k from rfl,map_mul,coord,show f (C ((o k)⁻¹))=C ((o k)⁻¹) from f.commutes _,
      ←mul_assoc,←map_mul,inv_mul_cancel₀ (unit k),map_one,one_mul]
  let g := aeval (R := ℂ) ![U,X i-C (o i)*U,X j-C (o j)*U]
  have split : f.comp g = AlgHom.id ℂ _ := by
    apply algHom_ext
    intro l
    have fi : f (X i) = C (o i)*X 0 + X 1 := by simp [f,fibreCentrePlaneParam,ne]
    have fj : f (X j) = C (o j)*X 0 + X 2 := by simp [f,fibreCentrePlaneParam,ne.symm]
    fin_cases l <;> simp [g,AlgHom.comp_apply,first,fi,fj,show ∀ a : ℂ, f (C a)=C a from fun a => f.commutes a]
  exact fun p => ⟨g p,DFunLike.congr_fun split p⟩

/-- If an irreducible projective surface is a cone at `o` and contains
the coordinate line `ij`, its homogeneous ideal is the plane ideal.
Dimension three here is the dimension of the affine cone. -/
theorem fibreCentreConeComponent (o : Fin 5 → ℂ) (unit : ∀ k,o k≠0) (i j : Fin 5) (ne : i≠j)
    (I : Ideal (MvPolynomial (Fin 5) ℂ)) [I.IsPrime] (dim : affineDimension I=3)
    (line : ∀ b c : ℂ, ∀ p∈I, aeval (fun k => (if k=i then b else 0)+(if k=j then c else 0)) p=0)
    (cone : ∀ x : Fin 5 → ℂ, (∀ p∈I, aeval x p=0) → ∀ a : ℂ, ∀ p∈I, aeval (fun k => a*o k+x k) p=0) :
    I = RingHom.ker (fibreCentrePlaneParam o i j) := by
  let f := fibreCentrePlaneParam o i j
  let J := RingHom.ker f
  have inside : I≤J := by
    intro p hp
    change f p=0
    apply MvPolynomial.funext
    intro t
    change aeval t (f p)=_
    rw [map_zero]
    dsimp only [f,fibreCentrePlaneParam]
    rw [comp_aeval_apply]
    convert cone _ (line (t 1) (t 2)) (t 0) p hp using 2
    congr 1
    funext k
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp [hi,hj,ne,ne.symm,mul_comm]
  let E := Ideal.quotientKerAlgEquivOfSurjective (fibreCentrePlaneParamSurjective o unit i j ne)
  let : J.IsPrime := RingHom.ker_isPrime _
  have rank : Algebra.trdeg ℂ (MvPolynomial (Fin 5) ℂ ⧸ J)=3 := by
    simpa only [J,f,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Cardinal.lift_id,Cardinal.lift_natCast,Fintype.card_fin, Nat.cast_ofNat] using E.trdeg_eq
  have size : affineDimension J=3 := by
    exact_mod_cast (hilbert_natDegree_eq_trdeg J _ (coordinateHilbert_eventually J)).trans rank
  exact prime_same_dimension_eq (h := 2) I J inside dim size

end
end SquareFreeQuintic
