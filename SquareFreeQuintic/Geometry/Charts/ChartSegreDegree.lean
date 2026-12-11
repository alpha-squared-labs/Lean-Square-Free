/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartBranchSection
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay

/-! Transferring the affine degree budget of a parent to its Segre degree. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Filter Submodule OAI.QuarticPowerFree
open scoped Topology
noncomputable section

/-- Each (l,s)-monomial of the five-coordinate branch lifts, up to fixed
projective scales, to an affine section of total degree at most l+s. -/
theorem chartBranchHilbertBound (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)))
    (a b : Fin 5 → MvPolynomial (Fin 8) ℂ) (da : ∀ i,(a i).totalDegree≤1) (db : ∀ i,(b i).totalDegree≤1)
    (u v : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)) (nu : u≠0) (nv : v≠0)
    (left : ∀ i,aeval (genericPoint I) (a i)=u*D.a i) (right : ∀ i,aeval (genericPoint I) (b i)=v*D.b i)
    (l s : ℕ) :
    biHilbert D.a D.b l s ≤ Module.finrank ℂ ((totalSpace (l+s)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) := by
  let A := MvPolynomial (Fin 8) ℂ ⧸ I
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := IsScalarTower.toAlgHom ℂ A (FractionRing A)
  rw [←biHilbertScaledImage f (IsFractionRing.injective A _) (q ∘ a) (q ∘ b) D.a D.b u v nu nv
    (fun i => by simpa only [f,q,A,Function.comp_apply,AlgHom.comp_apply,aeval_genericPoint] using left i)
    (fun i => by simpa only [f,q,A,Function.comp_apply,AlgHom.comp_apply,aeval_genericPoint] using right i)]
  let _ := totalSpace_finite (K := ℂ) (n := 8) (l+s)
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,j,hl,hs,rfl⟩
  refine ⟨∏ k,(a k)^(i k)*(b k)^(j k),mem_totalSpace.mpr ?_,by simp [q]⟩
  refine (totalDegree_finsetProd ..).trans ?_
  rw [←hl,←hs,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  refine (totalDegree_mul ..).trans (add_le_add ((totalDegree_pow ..).trans ?_) ((totalDegree_pow ..).trans ?_))
  · simpa using Nat.mul_le_mul_left (i k) (da k)
  · simpa using Nat.mul_le_mul_left (j k) (db k)

/-- If the tree parent has dimension r, the Segre degree of its branch is
at most 2^r times its affine degree. Both bounds precede the determinant degree. -/
theorem chartBranchSegreDegree (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)))
    (a b : Fin 5 → MvPolynomial (Fin 8) ℂ) (da : ∀ i,(a i).totalDegree≤1) (db : ∀ i,(b i).totalDegree≤1)
    (u v : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)) (nu : u≠0) (nv : v≠0)
    (left : ∀ i,aeval (genericPoint I) (a i)=u*D.a i) (right : ∀ i,aeval (genericPoint I) (b i)=v*D.b i)
    (r : ℕ) (dim : affineDimension I=r) (d : ℕ → ℕ) (mixed : MixedDegrees D r d) :
    mixedVolume r d 1 1 ≤ 2^r*(affineDegree I:ℝ) := by
  let P := coordinateHilbert I
  have top : P.natDegree=r := dim
  have lim := polynomial_coefficient_limit P r top.le
  have large : Tendsto (fun m : ℕ => m+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right m m) tendsto_id
  have cont := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  have upper := (cont.continuousAt.tendsto.comp (lim.comp large)).const_mul ((2:ℝ)^r*(r.factorial:ℝ))
  have lower := mixed 1 1 (by decide) (by decide)
  have compare := chartBranchHilbertBound I D a b da db u v nu nv left right
  have h := le_of_tendsto_of_tendsto lower upper (by
    filter_upwards [large.eventually (coordinateHilbert_eventually I)] with m hm
    have qle : (biHilbert D.a D.b m m:ℚ)≤(Module.finrank ℂ ((totalSpace (m+m)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap):ℚ) := by exact_mod_cast compare m m
    rw [hm] at qle
    have le : (biHilbert D.a D.b m m:ℝ)≤((P.eval (m+m:ℕ):ℚ):ℝ) := by exact_mod_cast qle
    dsimp only [Function.comp_apply]
    simp only [one_mul,Nat.cast_add,Rat.cast_div,Rat.cast_pow]
    calc
      _ ≤ (r.factorial:ℝ)*((P.eval (m+m:ℕ):ℚ):ℝ)/(m:ℝ)^r := by gcongr
      _ = _ := by push_cast; rw [show (m:ℝ)+(m:ℝ)=2*m by ring,mul_pow]; field_simp)
  simpa [P,affineDegree,dim,mul_assoc] using h

end
end SquareFreeQuintic
