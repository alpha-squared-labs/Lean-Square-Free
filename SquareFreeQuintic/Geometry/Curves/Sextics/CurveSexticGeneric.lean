/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticChange

/-! The fractional linear change on the generic function and both blocks. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The rational change of chart simultaneously reparametrizes the original
input and evaluates each affine polynomial block at the new transcendental
parameter. -/
theorem curveSexticGenericChange {L K : Type} [Field L] [NumberField L] [Field K] [Algebra ℂ K]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (G : CurveSexticProjectiveChart T D)
    (m : Matrix (Fin 2) (Fin 2) ℚ) (det : m 0 0*m 1 1-m 0 1*m 1 0≠0)
    (r : RatFunc ℚ) (time : G.equiv (TauCeti.ratFuncMapRingHom ℚ ℂ r)=D.n) :
    ∃ (E : RatFunc ℂ ≃ₐ[ℂ] K) (r' : RatFunc ℚ) (s v : K),
      E (TauCeti.ratFuncMapRingHom ℚ ℂ r')=D.n ∧ s≠0 ∧ v≠0 ∧
      ∀ k,Polynomial.aeval (E RatFunc.X) (curveSexticPullback m (G.left k))=s*D.a k ∧
        Polynomial.aeval (E RatFunc.X) (curveSexticPullback m (G.right k))=v*D.b k := by
  let z := (T.A⁻¹.map (algebraMap ℂ K)).mulVec D.a
  have param : G.equiv RatFunc.X=z G.i/z G.j := G.parameter
  have nz : z G.j≠0 := fun h => RatFunc.X_ne_zero (G.equiv.injective (by rw [param,h,div_zero,map_zero]))
  let a : ℂ := m 0 0
  let b : ℂ := m 0 1
  let c : ℂ := m 1 0
  let d : ℂ := m 1 1
  have dm : a*d-b*c≠0 := by dsimp only [a,b,c,d]; exact_mod_cast det
  let g := RatFunc.mobiusAutOf dm
  let E := g.symm.trans G.equiv
  let t := E RatFunc.X
  let S (i : Fin 2) : K := (m i 0:K)*t+(m i 1:K)
  have inner (w : ℂ) : E (RatFunc.C w)=algebraMap ℂ K w := by simpa only [RatFunc.algebraMap_eq_C] using E.commutes w
  have constant (i j : Fin 2) : E (RatFunc.C ((m i j:ℚ):ℂ))=(m i j:K) := by rw [inner]; simp
  have coord (i : Fin 2) : E (RatFunc.C ((m i 0:ℚ):ℂ)*RatFunc.X+RatFunc.C ((m i 1:ℚ):ℂ))=S i := by
    simp only [map_add,map_mul,constant,S,t]
  have dn : S 1≠0 := (coord 1).symm ▸ (map_ne_zero_iff E E.injective).mpr (RatFunc.mobiusOf_den_ne_zero dm)
  have ratio : S 0/S 1=z G.i/z G.j := calc
    _ = E (RatFunc.mobiusOf a b c d) := by rw [RatFunc.mobiusOf_def,map_div₀]; exact congrArg₂ (·/·) (coord 0).symm (coord 1).symm
    _ = G.equiv RatFunc.X := by rw [←RatFunc.mobiusAutOf_X dm]; exact congrArg G.equiv (g.symm_apply_apply RatFunc.X)
    _ = _ := param
  let s := S 1/z G.j
  have changeCoords : S=s • ![z G.i,z G.j] := by
    funext k; fin_cases k
    · change S 0=(S 1/z G.j)*z G.i
      field_simp [nz]
      linear_combination (div_eq_div_iff dn nz).mp ratio
    · change S 1=S 1/z G.j*z G.j
      rw [div_mul_cancel₀ _ nz]
  obtain ⟨u,nu,gen⟩ := G.generic
  have ns : s≠0 := div_ne_zero dn nz
  refine ⟨E,RatFunc.mobiusAutOf det r,s,s^4*u,?_,ns,mul_ne_zero (pow_ne_zero _ ns) nu,?_⟩
  · rw [curveRationalMobius]
    exact (congrArg G.equiv (g.symm_apply_apply _)).trans time
  · intro k
    rw [curveSexticPullbackEval,curveSexticPullbackEval]
    change MvPolynomial.aeval S (G.left k)=_ ∧ MvPolynomial.aeval S (G.right k)=_
    rw [changeCoords,(G.left_degree k).aeval_smul_of_algebra,(G.right_degree k).aeval_smul_of_algebra,
      pow_one,smul_eq_mul,smul_eq_mul,(gen k).1,(gen k).2,mul_assoc]
    exact ⟨rfl,rfl⟩

end
end SquareFreeQuintic
