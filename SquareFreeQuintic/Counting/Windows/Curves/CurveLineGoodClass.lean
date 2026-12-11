/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveLineMinor
public import SquareFreeQuintic.Counting.Patches.ProjectiveResidues

/-! Good-prime recovery of the original parameter throughout a linear-block curve. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The primitive representative of an actual row divides every integral lift
of the linear system in its rational direction, including at content primes. -/
private theorem primitiveRowScale (U : Fin 5 → MvPolynomial (Fin 2) ℤ)
    (F : Fin 5 → MvPolynomial (Fin 2) ℂ) (c k : ℂ)
    (lift : ∀ i,map (Int.castRingHom ℂ) (U i)=C c*F i) (v : Fin 5 → ℤ) (s t : ℤ)
    (row : ∀ i,(v i:ℂ)=k*eval ![(s:ℂ),(t:ℂ)] (F i))
    (e : Fin 5 ≃ Fin 5) (a : PrimitiveGridBlock) (orig : ∃ g : ℤ,g≠0 ∧ ∀ i,v (e i)=g*a.val i) :
    ∃ h : ℤ,∀ i,eval ![s,t] (U (e i))=h*a.val i := by
  obtain ⟨g,ng,coords⟩ := orig
  have cross := curveIntegralRowCross U F v s t c k lift row
  apply Exists.imp _ (curveIntegralProjectiveScale (fun i => eval ![s,t] (U (e i))) a.val ?_)
  · intro h all i
    simpa only [a.property,one_mul] using all i
  · intro i j
    apply mul_left_cancel₀ ng
    have h := cross (e j) (e i)
    rw [coords,coords] at h
    linear_combination h

/-- One bounded nonzero integer, chosen before the primes, controls the
parameter determinants of all pairs in every actual biprojective residue class. -/
theorem curveLineGoodClass {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (θ : 𝓞 L) (μ m : ℕ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ) {b : ℕ} (F : CurveParameterForms 1 b)
    (H : ℝ) {condition : MvPolynomial (Fin 2) ℤ → Prop}
    (cert : CurveDivisorCertificate T θ μ m ℓ C₀ F H condition) :
    ∃ D : ℤ,D≠0 ∧ |(D:ℝ)|≤2*(integralKernelHeight (5*(1+1)) (2*H^(1+1)))^2 ∧
      ∀ (S : Finset ℕ), (∀ p∈S,p.Prime) → ∀ (e : Fin 5 ≃ Fin 5)
      (u v : ℕ×ℕ) (r : CurveParameterRow T θ μ m F H u) (s : CurveParameterRow T θ μ m F H v)
      (a b : PrimitiveGridBlock × PrimitiveGridBlock), pairedResidueClass S a b →
      (∃ g : ℤ,g≠0 ∧ ∀ i,T.coord r.α (e i)=g*a.1.val i) →
      (∃ g : ℤ,g≠0 ∧ ∀ i,T.coord s.α (e i)=g*b.1.val i) →
      ((∏ p∈S,p : ℕ):ℤ) ∣ D*(r.s*s.t-r.t*s.s) := by
  obtain ⟨U,V,x,y,RA,RB,nx,_,lift,_,size,_⟩ := cert
  have hom (i) : (U i).IsHomogeneous 1 := by
    have h : (map (Int.castRingHom ℂ) (U i)).IsHomogeneous 1 := lift i ▸ (F.left_degree i).C_mul x
    intro k nz
    apply h
    rw [coeff_map]
    change (((U i).coeff k : ℤ) : ℂ)≠0
    exact_mod_cast nz
  have free (z : Fin 2 → ℂ) (nz : z≠0) : ∃ i,aeval z (U i)≠0 := by
    obtain ⟨i,hit⟩ := F.left_free z nz
    refine ⟨i,?_⟩
    change eval₂ (Int.castRingHom ℂ) z (U i)≠0
    rw [←eval_map,lift,map_mul,eval_C]
    exact mul_ne_zero nx hit
  obtain ⟨i,j,D,live,bound,id⟩ := curveLineParameterMinor U _ hom free (fun i j => (size i j).1)
  refine ⟨D,live,bound,?_⟩
  intro S prime e u v r s a b residue ra sb
  obtain ⟨g,rg⟩ := primitiveRowScale U F.left _ _ lift _ _ _ r.left e a.1 ra
  obtain ⟨h,sh⟩ := primitiveRowScale U F.left _ _ lift _ _ _ s.left e b.1 sb
  have rv (k) := rg (e.symm k)
  have sv (k) := sh (e.symm k)
  simp only [Equiv.apply_symm_apply] at rv sv
  rw [←id,rv,sv,rv,sv,Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro p hp q hq ne
    exact ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne).isCoprime
  · intro p mem
    let : Fact p.Prime := ⟨prime p mem⟩
    have same := congrArg Prod.fst (residue p mem (prime p mem))
    obtain ⟨z,eqn⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp same
    have equal (l) : z*(b.1.val l:ZMod p)=(a.1.val l:ZMod p) := congrFun eqn l
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [←equal,←equal]
    ring

/-- On a fixed divisor slice the primitive parameter determinant differs from
the difference of the free parameters by the fixed signed divisor alone. -/
theorem curvePoleParameterCongruence (q D M A B C E z t v : ℤ)
    (det : A*E-B*C=1) (divides : z∣M) (good : IsCoprime q (D*M))
    (cross : q∣D*((E*z-B*v)*(-C*z+A*t)-(-C*z+A*v)*(E*z-B*t))) : q∣t-v := by
  have id : (E*z-B*v)*(-C*z+A*t)-(-C*z+A*v)*(E*z-B*t)=z*(t-v) := by
    linear_combination z*(t-v)*det
  rw [id] at cross
  exact ((good.of_isCoprime_of_dvd_right (dvd_mul_left M D)).of_isCoprime_of_dvd_right divides).dvd_of_dvd_mul_left
    ((good.of_isCoprime_of_dvd_right (dvd_mul_right D M)).dvd_of_dvd_mul_left cross)

end
end SquareFreeQuintic
