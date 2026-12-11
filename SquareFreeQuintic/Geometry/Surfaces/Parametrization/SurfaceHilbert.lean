/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertCoordinates
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterDegree
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceBaseInterpolation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! The bihomogeneous coordinate spans on the explicit parameter surface. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
open scoped Topology
noncomputable section

/-- Injective evaluation of the bivariate coordinate ring on two successive
transcendental parameters. -/
theorem diagonalSurfaceEvaluation {K : Type*} [Field K] [Algebra ℂ K] (n v : K)
    (hn : Transcendental ℂ n) (hv : Transcendental (IntermediateField.adjoin ℂ {n}) v) :
    ∃ f : ℂ[X][X] →ₐ[ℂ] K, Function.Injective f ∧ f (C X) = n ∧ f X = v := by
  let E := IntermediateField.adjoin ℂ {n}
  let t := IntermediateField.AdjoinSimple.gen ℂ n
  let i := (aeval (R := ℂ) t).toRingHom
  have tr : Transcendental ℂ t := (transcendental_algebraMap_iff (R := ℂ) (A := K) (algebraMap E K).injective).mp hn
  let f := (aeval (R := E) v).toRingHom.comp (mapRingHom i)
  have fi : Function.Injective f := (transcendental_iff_injective.mp hv).comp
    (Polynomial.map_injective _ (transcendental_iff_injective.mp tr))
  let g : ℂ[X][X] →ₐ[ℂ] K := { f with
    commutes' := fun c => by
      change f (C (C c)) = _
      simp [f,i] }
  refine ⟨g,fi,?_,?_⟩
  · change f (C X) = n
    simp [f,i,t]
  · change f X = v
    simp [f]

private theorem surfaceForm_ne_zero {k : Type*} [Field k] (A B : Fin 5 → k)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (i : Fin 5) :
    C (A i) + C (B i)*X ≠ 0 := by
  intro h
  obtain ⟨j,hj⟩ := exists_ne i
  apply det i j hj.symm
  have a := congrArg (fun p : k[X] => p.coeff 0) h
  have b := congrArg (fun p : k[X] => p.coeff 1) h
  simp at a b
  simp [a,b]

/-- The five products of four distinct binary linear forms are independent,
also when one of the five roots lies at infinity on the chosen chart. -/
theorem diagonalOmittedProducts {k : Type*} [Field k] (A B : Fin 5 → k)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) :
    LinearIndependent k (fun i => ∏ h ∈ Finset.univ.erase i, (C (A h)+C (B h)*X)) := by
  classical
  let u (i : Fin 5) : k[X] := C (A i) + C (B i)*X
  let p (i : Fin 5) := ∏ j ∈ Finset.univ.erase i, u j
  apply Fintype.linearIndependent_iff.mpr
  intro c rel i
  change ∑ j, c j • p j = 0 at rel
  have finiteRoot (i : Fin 5) (bi : B i ≠ 0) : c i = 0 := by
    let x := -(A i)/B i
    have own : (u i).eval x = 0 := by simp [u,x]; field_simp; ring
    have other (j : Fin 5) (ne : j ≠ i) : (u j).eval x ≠ 0 := by
      intro zero
      apply det j i ne
      simp only [u,eval_add,eval_C,eval_mul,eval_X,x] at zero
      field_simp [bi] at zero
      linear_combination zero
    have nz : (p i).eval x ≠ 0 := by
      simpa only [p,eval_prod] using Finset.prod_ne_zero_iff.mpr
        (fun j (hj : j ∈ Finset.univ.erase i) => other j (Finset.mem_erase.mp hj).1)
    have vanish (j : Fin 5) (ne : j ≠ i) : (p j).eval x = 0 := by
      simp only [p,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase_of_ne_of_mem ne.symm (Finset.mem_univ _)) own
    have evaluated := congrArg (Polynomial.eval x) rel
    simp only [eval_finsetSum,eval_smul,eval_zero,smul_eq_mul] at evaluated
    rw [Finset.sum_eq_single i (fun j _ ne => by rw [vanish j ne,mul_zero]) (by simp)] at evaluated
    exact (mul_eq_zero.mp evaluated).resolve_right nz
  by_cases bi : B i ≠ 0
  · exact finiteRoot i bi
  · have z := not_ne_iff.mp bi
    have away (j : Fin 5) (ne : j ≠ i) : c j = 0 :=
      finiteRoot j (fun zz => det j i ne (by simp [z,zz]))
    rw [Finset.sum_eq_single i (fun j _ ne => by rw [away j ne,zero_smul]) (by simp)] at rel
    exact (smul_eq_zero.mp rel).resolve_right (Finset.prod_ne_zero_iff.mpr
      (fun j _ => surfaceForm_ne_zero A B det j))

/-- All linear relations in the first mixed bidegree are diagonal. The two
scalar equations on the diagonal are the constant and linear coefficients
of the original pencil of binary forms. -/
theorem diagonalProductRelations (θ A B : Fin 5 → ℂ) (hθ : Function.Injective θ)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (c : Fin 5 → Fin 5 → ℂ) :
    let S := diagonalSurfaceSections θ A B
    (∑ j, ∑ i, c i j • (S.1 i*S.2 j)) = 0 ↔
      (∀ i j, i ≠ j → c i j = 0) ∧ (∑ i, c i i*A i) = 0 ∧ (∑ i, c i i*B i) = 0 := by
  classical
  intro S
  let u (i : Fin 5) : ℂ[X] := C (A i)+C (B i)*X
  let q (i : Fin 5) : ℂ[X][X] := C X - C (C (θ i))
  let v (i : Fin 5) : ℂ[X][X] := C (C (A i))+C (C (B i))*X
  let common := (∏ h, q h)*(∏ h, v h)
  have vn (i : Fin 5) : v i ≠ 0 := by
    have eqn : v i = (u i).map (C : ℂ →+* ℂ[X]) := by simp [u,v]
    rw [eqn]; exact (Polynomial.map_ne_zero_iff C_injective).mpr (surfaceForm_ne_zero A B det i)
  have qn (i : Fin 5) : q i ≠ 0 := by
    simpa only [q,← map_sub] using (C_ne_zero.mpr (X_sub_C_ne_zero (θ i)) : C (X-C (θ i)) ≠ (0:ℂ[X][X]))
  have cn : common ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => qn i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => vn i))
  have coords (i j : Fin 5) : S.1 i*S.2 j =
      (q i * ∏ h ∈ Finset.univ.erase i, v h)*(v j^2 * ∏ h ∈ Finset.univ.erase j, q h) := by
    simp only [S,diagonalSurfaceSections,surfaceClearedRatios,q,v]
  have diag (i : Fin 5) : S.1 i*S.2 i = common*v i := by
    rw [coords,show common = (q i * ∏ h ∈ Finset.univ.erase i, q h) *
        (v i * ∏ h ∈ Finset.univ.erase i, v h) by
      simp [common,Finset.mul_prod_erase _ _ (Finset.mem_univ _)]]
    ring
  have diagSum (off : ∀ i j, i ≠ j → c i j = 0) :
      (∑ j, ∑ i, c i j • (S.1 i*S.2 j)) =
        common*(C (C (∑ i, c i i*A i)) + C (C (∑ i, c i i*B i))*X) := by
    have row (j : Fin 5) : (∑ i, c i j • (S.1 i*S.2 j)) = common*(c j j • v j) := by
      rw [Finset.sum_eq_single j (fun i _ ne => by rw [off i j ne,zero_smul]) (by simp),diag, mul_smul_comm]
    simp_rw [row,← Finset.mul_sum]
    congr 1
    simp only [v,smul_add,← smul_mul_assoc,Polynomial.smul_C,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.sum_mul,← map_sum]
  constructor
  · intro rel
    have off (i j : Fin 5) (ne : i ≠ j) : c i j = 0 := by
      let f := Polynomial.mapRingHom (evalRingHom (θ j))
      have fq (h : Fin 5) : f (q h) = C (θ j - θ h) := by simp [f,q]
      have fv (h : Fin 5) : f (v h) = u h := by simp [f,v,u]
      have fj (k : Fin 5) (nk : k ≠ j) : f (S.2 k) = 0 := by
        change f (v k^2 * ∏ h ∈ Finset.univ.erase k, q h) = 0
        rw [map_mul,map_prod,Finset.prod_eq_zero (i := j) (Finset.mem_erase_of_ne_of_mem nk.symm (Finset.mem_univ _))
          (by simp [fq]),mul_zero]
      let d := (u j)^2 * ∏ h ∈ Finset.univ.erase j, C (θ j-θ h)
      have dn : d ≠ 0 := mul_ne_zero (pow_ne_zero _ (surfaceForm_ne_zero A B det j))
        (Finset.prod_ne_zero_iff.mpr fun k hk => C_ne_zero.mpr (sub_ne_zero.mpr
          (hθ.ne (Finset.mem_erase.mp hk).1.symm)))
      have evaluateTerm (a : ℂ) (p : ℂ[X][X]) : f (a • p) = a • f p := by
        simp [Algebra.smul_def, Polynomial.algebraMap_apply, f]
      have image := congrArg f rel
      simp only [map_sum,map_zero,evaluateTerm,map_mul] at image
      rw [Finset.sum_eq_single j (fun k _ nk => by simp only [fj k nk,mul_zero,smul_zero,Finset.sum_const_zero])
        (by simp)] at image
      have evala (k : Fin 5) : f (S.1 k) = C (θ j-θ k) * ∏ h ∈ Finset.univ.erase k, u h := by
        change f (q k * ∏ h ∈ Finset.univ.erase k, v h) = _
        rw [map_mul,map_prod,fq]; simp only [fv]
      have evalb : f (S.2 j) = d := by
        change f (v j^2 * ∏ h ∈ Finset.univ.erase j, q h) = _
        simp only [d,map_mul,map_pow,map_prod,fv,fq]
      have zero : ∑ k, (c k j*(θ j-θ k)) • (∏ h ∈ Finset.univ.erase k, u h) = 0 := by
        apply mul_right_cancel₀ dn
        rw [zero_mul,Finset.sum_mul,← image]
        apply Finset.sum_congr rfl
        intro k _
        rw [evala,evalb,← smul_smul,smul_mul_assoc,Polynomial.smul_eq_C_mul (θ j-θ k)]
      exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp (diagonalOmittedProducts A B det) _ zero i)).resolve_right
        (sub_ne_zero.mpr (hθ.ne ne.symm))
    rw [diagSum off] at rel
    have van := (mul_eq_zero.mp rel).resolve_left cn
    have a := congrArg (fun p : ℂ[X][X] => p.coeff 0) van
    have b := congrArg (fun p : ℂ[X][X] => p.coeff 1) van
    exact ⟨off,by simpa only [coeff_add,coeff_C_zero,coeff_mul_X_zero,add_zero,coeff_zero,C_eq_zero] using a,
      by simpa only [coeff_add,coeff_C_succ,coeff_mul_X,coeff_C_zero,zero_add,coeff_zero,C_eq_zero] using b⟩
  · rintro ⟨off,a,b⟩
    simp [diagSum off,a,b]

private theorem biMonomials_one_one {R : Type*} [CommSemiring R] (a b : Fin 5 → R) :
    biMonomialValues a b 1 1 = Set.range (fun z : Fin 5 × Fin 5 => a z.2*b z.1) := by
  classical
  have one (I : Fin 5 → ℕ) (h : ∑ i, I i = 1) :
      ∃ j, I = fun i => if i = j then 1 else 0 := by
    obtain ⟨j,pos⟩ : ∃ j, I j ≠ 0 := by
      by_contra! z
      simp [z] at h
    have part := Finset.sum_erase_add Finset.univ I (Finset.mem_univ j)
    rw [h] at part
    have rest : ∑ i ∈ Finset.univ.erase j, I i = 0 := by omega
    refine ⟨j,funext fun i => ?_⟩
    split_ifs with eqn
    · subst i; omega
    · exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp rest i
        (Finset.mem_erase_of_ne_of_mem eqn (Finset.mem_univ _))
  have term (j k : Fin 5) : (∏ i, a i ^ (if i = j then 1 else 0 : ℕ) *
      b i ^ (if i = k then 1 else 0 : ℕ)) = a j*b k := by
    rw [Finset.prod_mul_distrib]
    simp [apply_ite]
  ext v
  constructor
  · rintro ⟨I,J,hI,hJ,rfl⟩
    obtain ⟨j,rfl⟩ := one I hI
    obtain ⟨k,rfl⟩ := one J hJ
    exact ⟨(k,j),(term j k).symm⟩
  · rintro ⟨⟨k,j⟩,rfl⟩
    exact ⟨_,_,by simp,by simp,(term j k).symm⟩

/-- At bidegree (1,1) the twenty off-diagonal products and two independent
diagonal products span a space of dimension 22. -/
theorem diagonalSurfaceFirstHilbert (θ A B : Fin 5 → ℂ) (hθ : Function.Injective θ)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) :
    let S := diagonalSurfaceSections θ A B
    biHilbert S.1 S.2 1 1 = 22 := by
  classical
  intro S
  let F := Fintype.linearCombination ℂ (fun z : Fin 5 × Fin 5 => S.1 z.2 * S.2 z.1)
  let G := Fintype.linearCombination ℂ (fun i : Fin 5 => (A i,B i))
  have gker (d : Fin 5 → ℂ) : d ∈ G.ker ↔ (∑ i, d i*A i) = 0 ∧ (∑ i, d i*B i) = 0 := by
    have fst (v : Fin 5 → ℂ × ℂ) : (∑ i, v i).1 = ∑ i, (v i).1 := map_sum (AddMonoidHom.fst ℂ ℂ) v Finset.univ
    have snd (v : Fin 5 → ℂ × ℂ) : (∑ i, v i).2 = ∑ i, (v i).2 := map_sum (AddMonoidHom.snd ℂ ℂ) v Finset.univ
    rw [LinearMap.mem_ker,show G d = _ from Fintype.linearCombination_apply ..,Prod.ext_iff,fst,snd]
    rfl
  have fker (c : Fin 5 × Fin 5 → ℂ) : c ∈ F.ker ↔
      (∀ i j, i ≠ j → c (j,i) = 0) ∧ (fun i => c (i,i)) ∈ G.ker := by
    rw [gker,LinearMap.mem_ker,show F c = _ from Fintype.linearCombination_apply ..,Fintype.sum_prod_type]
    exact diagonalProductRelations θ A B hθ det _
  let e : F.ker ≃ₗ[ℂ] G.ker :=
    { toFun := fun c => ⟨fun i => c.val (i,i),((fker c.val).mp c.property).2⟩
      invFun := fun d => ⟨(fun z => if z.2 = z.1 then d.val z.2 else 0),by
        apply (fker _).mpr
        exact ⟨fun i j ne => by simp [ne],by simp⟩⟩
      left_inv := fun c => by
        ext ⟨j,i⟩
        by_cases eqn : i = j
        · simp [eqn]
        · simp [eqn,((fker c.val).mp c.property).1 i j eqn]
      right_inv := fun d => by ext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have surj : Function.Surjective G := by
    rintro ⟨x,y⟩
    let z := A 0*B 1-A 1*B 0
    have zn : z ≠ 0 := det 0 1 (by decide)
    let v := (x*B 1-y*A 1)/z
    let w := (y*A 0-x*B 0)/z
    refine ⟨Pi.single 0 v + Pi.single 1 w,?_⟩
    rw [map_add]
    simp only [G,Fintype.linearCombination_apply_single,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq]
    constructor <;> dsimp only [v,w] <;> field_simp [zn] <;> dsimp only [z] <;> ring
  have dg := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_prod] at dg
  norm_num at dg
  have df := F.finrank_range_add_finrank_ker
  rw [e.finrank_eq] at df
  have dom : Module.finrank ℂ (Fin 5 × Fin 5 → ℂ) = 25 := by simp
  rw [dom] at df
  change Module.finrank ℂ (Submodule.span ℂ (biMonomialValues S.1 S.2 1 1)) = 22
  rw [biMonomials_one_one,← Fintype.range_linearCombination]
  change Module.finrank ℂ F.range = 22
  omega

/-- The five independent jet quotients bound the actual product span in
every bidegree, including the two axes. -/
theorem diagonalSurfaceHilbertUpper (θ A B : Fin 5 → ℂ) (hθ : Function.Injective θ)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (l s : ℕ) :
    let S := diagonalSurfaceSections θ A B
    2 * biHilbert S.1 S.2 l s ≤ 3*l^2+26*l*s+6*s^2+5*l+2*s+2 := by
  intro S
  let P := diagonalParameterForms θ A B
  obtain ⟨T,finite,bound,inside⟩ := diagonalParameterKernelBound θ A B hθ det l s
  let f := MvPolynomial.aeval (R := ℂ) (![C X,1,1,X] : Fin 4 → ℂ[X][X])
  have q (i : Fin 5) : f (P.1 i) = C X-C (C (θ i)) := by
    simp [P,diagonalParameterForms,f,Polynomial.algebraMap_apply]
  have u (i : Fin 5) : f (P.2 i) = C (C (A i))+C (C (B i))*X := by
    simp [P,diagonalParameterForms,f,Polynomial.algebraMap_apply]
  dsimp only [P] at q u
  have inc : Submodule.span ℂ (biMonomialValues S.1 S.2 l s) ≤ T.map f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,ha,hb,rfl⟩
    refine ⟨_,inside a b ha hb,?_⟩
    change f _ = _
    simp only [map_prod,map_mul,map_pow,q,u,S,diagonalSurfaceSections,surfaceClearedRatios]
  exact (Nat.mul_le_mul_left 2 ((Submodule.finrank_mono inc).trans (Submodule.finrank_map_le ..))).trans bound

/-- The lower estimate for the product span in positive bidegrees. -/
theorem diagonalSurfaceHilbertLower (θ A B : Fin 5 → ℂ) (hθ : Function.Injective θ)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (l s : ℕ) (hl : 0 < l) (hs : 0 < s) :
    let S := diagonalSurfaceSections θ A B
    ∀ t : ℝ, t < 3*(l:ℝ)^2+26*l*s+6*(s:ℝ)^2 →
      ∀ᶠ k : ℕ in atTop, t < 2*(biHilbert S.1 S.2 (l*k) (s*k) : ℝ)/(k:ℝ)^2 := by
  intro S t ht
  let V : ℝ := 3*(l:ℝ)^2+26*l*s+6*(s:ℝ)^2
  obtain ⟨c,M,shift⟩ := diagonalSurfaceShiftedDegree θ A B hθ det l s hl hs
  have limit : Tendsto (fun k : ℕ => V*((k:ℝ)/(k+c))^2) atTop (𝓝 V) := by
    simpa using ((tendsto_natCast_div_add_atTop (c:ℝ)).pow 2).const_mul V
  obtain ⟨N,lower⟩ := eventually_atTop.mp (limit.eventually (lt_mem_nhds (show t<V from ht)))
  filter_upwards [eventually_ge_atTop (c+max M N)] with n hn
  let k := n-c
  have kn : n=c+k := by dsimp [k]; omega
  have large : max M N≤k := by omega
  have num : V*(k:ℝ)^2 ≤ 2*(biHilbert S.1 S.2 (l*(c+k)) (s*(c+k)):ℝ) := by
    dsimp only [V]
    exact_mod_cast shift k ((le_max_left _ _).trans large)
  rw [kn,Nat.cast_add]
  have h := lower k ((le_max_right _ _).trans large)
  rw [div_pow,←mul_div_assoc,add_comm (k:ℝ) (c:ℝ)] at h
  exact h.trans_le (div_le_div_of_nonneg_right num (sq_nonneg _))


/-- The Hilbert leading term of the actual product spans of the two
parameter systems. The five local product ideals give the upper bound,
and saturation with a fixed degree shift gives the lower bound. -/
theorem diagonalSurfaceHilbertLimit (θ A B : Fin 5 → ℂ) (hθ : Function.Injective θ)
    (det : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (l s : ℕ) (hl : 0 < l) (hs : 0 < s) :
    let S := diagonalSurfaceSections θ A B
    Tendsto (fun k : ℕ => (2 : ℝ) * biHilbert S.1 S.2 (l*k) (s*k) / (k : ℝ)^2)
      atTop (𝓝 (3*(l:ℝ)^2+26*l*s+6*(s:ℝ)^2)) := by
  intro S
  let V := 3*(l:ℝ)^2+26*l*s+6*(s:ℝ)^2
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have upper : Tendsto (fun k : ℕ => V+(5*l+2*(s:ℝ))*(k:ℝ)⁻¹+2*((k:ℝ)⁻¹)^2) atTop (𝓝 V) := by
    simpa using ((tendsto_const_nhds (x := V)).add (inv.const_mul (5*l+2*(s:ℝ)))).add
      ((inv.pow 2).const_mul 2)
  refine tendsto_order.mpr ⟨diagonalSurfaceHilbertLower θ A B hθ det l s hl hs,fun t ht => ?_⟩
  filter_upwards [upper.eventually (gt_mem_nhds ht),eventually_gt_atTop (0:ℕ)] with k hk pos
  apply lt_of_le_of_lt _ hk
  apply (div_le_iff₀ (by positivity)).mpr
  have bound := diagonalSurfaceHilbertUpper θ A B hθ det (l*k) (s*k)
  have realBound : (2:ℝ)*biHilbert S.1 S.2 (l*k) (s*k) ≤
      3*((l:ℝ)*k)^2+26*(l*k)*(s*k)+6*((s:ℝ)*k)^2+5*(l*k)+2*(s*k)+2 := by exact_mod_cast bound
  apply realBound.trans_eq
  dsimp [V]
  field_simp
  ring

end
end SquareFreeQuintic
