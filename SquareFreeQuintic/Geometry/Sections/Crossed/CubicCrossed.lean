/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.Crossed.CubicCrossedSection
public import SquareFreeQuintic.Geometry.Sections.Crossed.CubicCrossedRamification
public import SquareFreeQuintic.Geometry.Sections.Crossed.CubicCrossedFactors
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import Mathlib.Tactic

/-! The ramification obstruction for crossed sections on two complementary triples of the same branch. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial IntermediateField TauCeti
open scoped IntermediateField
noncomputable section

private abbrev R := RatFunc ℂ

private def affineCubic (G : MvPolynomial (Fin 3) ℂ) : ℂ[X][X] :=
  (Bivariate.equivMvPolynomial ℂ).symm (dehomogenize 0 G)

private theorem affineCubicDegree (P : BiPoly 3) (w : Fin 3 → ℂ)
    (live : w 2*cubicCrossedPure P 2≠0) : (affineCubic (cubicCrossedForm P w)).natDegree=3 := by
  let G := cubicCrossedForm P w
  let F := dehomogenize 0 G
  have hom := cubicCrossedFormHomogeneous P w
  have bound : F.totalDegree≤3 := (totalDegree_dehomogenize_le _ G).trans hom.totalDegree_le
  apply natDegree_eq_of_le_of_coeff_ne_zero (Bivariate.natDegree_equivMvPolynomial_symm_le bound)
  have eq := coeff_dehomogenize_single hom (0:Fin 3) (1:Fin 2)
  have top : F.coeff (Finsupp.single 1 3)=w 2*cubicCrossedPure P 2 := by
    simpa [F,G,cubicCrossedFormPureCoeff] using eq
  change ((Bivariate.equivMvPolynomial ℂ).symm F).coeff 3≠0
  rw [Bivariate.coeff_equivMvPolynomial_symm_of_totalDegree_le bound,top]
  exact C_ne_zero.mpr live

private theorem affineCubicDegreeDrop (P : BiPoly 3) (w : Fin 3 → ℂ)
    (zero : w 2=0) : (affineCubic (cubicCrossedForm P w)).natDegree≤1 := by
  have c1 : (1+1 : Fin 3)=2 := by decide
  have c2 : (1+2 : Fin 3)=0 := by decide
  have c3 : (2+1 : Fin 3)=0 := by decide
  have c4 : (2+2 : Fin 3)=1 := by decide
  let A : ℂ[X] :=
    C (w 0*cubicCrossedCoefficient P 0 0 2)*X +
    C (w 0*cubicCrossedPure P 0) +
    C (w 1*cubicCrossedCoefficient P 1 1 2)*X^2 +
    C (w 1*cubicCrossedPure P 1)*X^3
  let B : ℂ[X] :=
    C (w 0*cubicCrossedCoefficient P 0 0 0+w 1*cubicCrossedCoefficient P 1 1 1)*X +
    C (w 0*cubicCrossedCoefficient P 0 0 1) +
    C (w 1*cubicCrossedCoefficient P 1 1 0)*X^2
  have deh0 : dehomogenize (0:Fin 3) (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ)=1 := by
    rw [dehomogenize_X]
    rfl
  have deh1 : dehomogenize (0:Fin 3) (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ)=MvPolynomial.X 0 := by
    rw [dehomogenize_X]
    rfl
  have deh2 : dehomogenize (0:Fin 3) (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ)=MvPolynomial.X 1 := by
    rw [dehomogenize_X]
    rfl
  have dehC (c : ℂ) : dehomogenize (0:Fin 3) (MvPolynomial.C c)=MvPolynomial.C c :=
    MvPolynomial.algHom_C _ _
  have expand : affineCubic (cubicCrossedForm P w)=C A+C B*X := by
    simp only [affineCubic,cubicCrossedForm,Fin.sum_univ_three,c1,c2,c3,c4,zero,zero_mul,
      map_add,map_mul,map_pow,deh0,deh1,deh2,dehC,
      Bivariate.equivMvPolynomial_symm_C,Bivariate.equivMvPolynomial_symm_X_0,
      Bivariate.equivMvPolynomial_symm_X_1,map_one,map_zero,zero_add,add_zero,mul_one]
    simp only [A,B,map_add,map_mul,map_pow]
    ring
  rw [expand]
  exact natDegree_add_le_of_degree_le (by simp)
    (by simpa only [pow_one] using (natDegree_C_mul_X_pow_le B 1))

private def triple (k : Fin 5) (k0 : k≠0) (k1 : k≠1) : Fin 3 ↪ Fin 5 :=
  ⟨![0,1,k],by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [show (0:Fin 5)≠1 by decide,show (1:Fin 5)≠0 by decide]⟩

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem reciprocalRatiosGenerate (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) {P : BiPoly 3} (hp : sectionEquation D I P 2 1)
    (one : Module.finrank (pairedField D I) K=1) :
    let x := D.a (I 0)/D.a (I 1)
    let y := D.a (I 0)/D.a (I 2)
    ℂ⟮y,x⟯=⊤ := by
  intro x y
  have gen := (cubicSpanTripleField D full I hp (by simpa using one)).1
  apply top_unique
  rw [←gen]
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have xm : x∈ℂ⟮y,x⟯ := subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have ym : y∈ℂ⟮y,x⟯ := subset_adjoin ℂ _ (Set.mem_insert _ _)
  fin_cases i
  · change D.a (I 1)/D.a (I 0)∈ℂ⟮y,x⟯
    simpa only [x,inv_div] using (ℂ⟮y,x⟯).inv_mem xm
  · change D.a (I 2)/D.a (I 0)∈ℂ⟮y,x⟯
    simpa only [y,inv_div] using (ℂ⟮y,x⟯).inv_mem ym

private theorem cubicRationalChart (D : Branch K) (full : fullProjections D 2) (x y : K)
    (hx : Transcendental ℂ x) (gen : ℂ⟮y,x⟯=⊤) :
    let := ratFuncAlgebraOfTranscendental hx
    ∃ e : RatFunc R ≃ₐ[R] K, e RatFunc.X=y := by
  let := ratFuncAlgebraOfTranscendental hx
  let := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have top : R⟮y⟯=⊤ := adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hx gen
  have tr : Transcendental R y := by
    intro alg
    let : Algebra.IsAlgebraic R (⊤ : IntermediateField R K) := top ▸ isAlgebraic_adjoin_simple alg.isIntegral
    have al : Algebra.IsAlgebraic R K := IntermediateField.topEquiv.isAlgebraic
    have trdeg := trdeg_add_eq ℂ R (A := K)
    rw [(IsFunctionField.ratFunc ℂ).trdeg_eq_one,trdeg_eq_zero_iff.mpr al,add_zero,full.1] at trdeg
    norm_num at trdeg
  let e := (RatFunc.algEquivOfTranscendental y tr).trans
    ((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv)
  exact ⟨e,RatFunc.algEquivOfTranscendental_X y tr⟩

private theorem chartPolynomialValue (x y : K) (hx : Transcendental ℂ x)
    (G : MvPolynomial (Fin 3) ℂ) :
    let := ratFuncAlgebraOfTranscendental hx
    aeval y ((affineCubic G).map (algebraMap ℂ[X] R))=MvPolynomial.aeval ![1,x,y] G := by
  let := ratFuncAlgebraOfTranscendental hx
  let := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let : Algebra ℂ[X] K := ((algebraMap R K).comp (algebraMap ℂ[X] R)).toAlgebra
  let : IsScalarTower ℂ[X] R K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℂ ℂ[X] K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ R K,IsScalarTower.algebraMap_apply ℂ ℂ[X] R]
    rfl
  have Xval : algebraMap ℂ[X] K X=x := by
    change algebraMap R K (algebraMap ℂ[X] R X)=x
    rw [RatFunc.algebraMap_X,algebraMap_ratFuncAlgebraOfTranscendental_X hx]
  change aeval y ((affineCubic G).map (algebraMap ℂ[X] R))=MvPolynomial.aeval ![1,x,y] G
  rw [aeval_map_algebraMap,←Bivariate.aeval_equivMvPolynomial y (affineCubic G),Xval]
  simp only [affineCubic,AlgEquiv.apply_symm_apply,aeval_dehomogenize]
  have ins : (Fin.insertNth 0 1 ![x,y] : Fin 3 → K)=![1,x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [ins]

private theorem transportedPolynomialValue {E T : Type*} [Field E] [Field T] [Algebra E T]
    (e : RatFunc E ≃ₐ[E] T) (p : E[X]) (y : T) (eq : e RatFunc.X=y) :
    e (algebraMap E[X] (RatFunc E) p)=aeval y p := by
  rw [←eq,←RatFunc.aeval_X_left_eq_algebraMap]
  exact (Polynomial.aeval_algHom_apply e.toAlgHom RatFunc.X p).symm

/-- At either exterior root, the reciprocal cubic in the original chart
has a double line. The complementary chart changes only the third ratio,
so the valuation is transported over the same field of the shared ratio. -/
theorem cubicCrossedExteriorLine (D : Branch K) (full : fullProjections D 2)
    (I J : Fin 3 ↪ Fin 5) (same0 : J 0=I 0) (same1 : J 1=I 1)
    (extRoot : ∀ i,J 2≠I i)
    (P Q : BiPoly 3) (hp : sectionEquation D I P 2 1) (hq : sectionEquation D J Q 2 1)
    (oneP : Module.finrank (pairedField D I) K=1)
    (oneQ : Module.finrank (pairedField D J) K=1)
    (ps : cubicCrossedNoSquares P) (qs : cubicCrossedNoSquares Q)
    (pn : ∀ i,cubicCrossedPure P i≠0) (qn : cubicCrossedPure Q 2≠0) :
    ∃ L M : Fin 3 → ℂ, cubicCrossedForm P (fun i => D.θ (J 2)-D.θ (I i))=
      (cubicLinearForm L)^2*cubicLinearForm M := by
  let : Field R := inferInstanceAs (Field (RatFunc ℂ))
  let : Field (RatFunc R) := inferInstanceAs (Field (RatFunc (RatFunc ℂ)))
  let x := D.a (I 0)/D.a (I 1)
  let y := D.a (I 0)/D.a (I 2)
  let z := D.a (J 0)/D.a (J 2)
  let t := D.θ (J 2)
  have hx : Transcendental ℂ x := fun alg =>
    branchRatioTranscendental D full.2.2.2 (by rw [full.1]; norm_num) (I 0) (I 1)
      (I.injective.ne (by decide)) (alg.tower_top _)
  let := ratFuncAlgebraOfTranscendental hx
  let := isScalarTower_ratFuncAlgebraOfTranscendental hx
  obtain ⟨e,ey⟩ := cubicRationalChart D full x y hx (reciprocalRatiosGenerate D full I hp oneP)
  obtain ⟨f,fz⟩ := cubicRationalChart D full x z hx (by
    simpa only [x,z,same0,same1] using reciprocalRatiosGenerate D full J hq oneQ)
  let g (s : BiPoly 3) (w : Fin 3 → ℂ) := cubicCrossedForm s w
  let H (s : BiPoly 3) (w : Fin 3 → ℂ) := affineCubic (g s w)
  let evalPoly (s : BiPoly 3) (w : Fin 3 → ℂ) :=
    (H s w).map (algebraMap ℂ[X] R)
  let G (s : BiPoly 3) (w : Fin 3 → ℂ) := algebraMap R[X] (RatFunc R) (evalPoly s w)
  let wp (i : Fin 3) := t-D.θ (I i)
  let wq (i : Fin 3) := t-D.θ (J i)
  have expr (U : Fin 3 ↪ Fin 5) (s : BiPoly 3) (hs : sectionEquation D U s 2 1)
      (strict : cubicCrossedNoSquares s) (hu : D.a (U 0)/D.a (U 1)=x)
      (a : RatFunc R ≃ₐ[R] K) (au : a RatFunc.X=D.a (U 0)/D.a (U 2)) :
      a (G s (fun i => t-D.θ (U i))/G s (fun _ => 1))=algebraMap ℂ K t-D.n := by
    have coord : (![1,x,D.a (U 0)/D.a (U 2)] : Fin 3 → K)=fun i => D.a (U 0)/D.a (U i) := by
      funext i
      fin_cases i
      · simp [div_self (D.unitCoords (U 0)).1]
      · exact hu.symm
      · rfl
    have ev (w : Fin 3 → ℂ) : a (G s w)=MvPolynomial.aeval (fun i => D.a (U 0)/D.a (U i)) (g s w) := by
      dsimp only [G]
      rw [transportedPolynomialValue a _ _ au]
      exact (chartPolynomialValue x _ hx (g s w)).trans (congrArg (fun v => MvPolynomial.aeval v (g s w)) coord)
    obtain ⟨live,value⟩ := cubicCrossedTimePencil D full U hs strict
    have divEq : a (G s (fun i => t-D.θ (U i))/G s (fun _ => 1))=
        a (G s (fun i => t-D.θ (U i)))/a (G s (fun _ => 1)) :=
      map_div₀ a (G s (fun i => t-D.θ (U i))) (G s (fun _ => 1))
    rw [divEq,ev,ev]
    dsimp only [g]
    rw [cubicCrossedFibreEquation s (fun i => D.θ (U i)) t,map_sub,map_mul,MvPolynomial.aeval_C]
    change MvPolynomial.aeval (fun i => D.a (U 0)/D.a (U i))
      (cubicCrossedForm s (fun i => D.θ (U i)))=_ at value
    rw [value]
    rw [←sub_mul,mul_div_cancel_right₀ _ live]
  have eqE : e (G P wp/G P (fun _ => 1))=algebraMap ℂ K t-D.n :=
    expr I P hp ps rfl e ey
  have eqF : f (G Q wq/G Q (fun _ => 1))=algebraMap ℂ K t-D.n :=
    expr J Q hq qs (by rw [same0,same1]) f fz
  have same : G P wp/G P (fun _ => 1)=(f.trans e.symm) (G Q wq/G Q (fun _ => 1)) :=
    e.injective (by simpa only [AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply] using eqE.trans eqF.symm)
  have qTop : (evalPoly Q (fun _ => 1)).natDegree=3 := by
    dsimp only [evalPoly]
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] R)]
    exact affineCubicDegree Q _ (by simpa using qn)
  have qDrop : (evalPoly Q wq).natDegree≤1 := by
    dsimp only [evalPoly]
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] R)]
    exact affineCubicDegreeDrop Q wq (sub_self _)
  have qLive : evalPoly Q wq≠0 := by
    intro gone
    have zero : G Q wq=0 := by
      dsimp only [G]
      rw [gone,map_zero]
    rw [zero,zero_div,show f 0=0 from map_zero f] at eqF
    exact full.2.2.2 ((sub_eq_zero.mp eqF.symm) ▸ isAlgebraic_algebraMap t)
  have pTop : (evalPoly P wp).natDegree=3 := by
    dsimp only [evalPoly]
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] R)]
    exact affineCubicDegree P wp (mul_ne_zero (sub_ne_zero.mpr (D.distinct.ne (extRoot 2))) (pn 2))
  have pDen : (evalPoly P (fun _ => 1)).natDegree=3 := by
    dsimp only [evalPoly]
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] R)]
    exact affineCubicDegree P _ (by simpa using pn 2)
  obtain ⟨r,hr⟩ := cubicFibreDoubleRoot (f.trans e.symm) _ _ _ _ pTop pDen qDrop qLive qTop same
  apply cubicFibreDoubleLine (g P wp) (cubicCrossedFormHomogeneous P wp) _ r hr
  dsimp only [g]
  rw [cubicCrossedFormPureCoeff]
  exact mul_ne_zero (sub_ne_zero.mpr (D.distinct.ne (extRoot 2))) (pn 2)

private theorem evalLinear (L : Fin 3 → ℂ) (i : Fin 3) :
    MvPolynomial.eval (Pi.single i 1) (cubicLinearForm L)=L i := by
  simp [cubicLinearForm,Pi.single_apply,Finset.sum_ite_eq']

private theorem evalDerivativeLinear (L : Fin 3 → ℂ) (i j : Fin 3) :
    MvPolynomial.eval (Pi.single i 1) (MvPolynomial.pderiv j (cubicLinearForm L))=L j := by
  classical
  unfold cubicLinearForm
  rw [map_sum,map_sum,Finset.sum_eq_single j]
  · simp
  · intro k _ ne
    simp [MvPolynomial.pderiv_X_of_ne ne]
  · simp

/-- The full-projection branch cannot have all ten triple
equations birational of bidegree (2,1) with three
crossed rows and all three crossed coefficients nonzero. -/
theorem cubicCrossedSectionImpossible (D : Branch K) (full : fullProjections D 2)
    (rows : ∀ I : Fin 3 ↪ Fin 5,∃ P : BiPoly 3,sectionEquation D I P 2 1 ∧
      Module.finrank (pairedField D I) K=1 ∧ cubicCrossedNoSquares P ∧ ∀ i,cubicCrossedPure P i≠0) :
    False := by
  let I := triple 2 (by decide) (by decide)
  let J (v : Fin 2) := triple (if v=0 then 3 else 4) (by fin_cases v <;> decide) (by fin_cases v <;> decide)
  obtain ⟨P,hP,op,sp,np⟩ := rows I
  have outside (v : Fin 2) (i : Fin 3) : J v 2≠I i := by fin_cases v <;> fin_cases i <;> decide
  have ext (v : Fin 2) : ∃ L M : Fin 3 → ℂ,
      cubicCrossedForm P (fun i => D.θ (J v 2)-D.θ (I i))=(cubicLinearForm L)^2*cubicLinearForm M := by
    obtain ⟨Q,hQ,oq,sq,nq⟩ := rows (J v)
    exact cubicCrossedExteriorLine D full I (J v) rfl rfl (outside v) P Q hP hQ op oq sp sq np (nq 2)
  choose L M fac using ext
  let θ := D.θ ∘ I
  let t (v : Fin 2) := D.θ (J v 2)
  apply crossedCubicExteriorDoubleFactors θ (cubicCrossedPure P) (D.distinct.comp I.injective)
    np t (D.distinct.ne (by decide)) (fun v i => D.distinct.ne (outside v i))
    (cubicCrossedMixed P) L M
  · intro v i
    have h := congrArg (MvPolynomial.eval (Pi.single i 1)) (fac v)
    rw [cubicCrossedFormPureEval,map_mul,map_pow,evalLinear,evalLinear] at h
    exact h.symm
  · intro v i j ne
    have h := congrArg (fun p => MvPolynomial.eval (Pi.single i 1) (MvPolynomial.pderiv j p)) (fac v)
    simp only [cubicCrossedFormMixedCoeff _ _ i j ne,MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow,map_add,map_mul,map_pow,map_natCast,evalLinear,evalDerivativeLinear] at h
    dsimp only [θ,t,Function.comp_apply]
    linear_combination -h

end
end SquareFreeQuintic
