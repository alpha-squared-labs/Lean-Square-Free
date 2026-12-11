/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicAffinePatch
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicRadialParameters
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexTangent
import TauCeti.Algebra.DualNumber.Polynomial
import Mathlib.Tactic

/-! The first coefficients on the blowup chart agree with a basis of the actual vertex tangent. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix Polynomial
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "P" => MvPolynomial (Fin 2) ℂ
local notation "e" i => (Pi.single i 1 : Fin 5 → ℂ)
variable {K : Type} [Field K] [Algebra ℂ K]

private def affinePath {E : Type} [Field E] [Algebra ℂ E] (w : Fin 2 → ℂ) (v : Fin 2 → E) :
    Fin 2 → E[X] := fun i => C (algebraMap ℂ E (w i))+C (v i)*X

private theorem pathConstant {E : Type} [Field E] [Algebra ℂ E]
    (w : Fin 2 → ℂ) (v : Fin 2 → E) (F : P) :
    (MvPolynomial.aeval (affinePath w v) F).coeff 0=algebraMap ℂ E (MvPolynomial.aeval w F) := by
  let f : E[X] →ₐ[ℂ] E := (Polynomial.aeval (R := E) (0:E)).restrictScalars ℂ
  let g := Algebra.ofId ℂ E
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  change f (MvPolynomial.aeval (affinePath w v) F)=g (MvPolynomial.aeval w F)
  rw [MvPolynomial.comp_aeval_apply,MvPolynomial.comp_aeval_apply]
  apply congrArg (fun t : Fin 2 → E => MvPolynomial.aeval t F)
  funext i
  simp [f,g,affinePath]

private theorem pathLinear {E : Type} [Field E] [Algebra ℂ E] (w : Fin 2 → ℂ) (v : Fin 2 → E) (F : P) :
    (MvPolynomial.aeval (affinePath w v) F).coeff 1=
      ∑ j,v j*algebraMap ℂ E (MvPolynomial.aeval w (MvPolynomial.pderiv j F)) := by
  classical
  let c := algebraMap ℂ E
  let ev : P →ₐ[ℂ] E[X] := MvPolynomial.aeval (affinePath w v)
  let base : P →ₐ[ℂ] ℂ := MvPolynomial.aeval w
  have second (i : Fin 2) : ((affinePath w v) i).coeff 1=v i := by
    simp only [affinePath,coeff_add,coeff_C,coeff_C_mul_X,one_ne_zero,ite_false,ite_true,zero_add]
  have first (i : Fin 2) : ((affinePath w v) i).coeff 0=c (w i) := by simp [affinePath,c]
  change (ev F).coeff 1=∑ j,v j*c (base (MvPolynomial.pderiv j F))
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [ev,base,MvPolynomial.aeval_C,MvPolynomial.pderiv_C,map_zero,mul_zero,Finset.sum_const_zero]
    change (C (c a)).coeff 1=0
    simp
  | add A B ha hb =>
    simp only [map_add,coeff_add,ha,hb,mul_add,Finset.sum_add_distrib]
  | mul_X F k hf =>
    rw [map_mul,Polynomial.mul_coeff_one,MvPolynomial.aeval_X,first,second,hf,
      show (ev F).coeff 0=c (base F) from pathConstant w v F]
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.pderiv_X]
    have x (j : Fin 2) :
        c (base ((Pi.single j 1 : Fin 2 → P) k))=(if j=k then 1 else 0) := by
      by_cases hj : j=k <;> simp [hj,base]
    simp_rw [x,mul_add,←mul_assoc]
    rw [Finset.sum_add_distrib,←Finset.sum_mul]
    have val : base (MvPolynomial.X k)=w k := MvPolynomial.aeval_X w k
    simp [val,mul_ite,mul_comm,mul_left_comm,add_comm]

private def chartPolynomial {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool) (c : ℂ) :
    Fin 5 → P := c • cubicUnitChartPoint frame flip second MvPolynomial.X

private theorem chartPolynomial_eval {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool) (c : ℂ)
    {E : Type} [CommRing E] [Algebra ℂ E] (t : Fin 2 → E) :
    (fun i => MvPolynomial.aeval t (chartPolynomial frame flip second c i)) =
      algebraMap ℂ E c • cubicUnitChartPoint frame flip second t := by
  let g : P →ₐ[ℂ] E := MvPolynomial.aeval t
  have eqT : g ∘ MvPolynomial.X=t := funext fun i => MvPolynomial.aeval_X t i
  have eq := cubicUnitChartMap frame flip second g MvPolynomial.X
  rw [eqT] at eq
  funext i
  change g (c • (cubicUnitChartPoint frame flip second MvPolynomial.X) i)=_
  rw [Algebra.smul_def,map_mul,AlgHom.commutes,show g (cubicUnitChartPoint frame flip second MvPolynomial.X i)=
    cubicUnitChartPoint frame flip second t i from congrFun eq i]
  rfl

private theorem multiplyCoefficient (M : Matrix (Fin 5) (Fin 5) ℂ) (Y : Fin 5 → ℂ[X]) (n : ℕ) :
    (fun i => (((M.map (algebraMap ℂ ℂ[X])).mulVec Y) i).coeff n)=M.mulVec (fun i => (Y i).coeff n) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Polynomial.finsetSum_coeff,Matrix.map_apply]
  exact Finset.sum_congr rfl fun j _ => Polynomial.coeff_C_mul ..

private theorem basisFromTwo {M : Type} [AddCommGroup M] [Module ℂ M]
    (dim : Module.finrank ℂ M=2) (b : Fin 2 → M) (ind : LinearIndependent ℂ b) :
    ∃ U : Module.Basis (Fin 2) ℂ M, ⇑U=b := by
  have card : Fintype.card (Fin 2)=Module.finrank ℂ M := (Fintype.card_fin 2).trans dim.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank ind card,
    coe_basisOfLinearIndependentOfCardEqFinrank ind card⟩

set_option maxHeartbeats 800000 in
private theorem normalizeChartBasis {x : Fin 5 → K} (p : Fin 5) (onP : fibreCentreOnProjectedSurface x (e p))
    (c : ℂ) (hc : c≠0) (project : V →ₗ[ℂ] Fin 3 → ℂ) (bp : project (e p) 0=c)
    (raw : Fin 2 → V) (rawMem : ∀ k,raw k∈cubicAffineTangent x (e p))
    (rawProject : ∀ k,project (raw k)=c • (![0,(Pi.single k 1 : Fin 2 → ℂ) 0,(Pi.single k 1 : Fin 2 → ℂ) 1] : Fin 3 → ℂ))
    (dimT : Module.finrank ℂ (cubicVertexTangent x p)=2) :
    ∃ U : Module.Basis (Fin 2) ℂ (cubicVertexTangent x p), ∀ (k : Fin 2) (i : Fin 5), i≠p →
      (U k).val.val i=raw k i := by
  choose b off using fun k => cubicVertexRemoveRadial p onP (raw k) (rawMem k)
  have bVal (k : Fin 2) : (b k).val.val=raw k-(raw k p) • e p := by
    funext i
    change (b k).val.val i=raw k i-(raw k p)*(e p) i
    by_cases ip : i=p
    · subst i
      have z : (b k).val.val p=0 := (b k).property
      rw [z,Pi.single_eq_same,mul_one,sub_self]
    · rw [off k i ip,Pi.single_eq_of_ne ip,mul_zero,sub_zero]
  let L : V →ₗ[ℂ] (Fin 2 → ℂ) :=
    (LinearMap.pi fun j : Fin 2 => (LinearMap.proj j.succ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) -
      (project (e p) j.succ/c) • LinearMap.proj 0).comp project
  have atL (q : V) (j : Fin 2) : L q j=project q j.succ-(project (e p) j.succ/c)*project q 0 := rfl
  have kill : L (e p)=0 := by
    funext j
    rw [atL,bp,div_mul_cancel₀ _ hc,sub_self,Pi.zero_apply]
  have first (k : Fin 2) : L (raw k)=c • (Pi.single k 1 : Fin 2 → ℂ) := by
    funext j
    rw [atL,rawProject k]
    fin_cases j
    · change c*(Pi.single k 1 : Fin 2 → ℂ) 0-_* (c*0)=c*(Pi.single k 1 : Fin 2 → ℂ) 0
      rw [mul_zero,mul_zero,sub_zero]
    · change c*(Pi.single k 1 : Fin 2 → ℂ) 1-_* (c*0)=c*(Pi.single k 1 : Fin 2 → ℂ) 1
      rw [mul_zero,mul_zero,sub_zero]
  let f : (cubicVertexTangent x p) →ₗ[ℂ] (Fin 2 → ℂ) :=
    L.comp ((cubicAffineTangent x (e p)).subtype.comp (cubicVertexTangent x p).subtype)
  have identify (k : Fin 2) : f (b k)=c • (Pi.single k 1 : Fin 2 → ℂ) := by
    change L (b k).val.val=_
    rw [bVal,map_sub,map_smul,kill,smul_zero,sub_zero,first]
  have ind : LinearIndependent ℂ b := by
    apply LinearIndependent.of_comp f
    have eq : f ∘ b=(fun _ : Fin 2 => (hc.isUnit.unit : ℂˣ)) • (Pi.basisFun ℂ (Fin 2) : Fin 2 → Fin 2 → ℂ) := by
      funext k
      rw [Function.comp_apply,identify,Pi.smul_apply',Pi.basisFun_apply]
      change c • (Pi.single k 1 : Fin 2 → ℂ)=(↑hc.isUnit.unit : ℂ) • (Pi.single k 1 : Fin 2 → ℂ)
      rw [IsUnit.unit_spec]
    rw [eq]
    exact (Pi.basisFun ℂ (Fin 2)).linearIndependent.units_smul _
  obtain ⟨U,basisVal⟩ := basisFromTwo dimT b ind
  refine ⟨U,fun k i ip => ?_⟩
  exact (congrArg (fun t : cubicVertexTangent x p => t.val.val i)
    (congrFun basisVal k)).trans (off k i ip)

private theorem chartTangentBasis {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool)
    (valid : second=true → frame.cone=false) (p : Fin 5) (onP : fibreCentreOnProjectedSurface x (e p))
    (c : ℂ) (w : Fin 2 → ℂ) (hc : c≠0)
    (pivot : (frame.matrix.mulVec (e p)) (cubicModelChartIndices frame.cone flip second 0)=c)
    (expr : (e p)=c • cubicUnitChartPoint frame flip second w)
    (dimT : Module.finrank ℂ (cubicVertexTangent x p)=2) :
    ∃ U : Module.Basis (Fin 2) ℂ (cubicVertexTangent x p), ∀ (k : Fin 2) (i : Fin 5), i≠p →
      (U k).val.val i=MvPolynomial.aeval w (MvPolynomial.pderiv k (chartPolynomial frame flip second c i)) := by
  let I := cubicModelChartIndices frame.cone flip second
  let Q := chartPolynomial frame flip second c
  have atCenter (i : Fin 5) : MvPolynomial.aeval w (Q i)=(e p) i := by
    rw [congrFun expr i]
    exact (congrFun (chartPolynomial_eval frame flip second c w) i).trans
      (by simp only [Algebra.algebraMap_self,RingHom.id_apply])
  let arc (k : Fin 2) (i : Fin 5) : ℂ[X] :=
    MvPolynomial.aeval (affinePath w (Pi.single k (1:ℂ))) (Q i)
  let raw (k : Fin 2) (i : Fin 5) := (arc k i).coeff 1
  have rawMem (k : Fin 2) : raw k∈cubicAffineTangent x (e p) := by
    apply (cubicAffineTangent_iff_dual x _ _ onP).mpr
    intro H n hom zero
    have van : MvPolynomial.aeval (arc k) H=0 := by
      rw [show arc k=(fun i => MvPolynomial.aeval (affinePath w (Pi.single k (1:ℂ))) (Q i)) from rfl,
        chartPolynomial_eval,hom.aeval_smul_of_algebra]
      exact mul_eq_zero_of_right _ (cubicModelParametricVanishing frame H hom zero _ _ _ _)
    let g : ℂ[X] →ₐ[ℂ] DualNumber ℂ := Polynomial.aeval (DualNumber.eps : DualNumber ℂ)
    have derived := congrArg g van
    rw [MvPolynomial.comp_aeval_apply,map_zero] at derived
    have dual : g ∘ arc k = cubicDualPoint (e p) (raw k) := by
      funext j
      apply TrivSqZeroExt.ext
      · change (g (arc k j)).fst=(e p) j
        rw [DualNumber.fst_aeval_eps,Algebra.algebraMap_self,RingHom.id_apply]
        exact (pathConstant w (Pi.single k (1:ℂ)) (Q j)).trans (by simp [atCenter])
      · change (Polynomial.aeval (DualNumber.eps : DualNumber ℂ) (arc k j)).snd=(arc k j).coeff 1
        rw [DualNumber.snd_aeval_eps,Algebra.algebraMap_self,RingHom.id_apply]
    change MvPolynomial.aeval (g ∘ arc k) H=0 at derived
    rwa [dual] at derived
  let project : V →ₗ[ℂ] (Fin 3 → ℂ) :=
    (LinearMap.pi fun j => (LinearMap.proj (I j) : V →ₗ[ℂ] ℂ)).comp frame.matrix.mulVecLin
  have rawProject (k : Fin 2) :
      project (raw k)=c • (![0,(Pi.single k 1 : Fin 2 → ℂ) 0,(Pi.single k 1 : Fin 2 → ℂ) 1] : Fin 3 → ℂ) := by
    let T := affinePath w (Pi.single k (1:ℂ))
    have chartVal := cubicUnitChartRestrict frame flip second valid T
    have eqn : (frame.matrix.map (algebraMap ℂ ℂ[X])).mulVec (arc k) ∘ I =
        (C c) • (![1,T 0,T 1] : Fin 3 → ℂ[X]) := by
      rw [show arc k=fun i => MvPolynomial.aeval T (Q i) from rfl,chartPolynomial_eval,Matrix.mulVec_smul]
      funext i
      change C c * _ = C c * _
      exact congrArg (C c * ·) (congrFun chartVal i)
    funext i
    have h := congrArg (fun H : ℂ[X] => H.coeff 1) (congrFun eqn i)
    change (((frame.matrix.map (algebraMap ℂ ℂ[X])).mulVec (arc k)) (I i)).coeff 1 =
      ((C c)*(![1,T 0,T 1] : Fin 3 → ℂ[X]) i).coeff 1 at h
    rw [Polynomial.coeff_C_mul] at h
    have left := congrFun (multiplyCoefficient frame.matrix (arc k) 1) (I i)
    rw [left] at h
    change (frame.matrix.mulVec (raw k)) (I i)=_
    rw [h]
    have zero : (1 : ℂ[X]).coeff 1=0 := by
      rw [←C_1,coeff_C,ite_eq_right one_ne_zero]
    have coef (j : Fin 2) : (T j).coeff 1=(Pi.single k 1 : Fin 2 → ℂ) j := by
      simp only [T,affinePath,coeff_add,coeff_C,coeff_C_mul_X,one_ne_zero,ite_false,ite_true,zero_add]
    fin_cases i
    · change c*(1:ℂ[X]).coeff 1=c*0
      rw [zero]
    · change c*(T 0).coeff 1=c*(Pi.single k 1 : Fin 2 → ℂ) 0
      rw [coef]
    · change c*(T 1).coeff 1=c*(Pi.single k 1 : Fin 2 → ℂ) 1
      rw [coef]
  have bp : project (e p) 0=c := pivot
  obtain ⟨U,tangent⟩ := normalizeChartBasis p onP c hc project bp raw rawMem rawProject dimT
  refine ⟨U,fun k i ip => ?_⟩
  have first : raw k i=MvPolynomial.aeval w (MvPolynomial.pderiv k (Q i)) := by
    change (MvPolynomial.aeval (affinePath w (Pi.single k (1:ℂ))) (Q i)).coeff 1=_
    rw [pathLinear]
    simp [Pi.single_apply,ite_mul]
  exact (tangent k i ip).trans first

set_option maxHeartbeats 600000 in
/-- At a smooth coordinate vertex the actual left coordinates become
polynomials in the transverse blowup parameter up to a single field
scalar. Their first coefficients away from the vertex are the two
tangent-basis coordinates on the generic tangent direction. -/
theorem cubicVertexLeftArc {x : Fin 5 → K} (frame : CubicModelFrame x)
    (vertices : ∀ p : Fin 5,fibreCentreOnProjectedSurface x (e p))
    (noLine : ∀ i j : Fin 5,i≠j → ¬∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t))
    (one : x 0=1) (gen : blockField x=⊤) (dim : Algebra.trdeg ℂ K=2) (p : Fin 5) :
    let E := RatFunc ℂ
    let F := RatFunc E
    ∃ (f : K ≃ₐ[ℂ] F) (a : Fin 5 → E[X]) (s : F), s≠0 ∧
      (∀ i, f (x i)=s*algebraMap E[X] F (a i)) ∧
      (∀ i, (a i).coeff 0=algebraMap ℂ E ((e p) i)) ∧
      ∃ U : Module.Basis (Fin 2) ℂ (cubicVertexTangent x p), ∀ i≠p,
        (a i).coeff 1=algebraMap ℂ E ((U 0).val.val i)+algebraMap ℂ E ((U 1).val.val i)*RatFunc.X := by
  intro E F
  let : Field F := inferInstanceAs (Field (RatFunc (RatFunc ℂ)))
  obtain ⟨flip,second,valid,live⟩ := vertexUnitChart frame vertices noLine p
  let I := cubicModelChartIndices frame.cone flip second
  let y := frame.matrix.mulVec (e p)
  let c := y (I 0)
  let w (j : Fin 2) := y (I j.succ)/c
  let Q := chartPolynomial frame flip second c
  have expr : (e p)=c • cubicUnitChartPoint frame flip second w := by
    simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using
      cubicUnitChartRestore frame flip second valid (e p)
        (by simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using
          (cubicModelClosedImage frame (e p)).mp (vertices p))
        (by simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using live)
  have atCenter (i : Fin 5) : MvPolynomial.aeval w (Q i)=(e p) i := by
    rw [congrFun expr i]
    simpa only [Algebra.algebraMap_self,RingHom.id_apply] using
      congrFun (chartPolynomial_eval frame flip second c w) i
  have dimT := (cubicVertexTangentOfModel frame vertices noLine p).1
  obtain ⟨U,tangent⟩ := chartTangentBasis frame flip second valid p (vertices p) c w live rfl expr dimT
  obtain ⟨t,s,sn,xval,ind,top⟩ := cubicUnitChartGeneric frame flip second valid (e p) (vertices p) live one gen dim
  obtain ⟨f,hf⟩ := cubicRadialChartEquiv t ind top w
  let a (i : Fin 5) := MvPolynomial.aeval (cubicRadialParameters w) (Q i)
  let sc := f s / algebraMap ℂ F c
  have fc : algebraMap ℂ F c≠0 := by
    simpa only [map_zero] using (algebraMap ℂ F).injective.ne live
  let j := IsScalarTower.toAlgHom ℂ E[X] F
  have aImage (i : Fin 5) : j (a i)=algebraMap ℂ F c * cubicUnitChartPoint frame flip second (f ∘ t) i := by
    change j (MvPolynomial.aeval (cubicRadialParameters w) (Q i))=_
    rw [MvPolynomial.comp_aeval_apply]
    rw [show (fun i => j (cubicRadialParameters w i))=f ∘ t from funext fun i => (hf i).symm]
    exact congrFun (chartPolynomial_eval frame flip second c (f ∘ t)) i
  have path : cubicRadialParameters w=affinePath w (![1,(RatFunc.X : E)] : Fin 2 → E) := by
    funext i
    fin_cases i <;> simp [cubicRadialParameters,affinePath] <;> rfl
  have fs : f s≠0 := by simpa using f.injective.ne sn
  refine ⟨f,a,sc,div_ne_zero fs fc,fun i => ?_,fun i => ?_,U,fun i ip => ?_⟩
  · rw [show x i=s*cubicUnitChartPoint frame flip second t i from congrFun xval i,map_mul]
    change f s*f (cubicUnitChartPoint frame flip second t i)=sc*j (a i)
    have mapC := congrFun (cubicUnitChartMap frame flip second f.toAlgHom t) i
    change f (cubicUnitChartPoint frame flip second t i)=cubicUnitChartPoint frame flip second (f ∘ t) i at mapC
    rw [mapC,aImage]
    dsimp only [sc]
    field_simp [fc]
  · change (MvPolynomial.aeval (cubicRadialParameters w) (Q i)).coeff 0=_
    rw [path,pathConstant,atCenter]
  · change (MvPolynomial.aeval (cubicRadialParameters w) (Q i)).coeff 1=_
    rw [path,pathLinear,Fin.sum_univ_two,tangent 0 i ip,tangent 1 i ip]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,mul_comm (RatFunc.X : E)]
    rfl

end
end SquareFreeQuintic
