/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreSections
public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionDegree
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import all SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneNetPowerCodimension
import Mathlib.Tactic

/-! A bound for the eventual rectangular section defect on a split quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset Module MvPolynomial Submodule
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 3) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "H" => homogeneousSubmodule (Fin 4) ℂ
local notation "box" => quadricAffineBox

private def segreEquation : P := X 0*X 3-X 1*X 2

private theorem segreEquationHom : segreEquation.IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ (0:Fin 4)).mul (isHomogeneous_X ℂ 3)).sub
    ((isHomogeneous_X ℂ (1:Fin 4)).mul (isHomogeneous_X ℂ 2))

private theorem segreEquationZero : quadricSegreDehomogenize segreEquation=0 := by
  simp [quadricSegreDehomogenize,quadricAffineSegrePoint,segreEquation]

private theorem segreDegreeCap {F : P} {d : ℕ} (h : F.IsHomogeneous d) (i : Fin 2) :
    (quadricSegreDehomogenize F).degreeOf i≤d := by
  apply affineEvaluationDegree _ h i
  intro j
  have xy : ((X 0*X 1):A).degreeOf i≤1 := (degreeOf_mul_le i ..).trans (by
    fin_cases i <;> simp [degreeOf_X])
  fin_cases j <;> fin_cases i <;> simp_all [quadricAffineSegrePoint,degreeOf_X]

private theorem segreMapPiece (d : ℕ) : (H d).map quadricSegreDehomogenize.toLinearMap=box d d := by
  apply le_antisymm
  · rintro _ ⟨F,hF,rfl⟩
    exact (quadricAffineBoxMem _ _ _).mpr ⟨segreDegreeCap hF 0,segreDegreeCap hF 1⟩
  · intro p hp
    obtain ⟨e,f⟩ := (quadricAffineBoxMem _ _ _).mp hp
    exact quadricSegreHomogeneousLift p d (fun i => by fin_cases i <;> assumption)

private theorem segreAffineImageRank (J : Ideal P) (det : segreEquation∈J)
    [Module.Finite ℂ (A ⧸ J.map quadricSegreDehomogenize.toRingHom)] (d : ℕ) :
    fibreCentreHilbert (J.map (TauCeti.dehomogenize (R := ℂ) (3:Fin 4)).toRingHom) d≤
      finrank ℂ (A ⧸ J.map quadricSegreDehomogenize.toRingHom) := by
  let δ := TauCeti.dehomogenize (R := ℂ) (3:Fin 4)
  let U := J.map δ.toRingHom
  let q := Ideal.Quotient.mkₐ ℂ U
  let c : B →ₐ[ℂ] A := aeval (![X 0*X 1,X 0,X 1] : Fin 3 → A)
  let r : A →ₐ[ℂ] B := rename (Fin.succ : Fin 2 → Fin 3)
  have pull (j : Fin 3) : δ (X j.castSucc)=X j := by
    change TauCeti.dehomogenize (R := ℂ) 3 (X j.castSucc)=X j
    rw [show j.castSucc=(3:Fin 4).succAbove j by fin_cases j <;> decide,
      TauCeti.dehomogenize_X,Fin.insertNth_apply_succAbove]
  have pull0 : δ (X 0)=X 0 := pull 0
  have pull1 : δ (X 1)=X 1 := pull 1
  have pull2 : δ (X 2)=X 2 := pull 2
  have pull3 : δ (X 3)=1 := by
    change TauCeti.dehomogenize (R := ℂ) (3:Fin 4) (X 3)=1
    rw [TauCeti.dehomogenize_X,Fin.insertNth_apply_same]
  have comp : c.comp δ=quadricSegreDehomogenize := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [quadricSegreDehomogenize,quadricAffineSegrePoint,c,pull0,pull1,pull2,pull3]
  have split : Function.Surjective c := by
    have cr : c.comp r=AlgHom.id ℂ A := by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j <;> simp [c,r]
    exact fun x => ⟨r x,DFunLike.congr_fun cr x⟩
  have equation : δ segreEquation=X 0-X 1*X 2 := by
    simp [segreEquation,pull0,pull1,pull2,pull3]
  have rel : q (X 0)=q (X 1)*q (X 2) := by
    have zero : q (δ segreEquation)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ det)
    rw [equation,map_sub,map_mul] at zero
    exact sub_eq_zero.mp zero
  have lifts : (q.comp r).comp c=q := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [c,r,rel]
  have transfer : U.map c.toRingHom=J.map quadricSegreDehomogenize.toRingHom := by
    rw [show U=J.map δ.toRingHom from rfl,Ideal.map_map]
    exact congrArg (fun f : P →ₐ[ℂ] A => J.map f.toRingHom) comp
  have kill : J.map quadricSegreDehomogenize.toRingHom≤RingHom.ker (q.comp r).toRingHom := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := (Ideal.mem_map_iff_of_surjective c.toRingHom split).mp (transfer.symm ▸ hp)
    change (q.comp r) (c z)=0
    rw [show (q.comp r) (c z)=q z from DFunLike.congr_fun lifts z]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  let e := Ideal.Quotient.liftₐ (J.map quadricSegreDehomogenize.toRingHom) (q.comp r) kill
  have sur : Function.Surjective e := by
    intro v
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective v
    refine ⟨Ideal.Quotient.mk _ (c z),?_⟩
    exact DFunLike.congr_fun lifts z
  let _ : Module.Finite ℂ (B ⧸ U) := Module.Finite.of_surjective e.toLinearMap sur
  exact (Submodule.finrank_le _).trans (LinearMap.finrank_le_finrank_of_surjective (f := e.toLinearMap) sur)

set_option maxHeartbeats 2100000 in
/-- For each fixed power the eventual defect from the full rectangular
section space is at most the affine colength of the base-ideal power.
The support condition uses the full projective Segre cone. -/
theorem quadricSegreNetBoxBound {h k : ℕ} (G : Fin h → P)
    (degree : ∀ j,(G j).IsHomogeneous k)
    (avoid : ∀ z : Fin 4 → ℂ, z≠0 → z 3=0 → z 0*z 3=z 1*z 2 → ∃ j, aeval z (G j)≠0)
    (s : ℕ) :
    let b := quadricSegreDehomogenize ∘ G
    let I := Ideal.span (Set.range b)
    Module.Finite ℂ (A ⧸ I^s) →
    ∀ᶠ n : ℕ in atTop,
      let R := box n n*(span ℂ (Set.range b))^s
      finrank ℂ R≤(n+k*s+1)^2 ∧
      (n+k*s+1)^2≤finrank ℂ R+finrank ℂ (A ⧸ I^s) := by
  classical
  intro b I finite
  let D := Ideal.span ({segreEquation} : Set P)
  let K := Ideal.span (Set.range G)
  let J := D ⊔ K^s
  let V := span ℂ (Set.range G)
  have spanK : K = Ideal.span (V : Set P) :=
    (Submodule.span_span_of_tower ℂ P (Set.range G)).symm
  have powers : K^s=Ideal.span ((V^s : Submodule ℂ P) : Set P) := by rw [idealSpanPower,spanK]
  have capV : V≤H k := Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact degree j)
  have capPow : V^s≤H (k*s) := by
    rw [←homogeneousSubmodule_one_pow (σ := Fin 4) (R := ℂ) k] at capV
    rw [←homogeneousSubmodule_one_pow (σ := Fin 4) (R := ℂ) (k*s),pow_mul]
    exact pow_le_pow_left' capV _
  have homD := Ideal.homogeneous_span (H) ({segreEquation} : Set P) (by
    rintro _ rfl; exact ⟨2,segreEquationHom⟩)
  have homPower : (K^s).IsHomogeneous H := by
    rw [powers]
    exact Ideal.homogeneous_span H _ (fun p hp => ⟨k*s,capPow hp⟩)
  have homJ := homD.sup homPower
  have away (z : Fin 4 → ℂ) (hz : z∈zeroLocus ℂ J) (pivot : z 3=0) : z=0 := by
    by_contra live
    have det := hz segreEquation (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    have eq : z 0*z 3=z 1*z 2 := sub_eq_zero.mp (by simpa [segreEquation] using det)
    obtain ⟨j,jn⟩ := avoid z live pivot eq
    have h := hz ((G j)^s) (Ideal.mem_sup_right (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) s))
    rw [map_pow] at h
    exact (pow_ne_zero s jn) h
  have d0 : D.map quadricSegreDehomogenize.toRingHom=⊥ := by
    rw [show D=Ideal.span {segreEquation} from rfl,Ideal.map_span,Set.image_singleton,
      show quadricSegreDehomogenize.toRingHom segreEquation=0 from segreEquationZero,Ideal.span_singleton_zero]
  have image : J.map quadricSegreDehomogenize.toRingHom=I^s := by
    have i0 : K.map quadricSegreDehomogenize.toRingHom=I := by
      rw [show K=Ideal.span (Set.range G) from rfl,Ideal.map_span,show I=Ideal.span (Set.range b) from rfl,
        ← Set.range_comp]
      rfl
    rw [show J=D⊔K^s from rfl,Ideal.map_sup,Ideal.map_pow,d0,i0,bot_sup_eq]
  have finite' : Module.Finite ℂ (A ⧸ J.map quadricSegreDehomogenize.toRingHom) := image.symm ▸ finite
  let _ := finite'
  have gr := fibreCentreSectionGradedRank J (fun p hp j => (mem_iff_homogeneousComponent_mem homJ p).mp hp j)
    (3:Fin 4) away
  obtain ⟨M,hM⟩ := eventually_atTop.mp gr
  filter_upwards [eventually_ge_atTop M] with n hn
  have eqGr := hM (n+k*s) (hn.trans (Nat.le_add_right _ _))
  dsimp only
  let R := box n n*(span ℂ (Set.range b))^s
  let W := box (n+k*s) (n+k*s)
  let F := H (n+k*s)
  have mapV : V.map quadricSegreDehomogenize.toLinearMap=span ℂ (Set.range b) := by
    rw [show V=span ℂ (Set.range G) from rfl,map_span,Set.range_comp]
    rfl
  have row : (H n*V^s : Submodule ℂ P).map quadricSegreDehomogenize.toLinearMap=R := by
    rw [Submodule.map_mul,Submodule.map_pow,mapV,segreMapPiece]
  have incl : R≤W := by
    change R≤box (n+k*s) (n+k*s)
    rw [←row,←segreMapPiece]
    exact Submodule.map_mono ((mul_le_mul_right capPow (H n)).trans (homogeneousSubmodule_mul ..))
  have eraseD {p : P} (mem : p∈D) : quadricSegreDehomogenize p=0 :=
    Ideal.mem_bot.mp (by
      have hh := Ideal.mem_map_of_mem quadricSegreDehomogenize.toRingHom mem
      rwa [d0] at hh)
  have component (p : P) (mem : p∈K^s) :
      ∀ c : P, quadricSegreDehomogenize (homogeneousComponent (n+k*s) (c*p))∈R := by
    rw [powers] at mem
    induction mem using Submodule.span_induction with
    | mem p hp =>
      intro c
      have dh : p.IsHomogeneous (k*s) := capPow hp
      rw [dh.homogeneousComponent_mul_right,ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel]
      rw [←row]
      exact Submodule.mem_map_of_mem (mul_mem_mul (homogeneousComponent_isHomogeneous n c) hp)
    | zero => intro c; simp
    | add p q _ _ hp hq => intro c; simpa only [mul_add,map_add] using R.add_mem (hp c) (hq c)
    | smul c p _ hp => intro d; simpa only [smul_eq_mul,mul_assoc] using hp (d*c)
  have cut (p : P) (hp : p∈J) (dh : p.IsHomogeneous (n+k*s)) : quadricSegreDehomogenize p∈R := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
    rw [←homogeneousComponent_eq_self dh,map_add,map_add,
      eraseD ((mem_iff_homogeneousComponent_mem homD u).mp hu _),zero_add]
    simpa only [one_mul] using component v hv 1
  let _ : Module.Finite ℂ F := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  let Q := (Ideal.Quotient.mkₐ ℂ J).toLinearMap.domRestrict F
  have mapF : F.map quadricSegreDehomogenize.toLinearMap=W := segreMapPiece (n+k*s)
  let f : F →ₗ[ℂ] W := (quadricSegreDehomogenize.toLinearMap.domRestrict F).codRestrict W
    (fun z => mapF ▸ Submodule.mem_map_of_mem z.property)
  have onto : Function.Surjective f := by
    intro z
    have zmem : z.val∈F.map quadricSegreDehomogenize.toLinearMap := by rw [mapF]; exact z.property
    obtain ⟨u,hu,eq⟩ := Submodule.mem_map.mp zmem
    exact ⟨⟨u,hu⟩,Subtype.ext eq⟩
  let q := (R.comap W.subtype).mkQ
  have qOn : Function.Surjective q := (R.comap W.subtype).mkQ_surjective
  have le : Q.ker≤(q.comp f).ker := by
    intro p hp
    apply LinearMap.mem_ker.mpr
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr
      (cut p.val (Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hp)) p.property)
  have dim := (q.comp f).finrank_range_add_finrank_ker
  have dimQ := Q.finrank_range_add_finrank_ker
  have compared : finrank ℂ (LinearMap.range (q.comp f))≤finrank ℂ Q.range := by
    have h := Submodule.finrank_mono le
    omega
  have all : Function.Surjective (q.comp f) := qOn.comp onto
  rw [LinearMap.range_eq_top.mpr all,finrank_top] at compared
  rw [LinearMap.range_domRestrict,eqGr] at compared
  have colength := segreAffineImageRank J (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) (n+k*s)
  rw [image] at colength
  have full := (R.comap W.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe incl).finrank_eq] at full
  have hW : finrank ℂ W=(n+k*s+1)^2 := by rw [show W=box (n+k*s) (n+k*s) from rfl,quadricAffineBoxRank,pow_two]
  rw [hW] at full
  change finrank ℂ R≤(n+k*s+1)^2 ∧ (n+k*s+1)^2≤finrank ℂ R+finrank ℂ (A ⧸ I^s)
  refine ⟨(Submodule.finrank_mono incl).trans_eq hW,?_⟩
  omega

end
end SquareFreeQuintic
