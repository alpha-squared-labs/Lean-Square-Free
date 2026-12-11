/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeProjectionCoordinates
public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionOpenDegree
import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.AffineProjectionColumns
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The projection degree on sections in a common principal open. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem projectionSectionsGrade {m h : ℕ} (I : Fin m ↪ Fin h)
    {k a b t : ℕ} {F : Fin k → BiPoly h} {P : Fin k → BiPoly m}
    (fg : ∀ j, F j ∈ coneDegreeSpace h (t,t)) (pg : ∀ j, P j ∈ coneDegreeSpace m (a,b)) :
    (∑ j, F j * coneProjectionRename I (P j)) ∈ coneDegreeSpace h ((a+t : ℕ),(b+t : ℕ)) := by
  apply Submodule.sum_mem
  intro j _
  change IsWeightedHomogeneous coneBlockWeight (F j * coneProjectionRename I (P j))
    (((a+t : ℕ):ℤ),((b+t : ℕ):ℤ))
  simpa only [Nat.cast_add,Prod.mk_add_mk,add_comm] using (fg j).mul (coneProjectionRenameDegree I (pg j))

set_option maxHeartbeats 1600000 in
private theorem pairedProjectionSectionContraction (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) :
    let k := finrank (pairedField D I) K
    let w : BiPoly 3 := X (.inl 0) * X (.inr 0)
    ∃ (u v : BiPoly 3) (n : ℕ) (F : Fin k → BiPoly 5),
      u = w*v ∧ u ∈ coneDegreeSpace 3 (n,n) ∧ u ∉ imageIdeal D I ∧
      (∀ j, F j ∈ coneDegreeSpace 5 ((k-1 : ℕ),(k-1 : ℕ))) ∧
      ∀ {c d : ℕ} {g : BiPoly 3}, g ∈ coneDegreeSpace 3 (c,d) →
        let Q := imageIdeal D I ⊔ Ideal.span {g}
        let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {coneProjectionRename I g}
        ∃ N : ℕ, ∀ j ≥ N, ∀ {a b : ℕ} (P : Fin k → BiPoly 3),
          (∀ i, P i ∈ coneDegreeSpace 3 (a,b)) →
          (∑ i, F i * coneProjectionRename I (P i)) ∈ J.colon {(coneProjectionRename I u)^j} →
          ∀ i, P i ∈ Q.colon {u^j} := by
  classical
  intro k w
  let p := I 0
  let x := Sum.elim (fun i => D.a i / D.a p) (fun i => D.b i / D.b p)
  let y := Sum.elim (fun i => D.a (I i) / D.a p) (fun i => D.b (I i) / D.b p)
  let S := Set.range y
  let E := IntermediateField.adjoin ℂ S
  let A := Algebra.adjoin ℂ S
  let B := Algebra.adjoin ℂ (Set.range x)
  let e := coneRatioEval (D.a ∘ I) (D.b ∘ I) 0 0
  let f := coneRatioEval D.a D.b p p
  let lift := coneProjectionRename I
  have eRange : A = e.range := (MvPolynomial.aeval_range y).symm
  have fRange : B = f.range := (MvPolynomial.aeval_range x).symm
  have ren (G : BiPoly 3) : f (lift G) = e G := coneProjectionRenameEval I D.a D.b 0 0 G
  have xp : D.a p ≠ 0 := (D.unitCoords p).1
  have yp : D.b p ≠ 0 := (D.unitCoords p).2
  have pv : e w=1 := by simp [e,w,coneRatioEval,p,xp,yp]
  obtain ⟨F,basis,fg,fe⟩ := pairedProjectionChartBasis D full I
  obtain ⟨δ,δn,contract⟩ := affineProjectionPrincipalColumnContraction S x basis
  have den : (δ : K) ∈ A := δ.property
  rw [eRange] at den
  obtain ⟨H,evalH⟩ := den
  change e H = (δ : K) at evalH
  obtain ⟨n,v,vg,ev⟩ := coneRatioHomogeneousLift (D.a ∘ I) (D.b ∘ I) 0 0 xp yp H
  let u := w*v
  have uw : IsWeightedHomogeneous coneBlockWeight w (1,1) :=
    (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl 0)).mul
      (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr 0))
  have ug : u ∈ coneDegreeSpace 3 ((n+1 : ℕ),(n+1 : ℕ)) := by
    change IsWeightedHomogeneous coneBlockWeight u (((n+1 : ℕ):ℤ),((n+1 : ℕ):ℤ))
    simpa only [u,Nat.cast_add,Nat.cast_one,Prod.mk_add_mk,add_comm] using uw.mul vg
  have δval : e u = (δ : K) := by
    change e v = e H at ev
    rw [show u = w*v from rfl,map_mul,pv,one_mul,ev,evalH]
  have un : u ∉ imageIdeal D I := fun zero => δn (δval.symm.trans
    ((coneRatioEvalHomogeneousZero (D.a ∘ I) (D.b ∘ I) 0 0 xp yp
      ((bidegree_iff_coneWeight u).mpr ug)).mp zero))
  refine ⟨u,v,n+1,F,rfl,ug,un,fg,?_⟩
  intro c d g gg Q J
  obtain ⟨N,stable⟩ := coneColonPowersStabilize Q u
  refine ⟨N,fun j jN a b P pg mem i => ?_⟩
  let W := ∑ t, F t * lift (P t)
  have wg : W ∈ coneDegreeSpace 5 ((a+(k-1) : ℕ),(b+(k-1) : ℕ)) :=
    projectionSectionsGrade I fg pg
  have mult := (coneProjectionRenameDegree I ug).pow j |>.mul wg
  have productGrade : lift u^j * W ∈ coneDegreeSpace 5
      (((j*(n+1)+(a+(k-1)) : ℕ):ℤ),((j*(n+1)+(b+(k-1)) : ℕ):ℤ)) := by
    change IsWeightedHomogeneous coneBlockWeight (lift u^j * W) _
    simpa [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Prod.mk_add_mk,Prod.smul_mk] using mult
  have inJ : lift u^j*W ∈ J := by
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm] at mem
    exact mem
  obtain ⟨Z,eq⟩ := (coneRatioPrincipalMembership D.a D.b p p xp yp productGrade
    (coneProjectionRenameDegree I gg)).mp ⟨0,by simpa using inJ⟩
  have eMem (G : BiPoly 3) : e G ∈ A := by
    rw [eRange]
    exact ⟨G,rfl⟩
  have sub : A ≤ E.toSubalgebra := Algebra.adjoin_le (IntermediateField.subset_adjoin ℂ S)
  let aP (t : Fin k) : E := ⟨e (P t),sub (eMem (P t))⟩
  have value : f W = ∑ t, (aP t : K)*basis t := by
    rw [show W = ∑ t, F t * lift (P t) from rfl,map_sum]
    apply sum_congr rfl
    intro t _
    rw [map_mul,ren,fe]
    exact mul_comm ..
  have rel : (δ : K)^j * (∑ t, (aP t : K)*basis t) = e g * f Z := by
    change f (lift u^j*W) = f (lift g)*f Z at eq
    simpa only [map_mul,map_pow,ren,δval,value] using eq
  have fMem : f Z ∈ B := by
    rw [fRange]
    exact ⟨Z,rfl⟩
  obtain ⟨r,h,hm,he⟩ := contract (e g) (eMem g) (f Z) fMem aP j rel i
  have range : h ∈ A := hm
  rw [eRange] at range
  obtain ⟨G,eG⟩ := range
  change e G = h at eG
  have eqn : e (u^r*P i) = e g * e G := by
    rw [map_mul,map_pow,δval,eG]
    exact he
  have weight := (ug.pow r).mul (pg i)
  have ui : u^r*P i ∈ coneDegreeSpace 3
      (((r*(n+1)+a : ℕ):ℤ),((r*(n+1)+b : ℕ):ℤ)) := by
    change IsWeightedHomogeneous coneBlockWeight (u^r*P i) _
    simpa [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Prod.mk_add_mk,Prod.smul_mk] using weight
  obtain ⟨m,hit⟩ := (coneRatioPrincipalMembership (D.a ∘ I) (D.b ∘ I) 0 0 xp yp ui gg).mpr ⟨G,eqn⟩
  apply coneColonPowersSaturated stable jN
  refine ⟨m+r,?_⟩
  rw [pow_add,mul_assoc,
    show u^m*(u^r*P i) = v^m*(w^m*(u^r*P i)) by rw [show u=w*v from rfl,mul_pow]; ring]
  exact Q.mul_mem_left _ hit

set_option synthInstance.maxHeartbeats 100000 in
private theorem projectionSectionsDimension {m h k a b t : ℕ} (I : Fin m ↪ Fin h)
    {Q : Ideal (BiPoly m)} {J : Ideal (BiPoly h)} {F : Fin k → BiPoly h}
    (fg : ∀ j, F j ∈ coneDegreeSpace h (t,t))
    (contracts : ∀ (P : Fin k → BiPoly m), (∀ i, P i ∈ coneDegreeSpace m (a,b)) →
      (∑ j, F j * coneProjectionRename I (P j)) ∈ J → ∀ i, P i ∈ Q) :
    (k:ℝ)*conePieceDimension Q (a,b) ≤ conePieceDimension J ((a+t : ℕ),(b+t : ℕ)) := by
  classical
  let V := coneDegreeSpace m ((a:ℤ),(b:ℤ))
  let U := coneQuotientPiece Q ((a:ℤ),(b:ℤ))
  let W := coneQuotientPiece J (((a+t : ℕ):ℤ),((b+t : ℕ):ℤ))
  let q₀ := (Ideal.Quotient.mkₐ ℂ Q).toLinearMap
  let q₁ := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  have vFinite : Module.Finite ℂ V := finitePiece m _
  let _ : Module.Finite ℂ V := vFinite
  let _ : Module.Finite ℂ U := Module.Finite.of_fg ((Module.Finite.iff_fg.mp vFinite).map q₀)
  let _ : Module.Finite ℂ W :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp (finitePiece h _)).map q₁)
  let lift := (coneProjectionRename I).toLinearMap
  let s (i : Fin k) : (Fin k → V) →ₗ[ℂ] BiPoly h :=
    (LinearMap.mulLeft ℂ (F i)).comp (lift.comp (V.subtype.comp (LinearMap.proj i)))
  let σ : (Fin k → V) →ₗ[ℂ] BiPoly h := ∑ i, s i
  have sig (P : Fin k → V) : σ P = ∑ i, F i * coneProjectionRename I (P i).val := by
    simp [σ,s,lift]
  let f := (q₁.comp σ).codRestrict W (fun P =>
    ⟨σ P,by rw [sig]; exact projectionSectionsGrade I fg (fun i => (P i).property),rfl⟩)
  let c := (q₀.domRestrict V).codRestrict U (fun v => ⟨v,v.property,rfl⟩)
  let g : (Fin k → V) →ₗ[ℂ] (Fin k → U) := LinearMap.pi (fun i => c.comp (LinearMap.proj i))
  have gs : Function.Surjective g := by
    intro y
    choose P deg eqn using fun i => (y i).property
    refine ⟨fun i => ⟨P i,deg i⟩,?_⟩
    funext i
    exact Subtype.ext (eqn i)
  have kernel : LinearMap.ker f ≤ LinearMap.ker g := by
    intro P hp
    have van : Ideal.Quotient.mk J (σ P) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
    have mem := Ideal.Quotient.eq_zero_iff_mem.mp van
    rw [sig] at mem
    have into := contracts (fun i => (P i).val) (fun i => (P i).property) mem
    apply LinearMap.mem_ker.mpr
    funext i
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (into i))
  have dim := Submodule.finrank_mono kernel
  have df := LinearMap.finrank_range_add_finrank_ker f
  have dg := LinearMap.finrank_range_add_finrank_ker g
  have le := Submodule.finrank_le (LinearMap.range f)
  rw [LinearMap.range_eq_top.mpr gs,finrank_top,Module.finrank_pi_fintype] at dg
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at dg
  change Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ W at le
  have rangeLe : k*finrank ℂ U ≤ finrank ℂ (LinearMap.range f) :=
    Nat.le_of_add_le_add_right (calc
      k*finrank ℂ U + finrank ℂ (LinearMap.ker g) = finrank ℂ (Fin k → V) := dg
      _ = finrank ℂ (LinearMap.range f) + finrank ℂ (LinearMap.ker f) := df.symm
      _ ≤ finrank ℂ (LinearMap.range f) + finrank ℂ (LinearMap.ker g) := Nat.add_le_add_left dim _)
  have out := rangeLe.trans le
  change (k:ℝ)*(finrank ℂ U : ℝ) ≤ (finrank ℂ W : ℝ)
  exact_mod_cast out

/-- On one principal open chosen before the hyperplane, the actual
function-field degree multiplies the projected section's Hilbert function.
The left and right pivots are retained coordinates of that projection. -/
theorem pairedProjectionSectionsOnOpen (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) :
    let k := finrank (pairedField D I) K
    ∃ (u : BiPoly 3) (n : ℕ), X (.inr 0) ∣ u ∧ u ∈ coneDegreeSpace 3 (n,n) ∧ u ∉ imageIdeal D I ∧
      ∀ {c d : ℕ} {g : BiPoly 3}, g ∈ coneDegreeSpace 3 (c,d) →
        let Q := imageIdeal D I ⊔ Ideal.span {g}
        let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {coneProjectionRename I g}
        ∃ N : ℕ, ∀ j ≥ N, ∀ a b : ℕ,
          (k:ℝ)*conePieceDimension (Q.colon {u^j}) (a,b) ≤
            conePieceDimension (J.colon {(coneProjectionRename I u)^j}) ((a+(k-1) : ℕ),(b+(k-1) : ℕ)) := by
  intro k
  obtain ⟨u,v,n,F,uv,ug,un,fg,compare⟩ := pairedProjectionSectionContraction D full I
  refine ⟨u,n,⟨X (.inl 0)*v,by rw [uv]; ring⟩,ug,un,?_⟩
  intro c d g gg Q J
  obtain ⟨N,contracts⟩ := compare gg
  exact ⟨N,fun j jN a b => projectionSectionsDimension I fg (contracts j jN)⟩

end
end SquareFreeQuintic
