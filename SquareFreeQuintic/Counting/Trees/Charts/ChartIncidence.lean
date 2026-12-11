/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartParentBranch
import all SquareFreeQuintic.Geometry.Charts.ChartBranchSection

/-! The cubic equations of the incidence pencil on an original tree chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset IntermediateField OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Eliminate the two scalar coefficients in pᵢ = h(n−θᵢ) using roots zero and one. -/
def incidencePencilRelation {R : Type*} [CommRing R] (p root : Fin 5 → R) (i : Fin 5) : R :=
  (root 0-root 1)*(p i-p 0)-(root 0-root i)*(p 1-p 0)

theorem incidencePencilRelationZero {R : Type*} [CommRing R] (root : Fin 5 → R) (h n : R) (i : Fin 5) :
    incidencePencilRelation (fun j => h*(n-root j)) root i=0 := by
  unfold incidencePencilRelation
  ring

theorem incidencePencilReconstruct {F : Type*} [Field F] (p root : Fin 5 → F)
    (distinct : root 0≠root 1) (difference : p 1≠p 0) (van : ∀ i,incidencePencilRelation p root i=0) :
    ∃ h n : F, h≠0 ∧ ∀ i,p i=h*(n-root i) := by
  let h := (p 1-p 0)/(root 0-root 1)
  have nz : h≠0 := div_ne_zero (sub_ne_zero.mpr difference) (sub_ne_zero.mpr distinct)
  refine ⟨h,p 0/h+root 0,nz,fun i => ?_⟩
  have step : p i-p 0=(root 0-root i)*h := by
    dsimp only [h]
    field_simp [sub_ne_zero.mpr distinct]
    have eqn := van i
    unfold incidencePencilRelation at eqn
    linear_combination eqn
  calc
    p i = p 0+(root 0-root i)*h := by linear_combination step
    _ = _ := by field_simp [nz]; ring

/-- The actual primitive chart point has nonzero conjugate coordinates on
both blocks, with a single nonzero scalar for all five cubic products. -/
theorem integralGridChartIncidence {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (μ n : ℕ) (positive : 0<μ) (α β : 𝓞 K) (na : α≠0) (nb : β≠0)
    (inc : α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ))
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b l r : Fin 5) (p : PrimitiveGridBlock × PrimitiveGridBlock)
    (ha : p.1.val a≠0) (hb : p.2.val b≠0) (s t : ℤ)
    (ra : ∀ i,s*p.1.val i=T.coord α (Equiv.swap 0 l i)) (rb : ∀ i,t*p.2.val i=T.coord β (Equiv.swap 0 r i)) :
    let z := gridAffineRatios (F := ℂ) vars a b p
    let x := fun i => eval z (gridChartForms a (vars.symm ∘ Sum.inl) (integralGridMatrix T l) i)
    let y := fun i => eval z (gridChartForms b (vars.symm ∘ Sum.inr) (integralGridMatrix T r) i)
    (∀ i,x i≠0 ∧ y i≠0) ∧ ∃ h : ℂ,h≠0 ∧ ∀ i,x i^2*y i=h*((n:ℂ)-T.σ i (θ:K)) := by
  intro z x y
  obtain ⟨left,right⟩ := representativeForms vars a b p ha hb (integralGridMatrix T l) (integralGridMatrix T r)
  let A : ℂ := s*p.1.val a
  let B : ℂ := t*p.2.val b
  have rowA (i) : A*x i=T.σ i (α:K) := by
    change A*eval z _=_
    rw [left,←integralGridPrimitiveValues T l α p.1 s ra i]
    dsimp [A]; field_simp
  have rowB (i) : B*y i=T.σ i (β:K) := by
    change B*eval z _=_
    rw [right,←integralGridPrimitiveValues T r β p.2 t rb i]
    dsimp [B]; field_simp
  have ax (i) := mul_ne_zero_iff.mp ((rowA i).trans_ne ((map_ne_zero _).mpr (by exact_mod_cast na)))
  have bys (i) := mul_ne_zero_iff.mp ((rowB i).trans_ne ((map_ne_zero _).mpr (by exact_mod_cast nb)))
  refine ⟨fun i => ⟨(ax i).2,(bys i).2⟩,(μ:ℂ)/(A^2*B),div_ne_zero (by exact_mod_cast positive.ne')
    (mul_ne_zero (pow_ne_zero _ (ax 0).1) (bys 0).1),fun i => ?_⟩
  have row := congrArg (fun k : 𝓞 K => T.σ i (k:K)) inc
  simp only [map_mul,map_pow,map_sub,map_natCast] at row
  rw [←rowA,←rowB] at row
  field_simp [(ax 0).1,(bys 0).1]
  linear_combination row

private theorem mapPencil {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p root : Fin 5 → R) (i : Fin 5) :
    φ (incidencePencilRelation p root i)=incidencePencilRelation (φ ∘ p) (φ ∘ root) i := by
  simp [incidencePencilRelation]

private theorem pencilDegree (A B : Fin 5 → MvPolynomial (Fin 8) ℂ) (root : Fin 5 → ℂ)
    (ha : ∀ i,(A i).totalDegree≤1) (hb : ∀ i,(B i).totalDegree≤1) (i : Fin 5) :
    (incidencePencilRelation (fun j => A j^2*B j) (fun j => C (root j)) i).totalDegree≤3 := by
  have product (j) : (A j^2*B j).totalDegree≤3 :=
    (totalDegree_mul ..).trans (by have := totalDegree_pow (A j) 2; have := ha j; have := hb j; omega)
  have part (j k : Fin 5) :
      ((C (root 0)-C (root j))*(A k^2*B k-A 0^2*B 0)).totalDegree≤3 := by
    rw [←map_sub]
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub ..).trans (max_le (product _) (product _))
  exact (totalDegree_sub ..).trans (max_le (part 1 i) (part i 1))

/-- A single point with nonvanishing coordinates certifies the open
conditions at the generic point of any incident prime component. -/
theorem gridGenericIncidence (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (A B : Fin 5 → MvPolynomial (Fin 8) ℂ) (root : Fin 5 → ℂ) (distinct : root 0≠root 1)
    (z : Fin 8 → ℂ) (onI : ∀ g∈I,eval z g=0) :
    let P := fun i => A i^2*B i
    (∀ i,incidencePencilRelation P (fun j => C (root j)) i∈I) →
    ((∀ i,eval z (A i)≠0 ∧ eval z (B i)≠0) ∧ ∃ h n : ℂ,h≠0 ∧ ∀ i,eval z (P i)=h*(n-root i)) →
    let F := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)
    let q : MvPolynomial (Fin 8) ℂ →+* F := (aeval (genericPoint I)).toRingHom
    (∀ i,q (A i)≠0 ∧ q (B i)≠0) ∧ ∃ h n : F,h≠0 ∧ ∀ i,q (P i)=h*(n-algebraMap ℂ F (root i)) := by
  intro P all actual F q
  let c := algebraMap ℂ F
  have specialize (g) (zero : q g=0) : eval z g=0 :=
    onI g ((aeval_genericPoint_eq_zero_iff I g).mp zero)
  obtain ⟨unit,h,n,nh,atCenter⟩ := actual
  have gu (i) : q (A i)≠0 ∧ q (B i)≠0 :=
    ⟨fun e => (unit i).1 (specialize _ e),fun e => (unit i).2 (specialize _ e)⟩
  have diff : q (P 1)≠q (P 0) := by
    intro same
    have e := specialize (P 1-P 0) (by rw [map_sub,same,sub_self])
    rw [map_sub,sub_eq_zero,atCenter,atCenter] at e
    exact distinct (sub_right_inj.mp (mul_left_cancel₀ nh e)).symm
  have van (i) : incidencePencilRelation (q ∘ P) (c ∘ root) i=0 := by
    have e : q (incidencePencilRelation P (fun j => C (root j)) i)=0 := (aeval_genericPoint_eq_zero_iff I _).mpr (all i)
    have eqC (j) : q (C (root j))=c (root j) := aeval_C _ _
    simpa only [Function.comp_def,eqC] using (mapPencil q P (fun j => C (root j)) i).symm.trans e
  obtain ⟨scale,time,ns,eqn⟩ := incidencePencilReconstruct (q ∘ P) (c ∘ root) (c.injective.ne distinct) diff van
  exact ⟨gu,scale,time,ns,eqn⟩

/-- On a stable prime parent carrying balanced factorization rows, either
a proper affine cubic vanishes on the sample or the parent function
field carries an incidence branch with the prescribed normalized blocks. -/
theorem gridParentIncidenceOrCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (hF : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ) (μ : ℕ) (pos : 0<μ)
    (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (stable : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, I=I.map (MvPolynomial.mapEquiv (Fin 8) σ.toRingEquiv).toRingHom)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b l r : Fin 5) {ι : Type*} (center : ι)
    (pts : ι → PrimitiveGridBlock × PrimitiveGridBlock)
    (axes : ∀ z,(pts z).1.val a≠0 ∧ (pts z).2.val b≠0)
    (onParent : ∀ z,∀ g∈I, eval (gridAffineRatios vars a b (pts z)) g=0)
    (rows : ∀ z,∃ (n : ℕ) (α β : 𝓞 K) (s t : ℤ), α≠0 ∧ β≠0 ∧ α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ) ∧
      (∀ k,s*(pts z).1.val k=T.coord α (Equiv.swap 0 l k)) ∧
       ∀ k,t*(pts z).2.val k=T.coord β (Equiv.swap 0 r k)) :
    (∃ g : MvPolynomial (Fin 8) ℂ,g.totalDegree≤3 ∧ g∉I ∧ ∀ z,eval (gridAffineRatios vars a b (pts z)) g=0) ∨
    let w := genericPoint I
    let A := fun i => aeval w (gridChartForms a (vars.symm ∘ Sum.inl) (integralGridMatrix T l) i)
    let B := fun i => aeval w (gridChartForms b (vars.symm ∘ Sum.inr) (integralGridMatrix T r) i)
    ∃ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)), D.f=f ∧ D.θ=(fun i => T.σ i (θ:K)) ∧
      A 0≠0 ∧ B 0≠0 ∧ (∀ i,A i=A 0*D.a i) ∧ ∀ i,B i=B 0*D.b i := by
  classical
  let A := gridChartForms a (vars.symm ∘ Sum.inl) (integralGridMatrix T l)
  let B := gridChartForms b (vars.symm ∘ Sum.inr) (integralGridMatrix T r)
  let P := fun i => A i^2*B i
  let root := fun i => T.σ i (θ:K)
  let R := fun i => incidencePencilRelation P (fun j => C (root j)) i
  let ev := fun z => eval (gridAffineRatios (F := ℂ) vars a b (pts z))
  have actual z : (∀ i,ev z (A i)≠0 ∧ ev z (B i)≠0) ∧
      ∃ h n : ℂ,h≠0 ∧ ∀ i,ev z (P i)=h*(n-root i) := by
    obtain ⟨n,α,β,s,t,na,nb,inc,ra,rb⟩ := rows z
    obtain ⟨unit,h,nh,e⟩ := integralGridChartIncidence T θ μ n pos α β na nb inc vars a b l r (pts z)
      (axes z).1 (axes z).2 s t ra rb
    exact ⟨unit,h,n,nh,fun i => by simpa only [P,map_mul,map_pow] using e i⟩
  by_cases all : ∀ i,R i∈I
  · right
    let F := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)
    let q : MvPolynomial (Fin 8) ℂ →+* F := (aeval (genericPoint I)).toRingHom
    let c := algebraMap ℂ F
    have inj : Function.Injective root := gridConjugateRootsInjective T θ model
      (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    obtain ⟨gu,scale,time,ns,eqn⟩ := gridGenericIncidence I A B root (inj.ne (by decide)) _
      (onParent center) all (actual center)
    have raw (i) : q (P i)=scale*(time-c (root i)) := eqn i
    obtain ⟨_,gen,desc⟩ := gridParentGeneric I
    obtain ⟨D,df,dr,_,da,db⟩ := gridParentBranch T f hF θ model (genericPoint I) gen
      (fun σ => desc σ (stable σ)) vars a b l r time scale ns gu
      (fun i => by
        change q (A i)^2*q (B i)=scale*(time-c (root i))
        simpa only [P,map_mul,map_pow] using raw i)
    refine ⟨D,df,dr,(gu 0).1,(gu 0).2,fun i => ?_,fun i => ?_⟩
    · rw [da]
      change q (A i)=q (A 0)*(q (A i)/q (A 0))
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ (gu 0).1]
    · rw [db]
      change q (B i)=q (B 0)*(q (B i)/q (B 0))
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ (gu 0).2]
  · left
    obtain ⟨i,live⟩ := not_forall.mp all
    refine ⟨R i,pencilDegree A B root (fun j => gridChartFormDegree _ _ _ j) (fun j => gridChartFormDegree _ _ _ j) i,live,fun z => ?_⟩
    obtain ⟨_,h,n,_,e⟩ := actual z
    have eqn : (ev z) ∘ P=fun j => h*(n-root j) := funext e
    change ev z (incidencePencilRelation P _ i)=0
    rw [mapPencil,eqn]
    simpa only [ev,Function.comp_def,eval_C] using incidencePencilRelationZero root h n i

end
end SquareFreeQuintic
