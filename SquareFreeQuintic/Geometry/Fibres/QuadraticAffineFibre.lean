/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.BirationalAffineFibre
import all SquareFreeQuintic.Geometry.Fibres.BirationalAffineFibre
import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceRightProjectionField
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-! The affine projection model for a retained pair of actual field degree two. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial Module Submodule
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

set_option maxHeartbeats 800000 in
/-- Above the retained affine coordinate plane, a coordinate outside the
quadratic base field generates the extension. One base denominator clears
its quadratic equation and every coordinate's linear representation. -/
theorem affineQuadraticProjectionModel {m : ℕ} (a : Fin m → K) (ι : Fin 2 → Fin m)
    (gen : IntermediateField.adjoin ℂ (Set.range a) = ⊤)
    (degree : finrank (IntermediateField.adjoin ℂ (Set.range (a ∘ ι))) K = 2) :
    ∃ (j : Fin m) (d : MvPolynomial (Fin 2) ℂ) (c b : Option (Fin m) → MvPolynomial (Fin 2) ℂ),
      a j ∉ IntermediateField.adjoin ℂ (Set.range (a ∘ ι)) ∧ aeval (a ∘ ι) d ≠ 0 ∧
      aeval (a ∘ ι) d * a j^2 = aeval (a ∘ ι) (c none) + aeval (a ∘ ι) (b none)*a j ∧
      ∀ i, aeval (a ∘ ι) d*a i = aeval (a ∘ ι) (c (some i)) + aeval (a ∘ ι) (b (some i))*a j := by
  classical
  let t := a ∘ ι
  let F := IntermediateField.adjoin ℂ (Set.range t)
  have index : finrank F K = 2 := degree
  let _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [index]; decide)
  have proper : F ≠ ⊤ := fun h => by
    have one := IntermediateField.finrank_eq_one_iff_eq_top.mpr h
    omega
  obtain ⟨j,hj⟩ : ∃ j, a j ∉ F := by
    by_contra! h
    apply proper
    exact top_unique (gen ▸ IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact h i))
  let u : Fin 2 → K := ![a j,1]
  have independent : LinearIndependent F u := linearIndependent_fin2.mpr ⟨one_ne_zero,fun x equal => hj (by
    change x • (1:K)=a j at equal
    rw [Algebra.smul_def,mul_one] at equal
    exact equal ▸ x.property)⟩
  have spanning := (independent.span_eq_top_of_card_eq_finrank' (by rw [index,Fintype.card_fin])).ge
  let v := Module.Basis.mk independent spanning
  let z (i : Option (Fin m)) : K := i.elim (a j^2) a
  let coeff (i : Option (Fin m) × Fin 2) : F := v.repr (z i.1) i.2
  have value (i : Option (Fin m)) : F.val (coeff (i,1))+F.val (coeff (i,0))*a j=z i := by
    have h := v.sum_repr (z i)
    have coe : (v : Fin 2 → K)=u := Module.Basis.coe_mk independent spanning
    rw [Fin.sum_univ_two,coe] at h
    change coeff (i,0) • (a j)+coeff (i,1) • (1:K)=z i at h
    simp only [Algebra.smul_def,mul_one] at h
    exact (add_comm _ _).trans h
  let σ := Fintype.equivFin (Option (Fin m) × Fin 2)
  let T := adjoinedCoordinate t
  obtain ⟨d,n,nz,frac⟩ := commonCoordinateDenominator (coeff ∘ σ.symm) T (adjoinedCoordinateGenerates t)
  have comp (p : MvPolynomial (Fin 2) ℂ) : F.val (aeval T p)=aeval t p :=
    MvPolynomial.comp_aeval_apply T F.val p
  let c (i : Option (Fin m)) := n (σ (i,1))
  let b (i : Option (Fin m)) := n (σ (i,0))
  have num (i : Option (Fin m)) (k : Fin 2) : aeval t (n (σ (i,k)))=aeval t d*F.val (coeff (i,k)) := by
    have q := congrArg F.val (frac (σ (i,k)))
    change F.val (aeval T (n (σ (i,k))))=F.val (aeval T d*coeff (σ.symm (σ (i,k)))) at q
    rw [map_mul,comp,comp,Equiv.symm_apply_apply] at q
    exact q
  have clear (i : Option (Fin m)) : aeval t d * z i=aeval t (c i)+aeval t (b i)*a j := by
    change aeval t d*z i=aeval t (n (σ (i,1)))+aeval t (n (σ (i,0)))*a j
    rw [num,num,mul_assoc,←mul_add,value]
  exact ⟨j,d,c,b,hj,fun h => nz (F.val.injective ((comp d).trans (h.trans (map_zero F.val).symm))),
    clear none,fun i => clear (some i)⟩

private def affineQuad {R : Type} [CommRing R] (b c : R) : Polynomial R :=
  Polynomial.X^2-Polynomial.C b*Polynomial.X-Polynomial.C c

private theorem affineQuadMonic {R : Type} [CommRing R] [Nontrivial R] (b c : R) :
    (affineQuad b c).Monic ∧ (affineQuad b c).natDegree=2 := by
  have degree : (affineQuad b c).natDegree ≤ 2 := by
    have first : ((Polynomial.X:Polynomial R)^2).natDegree ≤ 2 := by simp
    have second : (Polynomial.C b*Polynomial.X).natDegree ≤ 2 := by
      apply Polynomial.natDegree_mul_le.trans
      simp
    have last : (Polynomial.C c).natDegree ≤ 2 := by simp
    simpa only [max_self,affineQuad] using
      Polynomial.natDegree_sub_le_of_le (Polynomial.natDegree_sub_le_of_le first second) last
  have coeff : (affineQuad b c).coeff 2=1 := by
    simp [affineQuad,Polynomial.coeff_X_pow]
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 degree coeff,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero degree (coeff ▸ one_ne_zero)⟩

set_option maxHeartbeats 1600000 in
/-- Over a principal open, the actual affine fibre of a projection of
degree two consists of two distinct points. The open is obtained from
the common denominator and quadratic discriminant. -/
theorem affineQuadraticFibrePoints {m : ℕ} (a : Fin m → K) (ι : Fin 2 → Fin m)
    (ind : AlgebraicIndependent ℂ (a ∘ ι))
    (gen : IntermediateField.adjoin ℂ (Set.range a)=⊤)
    (degree : finrank (IntermediateField.adjoin ℂ (Set.range (a ∘ ι))) K=2) :
    ∃ bad : MvPolynomial (Fin 2) ℂ, bad≠0 ∧ ∀ s : Fin 2 → ℂ, aeval s bad≠0 →
      ∃ z w : Fin m → ℂ, z≠w ∧ ∀ x : Fin m → ℂ,
        ((∀ i,x (ι i)=s i) ∧ ∀ P : MvPolynomial (Fin m) ℂ, aeval a P=0 → aeval x P=0) ↔ x=z ∨ x=w := by
  classical
  let A := MvPolynomial (Fin 2) ℂ
  let t := a ∘ ι
  let F := IntermediateField.adjoin ℂ (Set.range t)
  have index : finrank F K=2 := degree
  let _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [index]; decide)
  obtain ⟨j,d,c,b,out,nd,square,line⟩ := affineQuadraticProjectionModel a ι gen degree
  let Z := aeval t d * a j
  let Q : Polynomial A := affineQuad (b none) (d*c none)
  let v (i : Fin m) : Polynomial A := Polynomial.C (d*c (some i))+Polynomial.C (b (some i))*Polynomial.X
  let ev : Polynomial A →ₐ[ℂ] K := Polynomial.eval₂AlgHom (aeval t) Z (fun _ => Commute.all ..)
  have evC (c : A) : ev (Polynomial.C c)=aeval t c := Polynomial.eval₂_C ..
  have evX : ev Polynomial.X=Z := Polynomial.eval₂_X ..
  let φ : A →ₐ[ℂ] F := aeval (adjoinedCoordinate t)
  have comp (P : A) : F.val (φ P)=aeval t P :=
    MvPolynomial.comp_aeval_apply (adjoinedCoordinate t) F.val P
  have φinj : Function.Injective φ := by
    intro P R same
    apply algebraicIndependent_iff_injective_aeval.mp ind
    rw [←comp,←comp,same]
  have outside : Z ∉ F := by
    intro incl
    have m : aeval t d ∈ F := comp d ▸ (φ d).property
    have v := F.div_mem incl m
    change aeval t d * a j / aeval t d ∈ F at v
    rw [mul_div_cancel_left₀ _ nd] at v
    exact out v
  have zPrime : Nat.Prime (finrank F K) := index.symm ▸ Nat.prime_two
  have simple : IntermediateField.adjoin F {Z}=⊤ := by
    apply ((IntermediateField.isSimpleOrder_of_finrank_prime F K zPrime).eq_bot_or_eq_top _).resolve_left
    intro eq
    obtain ⟨u,hu⟩ := IntermediateField.mem_bot.mp (eq ▸ IntermediateField.mem_adjoin_simple_self F Z)
    exact outside (hu ▸ u.property)
  have zero : ev Q=0 := by
    simp only [Q,affineQuad,map_sub,map_pow,map_mul,evC,evX]
    dsimp only [Z]
    change aeval t d*a j^2=aeval t (c none)+aeval t (b none)*a j at square
    linear_combination (aeval t d)*square
  have values (i : Fin m) : ev (v i)=(aeval t d)^2*a i := by
    simp only [v,map_add,map_mul,evC,evX]
    dsimp only [Z]
    have vol : aeval t d*a i=aeval t (c (some i))+aeval t (b (some i))*a j := line i
    linear_combination -(aeval t d)*vol
  have evaluate (P : Polynomial A) : Polynomial.aeval Z (P.map φ.toRingHom)=ev P := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    have h : (algebraMap F K).comp φ.toRingHom=(aeval t).toRingHom := RingHom.ext comp
    rw [h]
    rfl
  have monic := (affineQuadMonic (b none) (d*c none)).1
  have qdeg := (affineQuadMonic (b none) (d*c none)).2
  have fint := IsIntegral.of_finite F Z
  have minimum : Q.map φ.toRingHom=minpoly F Z := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic fint) (monic.map _)
    · exact minpoly.dvd F Z ((evaluate Q).trans zero)
    · rw [Polynomial.natDegree_map_eq_of_injective φinj,qdeg,
        (Field.primitive_element_iff_minpoly_natDegree_eq F Z).mp simple,index]
  have divides (P : Polynomial A) (hp : ev P=0) : Q ∣ P := by
    apply (Polynomial.map_dvd_map φ.toRingHom φinj monic).mp
    rw [minimum]
    exact minpoly.dvd F Z ((evaluate P).trans hp)
  let Δ : A := (b none)^2+4*d*c none
  have delta : aeval t Δ ≠ 0 := by
    intro dead
    have ident : aeval t Δ=(2*Z-aeval t (b none))^2 := by
      have q : Z^2-aeval t (b none)*Z-aeval t d*aeval t (c none)=0 := by
        simpa only [Q,affineQuad,map_sub,map_mul,map_pow,evC,evX] using zero
      simp only [Δ,map_add,map_mul,map_pow,map_ofNat]
      linear_combination -4*q
    have eq : 2*Z=aeval t (b none) := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp (ident.symm.trans dead))
    apply outside
    have mem : aeval t (b none) ∈ F := comp _ ▸ (φ (b none)).property
    have two : (2:K)∈F := by simpa only [one_add_one_eq_two] using F.add_mem F.one_mem F.one_mem
    have ntwo : (2:K)≠0 := by
      simpa only [map_ofNat] using (map_ne_zero (algebraMap ℂ K)).mpr (show (2:ℂ)≠0 by norm_num)
    have same : Z=aeval t (b none)/2 := (eq_div_iff ntwo).mpr ((mul_comm ..).trans eq)
    exact same.symm ▸ F.div_mem mem two
  refine ⟨d*Δ,fun h => (mul_ne_zero nd delta) (by rw [←map_mul,h,map_zero]),fun s good => ?_⟩
  have dg : aeval s d≠0 := fun h => good (by rw [map_mul,h,zero_mul])
  have sg : aeval s Δ≠0 := fun h => good (by rw [map_mul,h,mul_zero])
  obtain ⟨u,us⟩ := IsAlgClosed.exists_pow_nat_eq (aeval s Δ) (by decide : 0 < 2)
  have un : u≠0 := fun h => sg (us.symm.trans (by rw [h]; norm_num))
  let r₀ := (aeval s (b none)+u)/2
  let r₁ := (aeval s (b none)-u)/2
  have separate : r₀≠r₁ := fun eq => un (by dsimp only [r₀,r₁] at eq; linear_combination eq)
  let es (r : ℂ) : Polynomial A →ₐ[ℂ] ℂ := Polynomial.eval₂AlgHom (aeval s) r (fun _ => Commute.all ..)
  have esC (r : ℂ) (c : A) : es r (Polynomial.C c)=aeval s c := Polynomial.eval₂_C ..
  have esX (r : ℂ) : es r Polynomial.X=r := Polynomial.eval₂_X ..
  have roots (r : ℂ) : es r Q=0 ↔ r=r₀ ∨ r=r₁ := by
    have factor : es r Q=(r-r₀)*(r-r₁) := by
      simp only [Q,affineQuad,map_sub,map_mul,map_pow,esC,esX,r₀,r₁]
      simp only [Δ,map_add,map_mul,map_pow,map_ofNat] at us
      linear_combination (1/4:ℂ)*us
    rw [factor,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  have descend (r : ℂ) (root : es r Q=0) (P : Polynomial A) (rel : ev P=0) : es r P=0 := by
    obtain ⟨R,rfl⟩ := divides P rel
    rw [map_mul,root,zero_mul]
  let x (r : ℂ) (i : Fin m) := es r (v i)/(aeval s d)^2
  have xj (r : ℂ) (root : es r Q=0) : x r j=r/aeval s d := by
    have rel : ev (v j-Polynomial.C d*Polynomial.X)=0 := by
      rw [map_sub,map_mul,values,sub_eq_zero,evC,evX]
      dsimp only [Z]
      ring
    have h := descend r root _ rel
    rw [map_sub,map_mul,sub_eq_zero,esC,esX] at h
    rw [show x r j=es r (v j)/(aeval s d)^2 from rfl,h]
    field_simp [dg]
  have xaxes (r : ℂ) (root : es r Q=0) (i : Fin 2) : x r (ι i)=s i := by
    have rel : ev (v (ι i)-Polynomial.C (d^2*X i))=0 := by
      rw [map_sub,values,sub_eq_zero,evC,map_mul,map_pow,aeval_X]
      rfl
    have h := descend r root _ rel
    rw [map_sub,sub_eq_zero,esC,map_mul,map_pow,aeval_X] at h
    exact (div_eq_iff (pow_ne_zero _ dg)).mpr (h.trans (mul_comm ..))
  have xkernel (r : ℂ) (root : es r Q=0) (P : MvPolynomial (Fin m) ℂ) (rel : aeval a P=0) : aeval (x r) P=0 := by
    obtain ⟨L,hom,equal⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin (m+1)) (p := P) le_rfl
    let B : Fin (m+1) → Polynomial A := Fin.cons (Polynomial.C (d^2)) v
    have generic : (fun i => ev (B i))=(aeval t d)^2 • Fin.cons 1 a := by
      funext i
      cases i using Fin.cases with
      | zero =>
        change ev (Polynomial.C (d^2))=(aeval t d)^2*1
        rw [evC,map_pow,mul_one]
      | succ i => exact values i
    have specialize : (fun i => es r (B i))=(aeval s d)^2 • Fin.cons 1 (x r) := by
      funext i
      cases i using Fin.cases with
      | zero =>
        change es r (Polynomial.C (d^2))=(aeval s d)^2*1
        rw [esC,map_pow,mul_one]
      | succ i => exact (mul_div_cancel₀ (es r (v i)) (pow_ne_zero _ dg)).symm
    have g : ev (aeval B L)=0 := by
      rw [MvPolynomial.comp_aeval_apply,generic,hom.aeval_smul_of_algebra,
        ←Fin.insertNth_zero',←TauCeti.aeval_dehomogenize,equal,rel,smul_zero]
    have h := descend r root (aeval B L) g
    rw [MvPolynomial.comp_aeval_apply,specialize,hom.aeval_smul_of_algebra,
      ←Fin.insertNth_zero',←TauCeti.aeval_dehomogenize,equal,smul_eq_mul,mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ (pow_ne_zero _ dg))
  have zRoot := (roots r₀).mpr (Or.inl rfl)
  have wRoot := (roots r₁).mpr (Or.inr rfl)
  refine ⟨x r₀,x r₁,fun h => separate ?_,fun p => ⟨?_,?_⟩⟩
  · have eq := congrFun h j
    rw [xj r₀ zRoot,xj r₁ wRoot] at eq
    exact (div_left_inj₀ dg).mp eq
  · rintro ⟨axis,van⟩
    have rho (R : A) : aeval p (rename ι R)=aeval s R := by rw [aeval_rename,show p ∘ ι=s from funext axis]
    let r := aeval s d*p j
    have rq : es r Q=0 := by
      let G : MvPolynomial (Fin m) ℂ := rename ι d*X j^2-rename ι (c none)-rename ι (b none)*X j
      have eq : aeval a G=0 := by
        simp only [G,map_sub,map_mul,map_pow,aeval_rename,aeval_X]
        linear_combination square
      have h := van G eq
      simp only [G,map_sub,map_mul,map_pow,rho,aeval_X] at h
      simp only [Q,affineQuad,map_sub,map_mul,map_pow,esC,esX,r]
      linear_combination (aeval s d)*h
    have eqP : p=x r := by
      funext i
      let G : MvPolynomial (Fin m) ℂ := rename ι d*X i-rename ι (c (some i))-rename ι (b (some i))*X j
      have eq : aeval a G=0 := by
        simp only [G,map_sub,map_mul,aeval_rename,aeval_X]
        linear_combination line i
      have h := van G eq
      simp only [G,map_sub,map_mul,rho,aeval_X] at h
      apply (eq_div_iff (pow_ne_zero _ dg)).mpr
      simp only [v,map_add,map_mul,esC,esX,r]
      linear_combination (aeval s d)*h
    rcases (roots r).mp rq with h|h
    · exact Or.inl (h ▸ eqP)
    · exact Or.inr (h ▸ eqP)
  · rintro (rfl|rfl)
    · exact ⟨xaxes _ zRoot,xkernel _ zRoot⟩
    · exact ⟨xaxes _ wRoot,xkernel _ wRoot⟩

end
end SquareFreeQuintic
