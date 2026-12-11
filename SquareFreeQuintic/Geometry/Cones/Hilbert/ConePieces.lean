/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.ConeIncidence
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertCoordinates
public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeHilbert
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.Ideal.Quotient.Colon
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-! Bigraded pieces of the successive complete intersections. Integer
degrees allow shifted pieces with a negative coordinate to vanish. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

def coneBlockWeight {h : ℕ} : Fin h ⊕ Fin h → ℤ × ℤ :=
  Sum.elim (fun _ => (1,0)) (fun _ => (0,1))

abbrev coneDegreeSpace (h : ℕ) := weightedHomogeneousSubmodule ℂ (coneBlockWeight (h := h))

private theorem blockWeight_sum {h : ℕ} (m : (Fin h ⊕ Fin h) →₀ ℕ) :
    Finsupp.weight coneBlockWeight m =
      ((↑(∑ i, m (.inl i)) : ℤ), (↑(∑ i, m (.inr i)) : ℤ)) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  ext <;> simp [coneBlockWeight, Prod.fst_sum, Prod.snd_sum]

/-- The support characterization of bidegree applies over
any coefficient semiring, including rings of integers. -/
theorem gridBidegreeIffWeight {R : Type*} [CommSemiring R] {h a b : ℕ} (P : MvPolynomial (Fin h ⊕ Fin h) R) :
    (∀ m ∈ P.support, (∑ i, m (.inl i)) = a ∧ (∑ i, m (.inr i)) = b) ↔
      IsWeightedHomogeneous coneBlockWeight P ((a:ℤ),(b:ℤ)) := by
  change (∀ m ∈ P.support, _) ↔ ∀ ⦃m⦄, P.coeff m ≠ 0 → _
  simp only [mem_support_iff,blockWeight_sum,Prod.mk.injEq,Nat.cast_inj]

theorem bidegree_iff_coneWeight {h a b : ℕ} (P : BiPoly h) :
    bidegree P a b ↔ P ∈ coneDegreeSpace h (a,b) := gridBidegreeIffWeight P

private def blockExponents (h a b : ℕ) :
    {m : (Fin h ⊕ Fin h) →₀ ℕ // Finsupp.weight coneBlockWeight m = ((a:ℤ),(b:ℤ))} ≃
      Sym (Fin h) a × Sym (Fin h) b := by
  let e : {m : (Fin h ⊕ Fin h) →₀ ℕ // Finsupp.weight coneBlockWeight m = ((a:ℤ),(b:ℤ))} ≃
      {f : Fin h → ℕ // ∑ i, f i = a} × {g : Fin h → ℕ // ∑ i, g i = b} := {
    toFun := fun ⟨m,hm⟩ => by
      simp only [blockWeight_sum, Prod.mk.injEq, Nat.cast_inj] at hm
      exact (⟨_,hm.1⟩,⟨_,hm.2⟩)
    invFun := fun (f,g) => ⟨Finsupp.equivFunOnFinite.symm (Sum.elim f.val g.val), by
      simp [blockWeight_sum,f.property,g.property]⟩
    left_inv := by intro m; ext i; cases i <;> rfl
    right_inv := by intro ⟨f,g⟩; rfl }
  exact e.trans ((Sym.equivNatSumOfFintype _ a).symm.prodCongr (Sym.equivNatSumOfFintype _ b).symm)

private theorem piece_negative {h : ℕ} {d : ℤ × ℤ} (hn : d.1 < 0 ∨ d.2 < 0) :
    coneDegreeSpace h d = ⊥ := by
  apply le_antisymm _ bot_le
  intro P hp
  apply (show P = 0 → P ∈ (⊥ : Submodule ℂ (BiPoly h)) by simp)
  apply IsWeightedHomogeneous.eq_zero_of_no_monomials hp
  intro m hm
  rw [blockWeight_sum] at hm
  rcases d with ⟨x,y⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
  rcases hn with h|h <;> exact (Int.natCast_nonneg _).not_gt h

private theorem piece_positive (h a b : ℕ) :
    Module.Finite ℂ (coneDegreeSpace h (a,b)) ∧
      Module.finrank ℂ (coneDegreeSpace h (a,b)) = Fintype.card (Sym (Fin h) a × Sym (Fin h) b) := by
  classical
  rw [coneDegreeSpace,weightedHomogeneousSubmodule_eq_finsupp_supported]
  let B := (basisRestrictSupport ℂ {m : (Fin h ⊕ Fin h) →₀ ℕ |
    Finsupp.weight coneBlockWeight m = ((a:ℤ),(b:ℤ))}).reindex (blockExponents h a b)
  exact ⟨Module.Finite.of_basis B,Module.finrank_eq_card_basis B⟩

private instance finitePiece (h : ℕ) (d : ℤ × ℤ) : Module.Finite ℂ (coneDegreeSpace h d) := by
  rcases d with ⟨x,y⟩
  by_cases hn : x < 0 ∨ y < 0
  · rw [piece_negative hn]; infer_instance
  · push Not at hn
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := And.intro (Int.eq_ofNat_of_zero_le hn.1) (Int.eq_ofNat_of_zero_le hn.2)
    exact (piece_positive h a b).1

abbrev coneQuotientPiece {h : ℕ} (I : Ideal (BiPoly h)) (d : ℤ × ℤ) :=
  (coneDegreeSpace h d).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

/-- Dimension of the indicated homogeneous subspace of the affine cone quotient. -/
def conePieceDimension {h : ℕ} (I : Ideal (BiPoly h)) (d : ℤ × ℤ) : ℝ :=
  Module.finrank ℂ (coneQuotientPiece I d)

private theorem bot_dimension (h a b x y : ℕ) :
    conePieceDimension (h := h+1) ⊥ ((a:ℤ)-x,(b:ℤ)-y) = coneBoxCount h a b x y := by
  let f := (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (BiPoly (h+1)))).toLinearMap
  have inj : Function.Injective f := (RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk _)).mpr (Ideal.mk_ker)
  rw [conePieceDimension,(Submodule.equivMapOfInjective f inj _).finrank_eq.symm,coneBoxCount]
  split_ifs with hxy
  · rw [← Nat.cast_sub hxy.1,← Nat.cast_sub hxy.2,(piece_positive _ _ _).2]
    simp only [Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_fin,Nat.cast_mul]
    congr 1 <;> congr 1 <;> rw [show ∀ n : ℕ, h+1+n-1 = n+h by omega, Nat.choose_symm_add]
  · have hn : (a:ℤ)-x < 0 ∨ (b:ℤ)-y < 0 := by omega
    rw [piece_negative hn]; simp

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The kernel on a single bidegree is the shifted piece of the colon
quotient, also when the cutting equation is a zero divisor. -/
theorem conePieceColonCut {h : ℕ} (I : Ideal (BiPoly h))
    (hom : I.IsHomogeneous (coneDegreeSpace h)) {P : BiPoly h} {u : ℤ × ℤ}
    (hp : P ∈ coneDegreeSpace h u) (d : ℤ × ℤ) :
    conePieceDimension I d = conePieceDimension (I ⊔ Ideal.span {P}) d +
      conePieceDimension (I.colon {P}) (d-u) := by
  classical
  let J := I ⊔ Ideal.span {P}
  let q := Ideal.Quotient.mkₐ ℂ I
  let q' := Ideal.Quotient.mkₐ ℂ J
  let φ := Ideal.Quotient.factorₐ ℂ (show I ≤ J from le_sup_left)
  let f := φ.toLinearMap.domRestrict (coneQuotientPiece I d)
  have range_f : LinearMap.range f = coneQuotientPiece J d := by
    rw [LinearMap.range_domRestrict,coneQuotientPiece,← Submodule.map_comp]
    rfl
  let U := coneQuotientPiece (I.colon {P}) (d-u)
  let V := coneQuotientPiece I d
  let m := (TauCeti.ColonQuotient.mulColon ℂ I P).domRestrict U
  have mv (v : U) : m v ∈ V := by
    obtain ⟨r,hr,er⟩ := v.property
    have degree : u+(d-u) = d := by abel
    refine ⟨P*r,degree ▸ IsWeightedHomogeneous.mul hp hr,?_⟩
    change q (P*r) = TauCeti.ColonQuotient.mulColon ℂ I P v.val
    rw [← er]
    exact (TauCeti.ColonQuotient.mulColon_mk ℂ I P r).symm
  let g := m.codRestrict V mv
  have inj : Function.Injective g := fun x y e => Subtype.ext
    (TauCeti.ColonQuotient.mulColon_injective ℂ I P (congrArg Subtype.val e))
  have exactness : LinearMap.range g = LinearMap.ker f := by
    ext v
    constructor
    · rintro ⟨v,rfl⟩
      exact (TauCeti.ColonQuotient.exact_mulColon_factorₐ ℂ I P _).mpr ⟨v.val,rfl⟩
    · intro hv
      obtain ⟨p,hp',ep⟩ := v.property
      have pj : p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (show q' p = 0 by
        change φ (q p) = 0
        rw [show q p = v.val from ep]
        exact hv)
      rw [show J = Ideal.span {P} ⊔ I from sup_comm ..] at pj
      obtain ⟨r,b,hb,eqn⟩ := Ideal.mem_span_singleton_sup.mp pj
      let r' := (DirectSum.decompose (coneDegreeSpace h) r (d-u) : BiPoly h)
      let b' := (DirectSum.decompose (coneDegreeSpace h) b d : BiPoly h)
      have hh := congrArg (GradedRing.proj (coneDegreeSpace h) d) eqn
      rw [map_add] at hh
      have mulProj : GradedRing.proj (coneDegreeSpace h) d (r*P) = r' * P := by
        have hr := DirectSum.coe_decompose_mul_add_of_right_mem (coneDegreeSpace h) (a := r) (i := d-u) hp
        rw [show d-u+u = d by abel] at hr
        exact hr
      rw [mulProj,GradedRing.proj_apply,GradedRing.proj_apply,DirectSum.decompose_of_mem_same _ hp'] at hh
      have hb' : b' ∈ I := hom d hb
      have eqn' : q (r'*P+b') = q p := congrArg q hh
      rw [map_add,map_mul,show q b' = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb',add_zero,mul_comm] at eqn'
      refine ⟨⟨_,⟨r',(DirectSum.decompose (coneDegreeSpace h) r (d-u)).property,rfl⟩⟩,Subtype.ext ?_⟩
      change TauCeti.ColonQuotient.mulColon ℂ I P (Ideal.Quotient.mk _ r') = v.val
      rw [TauCeti.ColonQuotient.mulColon_mk]
      exact (map_mul q P r').trans (eqn'.trans ep)
  have ker_dim := LinearMap.finrank_range_of_inj inj
  rw [exactness] at ker_dim
  have dims := LinearMap.finrank_range_add_finrank_ker f
  rw [ker_dim,range_f] at dims
  unfold conePieceDimension
  exact_mod_cast dims.symm

/-- Multiplication by a nonzero homogeneous element in a domain accounts
for exactly the kernel of the next cut, in every integer bidegree. -/
theorem conePieceCut {h : ℕ} (I : Ideal (BiPoly h)) (prime : I.IsPrime)
    (hom : I.IsHomogeneous (coneDegreeSpace h)) {P : BiPoly h} {u : ℤ × ℤ}
    (hp : P ∈ coneDegreeSpace h u) (hn : P ∉ I) (d : ℤ × ℤ) :
    conePieceDimension (I ⊔ Ideal.span {P}) d =
      conePieceDimension I d - conePieceDimension I (d-u) := by
  have colon : I.colon {P} = I := le_antisymm (fun r hr =>
    (prime.mem_or_mem (Submodule.mem_colon_singleton.mp hr)).resolve_right hn) Ideal.le_colon
  have split := conePieceColonCut I hom hp d
  rw [colon] at split
  linarith

private theorem relation_degree {h : ℕ} (θ : Fin h → ℂ) (o j i : Fin h) :
    incidenceRelation θ o j i ∈ coneDegreeSpace h (2,1) := by
  have prod (k : Fin h) : productCoordinate k ∈ coneDegreeSpace h (2,1) :=
    ((isWeightedHomogeneous_X ℂ coneBlockWeight (.inl k)).pow 2).mul
      (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr k))
  have cprod (c : ℂ) (k : Fin h) : C c * productCoordinate k ∈ coneDegreeSpace h (2,1) :=
    (isWeightedHomogeneous_C coneBlockWeight c).mul (prod k)
  exact ((coneDegreeSpace h (2,1)).sub_mem (prod i) (cprod _ o)) |> fun e =>
    (coneDegreeSpace h (2,1)).sub_mem e (cprod _ j)

private theorem partial_homogeneous {h : ℕ} (θ : Fin h → ℂ) (o j : Fin h) (s : Finset (Fin h)) :
    (partialIncidenceIdeal θ o j s).IsHomogeneous (coneDegreeSpace h) :=
  Ideal.homogeneous_span _ _ (by rintro _ ⟨k,_,rfl⟩; exact ⟨_,relation_degree θ o j k⟩)

private theorem partial_dimension (h : ℕ) (θ : Fin (h+1) → ℂ) (o j : Fin (h+1))
    (S : Finset (Fin (h+1))) (ho : o ∉ S) (hj : j ∉ S) (a b x y : ℕ) :
    conePieceDimension (partialIncidenceIdeal θ o j S) ((a:ℤ)-x,(b:ℤ)-y) =
      coneCutDifference (coneBoxCount h a b) (List.replicate S.card (2,1)) x y := by
  classical
  induction S using Finset.induction_on generalizing x y with
  | empty => simpa [partialIncidenceIdeal,coneCutDifference] using bot_dimension h a b x y
  | @insert i S hi ih =>
    simp only [mem_insert,not_or] at ho hj
    have cut := conePieceCut _ (partialIncidencePrime θ o j S ho.2 hj.2)
      (partial_homogeneous θ o j S) (relation_degree θ o j i)
      (incidenceRelation_notMem θ o j i S hi (Ne.symm ho.1) (Ne.symm hj.1)) ((a:ℤ)-x,(b:ℤ)-y)
    have gen : partialIncidenceIdeal θ o j (insert i S) =
        partialIncidenceIdeal θ o j S ⊔ Ideal.span {incidenceRelation θ o j i} := by
      simp only [partialIncidenceIdeal,coe_insert,Set.image_insert_eq,Ideal.span_insert,sup_comm]
    have shift : ((a:ℤ)-x,(b:ℤ)-y) - (2,1) = ((a:ℤ)-(↑(x+2 : ℕ)),(b:ℤ)-(↑(y+1 : ℕ))) := by
      ext <;> simp <;> ring
    rw [gen,cut,shift,ih ho.2 hj.2,ih ho.2 hj.2,card_insert_of_notMem hi,List.replicate_succ]
    rfl

/-- The h+1 product coordinates subject to their two-parameter incidence
relations give h−1 successive cuts. -/
theorem incidenceHilbertFunction {h : ℕ} (θ : Fin 5 → ℂ) (ι : Fin (h+1) ↪ Fin 5)
    (o j : Fin (h+1)) (hn : θ (ι j) ≠ θ (ι o)) (a b x y : ℕ) :
    conePieceDimension (ambientIdeal θ ι) ((a:ℤ)-x,(b:ℤ)-y) =
      coneCutDifference (coneBoxCount h a b) (List.replicate (h-1) (2,1)) x y := by
  classical
  have ne : j ≠ o := fun e => hn (e ▸ rfl)
  rw [ambientIdeal_pivots θ ι o j hn,partial_dimension]
  · simp [card_erase_of_mem,ne]
  · simp
  · simp

/-- The extra prime section gives one further difference, independent of
which stage in the coefficient calculation its degree shift is applied. -/
theorem incidenceSectionHilbert {h : ℕ} (θ : Fin 5 → ℂ) (ι : Fin (h+1) ↪ Fin 5)
    (o j : Fin (h+1)) (hn : θ (ι j) ≠ θ (ι o)) {P : BiPoly (h+1)} {l s : ℕ}
    (hp : bidegree P l s) (pn : P ∉ ambientIdeal θ ι) (a b : ℕ) :
    conePieceDimension (ambientIdeal θ ι ⊔ Ideal.span {P}) (a,b) =
      coneCutDifference (coneBoxCount h a b) ((l,s)::List.replicate (h-1) (2,1)) 0 0 := by
  classical
  let S := (univ.erase o).erase j
  have po : o ∉ S := by simp [S]
  have pj : j ∉ S := by simp [S]
  have gen := ambientIdeal_pivots θ ι o j hn
  have cut := conePieceCut (ambientIdeal θ ι)
    (gen ▸ partialIncidencePrime (θ ∘ ι) o j S po pj)
    (gen ▸ partial_homogeneous (θ ∘ ι) o j S)
    ((bidegree_iff_coneWeight P).mp hp) pn ((a:ℤ),(b:ℤ))
  have first := incidenceHilbertFunction θ ι o j hn a b 0 0
  simp only [Nat.cast_zero,sub_zero] at first
  rw [cut,first]
  simp only [coneCutDifference,zero_add]
  exact congrArg (_ - ·) (incidenceHilbertFunction θ ι o j hn a b l s)

theorem coneQuotientHilbert {h : ℕ} (I : Ideal (BiPoly h)) (a b : ℕ) :
    conePieceDimension I (a,b) = (biHilbert
      (fun i => Ideal.Quotient.mk I (X (.inl i))) (fun i => Ideal.Quotient.mk I (X (.inr i))) a b : ℝ) := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ I
  let S := {m : (Fin h ⊕ Fin h) →₀ ℕ | Finsupp.weight coneBlockWeight m = ((a:ℤ),(b:ℤ))}
  have space : coneDegreeSpace h (a,b) = Submodule.span ℂ ((monomial · 1) '' S) :=
    (weightedHomogeneousSubmodule_eq_finsupp_supported ..).trans (restrictSupport_eq_span ..)
  have value (m : (Fin h ⊕ Fin h) →₀ ℕ) :
      q (monomial m 1) = ∏ i, q (X (.inl i))^m (.inl i) * q (X (.inr i))^m (.inr i) := by
    simp [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type,prod_mul_distrib]
  unfold conePieceDimension coneQuotientPiece biHilbert
  rw [space,Submodule.map_span,Set.image_image]
  apply congrArg (fun T : Set (BiPoly h ⧸ I) => (Module.finrank ℂ (Submodule.span ℂ T) : ℝ))
  ext z
  constructor
  · rintro ⟨m,hm,rfl⟩
    change Finsupp.weight coneBlockWeight m = _ at hm
    simp only [blockWeight_sum,Prod.mk.injEq,Nat.cast_inj] at hm
    exact ⟨_,_,hm.1,hm.2,value m⟩
  · rintro ⟨f,g,hf,hg,rfl⟩
    let m := Finsupp.equivFunOnFinite.symm (Sum.elim f g)
    refine ⟨m,?_,value m⟩
    change Finsupp.weight coneBlockWeight m = _
    rw [blockWeight_sum]
    exact Prod.ext (congrArg Nat.cast hf) (congrArg Nat.cast hg)

end
end SquareFreeQuintic
