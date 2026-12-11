/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Monoid.Lex
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.AddGroupWithTop
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import Mathlib.Tactic

/-! Compose the orders at a place and at a place of its residue function field. -/

@[expose] public section
namespace SquareFreeQuintic

open TauCeti
noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private def placeCoefficient (P : Place k K) (π : K) (hπ : P.ord π = 1) (m : ℤ) :
    P.filtration m →ₗ[k] P.ResidueField :=
  P.filtrationResidue (s := π ^ (-m)) (by simp [hπ])

private def placeInitial (P : Place k K) (π : K) (hπ : P.ord π = 1) (x : K) : P.ResidueField :=
  placeCoefficient P π hπ (P.ord x) ⟨x, P.mem_filtration_ord x⟩

private theorem placeCoefficient_eq_zero (P : Place k K) (π : K) (hπ : P.ord π = 1)
    {m : ℤ} (x : P.filtration m) (hx : (x : K) ≠ 0) :
    placeCoefficient P π hπ m x = 0 ↔ m < P.ord (x : K) := by
  have nz : π ≠ 0 := by rintro rfl; simp at hπ
  unfold placeCoefficient
  rw [Place.filtrationResidue_eq_zero_iff _ (zpow_ne_zero _ nz), P.mem_filtration_iff_le_ord hx]
  omega

private theorem placeInitial_ne_zero (P : Place k K) (π : K) (hπ : P.ord π = 1) {x : K}
    (hx : x ≠ 0) : placeInitial P π hπ x ≠ 0 :=
  fun h => (lt_irrefl (P.ord x)) ((placeCoefficient_eq_zero P π hπ ⟨x, P.mem_filtration_ord x⟩ hx).mp h)

private theorem placeCoefficient_of_ord (P : Place k K) (π : K) (hπ : P.ord π = 1)
    {m : ℤ} (x : P.filtration m) (same : P.ord (x : K) = m) :
    placeCoefficient P π hπ m x = placeInitial P π hπ (x : K) := by
  obtain ⟨z,hz⟩ := x
  dsimp at same ⊢
  subst m
  rfl

private theorem placeInitial_mul (P : Place k K) (π : K) (hπ : P.ord π = 1)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeInitial P π hπ (x*y) = placeInitial P π hπ x * placeInitial P π hπ y := by
  have nz : π ≠ 0 := by rintro rfl; simp at hπ
  simp only [placeInitial, placeCoefficient, Place.filtrationResidue_apply, ← map_mul]
  congr 1
  apply Subtype.ext
  change π ^ (-P.ord (x*y)) * (x*y) = (π ^ (-P.ord x) * x) * (π ^ (-P.ord y) * y)
  rw [P.ord_mul hx hy, neg_add, zpow_add₀ nz]
  ring

private theorem placeInitial_at_zero (P : Place k K) (π : K) (hπ : P.ord π = 1)
    (x : P.integers) (hx : P.ord (x : K) = 0) :
    placeInitial P π hπ (x : K) = IsLocalRing.residue P.integers x := by
  simp only [placeInitial, placeCoefficient, Place.filtrationResidue_apply]
  congr 1
  apply Subtype.ext
  change π ^ (-P.ord (x : K)) * (x : K) = (x : K)
  simp [hx]

private theorem placeOrder_cancel {E : Type*} [Field E] [Algebra ℂ E] (Q : Place ℂ E)
    (rational : Function.Surjective (algebraMap ℂ Q.ResidueField))
    {x y : E} (hy : y ≠ 0) (same : Q.ord x = Q.ord y) :
    ∃ c : ℂ, x-c • y = 0 ∨ Q.ord x < Q.ord (x-c • y) := by
  let m := Q.ord x
  obtain ⟨s, sn, hs⟩ := Q.exists_ne_zero_ord_eq (-m)
  let f := Q.filtrationResidue hs
  let u : Q.filtration m := ⟨x, Q.mem_filtration_ord x⟩
  let w : Q.filtration m := ⟨y,(Q.mem_filtration_iff_le_ord hy).mpr same.le⟩
  have wunit : f w ≠ 0 := by
    intro h
    have hmem := (Q.filtrationResidue_eq_zero_iff hs sn w).mp h
    have hi := (Q.mem_filtration_iff_le_ord hy).mp hmem
    change m+1 ≤ Q.ord y at hi
    omega
  obtain ⟨c, hc⟩ := rational (f u / f w)
  have vanishes : f (u-c • w) = 0 := by
    rw [map_sub, map_smul, Algebra.smul_def, hc, div_mul_cancel₀ _ wunit, sub_self]
  have mem : x-c • y ∈ Q.filtration (m+1) := (Q.filtrationResidue_eq_zero_iff hs sn _).mp vanishes
  refine ⟨c, or_iff_not_imp_left.mpr fun hn => ?_⟩
  have bound := (Q.mem_filtration_iff_le_ord hn).mp mem
  change Q.ord x + 1 ≤ Q.ord (x-c • y) at bound
  omega

section Composition

variable (P : Place k K) [Algebra ℂ P.ResidueField] (Q : Place ℂ P.ResidueField)
  (π : K) (hπ : P.ord π = 1)

open scoped Classical in
private def composedOrder (x : K) : WithTop (ℤ ×ₗ ℤ) :=
  if x = 0 then ⊤ else ↑(toLex (P.ord x, Q.ord (placeInitial P π hπ x)))

private theorem composedOrder_ne (x : K) (hx : x ≠ 0) :
    composedOrder P Q π hπ x = ↑(toLex (P.ord x, Q.ord (placeInitial P π hπ x))) := by
  simp [composedOrder,hx]

private theorem composedOrder_add (x y : K) :
    min (composedOrder P Q π hπ x) (composedOrder P Q π hπ y) ≤
      composedOrder P Q π hπ (x+y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add]; simp [composedOrder]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero]; simp [composedOrder]
  rcases eq_or_ne (x+y) 0 with zero | hz
  · simp [composedOrder,zero]
  wlog order : P.ord x ≤ P.ord y generalizing x y
  · simpa only [min_comm,add_comm] using this y x hy hx (by simpa only [add_comm] using hz) (le_of_not_ge order)
  let m := P.ord x
  have base : m ≤ P.ord (x+y) := by simpa only [m,min_eq_left order] using P.min_ord_le_ord_add hz
  rw [composedOrder_ne P Q π hπ _ hx, composedOrder_ne P Q π hπ _ hy, composedOrder_ne P Q π hπ _ hz,
    min_le_iff, WithTop.coe_le_coe, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  rcases base.eq_or_lt with atMin | larger
  · let u : P.filtration m := ⟨x,P.mem_filtration_ord x⟩
    let w : P.filtration m := ⟨y,(P.mem_filtration_iff_le_ord hy).mpr order⟩
    let f := placeCoefficient P π hπ m
    have sum : placeInitial P π hπ (x+y) = f u + f w := by
      rw [← map_add]
      exact (placeCoefficient_of_ord P π hπ (u+w) atMin.symm).symm
    have first : f u = placeInitial P π hπ x := placeCoefficient_of_ord P π hπ u rfl
    rcases order.eq_or_lt with same | largerY
    · have second : f w = placeInitial P π hπ y := placeCoefficient_of_ord P π hπ w same.symm
      have add : placeInitial P π hπ (x+y) = placeInitial P π hπ x + placeInitial P π hπ y := by
        rw [sum,first,second]
      have nonzero := placeInitial_ne_zero P π hπ hz
      rw [add] at nonzero ⊢
      exact (min_le_iff.mp (Q.min_ord_le_ord_add nonzero)).imp
        (fun h => Or.inr ⟨atMin,h⟩) (fun h => Or.inr ⟨same.symm.trans atMin,h⟩)
    · have second : f w = 0 := (placeCoefficient_eq_zero P π hπ w hy).mpr largerY
      rw [sum,first,second,add_zero]
      exact Or.inl (Or.inr ⟨atMin,le_rfl⟩)
  · exact Or.inl (Or.inl larger)

private def composedValuation : AddValuation K (WithTop (ℤ ×ₗ ℤ)) :=
  AddValuation.of (composedOrder P Q π hπ) (by simp [composedOrder]) (by
    have h : (1 : K) ≠ 0 := one_ne_zero
    rw [composedOrder_ne P Q π hπ _ h]
    have initial : placeInitial P π hπ (1 : K) = 1 :=
      (placeInitial_at_zero P π hπ (1 : P.integers) (P.ord_one)).trans (map_one _)
    rw [initial,P.ord_one,Q.ord_one]
    exact WithTop.coe_zero)
    (composedOrder_add P Q π hπ) (by
      intro x y
      rcases eq_or_ne x 0 with rfl | hx
      · simp [composedOrder]
      rcases eq_or_ne y 0 with rfl | hy
      · simp [composedOrder]
      rw [composedOrder_ne P Q π hπ _ (mul_ne_zero hx hy), composedOrder_ne P Q π hπ _ hx,
        composedOrder_ne P Q π hπ _ hy, placeInitial_mul P π hπ hx hy, P.ord_mul hx hy,
        Q.ord_mul (placeInitial_ne_zero P π hπ hx) (placeInitial_ne_zero P π hπ hy)]
      rfl)

variable [Algebra ℂ k] [Algebra ℂ K] [IsScalarTower ℂ k K] [IsScalarTower ℂ k P.ResidueField]

private theorem composedValuation_constant (c : ℂ) (hc : c ≠ 0) :
    composedValuation P Q π hπ (algebraMap ℂ K c) = 0 := by
  let a := algebraMap ℂ k c
  have anz : a ≠ 0 := (map_ne_zero (algebraMap ℂ k)).mpr hc
  rw [IsScalarTower.algebraMap_apply ℂ k K]
  change composedOrder P Q π hπ (algebraMap k K a) = 0
  rw [composedOrder_ne P Q π hπ _ ((map_ne_zero (algebraMap k K)).mpr anz)]
  let u : P.integers := algebraMap k P.integers a
  have coe : (u : K) = algebraMap k K a := by simp [u]
  have coeff : placeInitial P π hπ (u : K) = algebraMap ℂ P.ResidueField c := by
    rw [placeInitial_at_zero P π hπ u (by simp [coe, P.ord_algebraMap]),
      IsScalarTower.algebraMap_apply ℂ k P.ResidueField, P.algebraMap_residueField]
  rw [← coe, coeff, Q.ord_algebraMap, coe, P.ord_algebraMap]
  rfl

private theorem composedValuation_cancel
    (rational : Function.Surjective (algebraMap ℂ Q.ResidueField)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (same : composedValuation P Q π hπ x = composedValuation P Q π hπ y) :
    ∃ c : ℂ, composedValuation P Q π hπ x < composedValuation P Q π hπ (x-c • y) := by
  change composedOrder P Q π hπ x = composedOrder P Q π hπ y at same
  rw [composedOrder_ne P Q π hπ _ hx, composedOrder_ne P Q π hπ _ hy, WithTop.coe_inj] at same
  have orders : P.ord x = P.ord y ∧ Q.ord (placeInitial P π hπ x) = Q.ord (placeInitial P π hπ y) :=
    Prod.ext_iff.mp (toLex.injective same)
  let m := P.ord x
  let u : P.filtration m := ⟨x,P.mem_filtration_ord x⟩
  let w : P.filtration m := ⟨y,by change y ∈ P.filtration (P.ord x); rw [orders.1]; exact P.mem_filtration_ord y⟩
  let f := placeCoefficient P π hπ m
  have fx : f u = placeInitial P π hπ x := placeCoefficient_of_ord P π hπ u rfl
  have fy : f w = placeInitial P π hπ y := placeCoefficient_of_ord P π hπ w orders.1.symm
  obtain ⟨c,hc⟩ := placeOrder_cancel Q rational (placeInitial_ne_zero P π hπ hy) orders.2
  let z := u-(algebraMap ℂ k c) • w
  have zval : (z : K) = x-c • y := by
    change x-(algebraMap ℂ k c) • y = x-c • y
    rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply ℂ k K]
  refine ⟨c,?_⟩
  change composedOrder P Q π hπ x < composedOrder P Q π hπ (x-c • y)
  rw [← zval, composedOrder_ne P Q π hπ _ hx]
  rcases eq_or_ne (z : K) 0 with zero | hnz
  · simp [composedOrder,zero]
  rw [composedOrder_ne P Q π hπ _ hnz, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
  have ge := (P.mem_filtration_iff_le_ord hnz).mp z.property
  rcases ge.eq_or_lt with eq | lt
  · have fz := placeCoefficient_of_ord P π hπ z eq.symm
    have sub : f z = placeInitial P π hπ x - c • placeInitial P π hπ y := by
      dsimp [z]; rw [map_sub,map_smul,fx,fy,Algebra.smul_def,Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℂ k P.ResidueField]
    rw [← sub,fz] at hc
    exact Or.inr ⟨eq,hc.resolve_left (placeInitial_ne_zero P π hπ hnz)⟩
  · exact Or.inl lt

omit [Algebra ℂ k] [Algebra ℂ K] [IsScalarTower ℂ k K] [IsScalarTower ℂ k P.ResidueField] in
private theorem composedValuation_basis :
    (∃ x : K, composedValuation P Q π hπ x = ↑(toLex (1,0) : ℤ ×ₗ ℤ)) ∧
    (∃ y : K, composedValuation P Q π hπ y = ↑(toLex (0,1) : ℤ ×ₗ ℤ)) := by
  have πnz : π ≠ 0 := by rintro rfl; simp at hπ
  have πlead : placeInitial P π hπ π = 1 := by
    simp only [placeInitial,placeCoefficient,Place.filtrationResidue_apply,← map_one (IsLocalRing.residue P.integers)]
    congr 1
    apply Subtype.ext
    change π ^ (-P.ord π) * π = 1
    simp [hπ,πnz]
  refine ⟨⟨π,?_⟩,?_⟩
  · change composedOrder P Q π hπ π = _
    rw [composedOrder_ne P Q π hπ _ πnz,hπ,πlead,Q.ord_one]
  obtain ⟨a,anz,ha⟩ := Q.exists_ne_zero_ord_eq 1
  obtain ⟨y,hy⟩ := IsLocalRing.residue_surjective (R := P.integers) a
  have ynz : (y : K) ≠ 0 := by
    intro h
    have zero : y = 0 := Subtype.ext h
    exact anz (by rw [← hy, zero, map_zero])
  have order : P.ord (y : K) = 0 := by
    have lo := P.mem_integers_iff_ord_nonneg.mp y.property
    have hi : ¬0 < P.ord (y : K) := by rwa [← P.residue_eq_zero_iff_ord_pos ynz,hy]
    omega
  refine ⟨y,?_⟩
  change composedOrder P Q π hπ _ = _
  rw [composedOrder_ne P Q π hπ _ ynz, placeInitial_at_zero P π hπ y order,hy,ha,order]

end Composition

/-- A one-variable function field over a one-variable complex function field has a
rank-two valuation with scalar leading coefficients and both unit lattice directions. -/
theorem twoPlaceValuation [Algebra ℂ k] [Algebra ℂ K] [IsScalarTower ℂ k K]
    (base : IsFunctionField ℂ k) (ext : IsFunctionField k K) :
    ∃ v : AddValuation K (WithTop (ℤ ×ₗ ℤ)),
      (∀ c : ℂ, c ≠ 0 → v (algebraMap ℂ K c) = 0) ∧
      (∀ {x y : K}, x ≠ 0 → y ≠ 0 → v x = v y → ∃ c : ℂ, v x < v (x-c • y)) ∧
      (∃ x : K, v x = ↑(toLex (1,0) : ℤ ×ₗ ℤ)) ∧
      (∃ y : K, v y = ↑(toLex (0,1) : ℤ ×ₗ ℤ)) := by
  obtain ⟨P⟩ := Place.nonempty ext
  let _ := P.finiteDimensional_residueField ext
  let _ : Algebra ℂ P.ResidueField := Algebra.compHom P.ResidueField (algebraMap ℂ k)
  let _ : IsScalarTower ℂ k P.ResidueField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have res : IsFunctionField ℂ P.ResidueField := base.finite_extension
  obtain ⟨Q⟩ := Place.nonempty res
  have rational : Function.Surjective (algebraMap ℂ Q.ResidueField) :=
    Q.degree_eq_one_iff_algebraMap_surjective.mp (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField res)
  obtain ⟨π,_,hπ⟩ := P.exists_ne_zero_ord_eq 1
  exact ⟨composedValuation P Q π hπ, composedValuation_constant P Q π hπ,
    fun {x y} hx hy hv => composedValuation_cancel P Q π hπ rational hx hy hv, composedValuation_basis P Q π hπ⟩

end
end SquareFreeQuintic
