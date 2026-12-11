/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Existence
import Mathlib.Tactic

/-! The two degree-two functions on adjacent direction ratios. -/

@[expose] public section
namespace SquareFreeQuintic
open TauCeti
noncomputable section

private theorem uniqueLeastOrder (m n : ℤ) (diff : |m| ≠ |n|) :
    ∃ j : Fin 5, j ≠ 4 ∧ ∀ i : Fin 5, i ≠ j → (![m,-m,n,-n,0] : Fin 5 → ℤ) j < ![m,-m,n,-n,0] i := by
  simp [Fin.exists_fin_succ,Fin.forall_fin_succ]
  rcases le_or_gt 0 m with hm|hm <;> rcases le_or_gt 0 n with hn|hn <;>
    simp [abs_of_nonneg,abs_of_neg,hm,hn] at diff <;> omega

/-- In a relation between two genuine two-term Laurent functions and a
constant, a pole on either side forces equal absolute orders. -/
theorem bilinearSurfaceOrderMatch {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (z v : F) (zn : z ≠ 0) (vn : v ≠ 0) (a b c d e : k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (row : algebraMap k F a*z+algebraMap k F b/z+algebraMap k F c*v+
      algebraMap k F d/v+algebraMap k F e = 0) : |P.ord z| = |P.ord v| := by
  classical
  let φ := algebraMap k F
  let t : Fin 5 → F := ![φ a*z,φ b/z,φ c*v,φ d/v,φ e]
  have nz (x : k) (hx : x ≠ 0) : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  have ord (i : Fin 5) : P.ord (t i) = ![P.ord z,-P.ord z,P.ord v,-P.ord v,0] i := by
    fin_cases i <;> simp [t,P.ord_mul (nz a ha) zn,P.ord_div (nz b hb) zn,
      P.ord_mul (nz c hc) vn,P.ord_div (nz d hd) vn,φ,P.ord_algebraMap]
  by_contra diff
  obtain ⟨j,hj,low⟩ := uniqueLeastOrder _ _ diff
  have tn : t j ≠ 0 := by
    fin_cases j <;> first | exact mul_ne_zero (nz a ha) zn | exact div_ne_zero (nz b hb) zn |
      exact mul_ne_zero (nz c hc) vn | exact div_ne_zero (nz d hd) vn | exact False.elim (hj rfl)
  apply P.sum_ne_zero_of_forall_ord_lt (Finset.mem_univ j) tn (fun i _ ne => by simpa only [ord] using low i ne)
  simpa [t,φ,Fin.sum_univ_succ,add_assoc] using row

/-- Five nonzero equal absolute orders cannot sum to zero. -/
private theorem fiveOrders (m : Fin 5 → ℤ) (prod : ∑ i, m i = 0) (cycle : ∀ i, |m i| = |m (i+1)|) :
    m 0 = 0 := by
  have h1 : |m 1| = |m 0| := (cycle 0).symm
  have h2 : |m 2| = |m 0| := (cycle 1).symm.trans h1
  have h3 : |m 3| = |m 0| := (cycle 2).symm.trans h2
  have h4 : |m 4| = |m 0| := (cycle 3).symm.trans h3
  have sum : m 0 + (m 1 + (m 2 + (m 3 + m 4))) = 0 := by simpa [Fin.sum_univ_succ] using prod
  rcases abs_eq_abs.mp h1 with h1|h1 <;> rcases abs_eq_abs.mp h2 with h2|h2 <;>
    rcases abs_eq_abs.mp h3 with h3|h3 <;> rcases abs_eq_abs.mp h4 with h4|h4 <;> omega

/-- The degree-two/degree-two alternative is impossible on the function
field over ℂ(n), or over any constant field. TauCeti supplies a place at
which the first transcendental ratio has a pole. -/
theorem bilinearSurfaceTwoPoles {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (z : Fin 5 → F) (zn : ∀ i, z i ≠ 0)
    (tr : Transcendental k (z 0)) (prod : ∏ i, z i = 1)
    (a b c d e : Fin 5 → k) (units : ∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0 ∧ d i ≠ 0)
    (rows : ∀ i, algebraMap k F (a i)*z i + algebraMap k F (b i)/z i +
      algebraMap k F (c i)*z (i+1) + algebraMap k F (d i)/z (i+1) + algebraMap k F (e i) = 0) : False := by
  obtain ⟨P,hP⟩ := Place.exists_ord_neg hF tr
  have sum : ∑ i, P.ord (z i) = 0 := by rw [← P.ord_prod Finset.univ (fun i _ => zn i),prod,P.ord_one]
  have zero := fiveOrders (fun i => P.ord (z i)) sum fun i =>
    bilinearSurfaceOrderMatch P _ _ (zn i) (zn _) _ _ _ _ _ (units i).1 (units i).2.1
      (units i).2.2.1 (units i).2.2.2 (rows i)
  omega

/-- If one side contains both powers and has a zero or a pole, the other
side must have the same absolute order. Its two coefficients may vanish
independently. -/
theorem bilinearSurfacePoleStep {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (z v : F) (zn : z ≠ 0) (vn : v ≠ 0) (nz : P.ord z ≠ 0)
    (a b c d e : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (row : algebraMap k F a*z+algebraMap k F b/z+algebraMap k F c*v+
      algebraMap k F d/v+algebraMap k F e = 0) : |P.ord z| = |P.ord v| := by
  let φ := algebraMap k F
  have an := (map_ne_zero φ).mpr ha
  have bn := (map_ne_zero φ).mpr hb
  have lo : P.ord (φ a*z+φ b/z) = -|P.ord z| := by
    rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero an zn) (div_ne_zero bn zn)
      (by rw [P.ord_mul an zn,P.ord_div bn zn,P.ord_algebraMap,P.ord_algebraMap]; omega),
      P.ord_mul an zn,P.ord_div bn zn,P.ord_algebraMap,P.ord_algebraMap,zero_add,zero_sub]
    rw [abs_eq_max_neg]
    omega
  have negative : -|P.ord z| < 0 := neg_neg_of_pos (abs_pos.mpr nz)
  have low : P.ord (φ a*z+φ b/z+φ e) = -|P.ord z| := by
    by_cases he : e = 0
    · simpa only [he,map_zero,add_zero] using lo
    · have ne : φ a*z+φ b/z ≠ 0 := by intro h; rw [h,P.ord_zero] at lo; omega
      rw [P.ord_add_eq_min_of_ord_ne ne ((map_ne_zero φ).mpr he)
        (by rw [lo,P.ord_algebraMap]; omega),lo,P.ord_algebraMap,min_eq_left negative.le]
  have eqn : φ a*z+φ b/z+φ e = -(φ c*v+φ d/v) := by linear_combination row
  rw [eqn,P.ord_neg] at low
  by_cases hc : c = 0
  · rw [hc,map_zero,zero_mul,zero_add] at low
    by_cases hd : d = 0
    · rw [hd,map_zero,zero_div,P.ord_zero] at low; omega
    · rw [P.ord_div ((map_ne_zero φ).mpr hd) vn,P.ord_algebraMap,zero_sub] at low
      rw [abs_of_pos (by omega : 0 < P.ord v)]
      omega
  · by_cases hd : d = 0
    · rw [hd,map_zero,zero_div,add_zero,P.ord_mul ((map_ne_zero φ).mpr hc) vn,P.ord_algebraMap,zero_add] at low
      rw [abs_of_neg (by omega : P.ord v < 0)]
      omega
    · exact bilinearSurfaceOrderMatch P z v zn vn a b c d e ha hb hc hd row

/-- On a five-cycle, two powers on just one side of every row already
contradict the product identity. This includes mixed side degrees 2 and 1. -/
theorem bilinearSurfaceOneSided {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (z : Fin 5 → F) (zn : ∀ i, z i ≠ 0)
    (tr : Transcendental k (z 0)) (prod : ∏ i, z i = 1)
    (a b c d e : Fin 5 → k) (units : (∀ i, a i ≠ 0 ∧ b i ≠ 0) ∨ (∀ i, c i ≠ 0 ∧ d i ≠ 0))
    (rows : ∀ i, algebraMap k F (a i)*z i + algebraMap k F (b i)/z i +
      algebraMap k F (c i)*z (i+1) + algebraMap k F (d i)/z (i+1) + algebraMap k F (e i) = 0) : False := by
  obtain ⟨P,pole⟩ := Place.exists_ord_neg hF tr
  let m (i : Fin 5) := P.ord (z i)
  have sum : ∑ i, m i = 0 := by rw [show (∑ i, m i) = _ from (P.ord_prod Finset.univ (fun i _ => zn i)).symm,prod,P.ord_one]
  have forward (i : Fin 5) (h : a i ≠ 0 ∧ b i ≠ 0) (n : m i ≠ 0) : |m i| = |m (i+1)| :=
    bilinearSurfacePoleStep P _ _ (zn i) (zn _) n _ _ _ _ _ h.1 h.2 (rows i)
  have back (i : Fin 5) (h : c i ≠ 0 ∧ d i ≠ 0) (n : m (i+1) ≠ 0) : |m i| = |m (i+1)| :=
    (bilinearSurfacePoleStep P (z (i+1)) (z i) (zn _) (zn i) n (c i) (d i) (a i) (b i) (e i) h.1 h.2 (by linear_combination rows i)).symm
  have n₀ : m 0 ≠ 0 := ne_of_lt pole
  have fwd {s t : ℤ} (h : |s| = |t|) (n : s ≠ 0) : t ≠ 0 := by rintro rfl; exact n (by simpa using h)
  apply n₀
  apply fiveOrders m sum
  rcases units with l | r
  · have h₀ := forward 0 (l 0) n₀
    have n₁ : m 1 ≠ 0 := fwd h₀ n₀
    have h₁ := forward 1 (l 1) n₁
    have n₂ : m 2 ≠ 0 := fwd h₁ n₁
    have h₂ := forward 2 (l 2) n₂
    have n₃ : m 3 ≠ 0 := fwd h₂ n₂
    have h₃ := forward 3 (l 3) n₃
    have n₄ : m 4 ≠ 0 := fwd h₃ n₃
    intro i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact forward 4 (l 4) n₄
  · have h₄ := back 4 (r 4) n₀
    have n₄ : m 4 ≠ 0 := fwd h₄.symm n₀
    have h₃ := back 3 (r 3) n₄
    have n₃ : m 3 ≠ 0 := fwd h₃.symm n₄
    have h₂ := back 2 (r 2) n₃
    have n₂ : m 2 ≠ 0 := fwd h₂.symm n₃
    have h₁ := back 1 (r 1) n₂
    have n₁ : m 1 ≠ 0 := fwd h₁.symm n₂
    intro i; fin_cases i <;> first | exact h₄ | exact h₃ | exact h₂ | exact h₁ | exact back 0 (r 0) n₁

/-- Affine-linear relations with both slopes nonzero carry the same pole
around the whole cycle, contradicting its constant product. Applying the
same statement to the inverses covers the second same-sign alternative. -/
theorem bilinearSurfaceAffineCycle {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (z : Fin 5 → F) (zn : ∀ i, z i ≠ 0) (tr : Transcendental k (z 0))
    (prod : ∏ i, z i = 1) (a b c : Fin 5 → k) (slopes : ∀ i, a i ≠ 0 ∧ b i ≠ 0)
    (rows : ∀ i, algebraMap k F (a i)*z i + algebraMap k F (b i)*z (i+1) + algebraMap k F (c i) = 0) : False := by
  obtain ⟨P,pole⟩ := Place.exists_ord_neg hF tr
  let φ := algebraMap k F
  have step (i : Fin 5) (neg : P.ord (z i) < 0) : P.ord (z (i+1)) = P.ord (z i) := by
    have unit := slopes i
    have an : φ (a i) ≠ 0 := (map_ne_zero φ).mpr unit.1
    have bn : φ (b i) ≠ 0 := (map_ne_zero φ).mpr unit.2
    have az : P.ord (φ (a i)*z i) = P.ord (z i) := by rw [P.ord_mul an (zn _),P.ord_algebraMap,zero_add]
    have sum : P.ord (φ (a i)*z i+φ (c i)) = P.ord (z i) := by
      by_cases zero : c i = 0
      · simpa [zero] using az
      · rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero an (zn i)) ((map_ne_zero φ).mpr zero)
          (by rw [az,P.ord_algebraMap]; omega),az,P.ord_algebraMap,min_eq_left neg.le]
    have eqn : φ (a i)*z i+φ (c i) = -(φ (b i)*z (i+1)) := by linear_combination rows i
    rwa [eqn,P.ord_neg,P.ord_mul bn (zn _),P.ord_algebraMap,zero_add] at sum
  have h1 : P.ord (z 1) = P.ord (z 0) := step 0 pole
  have h2 : P.ord (z 2) = P.ord (z 0) := (step 1 (h1 ▸ pole)).trans h1
  have h3 : P.ord (z 3) = P.ord (z 0) := (step 2 (h2 ▸ pole)).trans h2
  have h4 : P.ord (z 4) = P.ord (z 0) := (step 3 (h3 ▸ pole)).trans h3
  have sum : ∑ i, P.ord (z i) = 0 := by rw [← P.ord_prod Finset.univ (fun i _ => zn i),prod,P.ord_one]
  have zero : P.ord (z 0)+(P.ord (z 1)+(P.ord (z 2)+(P.ord (z 3)+P.ord (z 4)))) = 0 := by
    simpa [Fin.sum_univ_succ] using sum
  omega

/-- With a constant zero pattern on the cycle, the two nonempty sides
must each be a single power, with opposite signs. -/
theorem bilinearSurfaceOppositeSigns {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (z : Fin 5 → F) (zn : ∀ i, z i ≠ 0)
    (tr : Transcendental k (z 0)) (product : ∏ i, z i = 1)
    (a b c d e : Fin 5 → k)
    (pattern : ∀ i, (a i = 0 ↔ a 0 = 0) ∧ (b i = 0 ↔ b 0 = 0) ∧
      (c i = 0 ↔ c 0 = 0) ∧ (d i = 0 ↔ d 0 = 0))
    (left : a 0 ≠ 0 ∨ b 0 ≠ 0)
    (rows : ∀ i, algebraMap k F (a i)*z i + algebraMap k F (b i)/z i +
      algebraMap k F (c i)*z (i+1) + algebraMap k F (d i)/z (i+1) + algebraMap k F (e i) = 0) :
    (b 0 = 0 ∧ c 0 = 0) ∨ (a 0 = 0 ∧ d 0 = 0) := by
  have two := bilinearSurfaceOneSided hF z zn tr product a b c d e
  by_cases az : a 0 = 0
  · have bn := left.resolve_left (not_not.mpr az)
    by_cases dz : d 0 = 0
    · exact Or.inr ⟨az,dz⟩
    · by_cases cz : c 0 = 0
      · exfalso
        apply bilinearSurfaceAffineCycle hF (fun i => (z i)⁻¹) (fun i => inv_ne_zero (zn i))
          (fun h => tr (IsAlgebraic.inv_iff.mp h)) (by simp [Finset.prod_inv_distrib,product]) b d e
          (fun i => ⟨(pattern i).2.1.not.mpr bn,(pattern i).2.2.2.not.mpr dz⟩)
        intro i
        simpa [(pattern i).1.mpr az,(pattern i).2.2.1.mpr cz,div_eq_mul_inv] using rows i
      · exact False.elim (two (Or.inr fun i => ⟨(pattern i).2.2.1.not.mpr cz,(pattern i).2.2.2.not.mpr dz⟩) rows)
  · by_cases bz : b 0 = 0
    · by_cases cz : c 0 = 0
      · exact Or.inl ⟨bz,cz⟩
      · by_cases dz : d 0 = 0
        · exfalso
          apply bilinearSurfaceAffineCycle hF z zn tr product a c e
            (fun i => ⟨(pattern i).1.not.mpr az,(pattern i).2.2.1.not.mpr cz⟩)
          intro i
          simpa [(pattern i).2.1.mpr bz,(pattern i).2.2.2.mpr dz] using rows i
        · exact False.elim (two (Or.inr fun i => ⟨(pattern i).2.2.1.not.mpr cz,(pattern i).2.2.2.not.mpr dz⟩) rows)
    · exact False.elim (two (Or.inl fun i => ⟨(pattern i).1.not.mpr az,(pattern i).2.1.not.mpr bz⟩) rows)

end
end SquareFreeQuintic
