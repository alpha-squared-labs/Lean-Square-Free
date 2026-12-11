/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySamuel
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySamuel

/-! Local multiplicity inequalities for the hyperplane and quadric. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter IsLocalRing
open scoped Topology
noncomputable section

/-- Multiplication by an element of the centre bounds the increase of
adic colength by the colength on its hypersurface section. -/
theorem fibreBoundarySliceStep {R : Type} [CommRing R] (m : Ideal R) (x : R)
    (hx : x ∈ m) (t : ℕ) :
    Module.length R (R ⧸ m^(t+1)) ≤ Module.length R (R ⧸ m^t) +
      Module.length R (R ⧸ (Ideal.span {x} ⊔ m^(t+1))) := by
  let I := m^t
  let J := m^(t+1)
  let K := Ideal.span {x} ⊔ J
  have incl : J ≤ K := le_sup_right
  let g := Submodule.factor incl
  let mul := J.mkQ.comp (LinearMap.mulLeft R x)
  have well : I ≤ mul.ker := by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change x*z ∈ m^(t+1)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx hz
  let f := I.liftQ mul well
  have eqn : f.range = g.ker := by
    ext z
    obtain ⟨a,rfl⟩ := J.mkQ_surjective z
    change (∃ b : R ⧸ I, f b = J.mkQ a) ↔ (Submodule.Quotient.mk a : R ⧸ K) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨v,rfl⟩ := I.mkQ_surjective b
      have diff : a-x*v ∈ J := (Submodule.Quotient.eq J).mp hb.symm
      exact Submodule.mem_sup.mpr ⟨x*v,Ideal.mem_span_singleton.mpr ⟨v,rfl⟩,_,diff,by ring⟩
    · intro belongs
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp belongs
      obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨I.mkQ v,(Submodule.Quotient.eq J).mpr ?_⟩
      change x*v-(x*v+c) ∈ J
      simpa using J.neg_mem hc
  have sizes := Module.length_eq_add_of_exact g.ker.subtype g (Submodule.subtype_injective _)
    (Submodule.factor_surjective incl) (LinearMap.exact_subtype_ker_map g)
  have image := Module.length_le_of_surjective f.rangeRestrict (fun ⟨z,b,hb⟩ => ⟨b,Subtype.ext hb⟩)
  rw [eqn] at image
  exact sizes.le.trans (add_le_add image le_rfl)

private theorem principalLayersAntitone {R : Type} [CommRing R] (y : R) :
    let I := Ideal.span {y}
    Antitone fun i : ℕ => Module.length R (I.GradedPiece i) := by
  intro I
  apply antitone_nat_of_succ_le
  intro i
  have next (k : ℕ) {a : R} (ha : a ∈ I ^ k) : y*a ∈ I ^ (k+1) := by
    rw [pow_succ']
    exact Ideal.mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩
  let term := ((LinearMap.mulLeft R y).comp (I ^ i).subtype).codRestrict (I ^ (i+1)) (fun a => next i a.property)
  let N (k : ℕ) := Submodule.comap (I ^ k).subtype (I ^ (k+1))
  have well : N i ≤ (N (i+1)).comap term := fun z hz => next (i+1) hz
  let f := (N i).mapQ (N (i+1)) term well
  apply Module.length_le_of_surjective f
  intro z
  obtain ⟨⟨a,ha⟩,rfl⟩ := (N (i+1)).mkQ_surjective z
  rw [pow_succ'] at ha
  obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
  exact ⟨(N i).mkQ ⟨v,hv⟩,rfl⟩

/-- For a finite principal section, high powers have exactly affine
colength. The constant records the early graded pieces and the slope is
the eventual length of a graded piece, including on a nonreduced curve. -/
theorem fibreBoundaryPrincipalSlope {R : Type} [CommRing R] (y : R)
    (finite : Module.length R (R ⧸ Ideal.span {y}) ≠ ⊤) :
    let I := Ideal.span {y}
    ∃ b C : ℕ,
      (∀ l : ℕ, Module.length R (R ⧸ I ^ l) ≤ (b*l+C : ℕ)) ∧
      ∀ᶠ l : ℕ in atTop, Module.length R (R ⧸ I ^ l) = (b*l+C : ℕ) := by
  intro I
  classical
  let h (i : ℕ) := (Module.length R (I.GradedPiece i)).toNat
  have decreasing := principalLayersAntitone y
  have fin (i : ℕ) : Module.length R (I.GradedPiece i) ≠ ⊤ := ne_top_of_le_ne_top finite
    ((decreasing (Nat.zero_le i)).trans I.gradedPieceZeroEquiv.length_eq.le)
  have value (i : ℕ) : (h i : ℕ∞) = Module.length R (I.GradedPiece i) := ENat.natCast_toNat (fin i)
  have low : Antitone h := fun _ _ le => ENat.toNat_le_toNat (decreasing le) (fin _)
  have attained : ∃ b, ∃ T, h T = b := ⟨h 0,0,rfl⟩
  let b := Nat.find attained
  obtain ⟨T,hT⟩ := Nat.find_spec attained
  have least (i : ℕ) : b ≤ h i := Nat.find_min' attained (show ∃ T, h T = h i from ⟨i,rfl⟩)
  let E (l : ℕ) := ∑ i ∈ Finset.range l, (h i - b)
  have const (l : ℕ) (hl : T ≤ l) : E l = E T := by
    induction l,hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      have eqn : h l = b := le_antisymm ((low hl).trans (le_of_eq hT)) (least l)
      simpa [E,Finset.sum_range_succ,eqn] using ih
  have mono : Monotone E := monotone_nat_of_le_succ fun l => by simp [E,Finset.sum_range_succ]
  have length (l : ℕ) : Module.length R (R ⧸ I ^ l) = (b*l + E l : ℕ) := by
    rw [lengthPowerLayers]
    simp_rw [←value]
    norm_cast
    induction l with
    | zero => simp [E]
    | succ l ih =>
      rw [Finset.sum_range_succ,ih,show E (l+1) = E l + (h l-b) from Finset.sum_range_succ ..,Nat.mul_succ]
      have := least l
      omega
  refine ⟨b,E T,fun l => ?_,(eventually_ge_atTop T).mono fun l hl => by rw [length,const l hl]⟩
  rw [length]
  exact_mod_cast Nat.add_le_add_left (if h : l ≤ T then mono h else (const l (by omega)).le) (b*l)

/-- At a coordinate line, a hyperplane equation through its generic
point contributes at least the one-dimensional base multiplicity. -/
theorem fibreBoundaryLineSlice {R : Type} [CommRing R] [IsLocalRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (μ b : ℕ)
    (base : Tendsto (fun l : ℕ => ((Module.length R (R ⧸ (maximalIdeal R)^l)).toNat : ℝ)/(l:ℝ)) atTop (𝓝 (μ:ℝ)))
    (proper : Module.length R (R ⧸ Ideal.span {x}) = b) : μ ≤ b := by
  let m := maximalIdeal R
  have bound (l : ℕ) : Module.length R (R ⧸ m^l) ≤ (l:ℕ∞)*b := by
    induction l with
    | zero => simp [Ideal.one_eq_top,Module.length_eq_zero]
    | succ l ih =>
      have le : Ideal.span {x} ≤ Ideal.span {x} ⊔ m^(l+1) := le_sup_left
      have slice := (Module.length_le_of_surjective (Submodule.factor le) (Submodule.factor_surjective le)).trans proper.le
      exact (fibreBoundarySliceStep m x hx l).trans ((add_le_add ih slice).trans (by simp [add_mul]))
  have cmp : (μ:ℝ) ≤ (b:ℝ) := le_of_tendsto_of_tendsto base tendsto_const_nhds (by
    filter_upwards [eventually_ge_atTop 1] with l hl
    apply (div_le_iff₀ (by positivity : (0:ℝ)<l)).mpr
    have fin : (Module.length R (R ⧸ m^l)).toNat ≤ l*b := by
      exact ENat.toNat_le_of_le_natCast (by simpa only [Nat.cast_mul] using bound l)
    exact_mod_cast (fin.trans (Nat.mul_comm l b).le))
  exact_mod_cast cmp

/-- A surface vertex of multiplicity μ contributes at least μ after a
hyperplane through it is sliced by a second parameter. A bounded term in
the one-dimensional slice colength allows embedded zero-dimensional parts. -/
theorem fibreBoundaryVertexSlice {R : Type} [CommRing R] [IsLocalRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (μ b C : ℕ)
    (base : Tendsto (fun l : ℕ => ((Module.length R (R ⧸ (maximalIdeal R)^l)).toNat : ℝ)/(l:ℝ)^2)
      atTop (𝓝 ((μ:ℝ)/2)))
    (slice : ∀ l : ℕ, Module.length R (R ⧸ (Ideal.span {x} ⊔ (maximalIdeal R)^l)) ≤ (b*l+C : ℕ)) :
    μ ≤ b := by
  let m := maximalIdeal R
  let S (l : ℕ) := ∑ i ∈ Finset.range l, (b*(i+1)+C)
  have cap (l : ℕ) : Module.length R (R ⧸ m^l) ≤ S l := by
    induction l with
    | zero => simp [S,Ideal.one_eq_top,Module.length_eq_zero]
    | succ l ih =>
      exact (fibreBoundarySliceStep m x hx l).trans
        ((add_le_add ih (slice (l+1))).trans (by simp [S,Finset.sum_range_succ]))
  have formula (l : ℕ) : 2*S l = b*l*(l+1) + 2*C*l := by
    induction l with
    | zero => simp [S]
    | succ l ih =>
      rw [show S (l+1) = S l + (b*(l+1)+C) from Finset.sum_range_succ ..,Nat.mul_add,ih]
      ring
  have inv : Tendsto (fun l : ℕ => (l:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have upper := tendsto_const_nhds (x := (b:ℝ)) |>.add (inv.const_mul ((b:ℝ)+2*C))
  simp only [mul_zero,add_zero] at upper
  have lower := base.const_mul 2
  have compare := le_of_tendsto_of_tendsto lower upper (by
    filter_upwards [eventually_ge_atTop 1] with l hl
    have size := (Nat.mul_le_mul_left 2 (ENat.toNat_le_of_le_natCast (cap l))).trans (formula l).le
    have re : 2*((Module.length R (R ⧸ m^l)).toNat : ℝ) ≤ (b:ℝ)*l*(l+1)+2*C*l := by exact_mod_cast size
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    change 2 * (_ / (l:ℝ)^2) ≤ (b:ℝ) + ((b:ℝ)+2*C)*(l:ℝ)⁻¹
    rw [←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hl')]
    calc
      _ ≤ _ := re
      _ = _ := by field_simp; ring)
  exact_mod_cast (by linarith : (μ:ℝ) ≤ b)

/-- For any proper hyperplane and quadric parameters through a vertex,
the Samuel multiplicity of the quadric on the hyperplane section exists
and bounds the surface multiplicity. All lengths are taken before removing
embedded components of the hyperplane section. -/
theorem fibreBoundaryVertexParameters {R : Type} [CommRing R] [IsLocalRing R]
    (x y : R) (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R) (μ : ℕ)
    (base : Tendsto (fun l : ℕ => ((Module.length R (R ⧸ (maximalIdeal R)^l)).toNat : ℝ)/(l:ℝ)^2)
      atTop (𝓝 ((μ:ℝ)/2)))
    (proper : Module.length R (R ⧸ (Ideal.span {x} ⊔ Ideal.span {y})) ≠ ⊤) :
    let J := Ideal.span {x}
    let L := Ideal.span {y}
    ∃ b : ℕ, μ ≤ b ∧ Tendsto (fun l : ℕ =>
      ((Module.length R (R ⧸ (J ⊔ L^l))).toNat : ℝ)/(l:ℝ)) atTop (𝓝 (b:ℝ)) := by
  intro J L
  let A := R ⧸ J
  let q := Ideal.Quotient.mk J
  have mapped : L.map q = Ideal.span {q y} := by simp only [L,Ideal.map_span,Set.image_singleton]
  have lengths (N : Ideal R) : Module.length A (A ⧸ N.map q) = Module.length R (R ⧸ (J ⊔ N)) := by
    rw [← Module.length_eq_of_surjective (S := R) (R := A) (M := A ⧸ N.map q) Ideal.Quotient.mk_surjective]
    exact (DoubleQuot.quotQuotEquivQuotSupₐ R J N).toLinearEquiv.length_eq
  have finite : Module.length A (A ⧸ Ideal.span {q y}) ≠ ⊤ := by rwa [←mapped,lengths]
  obtain ⟨b,C,cap,affine⟩ := fibreBoundaryPrincipalSlope (q y) finite
  have power (l : ℕ) : Module.length A (A ⧸ (Ideal.span {q y})^l) = Module.length R (R ⧸ (J ⊔ L^l)) := by
    rw [←mapped,←Ideal.map_pow,lengths]
  refine ⟨b,fibreBoundaryVertexSlice x hx μ b C base (fun l => ?_),?_⟩
  · have le : J ⊔ L^l ≤ J ⊔ (maximalIdeal R)^l :=
      sup_le_sup_left (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy)) l) J
    exact (Module.length_le_of_surjective (Submodule.factor le) (Submodule.factor_surjective le)).trans
      ((power l).symm.le.trans (cap l))
  · have inv : Tendsto (fun l : ℕ => (l:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have limit := tendsto_const_nhds (x := (b:ℝ)) |>.add (inv.const_mul (C:ℝ))
    simp only [mul_zero,add_zero] at limit
    apply limit.congr'
    filter_upwards [affine,eventually_ge_atTop 1] with l hl pos
    rw [power] at hl
    rw [hl,ENat.toNat_natCast]
    push_cast
    field_simp

end
end SquareFreeQuintic
