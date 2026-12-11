/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundarySurfaceChart
import Mathlib.Algebra.Algebra.Prod

/-! Comparing affine charts simultaneously at the generic surface and its coordinate stratum. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

variable {K E ι : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]

private def chartFractions (z : ι → K × E) : Subalgebra ℂ (K × E) :=
  sInf {B | (∀ i, z i ∈ B) ∧ ∀ a : K × E, a ∈ B → a.1 ≠ 0 → a.2 ≠ 0 → (a.1⁻¹,a.2⁻¹) ∈ B}

private theorem chartFractionGenerators (z : ι → K × E) (i : ι) : z i ∈ chartFractions z :=
  Algebra.mem_sInf.mpr fun _ h => h.1 i

private theorem chartFractionInv (z : ι → K × E) (a : K × E) (ha : a ∈ chartFractions z)
    (u : a.1 ≠ 0) (v : a.2 ≠ 0) : (a.1⁻¹,a.2⁻¹) ∈ chartFractions z :=
  Algebra.mem_sInf.mpr fun B h => h.2 a (Algebra.mem_sInf.mp ha B h) u v

private theorem chartFractions_le {z : ι → K × E} {B : Subalgebra ℂ (K × E)}
    (gens : ∀ i, z i ∈ B) (closed : ∀ a : K × E, a ∈ B → a.1 ≠ 0 → a.2 ≠ 0 → (a.1⁻¹,a.2⁻¹) ∈ B) :
    chartFractions z ≤ B := sInf_le ⟨gens,closed⟩

private theorem sameFractions {κ : Type} (z : ι → K × E) (w : κ → K × E)
    (zw : ∀ i, z i ∈ chartFractions w) (wz : ∀ i, w i ∈ chartFractions z) :
    chartFractions z = chartFractions w :=
  le_antisymm (chartFractions_le zw (chartFractionInv w)) (chartFractions_le wz (chartFractionInv z))

private theorem chartFractionLocal (z : ι → K × E) :
    let v := aeval (R := ℂ) (Prod.fst ∘ z)
    let w := aeval (R := ℂ) (Prod.snd ∘ z)
    let I := RingHom.ker v.toRingHom
    ∀ (live : I ≤ RingHom.ker w.toRingHom),
      let f := Ideal.Quotient.liftₐ I w live
      let p : PrimeSpectrum (MvPolynomial ι ℂ ⧸ I) := ⟨RingHom.ker f.toRingHom,RingHom.ker_isPrime _⟩
      letI : p.asIdeal.IsPrime := p.isPrime
      Nonempty (Localization.AtPrime p.asIdeal ≃+* chartFractions z) ∧
        (∀ a ∈ chartFractions z, a.1 = 0 → a.2 = 0) := by
  intro v w I live f p
  let A := MvPolynomial ι ℂ ⧸ I
  have : p.asIdeal.IsPrime := p.isPrime
  have : I.IsPrime := RingHom.ker_isPrime _
  let S := Localization.AtPrime p.asIdeal
  let g : A →ₐ[ℂ] K := Ideal.kerLiftAlg v
  let pair : A →ₐ[ℂ] K × E := g.prod f
  have gv : Function.Injective g := Ideal.kerLiftAlg_injective v
  have ng (u : p.asIdeal.primeCompl) : g u.val ≠ 0 :=
    fun h => u.property (show f u.val = 0 from (congrArg f (gv (h.trans (map_zero g).symm))).trans (map_zero f))
  have nf (u : p.asIdeal.primeCompl) : f u.val ≠ 0 := u.property
  have units (u : p.asIdeal.primeCompl) : IsUnit (pair u.val) :=
    Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr (ng u),isUnit_iff_ne_zero.mpr (nf u)⟩
  let h : S →+* K × E := IsLocalization.lift (M := p.asIdeal.primeCompl) (g := pair.toRingHom) units
  have extend (a : A) : h (algebraMap A S a) = pair a := IsLocalization.lift_eq (S := S) units a
  have inj : Function.Injective ((RingHom.fst K E).comp h) := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq p.asIdeal.primeCompl _).mpr
    intro a b
    change algebraMap A S a = algebraMap A S b ↔ (h (algebraMap A S a)).1 = (h (algebraMap A S b)).1
    rw [extend,extend,show (pair a).1 = g a from rfl,show (pair b).1 = g b from rfl]
    exact (IsLocalization.injective S p.asIdeal.primeCompl_le_nonZeroDivisors).eq_iff.trans gv.eq_iff.symm
  have hi : Function.Injective h := fun a b he => inj (congrArg Prod.fst he)
  have evalPair (P : MvPolynomial ι ℂ) : pair (Ideal.Quotient.mk I P) = aeval z P := by
    have eqn : v.prod w = aeval z := by apply algHom_ext; intro i; simp [v,w]
    exact DFunLike.congr_fun eqn P
  have bare (a : A) : pair a ∈ chartFractions z := by
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [evalPair]
    apply Algebra.adjoin_le (Set.range_subset_iff.mpr (chartFractionGenerators z))
    rw [← MvPolynomial.aeval_range (R := ℂ)]
    exact ⟨P,rfl⟩
  let B : Subalgebra ℂ (K × E) :=
    { h.range with algebraMap_mem' := fun r => ⟨algebraMap A S (algebraMap ℂ A r),(extend _).trans (pair.commutes r)⟩ }
  have eqn : B = chartFractions z := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨u,v,repr⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl a
      let c := pair v.val
      have frac : h a = pair u * (c.1⁻¹,c.2⁻¹) := by
        rw [←repr]
        apply (IsLocalization.lift_mk'_spec units u _ v).mpr
        apply Prod.ext
        · change g u = g v.val*(g u*(g v.val)⁻¹)
          rw [mul_left_comm,mul_inv_cancel₀ (ng v),mul_one]
        · change f u = f v.val*(f u*(f v.val)⁻¹)
          rw [mul_left_comm,mul_inv_cancel₀ (nf v),mul_one]
      exact frac ▸ (chartFractions z).mul_mem (bare u) (chartFractionInv z c (bare _) (ng v) (nf v))
    · apply chartFractions_le
      · intro i
        refine ⟨algebraMap A S (Ideal.Quotient.mk I (X i)),?_⟩
        rw [extend,evalPair,aeval_X]
      · rintro a ⟨b,rfl⟩ regular nonzero
        obtain ⟨u,v,repr⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl b
        have good : IsUnit b := by
          rw [←repr,IsLocalization.AtPrime.isUnit_mk'_iff S p.asIdeal]
          intro zero
          have lifted : h b * pair v.val = pair u := by
            rw [←extend,←extend,←map_mul,←repr,IsLocalization.mk'_spec]
          have com := congrArg Prod.snd lifted
          exact nonzero ((mul_eq_zero.mp (com.trans (show (pair u).2 = 0 from zero))).resolve_right (nf v))
        obtain ⟨b',hb⟩ := good.exists_right_inv
        have id := congrArg h hb
        rw [map_mul,map_one] at id
        refine ⟨b',Prod.ext ?_ ?_⟩
        · exact ((mul_eq_one_iff_inv_eq₀ regular).mp (congrArg Prod.fst id)).symm
        · exact ((mul_eq_one_iff_inv_eq₀ nonzero).mp (congrArg Prod.snd id)).symm
  let hB : S →+* B := h.rangeRestrict
  let eB : S ≃+* B := RingEquiv.ofBijective hB ⟨fun a b he => hi (congrArg Subtype.val he),fun b => ⟨b.property.choose,Subtype.ext b.property.choose_spec⟩⟩
  refine ⟨⟨eB.trans (Subalgebra.equivOfEq _ _ eqn).toRingEquiv⟩,?_⟩
  rw [←eqn]
  rintro _ ⟨a,rfl⟩ hz
  have az : a = 0 := inj (hz.trans (map_zero ((RingHom.fst K E).comp h)).symm)
  simp [az]

private def chartScale [Fintype ι] (z : ι → K × E) (c : ι → ℂ) : K × E := ∑ i, c i • z i

private def chartNormalized [Fintype ι] (z : ι → K × E) (c : ι → ℂ) (i : ι) : K × E :=
  ((z i).1 / (chartScale z c).1,(z i).2 / (chartScale z c).2)

private theorem normalizedFractions [Fintype ι] (z : ι → K × E) (a b : ι → ℂ)
    (a₁ : (chartScale z a).1 ≠ 0) (a₂ : (chartScale z a).2 ≠ 0)
    (b₁ : (chartScale z b).1 ≠ 0) (b₂ : (chartScale z b).2 ≠ 0) :
    chartFractions (chartNormalized z a) = chartFractions (chartNormalized z b) := by
  have includeChart (c d : ι → ℂ) (c₁ : (chartScale z c).1 ≠ 0) (c₂ : (chartScale z c).2 ≠ 0)
      (d₁ : (chartScale z d).1 ≠ 0) (d₂ : (chartScale z d).2 ≠ 0) (i : ι) :
      chartNormalized z c i ∈ chartFractions (chartNormalized z d) := by
    let w := chartNormalized z d
    let B := chartFractions w
    let s := chartScale w c
    have scale : s = ((chartScale z c).1 / (chartScale z d).1,(chartScale z c).2 / (chartScale z d).2) := by
      apply Prod.ext <;> simp [s,w,chartScale,chartNormalized,Prod.fst_sum,Prod.snd_sum,Algebra.smul_def,Finset.sum_div, mul_div_assoc]
    have hs : s ∈ B := B.sum_mem fun j _ => B.smul_mem (chartFractionGenerators w j) _
    have inv := chartFractionInv w s hs (scale ▸ div_ne_zero c₁ d₁) (scale ▸ div_ne_zero c₂ d₂)
    convert B.mul_mem (chartFractionGenerators w i) inv using 1
    ext <;> simp [w,scale,chartNormalized] <;> field_simp
  exact sameFractions _ _ (includeChart a b a₁ a₂ b₁ b₂) (includeChart b a b₁ b₂ a₁ a₂)

/-- The prime of the affine image defined by the specialization of a
coordinate tuple to the function field of a contained stratum. -/
def fibreBoundaryChartPointAt {κ B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] (v : κ → K) (w : κ → B)
    (live : RingHom.ker (aeval (R := ℂ) v).toRingHom ≤ RingHom.ker (aeval (R := ℂ) w).toRingHom) :
    PrimeSpectrum (MvPolynomial κ ℂ ⧸ RingHom.ker (aeval (R := ℂ) v).toRingHom) :=
  let f := Ideal.Quotient.liftₐ _ (aeval w) live
  ⟨RingHom.ker f.toRingHom,RingHom.ker_isPrime _⟩

private theorem chartFractionContainment (z : ι → K × E) :
    RingHom.ker (aeval (R := ℂ) (Prod.fst ∘ z)).toRingHom ≤ RingHom.ker (aeval (R := ℂ) (Prod.snd ∘ z)).toRingHom ↔
      ∀ a ∈ chartFractions z, a.1 = 0 → a.2 = 0 := by
  refine ⟨fun live => (chartFractionLocal z live).2,?_⟩
  intro inside P hz
  have mem : aeval z P ∈ chartFractions z := by
    apply Algebra.adjoin_le (Set.range_subset_iff.mpr (chartFractionGenerators z))
    rw [← MvPolynomial.aeval_range]
    exact ⟨P,rfl⟩
  have first : (AlgHom.fst ℂ K E).comp (aeval z) = aeval (Prod.fst ∘ z) := by apply algHom_ext; intro i; simp
  have second : (AlgHom.snd ℂ K E).comp (aeval z) = aeval (Prod.snd ∘ z) := by apply algHom_ext; intro i; simp
  exact (DFunLike.congr_fun second P).symm.trans (inside _ mem ((DFunLike.congr_fun first P).trans hz))

/-- Two affine presentations describe the same containment test and
isomorphic local rings at the specified stratum. Each pair of coordinate
values records its value at the ambient and stratum generic points. -/
def fibreBoundaryChartComparison {κ : Type} (u : ι → K × E) (v : κ → K × E) : Prop :=
  let live {α : Type} (w : α → K × E) := RingHom.ker (aeval (R := ℂ) (Prod.fst ∘ w)).toRingHom ≤
    RingHom.ker (aeval (R := ℂ) (Prod.snd ∘ w)).toRingHom
  (live u ↔ live v) ∧ ∀ (hu : live u) (hv : live v),
    Nonempty (Localization.AtPrime (fibreBoundaryChartPointAt (Prod.fst ∘ u) (Prod.snd ∘ u) hu).asIdeal ≃+*
      Localization.AtPrime (fibreBoundaryChartPointAt (Prod.fst ∘ v) (Prod.snd ∘ v) hv).asIdeal)

private theorem compareChartFractions {κ : Type} (u : ι → K × E) (v : κ → K × E)
    (eqn : chartFractions u = chartFractions v) : fibreBoundaryChartComparison u v := by
  constructor
  · change _ ≤ _ ↔ _ ≤ _
    rw [chartFractionContainment u,chartFractionContainment v,eqn]
  · intro hu hv
    obtain ⟨e⟩ := (chartFractionLocal u hu).1
    obtain ⟨f⟩ := (chartFractionLocal v hv).1
    exact ⟨(e.trans (Subalgebra.equivOfEq _ _ eqn).toRingEquiv).trans f.symm⟩

/-- Changing the common affine chart of the projective surface and of a
stratum preserves containment and the local ring at its generic point.
The two chart forms must be nonzero at both generic points. -/
theorem fibreBoundaryChartOverlap [Fintype ι] (z : ι → K × E) (a b : ι → ℂ) :
    let scale (c : ι → ℂ) := ∑ i, c i • z i
    let normalize (c : ι → ℂ) (i : ι) := ((z i).1/(scale c).1,(z i).2/(scale c).2)
    (scale a).1 ≠ 0 → (scale a).2 ≠ 0 → (scale b).1 ≠ 0 → (scale b).2 ≠ 0 →
      fibreBoundaryChartComparison (normalize a) (normalize b) := by
  intro scale normalize a₁ a₂ b₁ b₂
  exact compareChartFractions _ _ (normalizedFractions z a b a₁ a₂ b₁ b₂)

/-- On the chart with pivot equal to one, omitting that coordinate
preserves both the containment test and the generic local ring. -/
theorem fibreBoundaryOmitPivot {n : ℕ} (z : Fin (n+1) → K × E) (p : Fin (n+1)) (one : z p = 1) :
    fibreBoundaryChartComparison z (z ∘ p.succAbove) := by
  apply compareChartFractions
  apply sameFractions
  · intro i
    rcases p.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
    · rw [one]; exact (chartFractions _).one_mem
    · exact chartFractionGenerators (z ∘ p.succAbove) j
  · exact fun j => chartFractionGenerators z (p.succAbove j)

end
end SquareFreeQuintic
