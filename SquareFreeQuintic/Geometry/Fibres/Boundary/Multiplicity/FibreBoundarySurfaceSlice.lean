/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutSaturation
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySamuel
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Surjective

/-! Summing local surface multiplicities on a single simultaneous section. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter IsLocalRing MvPolynomial Submodule
open scoped Topology
noncomputable section

private theorem restrictedPowerLength {A : Type} [CommRing A] (x y : A)
    (p : PrimeSpectrum (A ⧸ Ideal.span {x})) (l : ℕ) :
    let F := Ideal.span {x}
    let H := A ⧸ F
    let S := Localization.AtPrime (p.asIdeal.comap (Ideal.Quotient.mk F))
    let L := Localization.AtPrime p.asIdeal
    let w := algebraMap H L (Ideal.Quotient.mk F y)
    Module.length L (L ⧸ (Ideal.span {w})^l) =
      Module.length S (S ⧸ (Ideal.span {algebraMap A S x} ⊔ (Ideal.span {algebraMap A S y})^l)) := by
  intro F H S L w
  let q := Ideal.Quotient.mk F
  let P := p.asIdeal.comap q
  let res := Localization.localRingHom P p.asIdeal q rfl
  have sur : Function.Surjective res := RingHom.surjective_localRingHom_of_surjective q Ideal.Quotient.mk_surjective p.asIdeal
  have sq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have denom : Submonoid.map q P.primeCompl = p.asIdeal.primeCompl :=
    Submonoid.map_comap_eq_of_surjective sq p.asIdeal.primeCompl
  have ker : RingHom.ker res = Ideal.span {algebraMap A S x} := by
    have h : RingHom.ker res = (RingHom.ker q).map (algebraMap A S) := IsLocalization.ker_map L q denom
    refine h.trans ((congrArg (Ideal.map (algebraMap A S)) (show RingHom.ker q = Ideal.span {x} from Ideal.mk_ker)).trans ?_)
    rw [Ideal.map_span,Set.image_singleton]
  let I := (Ideal.span {algebraMap A S y})^l
  have image : I.map res = (Ideal.span {w})^l := by
    rw [show I = (Ideal.span {algebraMap A S y})^l from rfl,Ideal.map_pow,Ideal.map_span,Set.image_singleton]
    rw [show res ((algebraMap A S) y) = w from Localization.localRingHom_to_map P p.asIdeal q rfl y]
  rw [Module.length_quotient,Module.length_quotient,←image,←Ideal.coheight_comap_of_surjective res sur,
    Ideal.comap_map_of_surjective res sur,←RingHom.ker_eq_comap_bot,ker,sup_comm]

private theorem principalEventualLayer {L : Type} [CommRing L] (w : L)
    (finite : Module.length L (L ⧸ Ideal.span {w}) ≠ ⊤) :
    let I := Ideal.span {w}
    ∃ b C : ℕ, (∀ l : ℕ, Module.length L (L ⧸ I ^ l) ≤ (b*l+C : ℕ)) ∧
      ∀ᶠ n : ℕ in atTop, (b : ℕ∞) = Module.length L (I.GradedPiece n) := by
  intro I
  obtain ⟨b,C,cap,affine⟩ := fibreBoundaryPrincipalSlope w finite
  refine ⟨b,C,cap,?_⟩
  obtain ⟨T,later⟩ := eventually_atTop.mp affine
  filter_upwards [eventually_ge_atTop T] with n hn
  have eqn := later (n+1) (by omega)
  change Module.length L (L ⧸ I ^ (n+1)) = _ at eqn
  rw [lengthPowerLayers,Finset.sum_range_succ,←lengthPowerLayers I n,later n hn] at eqn
  have add : (b*n+C : ℕ) + b = b*(n+1)+C := by ring
  have same : ((b*n+C:ℕ) : ℕ∞) + b = ((b*n+C:ℕ) : ℕ∞) + Module.length L (I.GradedPiece n) :=
    (by exact_mod_cast add : ((b*n+C:ℕ) : ℕ∞) + b = (b*(n+1)+C : ℕ)).trans eqn.symm
  exact le_antisymm ((ENat.add_le_add_iff_left (ENat.natCast_ne_top (b*n+C))).mp same.le)
    ((ENat.add_le_add_iff_left (ENat.natCast_ne_top (b*n+C))).mp same.ge)

/-- The stable principal layer on the hyperplane locally bounds each
surface vertex. The hypotheses are finite parameter colength, vanishing
at the centre, and the normalized surface multiplicity there. -/
theorem fibreBoundaryVertexLayerBound {A : Type} [CommRing A] (x y : A)
    (p : PrimeSpectrum (A ⧸ Ideal.span {x})) (μ : ℕ) :
    let F := Ideal.span {x}
    let H := A ⧸ F
    let S := Localization.AtPrime (p.asIdeal.comap (Ideal.Quotient.mk F))
    let L := Localization.AtPrime p.asIdeal
    let a := algebraMap A S x
    let b := algebraMap A S y
    let w := algebraMap H L (Ideal.Quotient.mk F y)
    a ∈ maximalIdeal S → b ∈ maximalIdeal S →
      Module.length S (S ⧸ (Ideal.span {a} ⊔ Ideal.span {b})) ≠ ⊤ →
      Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ)^2)
        atTop (𝓝 ((μ:ℝ)/2)) →
      ∀ᶠ n : ℕ in atTop, (μ:ℕ∞) ≤ Module.length L ((Ideal.span {w}).GradedPiece n) := by
  intro F H S L a b w ha hb finite base
  have length (l : ℕ) := restrictedPowerLength x y p l
  have fin : Module.length L (L ⧸ Ideal.span {w}) ≠ ⊤ := by
    have once := length 1
    change Module.length L (L ⧸ (Ideal.span {w})^1) = Module.length S (S ⧸ (Ideal.span {a} ⊔ (Ideal.span {b})^1)) at once
    rw [pow_one,pow_one] at once
    exact fun top => finite (once.symm.trans top)
  obtain ⟨s,C,cap,layers⟩ := principalEventualLayer w fin
  have lower := fibreBoundaryVertexSlice a ha μ s C base (fun l => by
    have le : Ideal.span {a} ⊔ (Ideal.span {b})^l ≤ Ideal.span {a} ⊔ (maximalIdeal S)^l :=
      sup_le_sup_left (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)) l) _
    exact (Module.length_le_of_surjective (Submodule.factor le) (Submodule.factor_surjective le)).trans
      ((length l).symm.le.trans (cap l)))
  filter_upwards [layers] with n h
  exact (Nat.cast_le.mpr lower).trans h.le

/-- The two parameters at a vertex centre and its surface multiplicity. -/
def fibreBoundaryVertexData {A : Type} [CommRing A] (x y : A)
    (p : PrimeSpectrum (A ⧸ Ideal.span {x})) (μ : ℕ) : Prop :=
  let S := Localization.AtPrime (p.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {x})))
  let a := algebraMap A S x
  let b := algebraMap A S y
  a ∈ maximalIdeal S ∧ b ∈ maximalIdeal S ∧
    Module.length S (S ⧸ (Ideal.span {a} ⊔ Ideal.span {b})) ≠ ⊤ ∧
    Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ)^2)
      atTop (𝓝 ((μ:ℝ)/2))

private theorem sumLocalSections {A : Type} [CommRing A] [Algebra ℂ A] (x y : A)
    (pts : Finset (PrimeSpectrum (A ⧸ Ideal.span {x}))) (μ : PrimeSpectrum (A ⧸ Ideal.span {x}) → ℕ)
    (data : ∀ p ∈ pts, fibreBoundaryVertexData x y p (μ p)) (bound : ℕ) :
    let H := A ⧸ Ideal.span {x}
    let w : H := Ideal.Quotient.mk (Ideal.span {x}) y
    (∀ᶠ n : ℕ in atTop, let J := fibreBoundarySectionAnnihilator w n ⊔ Ideal.span {w}
      Module.Finite ℂ (H ⧸ J) ∧ Module.finrank ℂ (H ⧸ J) ≤ bound) →
    ∑ p ∈ pts, μ p ≤ bound := by
  intro H w budget
  let len (p : PrimeSpectrum H) (n : ℕ) :=
    let L := Localization.AtPrime p.asIdeal
    Module.length L ((Ideal.span {algebraMap H L w}).GradedPiece n)
  have all : ∀ᶠ n : ℕ in atTop, ∀ p ∈ pts, (μ p:ℕ∞) ≤ len p n := pts.eventually_all.mpr (by
    intro p hp
    obtain ⟨ha,hb,proper,base⟩ := data p hp
    exact fibreBoundaryVertexLayerBound x y p (μ p) ha hb proper base)
  obtain ⟨n,ind,finite,degree⟩ := (all.and budget).exists
  have lower : ∑ p ∈ pts, (μ p : ℕ∞) ≤ ∑ p ∈ pts, len p n := Finset.sum_le_sum ind
  have total : ∑ p ∈ pts, (μ p : ℕ∞) ≤ bound :=
    lower.trans ((fibreBoundaryLocalLayerBudget w n pts finite).trans (Nat.cast_le.mpr degree))
  exact_mod_cast total

/-- On one affine chart containing the selected vertices, the same
hyperplane and degree-h section bound their summed surface multiplicities
by h e. The set of points may be empty and the surface may be singular. -/
theorem fibreBoundarySurfaceSliceSum {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ)
    (nonzero : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0) :
    let scale := ∑ i, algebraMap ℂ K (c i)*v i
    let ev := aeval (R := ℂ) (fun i => v i / scale)
    let I := RingHom.ker ev.toRingHom
    let A := MvPolynomial (Fin 5) ℂ ⧸ I
    let V := Submodule.span ℂ (Set.range fun i : Fin 5 => Ideal.Quotient.mk I (X i))
    ∀ (x y : A) (h : ℕ), 0 < h → x ∈ V → y ∈ V^h → x ≠ 0 →
      let F := Ideal.span {x}
      let H := A ⧸ F
      ∀ (pts : Finset (PrimeSpectrum H)) (μ : PrimeSpectrum H → ℕ),
        (∀ p ∈ pts, fibreBoundaryVertexData x y p (μ p)) →
        ∑ p ∈ pts, μ p ≤ h*e := by
  intro scale ev I A V x y h hd hx hy nx F H pts μ data
  exact sumLocalSections x y pts μ data (h*e)
    (fibreBoundarySurfaceSectionAlgebra v e surface c nonzero x y h hd hx hy nx)

end
end SquareFreeQuintic
