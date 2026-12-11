/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConePairEuler
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryParameterIndex
import TauCeti.RingTheory.Localization.Colon
import Mathlib.Tactic

/-! The signed coefficient of a cone component as a local parameter-power slope. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Submodule
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

set_option backward.isDefEq.respectTransparency.types false in

private theorem subquotientScalarLengths {R : Type*} [CommRing R] (I J : Ideal R) (z : R) :
    let V := Submodule.map I.mkQ J
    let m : Module.End R V := Algebra.lsmul R R V z
    Module.length R m.ker = Module.length R (Submodule.map I.mkQ ((I.colon {z})⊓J)) ∧
      Module.length R (V ⧸ m.range) = Module.length R (Submodule.map (I⊔Ideal.span {z}*J).mkQ J) := by
  intro V m
  let T := I⊔Ideal.span {z}*J
  have kernel : m.ker.map V.subtype=Submodule.map I.mkQ ((I.colon {z})⊓J) := by
    ext y
    constructor
    · rintro ⟨⟨_,a,ha,rfl⟩,zero,rfl⟩
      refine ⟨a,⟨Submodule.mem_colon_singleton.mpr ?_,ha⟩,rfl⟩
      have hz : I.mkQ (z*a)=0 := congrArg Subtype.val (LinearMap.mem_ker.mp zero)
      simpa [mul_comm] using (Submodule.Quotient.mk_eq_zero I).mp hz
    · rintro ⟨a,⟨zero,ha⟩,rfl⟩
      refine ⟨⟨_,a,ha,rfl⟩,Subtype.ext ?_,rfl⟩
      change I.mkQ (z*a)=0
      exact (Submodule.Quotient.mk_eq_zero I).mpr (mul_comm a z ▸ Submodule.mem_colon_singleton.mp zero)
  have lens : Module.length R m.ker=Module.length R (m.ker.map V.subtype) :=
    LinearEquiv.length_eq (Submodule.equivMapOfInjective V.subtype V.subtype_injective m.ker)
  rw [kernel] at lens
  refine ⟨lens,?_⟩
  let W := Submodule.map T.mkQ J
  let proj := Submodule.factor (show I≤T from le_sup_left)
  let π := (proj.domRestrict V).codRestrict W (by rintro ⟨_,a,ha,rfl⟩; exact ⟨a,ha,rfl⟩)
  have sur : Function.Surjective π := by rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨_,a,ha,rfl⟩,rfl⟩
  have eqn : π.ker=m.range := by
    ext y
    obtain ⟨_,a,ha,rfl⟩ := y
    constructor
    · intro zero
      have mem := (Submodule.Quotient.mk_eq_zero T).mp (show T.mkQ a=0 from congrArg Subtype.val (LinearMap.mem_ker.mp zero))
      obtain ⟨b,hb,c,hc,eq⟩ := Submodule.mem_sup.mp mem
      obtain ⟨s,hs,rfl⟩ := Ideal.mem_span_singleton_mul.mp hc
      refine ⟨⟨_,s,hs,rfl⟩,Subtype.ext ((Submodule.Quotient.eq I).mpr ?_)⟩
      change z*s-a∈I
      rw [←eq]; simpa using I.neg_mem hb
    · rintro ⟨⟨_,s,hs,rfl⟩,eq⟩
      apply Subtype.ext
      change T.mkQ a=0
      have diff : z*s-a ∈ I := (Submodule.Quotient.eq I).mp (congrArg Subtype.val eq)
      have inside : z*s∈T := Ideal.mem_sup_right (Ideal.mem_span_singleton_mul.mpr ⟨s,hs,rfl⟩)
      exact (Submodule.Quotient.mk_eq_zero T).mpr (by simpa using T.sub_mem inside (Ideal.mem_sup_left diff))
  have coker := (π.quotKerEquivOfSurjective sur).length_eq
  rwa [eqn] at coker

/-- In the localization, powers of f on J/I have eventually affine colength.
The slope subtracts exactly the length of the multiplication kernel. -/
theorem coneLocalSubquotientParameterPowers {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I J : Ideal R) (f : R) (p : PrimeSpectrum R)
    (finiteKer : coneLocalSubquotientLength I ((I.colon {f})⊓J) p ≠ ⊤)
    (finiteQuot : coneLocalSubquotientLength (I⊔Ideal.span {f}*J) J p ≠ ⊤) :
    let H (n : ℕ) := coneLocalSubquotientLength (I⊔Ideal.span {f^n}*J) J p
    let slope : ℤ := (H 1).toNat - ((coneLocalSubquotientLength I ((I.colon {f})⊓J) p).toNat : ℤ)
    ∃ C : ℕ, (∀ n, H n≠⊤) ∧ ∀ᶠ n : ℕ in atTop, ((H n).toNat : ℤ) = n*slope+C := by
  intro H slope
  let S := Localization.AtPrime p.asIdeal
  let ρ := algebraMap R S
  let V := Submodule.map (I.map ρ).mkQ (J.map ρ)
  let f' : Module.End S V := Algebra.lsmul S S V (ρ f)
  have cok (n : ℕ) : Module.length S (V ⧸ (f'^n).range) = H n := by
    have mul : f'^n = Algebra.lsmul S S V (ρ (f^n)) := by rw [map_pow,map_pow]
    change _ = Module.length S (Submodule.map ((I⊔Ideal.span {f^n}*J).map ρ).mkQ (J.map ρ))
    rw [mul,Ideal.map_sup,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
    exact (subquotientScalarLengths (I.map ρ) (J.map ρ) (ρ (f^n))).2
  have ker : Module.length S f'.ker = coneLocalSubquotientLength I ((I.colon {f})⊓J) p := by
    have col : (I.colon {f}).map ρ=(I.map ρ).colon {ρ f} := by
      rw [←Ideal.colon_span,IsLocalization.map_colon p.asIdeal.primeCompl S I _ (Submodule.fg_span_singleton f),
        Ideal.map_span,Set.image_singleton,Ideal.colon_span]
    change _ = Module.length S (Submodule.map (I.map ρ).mkQ (((I.colon {f})⊓J).map ρ))
    rw [IsLocalization.map_inf p.asIdeal.primeCompl S,col]
    exact (subquotientScalarLengths (I.map ρ) (J.map ρ) (ρ f)).1
  have one := cok 1
  rw [pow_one] at one
  have finite : H 1≠⊤ := by simpa only [H,pow_one] using finiteQuot
  obtain ⟨C,all,affine⟩ := fibreBoundaryParameterIndex f' (ker ▸ finiteKer) (one ▸ finite)
  refine ⟨C,fun n => cok n ▸ all n,?_⟩
  simpa only [cok,one,ker,slope] using affine

/-- At every minimal component of the actual two-cut cone, the local Euler
coefficient is the slope of the difference of two parameter-power colengths,
including the entire first annihilator module. -/
theorem conePairLocalEulerParameterPowers {h : ℕ} (J : Ideal (BiPoly h)) (hj : J.IsHomogeneous (coneDegreeSpace h))
    {g f : BiPoly h} {u : ℤ × ℤ} (hg : g∈coneDegreeSpace h u) (hf : f∈coneDegreeSpace h u)
    (p : PrimeSpectrum (BiPoly h)) :
    let M := J⊔Ideal.span {g}
    let C := J.colon {g}
    let L (n : ℕ) := coneLocalQuotientLength (M⊔Ideal.span {f^n}) p
    let B (n : ℕ) := coneLocalSubquotientLength (J⊔Ideal.span {f^n}*C) C p
    p.asIdeal∈(M⊔Ideal.span {f}).minimalPrimes →
      (∀ n, L n≠⊤ ∧ B n≠⊤) ∧ ∃ b : ℤ, ∀ᶠ n : ℕ in atTop,
        ((L n).toNat : ℤ)-(B n).toNat = n*conePairLocalEuler J g f p+b := by
  intro M C L B minimal
  obtain ⟨finL,finK,finB,finE⟩ := conePairLocalLengthsFinite J hj hg hf p minimal
  have full (I : Ideal (BiPoly h)) : coneLocalSubquotientLength I ⊤ p=coneLocalQuotientLength I p := by
    dsimp only [coneLocalSubquotientLength,coneLocalQuotientLength]
    rw [Ideal.map_top,(Submodule.map_mkQ_eq_top _ _).mpr (sup_top_eq _),Module.length_top]
  obtain ⟨b,fb,eb⟩ := coneLocalSubquotientParameterPowers J C f p finE finB
  have first := coneLocalSubquotientParameterPowers M ⊤ f p
  simp only [inf_top_eq,Ideal.mul_top,full] at first
  obtain ⟨a,fa,ea⟩ := first finK finL
  refine ⟨fun n => ⟨fa n,fb n⟩,(a:ℤ)-b,?_⟩
  filter_upwards [ea,eb] with n e₁ e₂
  change ((L n).toNat : ℤ)=_ at e₁
  change ((B n).toNat : ℤ)=_ at e₂
  rw [e₁,e₂]
  simp only [pow_one,conePairLocalEuler]
  dsimp [M,C]
  ring

private theorem localSubquotientLengthAntitone {R : Type*} [CommRing R] {I T : Ideal R} (le : I≤T)
    (J : Ideal R) (p : PrimeSpectrum R) : coneLocalSubquotientLength T J p ≤ coneLocalSubquotientLength I J p := by
  let S := Localization.AtPrime p.asIdeal
  let ρ := algebraMap R S
  let V (L : Ideal R) := Submodule.map (L.map ρ).mkQ (J.map ρ)
  let proj := Submodule.factor (Ideal.map_mono (f := ρ) le)
  let π := (proj.domRestrict (V I)).codRestrict (V T) (by rintro ⟨_,a,ha,rfl⟩; exact ⟨a,ha,rfl⟩)
  exact Module.length_le_of_surjective π (by rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨_,a,ha,rfl⟩,rfl⟩)

/-- The signed local coefficient is a parameter-power limit. If the first
annihilator already has finite length at the component, the ordinary parameter
colength alone has the same limit, even when the last equation is a zero divisor. -/
theorem conePairLocalEulerSamuelLimit {h : ℕ} (J : Ideal (BiPoly h)) (hj : J.IsHomogeneous (coneDegreeSpace h))
    {g f : BiPoly h} {u : ℤ × ℤ} (hg : g∈coneDegreeSpace h u) (hf : f∈coneDegreeSpace h u)
    (p : PrimeSpectrum (BiPoly h)) :
    let M := J⊔Ideal.span {g}
    let C := J.colon {g}
    let L (n : ℕ) := coneLocalQuotientLength (M⊔Ideal.span {f^n}) p
    let B (n : ℕ) := coneLocalSubquotientLength (J⊔Ideal.span {f^n}*C) C p
    let χ := conePairLocalEuler J g f p
    p.asIdeal∈(M⊔Ideal.span {f}).minimalPrimes →
      Tendsto (fun n : ℕ => (((L n).toNat : ℝ)-(B n).toNat)/(n:ℝ)) atTop (𝓝 (χ:ℝ)) ∧
      (coneLocalSubquotientLength J C p ≠ ⊤ →
        Tendsto (fun n : ℕ => ((L n).toNat : ℝ)/(n:ℝ)) atTop (𝓝 (χ:ℝ))) := by
  intro M C L B χ minimal
  obtain ⟨_,b,affine⟩ := conePairLocalEulerParameterPowers J hj hg hf p minimal
  have linear : Tendsto (fun n : ℕ => (χ:ℝ)+(b:ℝ)/(n:ℝ)) atTop (𝓝 (χ:ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (b:ℝ))
  have corrected : Tendsto (fun n : ℕ => (((L n).toNat : ℝ)-(B n).toNat)/(n:ℝ)) atTop (𝓝 (χ:ℝ)) := by
    apply linear.congr'
    filter_upwards [affine,eventually_ge_atTop 1] with n eqn pos
    have realEq : ((L n).toNat : ℝ)-(B n).toNat = (n:ℝ)*χ+b := by exact_mod_cast eqn
    rw [realEq,add_div,mul_div_cancel_left₀ _ (by exact_mod_cast (show n≠0 by omega))]
  refine ⟨corrected,fun finite => ?_⟩
  let k := (coneLocalSubquotientLength J C p).toNat
  have cap (n : ℕ) : (B n).toNat ≤ k := ENat.toNat_le_toNat (localSubquotientLengthAntitone le_sup_left C p) finite
  have negligible : Tendsto (fun n : ℕ => ((B n).toNat : ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity) (fun n => div_le_div_of_nonneg_right (by exact_mod_cast cap n) (by positivity))
      (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
  simpa only [sub_div,sub_add_cancel,add_zero] using corrected.add negligible

end
end SquareFreeQuintic
