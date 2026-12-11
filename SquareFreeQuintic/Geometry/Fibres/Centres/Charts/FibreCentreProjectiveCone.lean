/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreMovingWeights
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreMaximalMultiplicity
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! From the maximal affine jet multiplicity to the cone condition on all projective charts. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- Affine ideal of a component in the chart at pivot i, with origin at
the projective centre o. -/
def fibreCentreCentredIdeal (I : Ideal A₅) [I.IsPrime] (o : Fin 5 → ℂ) (i : Fin 5) : Ideal A₄ :=
  let x := genericPoint I
  RingHom.ker (aeval (R := ℂ) (fun j => x (i.succAbove j)/x i-algebraMap ℂ _ (o (i.succAbove j)/o i))).toRingHom

private theorem homogeneousKernelScale {K : Type} [Field K] [Algebra ℂ K] (y : Fin 4 → K)
    (hom : ∀ F∈RingHom.ker (aeval (R := ℂ) y).toRingHom,∀ n,homogeneousComponent n F∈RingHom.ker (aeval (R := ℂ) y).toRingHom)
    (u : K) (F : A₄) (zero : aeval y F=0) : aeval (u • y) F=0 := by
  conv_lhs => rw [←sum_homogeneousComponent F,map_sum]
  apply sum_eq_zero
  intro n _
  rw [(homogeneousComponent_isHomogeneous n F).aeval_smul_of_algebra]
  have vanish : aeval y (homogeneousComponent n F)=0 := hom F zero n
  simp [vanish]

/-- Whenever the ideal in a live chart is homogeneous about the centre,
the whole projective component is a cone, including at points outside
that affine chart. -/
theorem fibreCentreCentredProjectiveCone (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ F∈I,∀ n,homogeneousComponent n F∈I) (o : Fin 5 → ℂ) (i : Fin 5)
    (oi : o i≠0) (xi : genericPoint I i≠0)
    (chart : ∀ F∈fibreCentreCentredIdeal I o i,∀ n,homogeneousComponent n F∈fibreCentreCentredIdeal I o i) :
    ∀ z : Fin 5 → ℂ,(∀ F∈I,aeval z F=0) → ∀ t : ℂ,∀ F∈I,aeval (fun j => t*o j+z j) F=0 := by
  let K := FractionRing (A₅ ⧸ I)
  let x := genericPoint I
  let ι := algebraMap ℂ K
  let c (j : Fin 4) := o (i.succAbove j)/o i
  let y (j : Fin 4) := x (i.succAbove j)/x i-ι (c j)
  let H := (aeval (R := ℂ) (fun j : Fin 4 => X j+C (c j))).comp (TauCeti.dehomogenize i)
  have value (v : Fin 4 → K) (F : A₅) : aeval v (H F)=aeval (i.insertNth 1 (fun j => v j+ι (c j))) F := by
    change aeval v (aeval (fun j => X j+C (c j)) (TauCeti.dehomogenize i F))=_
    rw [comp_aeval_apply]
    simp only [map_add,aeval_X,aeval_C,TauCeti.aeval_dehomogenize,ι]
  have unit (b : ℂ) : ι b+x i≠0 := by
    intro zero
    have mem : C b+X i∈I := (aeval_genericPoint_eq_zero_iff I _).mp (by simpa [x,ι] using zero)
    have cb : b=0 := by simpa using originOnCone I hom _ mem
    exact xi (by simpa [cb,ι,x] using zero)
  intro z point t
  let v (j : Fin 5) := ι (t*o j)+x j
  have vi : v i≠0 := unit _
  have oi' : ι (o i)≠0 := (map_ne_zero_iff _ ι.injective).mpr oi
  have scaled (j) : (x i/v i)*y j+ι (c j)=v (i.succAbove j)/v i := by
    dsimp [y,c,v]
    rw [map_div₀,map_mul,map_mul]
    field_simp [show x i≠0 from xi,oi',show ι t*ι (o i)+x i≠0 by simpa [v,map_mul] using vi]
    ring
  have atGeneric (F : A₅) (mem : F∈I) (n : ℕ) (deg : F.IsHomogeneous n) : aeval v F=0 := by
    have first : aeval y (H F)=0 := by
      rw [value]
      simp only [y,sub_add_cancel,Fin.insertNth_one_div_eq_inv_smul i x xi,deg.aeval_smul_of_algebra,
        show aeval x F=0 from (aeval_genericPoint_eq_zero_iff I F).mpr mem,smul_zero]
    have after := homogeneousKernelScale y chart (x i/v i) (H F) first
    rw [value] at after
    simp only [Pi.smul_apply,smul_eq_mul,scaled,Fin.insertNth_one_div_eq_inv_smul i v vi,deg.aeval_smul_of_algebra,
      smul_eq_mul,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero vi))] at after
    exact after
  let shift := aeval (R := ℂ) (fun j : Fin 5 => C (t*o j)+X j)
  intro F mem
  have zero : aeval v F=0 := by
    conv_lhs => rw [←sum_homogeneousComponent F,map_sum]
    exact sum_eq_zero fun n _ => atGeneric _ (hom F mem n) n (homogeneousComponent_isHomogeneous n F)
  have translated : shift F∈I := (aeval_genericPoint_eq_zero_iff I _).mp (by
    change aeval x (aeval _ F)=0
    rw [comp_aeval_apply]
    simpa [v,ι] using zero)
  have atPoint := point (shift F) translated
  change aeval z (aeval _ F)=0 at atPoint
  rw [comp_aeval_apply] at atPoint
  simpa using atPoint

/-- If the total centre multiplicity equals the total cycle degree, each
positive-weight component is a projective cone. The local jet lengths and
affine degrees are those of its own centred pivot chart. -/
theorem fibreCentreCycleJetCones {κ : Type} [Fintype κ] {Q : MvPolynomial FibreCentrePluckerIndex ℂ}
    (Z : FibreCentreSurfaceCycle κ Q) (o : Fin 5 → ℂ) (unit : ∀ j,o j≠0)
    (i : κ → Fin 5) (live : ∀ a,@genericPoint _ ℂ _ (Z.ideal a) (Z.prime a) (i a)≠0)
    (μ : κ → ℝ) :
    let J (a : κ) := @fibreCentreCentredIdeal (Z.ideal a) (Z.prime a) o (i a)
    (∀ a,affineDimension (J a)=2) → (∀ a,affineDegree (J a)=(Z.degree a:ℚ)) →
    (∀ a,Tendsto (fun n : ℕ => (Module.finrank ℂ (A₄ ⧸ (J a ⊔ fibreCentreOrigin 4 ℂ^n)):ℝ)/(n:ℝ)^2)
      atTop (𝓝 (μ a/2))) →
    (∑ a,(Z.weight a:ℝ)*μ a=∑ a,(Z.weight a:ℝ)*(Z.degree a:ℝ)) →
    ∀ a,0 < Z.weight a → ∀ z : Fin 5 → ℂ,(∀ F∈Z.ideal a,aeval z F=0) →
      ∀ t : ℂ,∀ F∈Z.ideal a,aeval (fun j => t*o j+z j) F=0 := by
  intro J dim deg jets maximal a positive
  let _ : ∀ b,(Z.ideal b).IsPrime := Z.prime
  let _ : (J a).IsPrime := RingHom.ker_isPrime _
  have bound (b) : μ b≤(Z.degree b:ℝ) := by
    have upper := fibreCentreMultiplicityLeDegree (J b) (dim b) (μ b) (jets b)
    simpa [deg] using upper
  have equal : μ a=(Z.degree a:ℝ) := by
    apply (bound a).eq_of_not_lt
    intro less
    have lt := sum_lt_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left (bound b) (Nat.cast_nonneg (Z.weight b)))
      ⟨a,mem_univ _,mul_lt_mul_of_pos_left less (by exact_mod_cast positive : (0:ℝ)<Z.weight a)⟩
    exact lt.ne maximal
  have cone := fibreCentreCentredProjectiveCone (Z.ideal a) (Z.homogeneous a) o (i a) (unit _) (live a)
  apply cone
  apply fibreCentreMaximalHomogeneous (J a) (dim a)
  simpa [deg,equal] using jets a

/-- The multiplicity of a positive cycle at the centre, measured on a
live chart for each component by the leading coefficient of its jet lengths.
The affine degree in that chart agrees with the component form degree. -/
def fibreCentreCycleMultiplicity {κ : Type} [Fintype κ] {Q : MvPolynomial FibreCentrePluckerIndex ℂ}
    (Z : FibreCentreSurfaceCycle κ Q) (o : Fin 5 → ℂ) (mo : ℕ) : Prop :=
  ∃ (i : κ → Fin 5) (μ : κ → ℝ),
    (∀ a,0 < Z.weight a) ∧ (∀ a,@genericPoint _ ℂ _ (Z.ideal a) (Z.prime a) (i a)≠0) ∧
    (∀ a,let J := @fibreCentreCentredIdeal (Z.ideal a) (Z.prime a) o (i a)
         affineDimension J=2 ∧ affineDegree J=(Z.degree a:ℚ) ∧
         Tendsto (fun n : ℕ => (Module.finrank ℂ (A₄ ⧸ (J ⊔ fibreCentreOrigin 4 ℂ^n)):ℝ)/(n:ℝ)^2) atTop (𝓝 (μ a/2))) ∧
    ∑ a,(Z.weight a:ℝ)*μ a=(mo:ℝ)

/-- A weighted centre with the actual component jet lengths satisfies the
strict bound whenever its being a cone would exceed the degree budget. -/
theorem fibreCentreCycleJetBound {κ : Type} [Fintype κ] {Q : MvPolynomial FibreCentrePluckerIndex ℂ}
    (Z : FibreCentreSurfaceCycle κ Q) (o : Fin 5 → ℂ) (unit : ∀ j,o j≠0) (mo e M : ℕ)
    (degree : ∑ a,Z.weight a*Z.degree a=e) (centre : fibreCentreCycleMultiplicity Z o mo)
    (charge : (∀ a (z : Fin 5 → ℂ),(∀ F∈Z.ideal a,aeval z F=0) →
      ∀ t : ℂ,∀ F∈Z.ideal a,aeval (fun j => t*o j+z j) F=0) → M≤e) :
    mo≤e ∧ (e<M → mo<e) := by
  obtain ⟨i,μ,pos,live,component,total⟩ := centre
  have degreeR : ∑ a,(Z.weight a:ℝ)*(Z.degree a:ℝ)=(e:ℝ) := by exact_mod_cast degree
  have upper : (mo:ℝ)≤e := by
    rw [←total,←degreeR]
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    obtain ⟨dim,deg,jets⟩ := component a
    simpa [deg] using fibreCentreMultiplicityLeDegree _ dim (μ a) jets
  have bound : mo≤e := by exact_mod_cast upper
  refine ⟨bound,fun heavy => bound.lt_of_ne fun eqn => heavy.not_ge (charge ?_)⟩
  have maximal : ∑ a,(Z.weight a:ℝ)*μ a=∑ a,(Z.weight a:ℝ)*(Z.degree a:ℝ) := by rw [total,degreeR,eqn]
  have cones := fibreCentreCycleJetCones Z o unit i live μ (fun a => (component a).1)
    (fun a => (component a).2.1) (fun a => (component a).2.2) maximal
  exact fun a => cones a (pos a)

end
end SquareFreeQuintic
