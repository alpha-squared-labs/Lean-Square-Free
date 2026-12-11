/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreComponentJets
import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreSpecialization
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.LinearAlgebra.Exact
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic

/-! Positive quadratic jet growth for a closed point on an integral affine surface. -/

@[expose] public section
namespace SquareFreeQuintic
open Module MvPolynomial OAI.QuarticPowerFree
noncomputable section
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

private theorem quotientRankLe {I J : Ideal R} [Module.Finite k (R ⧸ I)] (le : I≤J) :
    finrank k (R ⧸ J)≤finrank k (R ⧸ I) :=
  LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.factorₐ k le).toLinearMap)
    (Ideal.Quotient.factor_surjective le)

private theorem linearJet [IsDomain R] [IsNoetherianRing R] (m : Ideal R) (proper : m≠⊤)
    (nonzero : m≠⊥) (finite : ∀ n,Module.Finite k (R ⧸ m^n)) (n : ℕ) :
    n≤finrank k (R ⧸ m^n) := by
  let _ := finite
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have le : m^(n+1)≤ m^n := Ideal.pow_le_pow_right (by omega)
    have strict : m^(n+1)< m^n := by
      apply lt_of_le_of_ne le
      intro eqn
      have powers (j : ℕ) : m^(n+j)=m^n := by
        induction j with
        | zero => simp
        | succ j ih' => rw [←Nat.add_assoc,pow_succ,ih',←pow_succ,eqn]
      have sub : m^n≤⨅ j : ℕ,m^j := le_iInf fun j => (powers j) ▸ Ideal.pow_le_pow_right (Nat.le_add_left j n)
      rw [Ideal.iInf_pow_eq_bot_of_isDomain m proper] at sub
      exact (pow_ne_zero n nonzero) (bot_unique sub)
    have onto := Ideal.Quotient.factor_surjective le
    have size := quotientRankLe (k := k) le
    have lt : finrank k (R ⧸ m^n)<finrank k (R ⧸ m^(n+1)) := by
      apply size.lt_of_ne
      intro eqn
      let f := (Ideal.Quotient.factorₐ k le).toLinearMap
      have injective : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqn.symm).mpr onto
      apply strict.not_ge
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp (injective ((show f (Ideal.Quotient.mk _ a)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha).trans (map_zero _).symm))
    omega

private theorem artinReesColon [IsNoetherianRing R] [IsDomain R] (m : Ideal R) (b : R) (nz : b≠0) :
    ∃ c : ℕ,∀ n,(m^(n+c)).colon {b}≤ m^n := by
  obtain ⟨c,ar⟩ := Ideal.exists_pow_inf_eq_pow_smul m (Ideal.span {b} : Ideal R)
  refine ⟨c,fun n a ha => ?_⟩
  have eqn := ar (n+c) (Nat.le_add_left ..)
  simp only [Ideal.smul_eq_mul,Ideal.mul_top,Nat.add_sub_cancel] at eqn
  have both : a*b∈m^(n+c)⊓Ideal.span {b} :=
    ⟨Submodule.mem_colon_singleton.mp ha,Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b)⟩
  have factor : a*b∈m^n*Ideal.span {b} := Ideal.mul_mono_right inf_le_right (eqn ▸ both)
  obtain ⟨u,hu,e⟩ := Ideal.mem_mul_span_singleton.mp factor
  exact mul_right_cancel₀ nz e ▸ hu

private theorem stepRank [IsNoetherianRing R] [IsDomain R] (m : Ideal R)
    (finite : ∀ n,Module.Finite k (R ⧸ m^n)) (b : R) (nz : b≠0)
    (curve : ∀ n,n≤finrank k (R ⧸ (m^n⊔Ideal.span {b}))) :
    ∃ c : ℕ,0<c ∧ ∀ n,finrank k (R ⧸ m^n)+(n+c)≤finrank k (R ⧸ m^(n+c)) := by
  obtain ⟨a,bound⟩ := artinReesColon m b nz
  let c := a+1
  refine ⟨c,Nat.succ_pos _,fun n => ?_⟩
  let N := n+c
  let I := m^N
  let _ : Module.Finite k (R ⧸ I) := finite N
  let f := TauCeti.ColonQuotient.mulColon k I b
  let g := (Ideal.Quotient.factorₐ k (show I≤I⊔Ideal.span {b} from le_sup_left)).toLinearMap
  have eqn := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact f g
    (TauCeti.ColonQuotient.exact_mulColon_factorₐ k I b)
  have inj : Function.Injective f := TauCeti.ColonQuotient.mulColon_injective k I b
  have onto : Function.Surjective g := Ideal.Quotient.factor_surjective le_sup_left
  let _ : Module.Finite k (R ⧸ I.colon {b}) := Module.Finite.of_injective f inj
  rw [LinearMap.finrank_range_of_inj inj,LinearMap.range_eq_top.mpr onto,finrank_top] at eqn
  have col : I.colon {b}≤ m^n := by
    change (m^(n+c)).colon {b}≤ m^n
    rw [show n+c=n+1+a by dsimp [c]; omega]
    exact (bound (n+1)).trans (Ideal.pow_le_pow_right (by omega))
  exact (Nat.add_le_add (quotientRankLe (k := k) col) (curve N)).trans eqn.ge

local notation "Poly₄" => MvPolynomial (Fin 4) ℂ
local notation "origin" => fibreCentreOrigin 4 ℂ

private theorem originDimension : affineDimension origin=0 := by
  let φ := aeval (R := ℂ) (0 : Fin 4 → ℂ)
  have ker : origin=RingHom.ker φ.toRingHom := (fibreCentreOriginMaximal 4 ℂ).eq_of_le (RingHom.ker_ne_top _) <|
    Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => show φ (X i)=0 by simp [φ])
  let E := Ideal.quotientKerAlgEquivOfSurjective (f := φ) (fun t => ⟨C t,aeval_C ..⟩)
  let _ : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  rw [ker]
  have dim := hilbert_natDegree_eq_trdeg _ _ (coordinateHilbert_eventually (RingHom.ker φ.toRingHom))
  have zero : Algebra.trdeg ℂ (Poly₄ ⧸ RingHom.ker φ.toRingHom)=0 := E.trdeg_eq.trans trdeg_eq_zero
  rw [zero] at dim
  exact_mod_cast dim

private abbrev originMap (I : Ideal Poly₄) := (origin).map (Ideal.Quotient.mk I)

private def jetEquiv (I : Ideal Poly₄) (n : ℕ) :
    ((Poly₄ ⧸ I) ⧸ (originMap I)^n) ≃ₐ[ℂ] Poly₄ ⧸ (I⊔origin^n) := by
  rw [show (originMap I)^n=(origin^n).map (Ideal.Quotient.mk I) from (Ideal.map_pow ..).symm]
  exact DoubleQuot.quotQuotEquivQuotSupₐ ℂ I (origin^n)

private theorem originBounds (I : Ideal Poly₄) (le : I<origin) :
    originMap I≠⊤ ∧ originMap I≠⊥ := by
  have eqn : (originMap I).comap (Ideal.Quotient.mk I)=origin := by
    rw [originMap,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change origin⊔RingHom.ker (Ideal.Quotient.mk I)=origin
    rw [I.mk_ker,sup_of_le_left le.le]
  constructor
  · intro top
    rw [top,Ideal.comap_top] at eqn
    exact (fibreCentreOriginMaximal ..).ne_top eqn.symm
  · intro bot
    rw [bot] at eqn
    change RingHom.ker (Ideal.Quotient.mk I)=origin at eqn
    rw [I.mk_ker] at eqn
    exact le.ne eqn

/-- At a closed point of any integral affine surface in four-space, its
truncations have positive quadratic growth, including at singular points.
The stride may depend on the surface and point. -/
theorem minimalCubicPositiveJets (I : Ideal Poly₄) [I.IsPrime] (dim : affineDimension I=2)
    (through : I≤origin) :
    ∃ c : ℕ,0<c ∧ ∀ n : ℕ,n^2≤2*finrank ℂ (Poly₄ ⧸ (I⊔origin^(c*n))) := by
  have zero := originDimension
  have sub : I<origin := lt_of_le_of_ne through (fun e => by rw [e,zero] at dim; omega)
  obtain ⟨b,hb,nb⟩ := exists_mem_notMem_of_lt sub
  have _ : (origin).IsPrime := (fibreCentreOriginMaximal ..).isPrime
  obtain ⟨P,hP,pm⟩ := Ideal.exists_minimalPrimes_le (J := origin)
    (sup_le through (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)) : I⊔Ideal.span {b}≤origin)
  have _ := hP.isPrime
  have dp := proper_cut_component_dimension I P b nb hP (h := 1) dim
  have lt : P<origin := lt_of_le_of_ne pm (fun e => by rw [e,zero] at dp; omega)
  let A := Poly₄ ⧸ I
  let m := originMap I
  let q := Ideal.Quotient.mkₐ ℂ I
  have finite (J : Ideal Poly₄) (n : ℕ) : Module.Finite ℂ ((Poly₄ ⧸ J) ⧸ originMap J^n) := by
    let _ := fibreCentreFiniteJet J n
    exact Module.Finite.equiv (jetEquiv J n).symm.toLinearEquiv
  have curve (n : ℕ) : n≤finrank ℂ (A ⧸ (m^n⊔Ideal.span {q b})) := by
    let f := Ideal.Quotient.factorₐ ℂ (le_sup_left.trans hP.le : I≤P)
    let g := (Ideal.Quotient.mkₐ ℂ ((originMap P)^n)).comp f
    have onto : Function.Surjective g := Ideal.Quotient.mk_surjective.comp (Ideal.Quotient.factor_surjective (le_sup_left.trans hP.le : I≤P))
    have image : m.map f.toRingHom=originMap P := by rw [show m=(origin).map (Ideal.Quotient.mk I) from rfl,Ideal.map_map]; rfl
    have subker : m^n⊔Ideal.span {q b}≤RingHom.ker g.toRingHom := by
      apply sup_le
      · intro v hv
        have belongs := Ideal.mem_map_of_mem f.toRingHom hv
        rw [Ideal.map_pow,image] at belongs
        exact Ideal.Quotient.eq_zero_iff_mem.mpr belongs
      · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
        have bf : f (q b)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hP.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        simp [g,bf]
    let π := Ideal.Quotient.liftₐ _ g (fun _ hv => subker hv)
    have surj : Function.Surjective π := fun v => by obtain ⟨a,rfl⟩ := onto v; exact ⟨Ideal.Quotient.mk _ a,rfl⟩
    let _ := finite I n
    let _ : Module.Finite ℂ (A ⧸ (m^n⊔Ideal.span {q b})) := Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ ℂ (show m^n≤ m^n⊔Ideal.span {q b} from le_sup_left)).toLinearMap (Ideal.Quotient.factor_surjective le_sup_left)
    exact (linearJet (originMap P) (originBounds P lt).1 (originBounds P lt).2 (finite P) n).trans
      (LinearMap.finrank_le_finrank_of_surjective (f := π.toLinearMap) surj)
  obtain ⟨c,pos,step⟩ := stepRank m (finite I) (q b) (fun z => nb (Ideal.Quotient.eq_zero_iff_mem.mp z)) curve
  refine ⟨c,pos,fun n => ?_⟩
  have growth (j : ℕ) : j^2≤2*finrank ℂ (A ⧸ m^(c*j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have bound := step (c*j)
      rw [Nat.mul_succ]
      have hj : j≤c*j := Nat.le_mul_of_pos_left j pos
      nlinarith
  rw [←(jetEquiv I (c*n)).toLinearEquiv.finrank_eq]
  exact growth n

end
end SquareFreeQuintic
