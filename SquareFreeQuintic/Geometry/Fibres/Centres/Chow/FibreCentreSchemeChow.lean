/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreCycleDivisibility
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! The Chow form of a homogeneous surface scheme, with generic lengths as exponents. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset Filter
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The kernel of the marked plane parametrization has degree one whenever its
affine cone has dimension three. This includes centres with zero coordinates. -/
theorem fibreCentrePlaneParameterDegree (o : Fin 5 → ℂ) (i j : Fin 5)
    (dim : affineDimension (RingHom.ker (fibreCentrePlaneParam o i j).toRingHom)=3) :
    affineDegree (RingHom.ker (fibreCentrePlaneParam o i j).toRingHom)=1 := by
  let φ := fibreCentrePlaneParam o i j
  let I := RingHom.ker φ.toRingHom
  let ψ : (A₅ ⧸ I) →ₐ[ℂ] A₃ := Ideal.kerLiftAlg φ
  have lower := one_le_affineDegree I (RingHom.ker_isPrime φ.toRingHom).ne_top
  apply le_antisymm _ lower
  have bound (n : ℕ) : fibreCentreHilbert I n≤(n+3).choose 3 := by
    let U : Submodule ℂ (A₅ ⧸ I) := (totalSpace n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
    let V := (totalSpace n : Submodule ℂ A₃)
    have inc : U.map ψ.toLinearMap≤V := by
      rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
      apply mem_totalSpace.mpr
      change (φ P).totalDegree≤n
      refine (totalDegree_aeval_le (D := 1) P (fun a _ => ?_)).trans ((mul_one _).trans_le (mem_totalSpace.mp hP))
      have opt (s t : Fin 5) (u : Fin 3) : ((if s=t then X u else 0) : A₃).IsHomogeneous 1 := by
        split_ifs <;> first | exact isHomogeneous_X ℂ _ | exact isHomogeneous_zero _ ℂ 1
      exact (((isHomogeneous_C_mul_X (o a) (0:Fin 3)).add (opt a i 1)).add (opt a j 2)).totalDegree_le
    let _ : Module.Finite ℂ V := totalSpace_finite n
    rw [←totalSpace_finrank (K := ℂ)]
    change Module.finrank ℂ U ≤ Module.finrank ℂ V
    calc
      Module.finrank ℂ U = Module.finrank ℂ (U.map ψ.toLinearMap) :=
        (Submodule.equivMapOfInjective ψ.toLinearMap (Ideal.kerLiftAlg_injective φ) U).finrank_eq
      _ ≤ Module.finrank ℂ V := Submodule.finrank_mono inc
  have cmp := coeff_le_of_eventually_nat_eval_le (coordinateHilbert I) (Polynomial.preHilbertPoly ℚ 3 0) 3 dim.le
    (by rw [Polynomial.natDegree_preHilbertPoly]) (by
      filter_upwards [coordinateHilbert_eventually I] with n eqn
      rw [←eqn,Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (Nat.zero_le _),Nat.sub_zero]
      exact_mod_cast bound n)
  rw [Polynomial.coeff_preHilbertPoly_self] at cmp
  change affineDegree I≤1
  rw [affineDegree,dim]
  norm_num at cmp ⊢
  linarith

/-- The fundamental surface cycle of any homogeneous three-dimensional affine
cone has a nonzero Chow product of its exact Hilbert degree. Its support is
all top primes and its factors use their own localized lengths and Hilbert degrees. -/
theorem fibreCentreSchemeChowForm (I : Ideal A₅) (hom : ∀ F∈I, ∀ n, homogeneousComponent n F∈I)
    (dim : affineDimension I=3) :
    ∃ (T : Finset (PrimeSpectrum A₅)) (e : ℕ) (G : Pl) (Z : FibreCentreSurfaceCycle T G),
      (∀ p,p∈T ↔ I≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      (∀ a : T, Z.ideal a=a.val.asIdeal ∧ (Z.weight a:ℕ∞)=coneLocalQuotientLength I a.val ∧
        0<Z.weight a ∧ (Z.degree a:ℚ)=affineDegree a.val.asIdeal ∧
        ∀ P,P∈fibreCentreIncidenceIdeal a.val.asIdeal ↔
          ∃ B,fibreCentreBracketMap P=fibreCentreBracketMap (Z.form a*B)) ∧
      (e:ℚ)=affineDegree I ∧ (∑ a,Z.weight a*Z.degree a)=e ∧ G.IsHomogeneous e ∧
      fibreCentreBracketMap G≠0 ∧ G=∏ a,(Z.form a)^(Z.weight a) := by
  classical
  obtain ⟨T,mem,components,degree⟩ := fibreCentreDegreeAssociativity I hom (h := 2) dim
  let w (a : T) := (coneLocalQuotientLength I a.val).toNat
  choose F d hd hf nz inc principal using fun a : T =>
    fibreCentreSurfaceChowDegree a.val.asIdeal ((mem _).mp a.property).2 (components _ a.property).2.1
  let e := ∑ a : T,w a*d a
  let G := ∏ a : T,(F a)^(w a)
  have pos (a : T) : 0<d a := by
    have one := one_le_affineDegree a.val.asIdeal a.val.isPrime.ne_top
    rw [←hd a] at one
    exact_mod_cast one
  let Z : FibreCentreSurfaceCycle T G := {
    ideal := fun a => a.val.asIdeal
    prime := fun a => a.val.isPrime
    dimension := fun a => ((mem _).mp a.property).2
    homogeneous := fun a => (components _ a.property).2.1
    weight := w
    degree := d
    degree_pos := pos
    form := F
    formDegree := hf
    incidence := inc
    planeDegree := by
      intro a o i j _ eqn
      have dp := ((mem _).mp a.property).2
      rw [eqn] at dp
      have rat := (hd a).trans ((congrArg affineDegree eqn).trans (fibreCentrePlaneParameterDegree o i j dp))
      exact_mod_cast rat
    product := ⟨1,one_ne_zero,fun v u => by simp [G]⟩ }
  refine ⟨T,e,G,Z,mem,fun a => ⟨rfl,ENat.natCast_toNat (components _ a.property).2.2.1,
    (components _ a.property).2.2.2,hd a,principal a⟩,?_,rfl,?_,?_,rfl⟩
  · rw [degree,←Finset.sum_coe_sort]
    simp only [e,Nat.cast_sum,Nat.cast_mul,hd,w]
  · exact IsHomogeneous.prod univ _ _ (fun a _ => by simpa only [Nat.mul_comm] using (hf a).pow (w a))
  · simp only [G,map_prod,map_pow]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero (w a) (nz a))

/-- For the fundamental cycle already constructed on G, a nonzero limit of the
same degree represents that cycle as soon as its frame polynomial is divisible by G. -/
theorem fibreCentreSchemeCycleOfDivisibility {κ : Type} [Fintype κ] (G Q : Pl)
    (Z : FibreCentreSurfaceCycle κ G) (e : ℕ) (degree : ∑ a,Z.weight a*Z.degree a=e)
    (product : G=∏ a,(Z.form a)^(Z.weight a)) (hom : Q.IsHomogeneous e)
    (live : fibreCentreBracketMap Q≠0) (divides : fibreCentreBracketMap G∣fibreCentreBracketMap Q) :
    ∃ Z' : FibreCentreSurfaceCycle κ Q, Z'.ideal=Z.ideal ∧ Z'.weight=Z.weight ∧
      Z'.degree=Z.degree ∧ Z'.form=Z.form := by
  rw [product,map_prod] at divides
  simp only [map_pow] at divides
  have eqn := (fibreCentreCycleProductIffDvd Q Z.form Z.weight Z.degree e hom live Z.formDegree degree).mpr divides
  exact ⟨{ Z with product := eqn },rfl,rfl,rfl,rfl⟩

end
end SquareFreeQuintic
