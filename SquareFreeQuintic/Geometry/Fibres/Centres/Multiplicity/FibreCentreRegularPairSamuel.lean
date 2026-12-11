/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairSamuel
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreNormalizationColength
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairSamuel
import Mathlib.Tactic

/-! Colength at a regular parameter pair on a finite birational algebra. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter LinearMap Submodule
open scoped Topology
noncomputable section

/-- The quadratic coefficient of a regular pair is half its first power colength. -/
theorem fibreCentreRegularPairSamuel {R : Type} [CommRing R] [IsNoetherianRing R] (g f : R)
    (regularG : IsSMulRegular R g) (regularF : IsSMulRegular (R ⧸ Ideal.span {g}) f)
    (finite : ∀ n : ℕ, Module.length R (R ⧸ ((Ideal.span {g,f})^n : Ideal R)) ≠ ⊤) :
    let J : Ideal R := Ideal.span {g,f}
    Tendsto (fun n : ℕ => ((Module.length R (R ⧸ (J^n : Ideal R))).toNat : ℝ)/(n:ℝ)^2)
      atTop (𝓝 (((Module.length R (R ⧸ J)).toNat : ℝ)/2)) := by
  intro J
  let u : Fin 2 → R := ![g,f]
  let φ := Fintype.linearCombination R u
  have generators : φ.range = J := by
    rw [show φ = Fintype.linearCombination R u from rfl,Fintype.range_linearCombination]
    exact congrArg Ideal.span (Matrix.range_cons_cons_empty g f ![])
  obtain ⟨_,lim⟩ := fibreCentrePairKoszulSamuel φ (fun n => generators.symm ▸ finite n)
  rw [generators] at lim
  have lens (i : Fin 3) :
      fibreBoundaryKoszulHomologyLength φ i = fibreBoundaryPairHomology R g f i := pairKoszulLengths u i
  let G : Ideal R := Ideal.span {g}
  have gRange : (Algebra.lsmul R R R g).range = G := by
    ext a
    change (∃ b, g*b = a) ↔ a ∈ G
    simp only [G,Ideal.mem_span_singleton',mul_comm g]
  have nonzerodivisor : (Algebra.lsmul R R R g).ker = ⊥ := LinearMap.ker_eq_bot.mpr regularG
  have quotientRegular : (Algebra.lsmul R R (R ⧸ G) f).ker = ⊥ := LinearMap.ker_eq_bot.mpr regularF
  obtain ⟨_,first,second⟩ := fibreBoundaryPairHomologyLengths g f G.mkQ G.mkQ_surjective
    (G.ker_mkQ.trans gRange.symm)
  rw [nonzerodivisor,quotientRegular] at first
  have h₁ : fibreBoundaryPairHomology R g f 1 = 0 := by
    rw [first]
    simp only [Module.length_eq_zero,add_zero]
  have h₂ : fibreBoundaryPairHomology R g f 2 = 0 := by
    rw [second]
    have : Subsingleton (↥((Algebra.lsmul R R R g).ker)) := nonzerodivisor.symm ▸ inferInstanceAs
      (Subsingleton (↥(⊥ : Submodule R R)))
    exact Module.length_eq_zero
  let d := (fibreBoundaryPairDifferentials R g f).1
  have fcomp : d = φ.comp (pairTuple R).toLinearMap := by
    apply LinearMap.ext
    rintro ⟨a,b⟩
    simp only [d,fibreBoundaryPairDifferentials,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul,LinearMap.comp_apply,φ,Fintype.linearCombination_apply,
      Fin.sum_univ_two]
    change g*a + f*b = a*g+b*f
    ring
  have h₀ : fibreBoundaryPairHomology R g f 0 = Module.length R (R ⧸ J) := by
    change Module.length R (R ⧸ d.range) = _
    rw [fcomp,LinearMap.range_comp_of_range_eq_top _ (pairTuple R).range,generators]
  have zero : fibreBoundaryKoszulHomologyLength φ 0 = Module.length R (R ⧸ J) := (lens 0).trans h₀
  have one : fibreBoundaryKoszulHomologyLength φ 1 = 0 := (lens 1).trans h₁
  have two : fibreBoundaryKoszulHomologyLength φ 2 = 0 := (lens 2).trans h₂
  dsimp only at lim
  rw [zero,one,two] at lim
  simpa only [ENat.toNat_zero,Nat.cast_zero,sub_zero,add_zero,Int.cast_natCast] using lim

private theorem lengthRestrictScalarsLe (A B M : Type)
    [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] :
    Module.length B M ≤ Module.length A M := by
  let L := (⊤ : Submodule B M).restrictScalars A
  let e : L ≃ₗ[A] M :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  calc
    Module.length B M = Module.length B (⊤ : Submodule B M) := Module.length_top.symm
    _ ≤ Module.length A L := Submodule.length_le_length_restrictScalars A (⊤ : Submodule B M)
    _ = Module.length A M := e.length_eq

/-- A regular pair on a finite birational algebra has first colength no
greater than the original quadratic multiplicity. -/
theorem fibreCentreBirationalRegularPairBound {A K : Type}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    (B : Subalgebra A K) [Module.Finite A B] (g f : A) (e : ℕ)
    (regularG : IsSMulRegular B (algebraMap A B g))
    (regularF : IsSMulRegular (B ⧸ Ideal.span {algebraMap A B g}) (algebraMap A B f))
    (finite : ∀ n : ℕ, Module.length A (A ⧸ ((Ideal.span {g,f})^n : Ideal A)) ≠ ⊤)
    (lim : Tendsto (fun n : ℕ => ((Module.length A (A ⧸ ((Ideal.span {g,f})^n : Ideal A))).toNat : ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((e:ℝ)/2))) :
    Module.length B (B ⧸ (Ideal.span {g,f}).map (algebraMap A B)) ≤ e := by
  let F : Ideal A := Ideal.span {g,f}
  let G := F.map (algebraMap A B)
  obtain ⟨k,cmp⟩ := fibreCentreFiniteBirationalColength B F
  have lengths (n : ℕ) : Module.length B (B ⧸ (G^n : Ideal B)) ≤ Module.length A (A ⧸ (F^(n+k) : Ideal A)) :=
    (lengthRestrictScalarsLe A B (B ⧸ (G^n : Ideal B))).trans (cmp n)
  have finiteB (n : ℕ) : Module.length B (B ⧸ (G^n : Ideal B)) ≠ ⊤ :=
    ne_top_of_le_ne_top (finite (n+k)) (lengths n)
  have spanG : G = Ideal.span {algebraMap A B g,algebraMap A B f} := by
    rw [show G = (Ideal.span {g,f}).map (algebraMap A B) from rfl,Ideal.map_span,Set.image_pair]
  let _ : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have limB := fibreCentreRegularPairSamuel _ _ regularG regularF (fun n => spanG ▸ finiteB n)
  rw [←spanG] at limB
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have factor : Tendsto (fun n : ℕ => (1 + (k:ℝ)*(n:ℝ)⁻¹)^2) atTop (𝓝 1) := by
    simpa using (((inv.const_mul (k:ℝ)).const_add 1).pow 2)
  have tail : Tendsto (fun n : ℕ => ((Module.length A (A ⧸ (F^(n+k) : Ideal A))).toNat : ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((e:ℝ)/2)) := by
    have shifted := (lim.comp (tendsto_add_atTop_nat k)).mul factor
    rw [mul_one] at shifted
    apply shifted.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have live : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have live' : ((n+k:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]
    field_simp [live,live']
    push_cast
    ring
  have ordered := le_of_tendsto_of_tendsto limB tail (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (by exact_mod_cast ENat.toNat_le_toNat (lengths n) (finite (n+k))) (sq_nonneg _))
  have size : (Module.length B (B ⧸ G)).toNat ≤ e := by exact_mod_cast (show
    ((Module.length B (B ⧸ G)).toNat : ℝ) ≤ e by linarith only [ordered])
  have first : Module.length B (B ⧸ G) ≠ ⊤ := by
    intro ht
    exact finiteB 1 ((congrArg (fun H : Ideal B => Module.length B (B ⧸ H)) (pow_one G)).trans ht)
  exact (ENat.natCast_toNat first).ge.trans (Nat.cast_le.mpr size)

end
end SquareFreeQuintic
