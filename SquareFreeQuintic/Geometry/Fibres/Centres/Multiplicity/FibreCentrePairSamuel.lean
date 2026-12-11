/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryEulerComparison
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulMultiplicity
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulCut
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import Mathlib.Tactic

/-! The two-parameter Hilbert–Samuel limit and ordinary cone intersection length. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter LinearMap Submodule TauCeti
open scoped Topology
noncomputable section

variable {R : Type} [CommRing R]

private theorem koszulSecondDifference [IsNoetherianRing R] (φ : Module.Dual R (Fin 2 → R))
    (finite : ∀ n : ℕ, Module.length R (R ⧸ (φ.range^n : Ideal R)) ≠ ⊤) :
    let L (n : ℕ) := ((Module.length R (R ⧸ (φ.range^n : Ideal R))).toNat : ℤ)
    let H (i : ℕ) := ((fibreBoundaryKoszulHomologyLength φ i).toNat : ℤ)
    (∀ i, fibreBoundaryKoszulHomologyLength φ i ≠ ⊤) ∧
      ∀ᶠ n : ℕ in atTop, L (n+2) - 2*L (n+1) + L n = H 0 - H 1 + H 2 := by
  classical
  intro L H
  let b := Pi.basisFun R (Fin 2)
  let V (i n : ℕ) := ((imageLength φ i n).toNat : ℤ)
  have homFinite (i : ℕ) : fibreBoundaryKoszulHomologyLength φ i ≠ ⊤ := by
    obtain ⟨n,eqn⟩ := (koszulTerm b φ i).exists
    rw [basisLength (b.exteriorPower i),←ENat.natCast_toNat (finite (n+1)),←Nat.cast_mul] at eqn
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) ((le_self_add.trans le_self_add).trans_eq eqn.symm)
  have term (i : ℕ) : ∀ᶠ n : ℕ in atTop,
      ((2:ℕ).choose i : ℤ)*L (n+1) = H i + V i (n+1) + (if i=0 then 0 else V (i-1) (n+2)) := by
    filter_upwards [koszulTerm b φ i] with n length
    have card : Fintype.card (Set.powersetCard (Fin 2) i) = (2:ℕ).choose i := by
      rw [Fintype.card_eq_nat_card,Set.powersetCard.card]
      simp
    rw [basisLength (b.exteriorPower i),card,←ENat.natCast_toNat (finite (n+1)),←Nat.cast_mul] at length
    have eqn := finiteThree _ _ _ _ length
    push_cast [apply_ite ENat.toNat] at eqn
    by_cases hi : i = 0 <;> simp only [hi,ite_true,ite_false,ENat.toNat_zero] at eqn ⊢ <;>
      dsimp only [L,H,V] <;> exact_mod_cast eqn
  let _ : Subsingleton (⋀[R]^3 (Fin 2 → R)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq 3 (by simp)
  have last (n : ℕ) : V 2 n = 0 := by
    have zero : (koszulDifferential φ 2).range = ⊥ := LinearMap.range_eq_bot.mpr
      (LinearMap.ext fun z => by rw [Subsingleton.elim z 0,map_zero]; rfl)
    have len : imageLength φ 2 n = 0 := by
      unfold imageLength
      rw [zero,Submodule.map_bot]
      exact Module.length_eq_zero
    simp [V,len]
  refine ⟨homFinite,?_⟩
  obtain ⟨c₀,t₀⟩ := eventually_atTop.mp (term 0)
  obtain ⟨c₁,t₁⟩ := eventually_atTop.mp (term 1)
  obtain ⟨c₂,t₂⟩ := eventually_atTop.mp (term 2)
  filter_upwards [eventually_ge_atTop (c₀+c₁+c₂+1)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have a := t₀ (k+2) (by omega)
  have b₁ := t₁ (k+1) (by omega)
  have c := t₂ k (by omega)
  norm_num [Nat.choose,last] at a b₁ c
  linarith only [a,b₁,c]

private theorem secondDifferenceLimit (L : ℕ → ℕ) (c : ℤ)
    (diff : ∀ᶠ n : ℕ in atTop, (L (n+2):ℤ) - 2*L (n+1) + L n = c) :
    Tendsto (fun n : ℕ => (L n : ℝ)/(n:ℝ)^2) atTop (𝓝 ((c:ℝ)/2)) := by
  obtain ⟨N,next⟩ := eventually_atTop.mp diff
  let a := (c:ℝ)/2
  let b := (L (N+1):ℝ) - L N - a*(2*N+1)
  let d := (L N : ℝ) - a*(N:ℝ)^2 - b*N
  let P (t : ℝ) := a*t^2 + b*t + d
  let agrees (k : ℕ) := P k = (L k : ℝ)
  have seed : agrees N ∧ agrees (N+1) := by
    dsimp only [agrees,P,d,b]
    push_cast
    constructor <;> ring
  have step (n : ℕ) (hn : N ≤ n) (h₀ : agrees n) (h₁ : agrees (n+1)) : agrees (n+2) := by
    have eq : (L (n+2) : ℝ) - 2*L (n+1) + L n = c := by exact_mod_cast next n hn
    dsimp only [agrees] at *
    rw [←h₀,←h₁] at eq
    simp only [P,a,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at eq ⊢
    linarith only [eq]
  have all (k : ℕ) : agrees (N+k) ∧ agrees (N+k+1) := by
    induction k with
    | zero => exact seed
    | succ k ih => exact ⟨ih.2,step (N+k) (Nat.le_add_right ..) ih.1 ih.2⟩
  apply (quadraticLimit a b d).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact congrArg (fun v : ℝ => v/((N+k:ℕ):ℝ)^2) (all k).1

/-- For two parameters of finite power colength, the quadratic limit is
half their Koszul Euler characteristic. All homology lengths are finite. -/
theorem fibreCentrePairKoszulSamuel [IsNoetherianRing R] (φ : Module.Dual R (Fin 2 → R))
    (finite : ∀ n : ℕ, Module.length R (R ⧸ (φ.range^n : Ideal R)) ≠ ⊤) :
    let H (i : ℕ) := ((fibreBoundaryKoszulHomologyLength φ i).toNat : ℤ)
    (∀ i, fibreBoundaryKoszulHomologyLength φ i ≠ ⊤) ∧
      Tendsto (fun n : ℕ => ((Module.length R (R ⧸ (φ.range^n : Ideal R))).toNat : ℝ)/(n:ℝ)^2)
        atTop (𝓝 (((H 0-H 1+H 2 : ℤ):ℝ)/2)) := by
  intro H
  obtain ⟨fin,diff⟩ := koszulSecondDifference φ finite
  exact ⟨fin,secondDifferenceLimit _ _ diff⟩

private def pairTuple (R : Type) [CommRing R] : (R × R) ≃ₗ[R] (Fin 2 → R) where
  toFun t := ![t.1,t.2]
  invFun v := (v 0,v 1)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' r a := by funext i; fin_cases i <;> rfl

private theorem pairKoszulLengths (v : Fin 2 → R) (i : Fin 3) :
    fibreBoundaryKoszulHomologyLength (Fintype.linearCombination R v) i =
      fibreBoundaryPairHomology R (v 0) (v 1) i := by
  classical
  let φ := Fintype.linearCombination R v
  let d := koszulDifferential φ
  let ds := fibreBoundaryPairDifferentials R (v 0) (v 1)
  let b := Pi.basisFun R (Fin 2)
  let F : Set.powersetCard (Fin 2) 2 := Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 2)).toOrderEmbedding)
  let e : Fin 1 ≃ Set.powersetCard (Fin 2) 2 := Equiv.ofBijective (fun _ => F) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ _ => Subsingleton.elim ..,?_⟩
    rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin 2) 2),Set.powersetCard.card]
    simp)
  let b₂ := (b.exteriorPower 2).reindex e.symm
  let zero := exteriorPower.zeroEquiv R (Fin 2 → R)
  let one := exteriorPower.oneEquiv R (Fin 2 → R)
  let e₁ := (pairTuple R).trans one.symm
  let e₂ := (LinearEquiv.funUnique (Fin 1) R R).symm.trans b₂.equivFun.symm
  let U := exteriorPower.ιMulti R 2 b
  have full : b₂ 0 = U := by
    rw [show b₂ 0 = b.exteriorPower 2 F from Module.Basis.reindex_apply ..,exteriorPower.basis_apply]
    change exteriorPower.ιMulti R 2 (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 2)).toOrderEmbedding)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have col (t : R) : e₂ t = t • U := by
    change b₂.equivFun.symm _ = _
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_one,full]
    rfl
  have bv (j : Fin 2) : φ (b j) = v j := by
    fin_cases j <;> simp [φ,b,Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply]
  have comm₁ (t : R × R) : d 0 (e₁ t) = zero.symm (ds.1 t) := by
    apply zero.injective
    rw [zero.apply_symm_apply,zeroEquiv_koszulDifferential_zero]
    rw [show exteriorPower.oneEquiv R (Fin 2 → R) (e₁ t) = pairTuple R t from one.apply_symm_apply _]
    rw [Fintype.linearCombination_apply,Fin.sum_univ_two]
    change t.1*v 0+t.2*v 1 = v 0*t.1+v 1*t.2
    ring
  have comm₂ (t : R) : d 1 (e₂ t) = e₁ (ds.2 t) := by
    apply one.injective
    rw [col,map_smul,map_smul]
    have dw : one (d 1 U) = v 0 • b 1 - v 1 • b 0 := by
      simpa only [Function.comp_apply,bv] using oneEquiv_koszulDifferential_one φ b
    rw [dw,show exteriorPower.oneEquiv R (Fin 2 → R) (e₁ (ds.2 t)) = pairTuple R (ds.2 t) from one.apply_symm_apply _]
    funext j
    change (t • (v 0 • b 1 - v 1 • b 0)) j = ![(-v 1)*t,v 0*t] j
    fin_cases j <;> simp [b,Pi.basisFun_apply] <;> ring
  fin_cases i
  · exact (homologyCongr ds.1 0 (d 0) 0 e₁ zero.symm zero.symm comm₁ (fun _ => (map_zero zero.symm).symm)).symm.trans
      (zeroOutgoing ds.1)
  · exact (homologyCongr ds.2 ds.1 (d 1) (d 0) e₂ e₁ zero.symm comm₂ comm₁).symm
  · let _ : Subsingleton (⋀[R]^3 (Fin 2 → R)) :=
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq 3 (by simp)
    let f : (⋀[R]^3 (Fin 2 → R)) →ₗ[R] R := 0
    have comm (t : ⋀[R]^3 (Fin 2 → R)) : d 2 t = e₂ (f t) := by
      rw [Subsingleton.elim t 0,map_zero,map_zero,map_zero]
    have eq := (homologyCongr f ds.2 (d 2) (d 1) (LinearEquiv.refl R _) e₂ e₁ comm comm₂).symm
    apply eq.trans
    apply LinearEquiv.length_eq
    apply Submodule.quotEquivOfEqBot
    ext t
    change t.val ∈ f.range ↔ t = 0
    simp [f]

private theorem pairQuotientLengths (I : Ideal R) (g f : R) (i : Fin 3) :
    let q := Ideal.Quotient.mk I
    fibreBoundaryPairHomology (R ⧸ I) (q g) (q f) i = fibreBoundaryPairHomology (R ⧸ I) g f i := by
  intro q
  let T := R ⧸ I
  let d := fibreBoundaryPairDifferentials T g f
  let D := fibreBoundaryPairDifferentials T (q g) (q f)
  have first : d.1 = D.1.restrictScalars R := LinearMap.ext fun _ => rfl
  have second : d.2 = D.2.restrictScalars R := by
    apply LinearMap.ext
    intro z
    change ((-f) • z,g • z) = ((-q f)*z,q g*z)
    rw [←map_neg]
    rfl
  have len (W : Type) [AddCommGroup W] [Module T W] [Module R W]
      (compat : ∀ (r : R) (z : W), algebraMap R T r • z = r • z) : Module.length T W = Module.length R W := by
    let _ : IsScalarTower R T W := IsScalarTower.of_algebraMap_smul compat
    exact (Module.length_eq_of_surjective (S := R) (R := T) Ideal.Quotient.mk_surjective).symm
  fin_cases i
  · change Module.length T (T ⧸ D.1.range) = Module.length R (T ⧸ d.1.range)
    rw [first]; exact len _ (fun _ _ => rfl)
  · change Module.length T (D.1.ker ⧸ D.2.range.comap D.1.ker.subtype) =
      Module.length R (d.1.ker ⧸ d.2.range.comap d.1.ker.subtype)
    rw [first,second]; exact len _ (fun _ _ => rfl)
  · change Module.length T D.2.ker = Module.length R d.2.ker
    rw [second]; exact len _ (fun _ _ => rfl)

/-- At a minimal prime of the two-generator cut, the parameter powers
have finite colength and quadratic growth with the actual local Euler coefficient. -/
theorem conePairLocalSamuel [IsNoetherianRing R] (I : Ideal R) (g f : R) (p : PrimeSpectrum R) :
    let F := Ideal.span {g,f}
    p.asIdeal ∈ (I ⊔ F).minimalPrimes →
      (∀ n : ℕ, coneLocalQuotientLength (I ⊔ F^n) p ≠ ⊤) ∧
      Tendsto (fun n : ℕ => ((coneLocalQuotientLength (I ⊔ F^n) p).toNat : ℝ)/(n:ℝ)^2) atTop
        (𝓝 ((conePairLocalEuler I g f p : ℝ)/2)) := by
  intro F minimal
  let S := Localization.AtPrime p.asIdeal
  let ρ := algebraMap R S
  let J := I.map ρ
  let G := F.map ρ
  let T := S ⧸ J
  let q := Ideal.Quotient.mk J
  let v : Fin 2 → T := ![q (ρ g),q (ρ f)]
  let φ := Fintype.linearCombination T v
  have generators : φ.range = G.map q := by
    change (Fintype.linearCombination T v).range = ((Ideal.span {g,f}).map ρ).map q
    rw [Fintype.range_linearCombination,Ideal.map_map,Ideal.map_span,Set.image_pair]
    have range : Set.range v = {q (ρ g),q (ρ f)} := by
      ext b
      constructor
      · rintro ⟨i,rfl⟩; fin_cases i <;> simp [v]
      · rintro (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    rw [range]
    rfl
  have primary : IsLocalRing.maximalIdeal S ≤ (J ⊔ G).radical := by
    have eq := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S p.asIdeal (I ⊔ F) minimal
    rw [Ideal.map_sup,IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S] at eq
    exact eq.ge
  have lens (n : ℕ) : Module.length T (T ⧸ (φ.range^n : Ideal T)) = coneLocalQuotientLength (I ⊔ F^n) p := by
    rw [generators,←Ideal.map_pow]
    change _ = Module.length S (S ⧸ (I ⊔ F^n).map ρ)
    rw [Ideal.map_sup,Ideal.map_pow ρ F n]
    rw [←Module.length_eq_of_surjective (S := S) (R := T) (M := T ⧸ (G^n).map q) Ideal.Quotient.mk_surjective]
    exact (DoubleQuot.quotQuotEquivQuotSupₐ S J (G^n)).toLinearEquiv.length_eq
  have finite (n : ℕ) : coneLocalQuotientLength (I ⊔ F^n) p ≠ ⊤ := by
    change Module.length S (S ⧸ (I ⊔ F^n).map ρ) ≠ ⊤
    rw [Ideal.map_sup,Ideal.map_pow]
    change Module.length S (S ⧸ (J ⊔ G^n)) ≠ ⊤
    cases n with
    | zero => simp
    | succ k =>
      have eq : (J ⊔ G^(k+1)).radical = (J ⊔ G).radical := by
        rw [Ideal.radical_sup,Ideal.radical_pow G (Nat.succ_ne_zero k),←Ideal.radical_sup]
      have fin := fibreBoundaryParameterPowersFinite (J ⊔ G^(k+1)) (eq.symm ▸ primary) 1
      exact (congrArg (fun D : Ideal S => Module.length S (S ⧸ D) ≠ ⊤) (pow_one (J ⊔ G^(k+1)))).mp fin
  obtain ⟨hfin,lim⟩ := fibreCentrePairKoszulSamuel φ (fun n => (lens n).symm ▸ finite n)
  let H i := fibreBoundaryKoszulHomologyLength φ i
  have lengths (i : Fin 3) : H i = fibreBoundaryPairHomology T (ρ g) (ρ f) i :=
    (pairKoszulLengths v i).trans (pairQuotientLengths J (ρ g) (ρ f) i)
  obtain ⟨h₀,h₁,h₂⟩ := fibreBoundaryLocalPairLengths I g f p
  have eq₁ : H 1 = _ := (lengths 1).trans h₁
  have len₁ : H 1 ≠ ⊤ := hfin 1
  have both := WithTop.add_ne_top.mp (eq₁ ▸ len₁)
  have index : ((H 0).toNat : ℤ) - (H 1).toNat + (H 2).toNat = conePairLocalEuler I g f p := by
    rw [show H 0 = _ from (lengths 0).trans h₀,eq₁,show H 2 = _ from (lengths 2).trans h₂,
      ENat.toNat_add both.1 both.2]
    simp only [conePairLocalEuler,Nat.cast_add]
    ring
  change Tendsto _ atTop (𝓝 ((((H 0).toNat - ((H 1).toNat : ℤ) + (H 2).toNat : ℤ) : ℝ)/2)) at lim
  rw [index] at lim
  exact ⟨finite,by simpa only [lens] using lim⟩

/-- Enlarging the parameter ideal can only decrease the local Euler coefficient
when both pairs are proper at the given prime. -/
theorem conePairLocalEulerAnti [IsNoetherianRing R] (I : Ideal R) (g f g' f' : R) (p : PrimeSpectrum R)
    (le : Ideal.span {g,f} ≤ Ideal.span {g',f'})
    (minimal : p.asIdeal ∈ (I ⊔ Ideal.span {g,f}).minimalPrimes)
    (minimal' : p.asIdeal ∈ (I ⊔ Ideal.span {g',f'}).minimalPrimes) :
    conePairLocalEuler I g' f' p ≤ conePairLocalEuler I g f p := by
  obtain ⟨finite,lim⟩ := conePairLocalSamuel I g f p minimal
  obtain ⟨_,lim'⟩ := conePairLocalSamuel I g' f' p minimal'
  let S := Localization.AtPrime p.asIdeal
  let ρ := algebraMap R S
  have bound (n : ℕ) :
      (coneLocalQuotientLength (I ⊔ (Ideal.span {g',f'})^n) p).toNat ≤
        (coneLocalQuotientLength (I ⊔ (Ideal.span {g,f})^n) p).toNat := by
    have incl : (I ⊔ (Ideal.span {g,f})^n).map ρ ≤ (I ⊔ (Ideal.span {g',f'})^n).map ρ :=
      Ideal.map_mono (sup_le_sup_left (pow_le_pow_left' le n) I)
    exact ENat.toNat_le_toNat (Module.length_le_of_surjective (Submodule.factor incl)
      (Submodule.factor_surjective incl)) (finite n)
  have ordered := le_of_tendsto_of_tendsto lim' lim (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (by exact_mod_cast bound n) (sq_nonneg _))
  exact_mod_cast (show (conePairLocalEuler I g' f' p : ℝ) ≤ (conePairLocalEuler I g f p : ℝ) by linarith)

end
end SquareFreeQuintic
