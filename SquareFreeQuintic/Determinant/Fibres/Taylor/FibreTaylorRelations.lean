/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorCutoffs
public import TauCeti.RingTheory.MvPolynomial.SamuelJet

/-! Relations in the strict weighted coefficient space for a projected base. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Finsupp
open scoped Classical
noncomputable section

/-- A polynomial with the given directional polynomial at each time degree. -/
def fibreTaylorTimePolynomial {σ : Type*} {n : ℕ} (P : Fin n → MvPolynomial σ ℂ) :
    MvPolynomial (Option σ) ℂ :=
  ∑ j : Fin n, X none ^ j.val * rename Option.some (P j)

private theorem timePolynomial_image {σ : Type*} {n : ℕ} (P : Fin n → MvPolynomial σ ℂ) :
    optionEquivLeft ℂ σ (fibreTaylorTimePolynomial P) = ∑ j : Fin n, Polynomial.monomial j.val (P j) := by
  let e := optionEquivLeft ℂ σ
  have rename_some (p : MvPolynomial σ ℂ) : e (rename Option.some p) = Polynomial.C p := by
    rw [show e (rename Option.some p) = (e.toAlgHom.comp (rename Option.some)) p from rfl,
      show e.toAlgHom.comp (rename Option.some) = Polynomial.CAlgHom from by ext j; simp [e]]
    rfl
  rw [fibreTaylorTimePolynomial, map_sum]
  apply sum_congr rfl
  intro j _
  change e (X none ^ j.val * rename Option.some (P j)) = _
  rw [map_mul, map_pow, rename_some, show e (X none) = Polynomial.X from optionEquivLeft_X_none ..,
    mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

/-- The weighted coefficient array records the ordinary directional
coefficients at the corresponding time degree. -/
theorem fibreTaylorTimePolynomialCoeff {σ : Type*} {n : ℕ} (P : Fin n → MvPolynomial σ ℂ)
    (a : Option σ →₀ ℕ) :
    (fibreTaylorTimePolynomial P).coeff a =
      if h : a none < n then (P ⟨a none,h⟩).coeff a.some else 0 := by
  rw [← optionEquivLeft_coeff_some_coeff_none ℂ σ a, timePolynomial_image, Polynomial.finsetSum_coeff]
  by_cases inside : a none < n
  · let j : Fin n := ⟨a none,inside⟩
    rw [dite_eq_left inside, Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hk
      simp [Polynomial.coeff_monomial, show k.val ≠ a none from fun e => hk (Fin.ext e)]
    · simp
  · rw [dite_eq_right inside]
    have zero : (∑ j : Fin n, (Polynomial.monomial j.val (P j)).coeff (a none)) = 0 := by
      apply sum_eq_zero
      intro j _
      simp [Polynomial.coeff_monomial, show j.val ≠ a none from fun e => inside (e ▸ j.isLt)]
    rw [zero]
    simp

/-- Directional truncations at time degree `j` retain ordinary degree at
most this value. The strict cutoff is one more than this value. -/
def fibreTaylorTimeSlice (w Z : ℝ) (j : Fin ⌈Z⌉₊) : ℕ := ⌈(Z-(j.val:ℝ))/w⌉₊-1

private theorem timeSlice_succ (w Z : ℝ) (hw : 0 < w) (j : Fin ⌈Z⌉₊) :
    fibreTaylorTimeSlice w Z j+1 = ⌈(Z-(j.val:ℝ))/w⌉₊ := by
  have jlt : (j.val:ℝ) < Z := Nat.lt_ceil.mp j.isLt
  have pos : 0 < ⌈(Z-(j.val:ℝ))/w⌉₊ := Nat.lt_ceil.mpr (by simpa using div_pos (sub_pos.mpr jlt) hw)
  unfold fibreTaylorTimeSlice
  omega

theorem fibreTaylorTimeSliceDegree {σ : Type*} [Fintype σ] (w Z : ℝ) (hw : 0 < w)
    (j : Fin ⌈Z⌉₊) (a : Option σ →₀ ℕ) (time : a none = j.val) :
    a ∈ jetExponents (Option.elim' 1 (fun _ : σ => w)) Z ↔ a.some.degree ≤ fibreTaylorTimeSlice w Z j := by
  rw [fibreTaylorMonomialCutoff w Z hw a, time, and_iff_right j.isLt, ← timeSlice_succ w Z hw j,
    Nat.lt_succ_iff, Finsupp.degree_eq_sum]
  simp only [Finsupp.some_apply]

/-- The exponents of weight less than `Z` are indexed by the admissible
time degrees and their genuine directional jets. -/
def fibreTaylorIndexEquiv {σ : Type*} [Fintype σ] (w Z : ℝ) (hw : 0 < w) :
    ↥(jetExponents (Option.elim' 1 (fun _ : σ => w)) Z) ≃
      Σ j : Fin ⌈Z⌉₊, {d : σ →₀ ℕ // d.degree ≤ fibreTaylorTimeSlice w Z j} where
  toFun a :=
    let j : Fin ⌈Z⌉₊ := ⟨a.val none, ((fibreTaylorMonomialCutoff w Z hw a.val).mp a.property).1⟩
    ⟨j, ⟨a.val.some, (fibreTaylorTimeSliceDegree w Z hw j a.val rfl).mp a.property⟩⟩
  invFun jd := ⟨jd.2.val.optionElim jd.1.val,
    (fibreTaylorTimeSliceDegree w Z hw jd.1 _ (optionElim_apply_none ..)).mpr
      (by simpa only [some_optionElim] using jd.2.property)⟩
  left_inv a := Subtype.ext (optionElim_some a.val)
  right_inv := by
    rintro ⟨j,d⟩
    have aux {a b : Fin ⌈Z⌉₊} (h : a = b)
        (u : {v : σ →₀ ℕ // v.degree ≤ fibreTaylorTimeSlice w Z a})
        (v : {v : σ →₀ ℕ // v.degree ≤ fibreTaylorTimeSlice w Z b})
        (e : u.val = v.val) : HEq u v := by
      subst b
      exact heq_of_eq (Subtype.ext e)
    apply Sigma.ext (Fin.ext (optionElim_apply_none ..))
    exact aux (Fin.ext (optionElim_apply_none ..)) _ _ (some_optionElim ..)

private theorem origin_map_taylor {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) :
    J.map (taylor (0 : σ → ℂ)) = J := by
  have iden : taylor (0 : σ → ℂ) = AlgHom.id ℂ (MvPolynomial σ ℂ) :=
    AlgHom.ext fun p => taylor_zero p
  rw [iden]
  change J.map (RingHom.id (MvPolynomial σ ℂ)) = J
  exact Ideal.map_id J

/-- A basis of the weighted relation jets can be lifted to time
polynomials with directional coefficients in `J`. Its codimension is
the sum of the actual directional quotient dimensions. -/
theorem fibreTaylorRelationRows {σ : Type*} [Fintype σ] (J : Ideal (MvPolynomial σ ℂ))
    (w Z : ℝ) (hw : 0 < w) :
    ∃ (r : ℕ) (P : Fin r → Fin ⌈Z⌉₊ → MvPolynomial σ ℂ),
      (∀ a j, P a j ∈ J) ∧
      LinearIndependent ℂ (fun a (d : ↥(jetExponents (Option.elim' 1 (fun _ : σ => w)) Z)) =>
        (fibreTaylorTimePolynomial (P a)).coeff d.val) ∧
      r + fibreTaylorRank (fun n => Module.finrank ℂ (MvPolynomial σ ℂ ⧸ (J ⊔ idealOfVars σ ℂ^n))) w Z =
        (jetExponents (Option.elim' 1 (fun _ : σ => w)) Z).card := by
  classical
  let T := jetExponents (Option.elim' 1 (fun _ : σ => w)) Z
  let E := fibreTaylorIndexEquiv (σ := σ) w Z hw
  let V (j : Fin ⌈Z⌉₊) := J.jetImage 0 (fibreTaylorTimeSlice w Z j)
  let _ (j : Fin ⌈Z⌉₊) : Fintype {d : σ →₀ ℕ // d.degree ≤ fibreTaylorTimeSlice w Z j} := Fintype.ofFinite _
  let r := Module.finrank ℂ (∀ j, V j)
  let B := Module.finBasis ℂ (∀ j, V j)
  let embed : (∀ j, V j) →ₗ[ℂ] (T → ℂ) :=
    LinearMap.pi fun d => (LinearMap.proj (E d).2).comp ((V (E d).1).subtype.comp (LinearMap.proj (E d).1))
  have entry (x : ∀ j, V j) (d : T) : embed x d = (x (E d).1).val (E d).2 := rfl
  have inj : Function.Injective embed := by
    intro u v eqn
    funext j
    apply Subtype.ext
    funext a
    have coordinate := congrFun eqn (E.symm ⟨j,a⟩)
    rw [entry, entry, E.apply_symm_apply] at coordinate
    exact coordinate
  have lift (a : Fin r) (j : Fin ⌈Z⌉₊) :
      ∃ p ∈ J, jetCoeffs (fibreTaylorTimeSlice w Z j) p = (B a j).val := by
    have p := (Ideal.mem_jetImage_iff J 0 _ (B a j).val).mp (B a j).property
    rwa [origin_map_taylor] at p
  choose P hp coeff using lift
  refine ⟨r,P,hp,?_,?_⟩
  · have same (a : Fin r) (d : T) : (fibreTaylorTimePolynomial (P a)).coeff d.val = embed (B a) d := by
      rw [entry, fibreTaylorTimePolynomialCoeff, dite_eq_left ((fibreTaylorMonomialCutoff w Z hw d.val).mp d.property).1]
      have coordinate := congrFun (coeff a (E d).1) (E d).2
      rw [jetCoeffs_apply] at coordinate
      exact coordinate
    have rows : (fun a (d : T) => (fibreTaylorTimePolynomial (P a)).coeff d.val) =
        fun a => embed (B a) := funext fun a => funext (same a)
    rw [rows]
    exact B.linearIndependent.map' embed (LinearMap.ker_eq_bot.mpr inj)
  · let Q (j : ℕ) := Module.finrank ℂ (MvPolynomial σ ℂ ⧸ (J ⊔ idealOfVars σ ℂ ^ ⌈(Z-(j:ℝ))/w⌉₊))
    have each (j : Fin ⌈Z⌉₊) : Module.finrank ℂ (V j) + Q j.val =
        Fintype.card {d : σ →₀ ℕ // d.degree ≤ fibreTaylorTimeSlice w Z j} := by
      have h := Ideal.finrank_jetQuotient_add_finrank_jetImage J 0 (fibreTaylorTimeSlice w Z j)
      rw [origin_map_taylor, timeSlice_succ w Z hw j, Nat.card_eq_fintype_card] at h
      exact (Nat.add_comm ..).trans h
    change r+(∑ j ∈ range ⌈Z⌉₊, Q j) = T.card
    rw [show r = ∑ j, Module.finrank ℂ (V j) from Module.finrank_pi_fintype ℂ,
      ← Fin.sum_univ_eq_sum_range, ← sum_add_distrib, ← Fintype.card_coe, Fintype.card_congr E,
      Fintype.card_sigma]
    exact sum_congr rfl (fun j _ => each j)

end
end SquareFreeQuintic
