/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorMovingMatrix
public import SquareFreeQuintic.Determinant.Taylor.Jets.JetApproximation
public import SquareFreeQuintic.Determinant.Grid.ConjugateDeterminant

/-! The analytic determinant bound for the moving projected-base charts. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped Topology Classical
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Option (Fin 4)

/-- The determinant estimate for any fixed number of analytic columns of
bounded mass, on a moving projected base in the chosen affine chart. -/
abbrev FibreTaylorAnalyticBound (I : ℕ → Ideal A₅) (o : ℕ → Fin 5 → ℂ) (i : Fin 5)
    (w : ℝ) (saving : ℕ → ℝ) : Prop :=
  ∀ (ℓ : ℕ) (R : V → ℝ), (∀ v, 0 < R v) → ∀ H : ℝ, 0 ≤ H →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ X : ℝ, 1 ≤ X → ∀ G : Fin ℓ → MvPowerSeries V ℂ,
      (∀ b, Summable (taylorMajorant (G b) R) ∧ (∑' m, taylorMajorant (G b) R m) ≤ H) →
      ∀ (t : Fin ℓ → ℂ) (x : Fin ℓ → Fin 5 → ℂ), (∀ a, x a i ≠ 0) →
      (∀ a P, P ∈ I n → eval (x a) P = 0) →
      let z := fun a => fibreTaylorVariables (o n) (x a) i (t a)
      (∀ a v, ‖z a v‖ ≤ R v*X^(-Option.elim' 1 (fun _ : Fin 4 => w) v)) →
      ‖(Matrix.of fun a b => ∑' m, taylorTerm (G b) (z a) m).det‖ ≤ C*X^(-saving ℓ)

private theorem movingPolynomialTaylorMass {σ α : Type*} [Fintype σ] [Fintype α]
    (G : ℕ → α → MvPolynomial σ ℂ) (F : α → MvPolynomial σ ℂ) (D : ℕ)
    (degree : ∀ n a, (G n a).totalDegree ≤ D)
    (limits : ∀ a m, Tendsto (fun n => (G n a).coeff m) atTop (𝓝 ((F a).coeff m)))
    (R : σ → ℝ) (pos : ∀ v, 0 ≤ R v) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ n : ℕ in atTop, ∀ a,
      let P : MvPowerSeries σ ℂ := G n a
      Summable (taylorMajorant P R) ∧ (∑' m, taylorMajorant P R m) ≤ H ∧
      ∀ z : σ → ℂ, (∑' m, taylorTerm P z m) = eval z (G n a) := by
  classical
  let tag := {m : σ →₀ ℕ // m.degree ≤ D}
  let _ : Fintype tag := Fintype.ofFinite _
  let S : Finset (σ →₀ ℕ) := (univ : Finset tag).map (Function.Embedding.subtype _)
  have support (n a) : (G n a).support ⊆ S := fun m hm =>
    mem_map.mpr ⟨⟨m,(le_totalDegree hm).trans (degree n a)⟩,mem_univ _,rfl⟩
  let mass (P : MvPolynomial σ ℂ) := ∑ m ∈ S, ‖P.coeff m‖ * ∏ v, R v ^ (m v)
  have nn (P) : 0 ≤ mass P := sum_nonneg fun m _ =>
    mul_nonneg (norm_nonneg _) (prod_nonneg fun v _ => pow_nonneg (pos v) _)
  let H := 1 + ∑ a, mass (F a)
  have posH : 0 < H := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun a _ => nn (F a))
  have converges (a) : Tendsto (fun n => mass (G n a)) atTop (𝓝 (mass (F a))) :=
    tendsto_finsetSum S fun m _ => (limits a m).norm.mul tendsto_const_nhds
  have each (a) : ∀ᶠ n : ℕ in atTop, mass (G n a) < H := by
    have le := single_le_sum (f := fun b => mass (F b)) (fun b _ => nn (F b)) (mem_univ a)
    exact (converges a).eventually_lt_const (by dsimp [H]; linarith)
  refine ⟨H,posH,(eventually_all.mpr each).mono (fun n small a => ?_)⟩
  let P : MvPowerSeries σ ℂ := G n a
  have outside (m) (hm : m ∉ (G n a).support) : P.coeff m = 0 :=
    (coeff_coe ..).trans (notMem_support_iff.mp hm)
  have majorZero (m) (hm : m ∉ S) : taylorMajorant P R m = 0 := by
    simp [taylorMajorant,outside m (fun h => hm (support n a h))]
  have finite : (Function.support (taylorMajorant P R)).Finite :=
    S.finite_toSet.subset fun m hm => by_contra fun h => hm (majorZero m h)
  refine ⟨summable_of_hasFiniteSupport finite,?_,fun z => ?_⟩
  · rw [tsum_eq_sum majorZero]
    exact (small a).le
  · have termZero (m) (hm : m ∉ (G n a).support) : taylorTerm P z m = 0 := by
      rw [taylorTerm,outside m hm,zero_mul]
    rw [tsum_eq_sum termZero, eval_eq']
    rfl

/-- At a fixed cutoff, the projected-base evaluation has a rank-bounded
approximant on the entire moving chart. Its constant and tail are chosen
before the scale, the Taylor columns, or the sample points. -/
theorem fibreTaylorMovingApproximation (I : ℕ → Ideal A₅) (o : ℕ → Fin 5 → ℂ) (c : Fin 5 → ℂ) (i : Fin 5)
    (lim : ∀ j, Tendsto (fun n => o n j) atTop (𝓝 (c j))) (live : c i ≠ 0)
    (hom : ∀ n P, P ∈ I n → ∀ d, homogeneousComponent d P ∈ I n) (w Z : ℝ) (hw : 0 < w)
    (R : V → ℝ) (pos : ∀ v, 0 < R v) (H : ℝ) (hH : 0 ≤ H) (ℓ : ℕ) :
    let q := Option.elim' 1 (fun _ : Fin 4 => w)
    let J := fibreCentreSchemeJetRank (fibreCentreCoefficientIdeal I) c i
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ X : ℝ, 1 ≤ X → ∀ G : Fin ℓ → MvPowerSeries V ℂ,
      (∀ b, Summable (taylorMajorant (G b) R) ∧ (∑' m, taylorMajorant (G b) R m) ≤ H) →
      ∀ (t : Fin ℓ → ℂ) (x : Fin ℓ → Fin 5 → ℂ), (∀ a, x a i ≠ 0) →
      (∀ a P, P ∈ I n → eval (x a) P = 0) →
      let z := fun a => fibreTaylorVariables (o n) (x a) i (t a)
      (∀ a v, ‖z a v‖ ≤ R v*X^(-q v)) →
      ∃ B : Matrix (Fin ℓ) (Fin ℓ) ℂ, B.rank ≤ fibreTaylorRank J w Z ∧
        ∀ a b, ‖(∑' m, taylorTerm (G b) (z a) m)-B a b‖ ≤ K*X^(-Z) := by
  classical
  intro q J
  let T := jetExponents q Z
  have qp (v : V) : 0 < q v := by cases v <;> simp [q, hw]
  obtain ⟨r,F,P,D,pick,C,rankEq,degree,limits,roots,hC,minor⟩ :=
    fibreTaylorMovingMinor I o c i lim live hom w Z hw
  obtain ⟨H₀,hH₀,mass⟩ := movingPolynomialTaylorMass P F D degree limits R (fun v => (pos v).le)
  let rad (m : V →₀ ℕ) := ∏ v, R v ^ (m v)
  have rp (m) : 0 < rad m := prod_pos fun v _ => pow_pos (pos v) _
  let L := ∑ m ∈ T, H/rad m
  have hL : 0 ≤ L := sum_nonneg fun m _ => div_nonneg hH (rp m).le
  let K := H + r*(H₀*(r*(C*L)))
  have rankBound : T.card-r = fibreTaylorRank J w Z := by
    change r+fibreTaylorRank J w Z = T.card at rankEq
    omega
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [minor,mass] with n hminor hmass
  intro X hX G columns t x unit points z box
  let E : Matrix (Fin ℓ) T ℂ := fun a m => ∏ v, z a v ^ (m.val v)
  let W : Matrix T (Fin ℓ) ℂ := fun m b => (G b).coeff m.val
  let M : Matrix (Fin ℓ) (Fin ℓ) ℂ := fun a b => ∑' m, taylorTerm (G b) (z a) m
  let A : Matrix (Fin r) T ℂ := Matrix.of fun a m => (P n a).coeff m.val
  have jets (m : T) (b) : ‖W m b‖ ≤ L := by
    have single := ((columns b).1.le_tsum m.val
      (fun d _ => mul_nonneg (norm_nonneg _) (rp d).le)).trans (columns b).2
    exact ((le_div_iff₀ (rp m.val)).mpr single).trans
      (single_le_sum (fun d _ => div_nonneg hH (rp d).le) m.property)
  have trunc (a b) : ‖M a b-(E*W) a b‖ ≤ H*X^(-Z) :=
    (weightedFreeApproximation q qp Z G R (fun v => (pos v).le) H columns X hX z box).2 a b
  have residual (a b) : ‖(E*A.transpose) a b‖ ≤ H₀*X^(-Z) := by
    have eqn : (E*A.transpose) a b = ∑ m ∈ T, taylorTerm (P n b) (z a) m := by
      rw [Matrix.mul_apply,← sum_attach T]
      apply sum_congr rfl
      intro m _
      exact mul_comm ..
    obtain ⟨summable,bounded,value⟩ := hmass b
    have remainder := (weightedTaylorRemainder q qp (P n b) R (fun v => (pos v).le)
      H₀ summable bounded X Z hX (z a) (box a)).2
    rw [value,roots n b (t a) (x a) (unit a) (points a), zero_sub, norm_neg, ←eqn] at remainder
    exact remainder
  obtain ⟨B,rk,err⟩ := jetApproximationOfMinor A pick (A.submatrix id pick)⁻¹ E W M C L
    (H*X^(-Z)) (H₀*X^(-Z)) hC.le (mul_nonneg hH₀.le (Real.rpow_nonneg (zero_le_one.trans hX) _))
    hminor.1 hminor.2 jets trunc residual
  refine ⟨B,rk.trans_eq (by simpa only [Fintype.card_coe,Fintype.card_fin] using rankBound),fun a b => ?_⟩
  exact (err a b).trans_eq (by rw [Fintype.card_fin]; dsimp [K]; ring)

/-- The product of the entry-error estimates uses a separate rank cutoff
for every singular value of the evaluation matrix. -/
theorem fibreTaylorMovingDeterminant (I : ℕ → Ideal A₅) (o : ℕ → Fin 5 → ℂ) (c : Fin 5 → ℂ) (i : Fin 5)
    (lim : ∀ j, Tendsto (fun n => o n j) atTop (𝓝 (c j))) (live : c i ≠ 0)
    (hom : ∀ n P, P ∈ I n → ∀ d, homogeneousComponent d P ∈ I n) (w : ℝ) (hw : 0 < w)
    (R : V → ℝ) (pos : ∀ v, 0 < R v) (H : ℝ) (hH : 0 ≤ H) (ℓ : ℕ) (Z : Fin ℓ → ℝ)
    (rank : ∀ k, fibreTaylorRank (fibreCentreSchemeJetRank (fibreCentreCoefficientIdeal I) c i) w (Z k) ≤ k.val) :
    let q := Option.elim' 1 (fun _ : Fin 4 => w)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ X : ℝ, 1 ≤ X → ∀ G : Fin ℓ → MvPowerSeries V ℂ,
      (∀ b, Summable (taylorMajorant (G b) R) ∧ (∑' m, taylorMajorant (G b) R m) ≤ H) →
      ∀ (t : Fin ℓ → ℂ) (x : Fin ℓ → Fin 5 → ℂ), (∀ a, x a i ≠ 0) →
      (∀ a P, P ∈ I n → eval (x a) P = 0) →
      let z := fun a => fibreTaylorVariables (o n) (x a) i (t a)
      (∀ a v, ‖z a v‖ ≤ R v*X^(-q v)) →
      ‖(Matrix.of fun a b => ∑' m, taylorTerm (G b) (z a) m).det‖ ≤ C*X^(-(∑ k, Z k)) := by
  classical
  intro q
  choose K hK tail using fun k : Fin ℓ => fibreTaylorMovingApproximation I o c i lim live hom w (Z k) hw R pos H hH ℓ
  let C := 1 + ∏ k, (ℓ : ℝ)*K k
  have nn : 0 ≤ ∏ k, (ℓ : ℝ)*K k := prod_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hK k)
  refine ⟨C,by dsimp [C]; positivity,(eventually_all.mpr tail).mono (fun n approx => ?_)⟩
  intro X hX G columns t x unit points z box
  apply (determinantOfEntryErrors _ (fun k => K k*X^(-Z k)) (fun k => ?_)).trans
  · have factor : (∏ k, (ℓ : ℝ)*(K k*X^(-Z k))) = (∏ k, (ℓ : ℝ)*K k)*X^(-(∑ k, Z k)) := by
      simp only [← mul_assoc,prod_mul_distrib,← Real.rpow_sum_of_pos (zero_lt_one.trans_le hX),sum_neg_distrib]
    rw [factor]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (zero_le_one.trans hX) _)
  · obtain ⟨B,rk,err⟩ := approx k X hX G columns t x unit points box
    exact ⟨B,rk.trans (rank k),err⟩

/-- For a moving surface base, the determinant has the archimedean
saving with the multiplicity of the full limiting scheme. -/
theorem fibreCentreLimitTaylorDeterminant (I : ℕ → Ideal A₅) (o : ℕ → Fin 5 → ℂ) (c : Fin 5 → ℂ) (i : Fin 5)
    (lim : ∀ j, Tendsto (fun n => o n j) atTop (𝓝 (c j))) (unit : ∀ j, c j ≠ 0)
    (hom : ∀ n P, P ∈ I n → ∀ d, homogeneousComponent d P ∈ I n)
    {Q : MvPolynomial FibreCentrePluckerIndex ℂ} {e : ℕ} {m : Fin 5 → Fin 2 → ℕ}
    (dim : affineDimension (fibreCentreCoefficientIdeal I) = 3)
    (bound : fibreCentreSchemeCentreBound (fibreCentreCoefficientIdeal I) Q e m) (w : ℝ) (hw : 0 < w) :
    ∃ mo : ℕ, mo ≤ e ∧ (e < ∑ j, ∑ a, m a j → mo ≤ e-1) ∧ ∀ ε : ℝ, 0 < ε →
      let d := ((mo:ℝ)+ε)/(6*w^2)
      let q := Option.elim' 1 (fun _ : Fin 4 => w)
      ∃ W : ℝ, 0 ≤ W ∧ ∀ (ℓ : ℕ) (R : V → ℝ), (∀ v, 0 < R v) → ∀ H : ℝ, 0 ≤ H →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ∀ X : ℝ, 1 ≤ X → ∀ G : Fin ℓ → MvPowerSeries V ℂ,
          (∀ b, Summable (taylorMajorant (G b) R) ∧ (∑' a, taylorMajorant (G b) R a) ≤ H) →
          ∀ (t : Fin ℓ → ℂ) (x : Fin ℓ → Fin 5 → ℂ), (∀ a, x a i ≠ 0) →
          (∀ a P, P ∈ I n → eval (x a) P = 0) →
          let z := fun a => fibreTaylorVariables (o n) (x a) i (t a)
          (∀ a v, ‖z a v‖ ≤ R v*X^(-q v)) →
          ‖(Matrix.of fun a b => ∑' m, taylorTerm (G b) (z a) m).det‖ ≤
            C*X^(-((d⁻¹)^(1/3:ℝ)*(ℓ:ℝ)^((1/3:ℝ)+1)/((1/3:ℝ)+1)-(ℓ:ℝ)*(W+2))) := by
  obtain ⟨mo,size,strict,cutoffs⟩ := fibreCentreLimitTaylorCutoffs
    (fibreCentreCoefficientIdealHomogeneous I hom) dim bound c unit i w hw
  refine ⟨mo,size,strict,fun ε hp => ?_⟩
  intro d q
  obtain ⟨W,hW,levels⟩ := cutoffs ε hp
  refine ⟨W,hW,fun ℓ R pos H hH => ?_⟩
  obtain ⟨Z,rank,save⟩ := levels ℓ
  obtain ⟨C,hC,det⟩ := fibreTaylorMovingDeterminant I o c i lim (unit i) hom w hw R pos H hH ℓ Z
    (fun k => (rank k).2)
  refine ⟨C,hC,det.mono (fun n estimate X hX G columns t x hunit points box => ?_)⟩
  exact (estimate X hX G columns t x hunit points box).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg save)) hC.le)

end
end SquareFreeQuintic
