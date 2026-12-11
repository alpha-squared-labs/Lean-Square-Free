/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetFamily
public import SquareFreeQuintic.Determinant.Taylor.PairedRankApproximation
public import SquareFreeQuintic.Determinant.Taylor.Jets.JetCutoffs
public import SquareFreeQuintic.Determinant.Grid.ConjugateDeterminant

@[expose] public section
namespace SquareFreeQuintic
open Finset Finsupp Matrix
noncomputable section
open scoped Classical

/-- Uniform archimedean bound after multiplying each column in one of k
groups by its own bounded diagonal row matrix. The cutoff rank coefficient
is k·c and the dimension is the total number of columns. -/
theorem compactTaylorBlockDeterminant {σ : Type*} [Fintype σ] (S : Set ((σ →₀ ℕ) → ℂ))
    (w : σ → ℝ) (hw : ∀ i, 0 < w i) (hr : 0 < Fintype.card σ-1)
    (R : σ → ℝ) (pos : ∀ i, 0 < R i) (H₀ H₁ : ℝ) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (bounded : ∀ v ∈ S, Summable (taylorMajorant (jetSeries v) R) ∧
      (∑' m, taylorMajorant (jetSeries v) R m) ≤ H₀)
    (D : ℝ) (hD : 0 < D) (survives : ∀ v ∈ closure S, ∃ m, weight w m ≤ D ∧ v m ≠ 0) (ℓ blocks : ℕ) (hb : 0 < blocks) (H : ℝ) (hn : 0 ≤ H) :
    let r := Fintype.card σ-1
    let q := 1/(r:ℝ)
    let c := (blocks:ℝ)*(D/((r.factorial:ℝ)*∏ i, w i))
    let W := ∑ i, w i
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ v ∈ closure S, ∀ G : Fin ℓ → MvPowerSeries σ ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H₁) →
      ∀ z : Fin ℓ → σ → ℂ, (∀ j i, ‖z j i‖ ≤ R i*X^(-w i)) →
      (∀ j, (∑' m, taylorTerm (jetSeries v) (z j) m) = 0) →
      ∀ (label : Fin ℓ → Fin blocks) (d : Fin ℓ → Fin blocks → ℂ), (∀ i j, ‖d i j‖ ≤ H) →
      ‖(Matrix.of fun i j => d i (label j)*(∑' m, taylorTerm (G j) (z i) m)).det‖ ≤
        C*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro r q c W
  let rank (a : σ →₀ ℕ) Z := blocks*((jetExponents w Z).card-(jetExponents w (Z-weight w a)).card)
  let save := (c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2)
  have cn : 0 < c := mul_pos (Nat.cast_pos.mpr hb) (div_pos hD (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (prod_pos fun i _ => hw i)))
  have wn : 0 ≤ W := sum_nonneg fun i _ => (hw i).le
  have select (a : σ →₀ ℕ) : ∃ Z : Fin ℓ → ℝ, weight w a ≤ D →
      (∀ k : Fin ℓ, rank a (Z k) ≤ k.val) ∧ save ≤ ∑ k, Z k := by
    by_cases ha : weight w a ≤ D
    · obtain ⟨zero,upper⟩ := (weightedCutoffRanks w hw D).2 a ha
      obtain ⟨Z,zspec,lower⟩ := finiteJetCutoffs r hr c W cn wn (rank a)
        (by simp only [rank,zero,mul_zero]) (by
          intro z hz
          simpa only [rank,c,W,r,Nat.cast_mul,mul_assoc] using mul_le_mul_of_nonneg_left (upper z hz) (Nat.cast_nonneg blocks : (0:ℝ) ≤ blocks)) ℓ
      exact ⟨Z,fun _ => ⟨fun k => (zspec k).2.1,lower⟩⟩
    · exact ⟨fun _ => 0,fun h => (ha h).elim⟩
  choose Z spec using select
  obtain ⟨compact,limits⟩ := compactTaylorClosure S R pos H₀ bounded
  obtain ⟨T,c₀,hc₀,low,normalized⟩ := jetNormalizationOfLimits (closure S) compact w hw D survives
  obtain ⟨a,t,pick,K,kpos,optimal,cover⟩ := compactTaylorMinors S R pos H₀ bounded w hw D c₀ hc₀ T low (fun v hv => normalized v (subset_closure hv))
    (fun _ => ℓ) Z
  let rad (m : σ →₀ ℕ) := ∏ i, R i^(m i)
  have rp m : 0 < rad m := prod_pos fun i _ => pow_pos (pos i) _
  let jetNorm (u : closure S) k := ∑ m ∈ jetExponents w (Z (a u) k), H₁/rad m
  let short (u : closure S) k := jetExponents w (Z (a u) k-weight w (a u))
  let cost (u : closure S) k := H₁ + ((short u k).card:ℝ)*((∑ b ∈ short u k, rad b)*H₀*((short u k).card*(K*jetNorm u k)))
  have coeffPos (u k) : 0 ≤ jetNorm u k := sum_nonneg fun m _ => div_nonneg hH₁ (rp m).le
  have costPos (u k) : 0 ≤ cost u k := by
    dsimp only [cost]
    have sumPos : 0 ≤ ∑ b ∈ short u k, rad b := sum_nonneg fun b _ => (rp b).le
    positivity [coeffPos u k]
  let M (u : closure S) := ∏ k, (ℓ : ℝ)*(H*cost u k)
  have mn (u) : 0 ≤ M u := prod_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hn (costPos u k))
  let C := 1+∑ u ∈ t, M u
  refine ⟨C,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun u _ => mn u),?_⟩
  intro X hX v hv G columns z box zero label d boundedRows
  obtain ⟨u,hu,good⟩ := cover v hv
  obtain ⟨rk,gain⟩ := spec (a u) (optimal u).2.1
  obtain ⟨summable,mass⟩ := limits v hv
  have approx (k : Fin ℓ) : ∃ B : Matrix (Fin ℓ) (Fin ℓ) ℂ, B.rank ≤ k.val ∧ ∀ i j,
      ‖d i (label j)*(∑' m, taylorTerm (G j) (z i) m)-B i j‖ ≤ (H*cost u k)*X^(-Z (a u) k) := by
    have coeff (j m) (hm : m ∈ jetExponents w (Z (a u) k)) : ‖(G j).coeff m‖ ≤ jetNorm u k := by
      have single := ((columns j).1.le_tsum m (fun i _ => mul_nonneg (norm_nonneg _) (rp i).le)).trans (columns j).2
      exact ((le_div_iff₀ (rp m)).mpr single).trans
        (single_le_sum (fun b _ => div_nonneg hH₁ (rp b).le) hm)
    obtain ⟨B,rankB,err⟩ := weightedApproximationAtZeros w hw (weight w (a u)) (Z (a u) k) (jetSeries v) G R
      (fun i => (pos i).le) K (jetNorm u k) H₀ H₁ kpos.le hH₀ summable mass columns coeff (pick u k)
      (good k).2.1 (good k).2.2 X hX z box zero
    obtain ⟨N,rankN,error⟩ := pairedRankApproximation (Matrix.of fun i j => ∑' m, taylorTerm (G j) (z i) m)
      B d H _ hn boundedRows err
    let cols (j : Fin ℓ) := (j,label j)
    refine ⟨N.submatrix id cols,((Matrix.rank_submatrix_le _ _ _).trans rankN).trans
      ((Nat.mul_le_mul_left blocks rankB).trans (rk k)),fun i j => ?_⟩
    rw [mul_assoc H]
    exact error i (cols j)
  apply (determinantOfEntryErrors _ _ approx).trans
  have eqn : (∏ k, (ℓ : ℝ)*((H*cost u k)*X^(-Z (a u) k))) = M u*X^(-(∑ k, Z (a u) k)) := by
    simp only [M,← mul_assoc,prod_mul_distrib,← Real.rpow_sum_of_pos (zero_lt_one.trans_le hX),sum_neg_distrib]
  rw [eqn]
  have bound := single_le_sum (fun v _ => mn v) hu
  exact mul_le_mul (by dsimp [C]; linarith) (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg gain))
    (Real.rpow_nonneg (zero_le_one.trans hX) _) (by dsimp [C]; linarith [mn u])

/-- The archimedean determinant bound on a family of analytic relations.
The same constant works for all relations in the coefficientwise closure,
all sections of bounded coefficient mass, all scales, and all samples of
zeros in the shrinking box. The cutoff and the minor are chosen before X. -/
theorem compactTaylorDeterminant {σ : Type*} [Fintype σ] (S : Set ((σ →₀ ℕ) → ℂ))
    (w : σ → ℝ) (hw : ∀ i, 0 < w i) (hr : 0 < Fintype.card σ-1)
    (R : σ → ℝ) (pos : ∀ i, 0 < R i) (H₀ H₁ : ℝ) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (bounded : ∀ v ∈ S, Summable (taylorMajorant (jetSeries v) R) ∧
      (∑' m, taylorMajorant (jetSeries v) R m) ≤ H₀)
    (D : ℝ) (hD : 0 < D) (survives : ∀ v ∈ closure S, ∃ m, weight w m ≤ D ∧ v m ≠ 0) (ℓ : ℕ) :
    let r := Fintype.card σ-1
    let q := 1/(r:ℝ)
    let c := D/((r.factorial:ℝ)*∏ i, w i)
    let W := ∑ i, w i
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ v ∈ closure S, ∀ G : Fin ℓ → MvPowerSeries σ ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H₁) →
      ∀ z : Fin ℓ → σ → ℂ, (∀ j i, ‖z j i‖ ≤ R i*X^(-w i)) →
      (∀ j, (∑' m, taylorTerm (jetSeries v) (z j) m) = 0) →
      ‖(Matrix.of fun i j => ∑' m, taylorTerm (G j) (z i) m).det‖ ≤
        C*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro r q c W
  obtain ⟨C,posC,all⟩ := compactTaylorBlockDeterminant S w hw hr R pos H₀ H₁ hH₀ hH₁ bounded D hD survives
    ℓ 1 one_pos 1 zero_le_one
  refine ⟨C,posC,?_⟩
  intro X hx v hv G sections z box zeros
  simpa [r,q,c,W] using all X hx v hv G sections z box zeros (fun _ => 0) (fun _ _ => 1) (by simp)

/-- The free-chart determinant estimate uses column coefficient
masses and holds for every sample in the weighted box,
without a vanishing relation or a rank assumption. -/
theorem freeTaylorDeterminant {σ : Type*} [Fintype σ] [Nonempty σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i) (H : ℝ) (hH : 0 ≤ H) (ℓ : ℕ) :
    let n := Fintype.card σ
    let q := 1/(n:ℝ)
    let c := 1/((n.factorial:ℝ)*∏ i, w i)
    let W := ∑ i, w i
    ∀ X : ℝ, 1 ≤ X → ∀ G : Fin ℓ → MvPowerSeries σ ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H) →
      ∀ z : Fin ℓ → σ → ℂ, (∀ j i, ‖z j i‖ ≤ R i*X^(-w i)) →
      ‖(Matrix.of fun i j => ∑' m, taylorTerm (G j) (z i) m).det‖ ≤
        ((ℓ:ℝ)*H)^ℓ*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro n q c W X hX G columns z box
  have cn : 0 < c := one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (prod_pos fun i _ => hw i))
  have wn : 0 ≤ W := sum_nonneg fun i _ => (hw i).le
  obtain ⟨zero,upper⟩ := (weightedCutoffRanks w hw 0).1
  obtain ⟨Z,choice,gain⟩ := finiteJetCutoffs n Fintype.card_pos c W cn wn (fun Z => (jetExponents w Z).card) zero upper ℓ
  apply (determinantOfEntryErrors _ (fun k => H*X^(-Z k)) (fun k => ?_)).trans
  · simp only [← mul_assoc,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.rpow_sum_of_pos
      (zero_lt_one.trans_le hX),sum_neg_distrib]
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg gain))
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) _)
  · obtain ⟨rank,err⟩ := weightedFreeApproximation w hw (Z k) G R pos H columns X hX z box
    exact ⟨_,rank.trans (choice k).2.1,err⟩

end
end SquareFreeQuintic
