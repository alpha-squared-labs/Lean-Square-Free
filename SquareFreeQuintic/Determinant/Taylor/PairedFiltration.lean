/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.PairedRelationDeterminant
public import SquareFreeQuintic.Geometry.Cones.ConeIncidence

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
noncomputable section
open scoped Classical

/-- The degree-(2,1) boundary coordinate L₀ in two product coordinates
Uᵢ = aᵢ² bᵢ = N₀ − θᵢL₀. -/
def pairedBoundarySection {h : ℕ} (θ : Fin h → ℂ) (o j : Fin h) : BiPoly h :=
  C (θ o-θ j)⁻¹*(productCoordinate j-productCoordinate o)

/-- After clearing one cofactor denominator, N₀ becomes the product of the
squared direction coordinates. Multiplication by v gives the residual
polynomial for one boundary factor after the column scale is extracted. -/
def pairedBoundaryResidual {r : ℕ} {π : Type*} (center : Fin r → MvPolynomial π ℂ) :
    MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) :=
  let u : Fin (r+1) → MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) :=
    Fin.cons 1 (fun i => C (center i)+X (some i))
  X none * ∏ i, (u i)^2

/-- Exact polynomial identity behind the column factor, before specializing
the center, the parameter s = X^(-ξ), or the residual section. -/
theorem pairedFilteredTaylor {r : ℕ} {π : Type*} (θ : Fin (r+1) → ℂ) (j : Fin (r+1))
    (distinct : θ 0 ≠ θ j) (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ)) (k : ℕ) :
    let L := map (C : ℂ →+* MvPolynomial π ℂ) (pairedBoundarySection θ 0 j)
    pairedTaylorPolynomial θ center s (L^k*P) =
      (C s)^k*((pairedBoundaryResidual center)^k*pairedTaylorPolynomial θ center s P) := by
  intro L
  let u : Fin (r+1) → MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) :=
    Fin.cons 1 (fun i => C (center i)+X (some i))
  let z : MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) := C s*X none
  let y := fun i => (1-C (C (θ i))*z)*∏ h ∈ univ.erase i, (u h)^2
  let φ := eval₂Hom C (Sum.elim u y)
  let U := ∏ i, (u i)^2
  have coord (i) : φ (map (C : ℂ →+* MvPolynomial π ℂ) (productCoordinate i)) =
      (1-C (C (θ i))*z)*U := by
    simp only [productCoordinate,map_mul,map_pow,map_X,φ,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr]
    dsimp only [U,y]
    rw [← mul_prod_erase univ (fun h => (u h)^2) (mem_univ i)]
    ring
  have inv : C (C (θ 0-θ j)⁻¹)*(C (C (θ 0))-C (C (θ j))) =
      (1 : MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ)) := by
    rw [← map_sub,← map_sub,← map_mul,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr distinct),map_one,map_one]
  have boundary : φ L = C s*pairedBoundaryResidual center := by
    dsimp only [L,pairedBoundarySection]
    rw [map_mul,map_sub,map_mul,map_sub,coord,coord]
    simp only [map_C,φ,eval₂Hom_C]
    change _ = C s*(X none*U)
    calc
      _ = (C (C (θ 0-θ j)⁻¹)*(C (C (θ 0))-C (C (θ j))))*(z*U) := by ring
      _ = _ := by rw [inv,one_mul]; dsimp [z]; ring
  change φ (L^k*P) = (C s)^k*((pairedBoundaryResidual center)^k*φ P)
  rw [map_mul,map_pow,boundary,mul_pow,mul_assoc]


/-- Exact extraction of the filtration powers with arbitrary additional
entry factors. In particular these may be the bounded row multipliers
coming from the k independent full-coordinate monomials. -/
theorem pairedFilteredDiagonalDeterminant {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (j : Fin (r+1)) (distinct : θ (idx 0) ≠ θ (idx j)) (center : Fin r → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (k : Fin ℓ → ℕ)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : Option (Fin r) → ℝ) (a b : ℕ) :
    let L := map (C : ℂ →+* MvPolynomial π ℂ) (pairedBoundarySection (θ ∘ idx) 0 j)
    let F := fun t => L^(k t)*P t
    (∀ p ∈ S, ∀ t m, m ∈ (map (eval p) (F t)).support →
      (∑ i, m (.inl i)) = a ∧ (∑ i, m (.inr i)) = b) →
    ∃ H K : ℝ, 0 ≤ H ∧ 0 < K ∧ ∀ p ∈ S, ∃ G : Fin ℓ → MvPowerSeries (Option (Fin r)) ℂ,
      (∀ t, Summable (taylorMajorant (G t) R) ∧ (∑' m, taylorMajorant (G t) R m) ≤ H) ∧
      ∀ (X ξ : ℝ), 0 < X → eval p s = ((X^(-ξ) : ℝ) : ℂ) →
      ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀) (v : Fin ℓ → ℂ),
        (∀ i, eval p s*v i = (pts i).z) →
        ∀ d : Fin ℓ → Fin ℓ → ℂ,
        let z := fun i => pairedTaylorVariables (pts i) idx (fun h => eval p (center h)) (v i)
        ‖(Matrix.of fun i t => d i t*pairedTaylorValue (pts i) idx (map (eval p) (F t))).det‖ ≤
          K*X^(-ξ*(∑ t, k t : ℕ))*‖(Matrix.of fun i t => d i t*(∑' m, taylorTerm (G t) (z i) m)).det‖ := by
  intro L F degree
  let pol := fun t => pairedBoundaryResidual center^(k t)*pairedTaylorPolynomial (θ ∘ idx) center s (P t)
  choose H nn bound using fun t => polynomialTaylorFamily (pol t) S compact R
  let d := (1/2:ℝ)*(1/C₀^2)^(2*(r+1))
  have dp : 0 < d := by dsimp [d]; positivity
  let B₀ := (d^b)⁻¹
  have bp : 0 < B₀ := inv_pos.mpr (pow_pos dp _)
  refine ⟨∑ t, H t,B₀^ℓ,sum_nonneg (fun t _ => nn t),pow_pos bp _,?_⟩
  intro p hp
  let G (t : Fin ℓ) : MvPowerSeries (Option (Fin r)) ℂ := (map (eval p) (pol t) : MvPolynomial _ ℂ)
  refine ⟨G,fun t => ⟨(bound t p hp).1,(bound t p hp).2.1.trans
    (single_le_sum (fun t _ => nn t) (mem_univ t))⟩,?_⟩
  intro X ξ xpos scale pts v time mult z
  let den i := (1-θ 0*((pts i).z:ℂ))*∏ h, (directionRatios A (integralDirection (pts i).left) (idx h))^2
  have size (i) : d ≤ ‖den i‖ := pairedGridDenominator hC (pts i) idx
  let N := Matrix.of fun i t => mult i t*(∑' m, taylorTerm (G t) (z i) m)
  let col := fun t => (eval p s)^(k t)
  let scaled := Matrix.of fun i t => col t*N i t
  let orig := Matrix.of fun i t => mult i t*pairedTaylorValue (pts i) idx (map (eval p) (F t))
  have det := determinantOfScaledRows orig scaled (fun i => (den i^b)⁻¹) B₀ (fun i => by
    rw [norm_inv,norm_pow]; exact inv_anti₀ (pow_pos dp _) (pow_le_pow_left₀ dp.le (size i) _)) (by
    intro i t
    have entry := (pairedGridTaylorRow hC (pts i) idx axis center s (F t) p (v i) (time i) a b (degree p hp t)).2
    change eval (z i) (map (eval p) (pairedTaylorPolynomial (θ ∘ idx) center s (F t))) =
      den i^b*pairedTaylorValue (pts i) idx (map (eval p) (F t)) at entry
    have split : pairedTaylorPolynomial (θ ∘ idx) center s (F t) = C s^(k t)*pol t :=
      pairedFilteredTaylor (θ ∘ idx) j distinct center s (P t) (k t)
    rw [split] at entry
    simp only [map_mul,map_pow,map_C,eval_C] at entry
    have cleared : col t*(∑' m, taylorTerm (G t) (z i) m) =
        den i^b*pairedTaylorValue (pts i) idx (map (eval p) (F t)) := by
      rw [(bound t p hp).2.2 (z i)]
      exact entry
    change mult i t*_ = (den i^b)⁻¹*(col t*(mult i t*_))
    rw [mul_left_comm (col t),cleared,mul_left_comm (mult i t),
      inv_mul_cancel_left₀ (pow_ne_zero _ (norm_pos_iff.mp (dp.trans_le (size i))))])
  have prod : (∏ t, ‖col t‖) = X^(-ξ*(∑ t, k t : ℕ)) := by
    simp only [col,scale,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos xpos _)]
    simp only [Nat.cast_sum,mul_sum,Real.rpow_sum_of_pos xpos,Real.rpow_mul_natCast xpos.le]
  change ‖orig.det‖ ≤ B₀^ℓ*X^(-ξ*(∑ t, k t : ℕ))*‖N.det‖
  simpa only [scaled,Matrix.det_mul_row,norm_mul,norm_prod,prod,mul_assoc] using det


/-- On the evaluation matrix of L₀^(kⱼ)Pⱼ, stripping the boundary
factors costs one bounded common multiplier per row and gains exactly
X^(-ξ ∑ kⱼ). The remaining analytic columns have uniform coefficient
mass on a compact parameter family, including at s = 0. -/
theorem pairedFilteredDeterminant {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (j : Fin (r+1)) (distinct : θ (idx 0) ≠ θ (idx j)) (center : Fin r → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (k : Fin ℓ → ℕ)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : Option (Fin r) → ℝ) (a b : ℕ) :
    let L := map (C : ℂ →+* MvPolynomial π ℂ) (pairedBoundarySection (θ ∘ idx) 0 j)
    let F := fun t => L^(k t)*P t
    (∀ p ∈ S, ∀ t m, m ∈ (map (eval p) (F t)).support →
      (∑ i, m (.inl i)) = a ∧ (∑ i, m (.inr i)) = b) →
    ∃ H K : ℝ, 0 ≤ H ∧ 0 < K ∧ ∀ p ∈ S, ∃ G : Fin ℓ → MvPowerSeries (Option (Fin r)) ℂ,
      (∀ t, Summable (taylorMajorant (G t) R) ∧ (∑' m, taylorMajorant (G t) R m) ≤ H) ∧
      ∀ (X ξ : ℝ), 0 < X → eval p s = ((X^(-ξ) : ℝ) : ℂ) →
      ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀) (v : Fin ℓ → ℂ),
        (∀ i, eval p s*v i = (pts i).z) →
        let z := fun i => pairedTaylorVariables (pts i) idx (fun h => eval p (center h)) (v i)
        ‖(Matrix.of fun i t => pairedTaylorValue (pts i) idx (map (eval p) (F t))).det‖ ≤
          K*X^(-ξ*(∑ t, k t : ℕ))*‖(Matrix.of fun i t => ∑' m, taylorTerm (G t) (z i) m).det‖ := by
  intro L F degree
  obtain ⟨H,K,hn,kp,model⟩ := pairedFilteredDiagonalDeterminant (A := A) (B := B) hC idx axis j distinct center
    s k P S compact R a b degree
  refine ⟨H,K,hn,kp,?_⟩
  intro p hp
  obtain ⟨G,mass,det⟩ := model p hp
  refine ⟨G,mass,?_⟩
  intro X ξ xp scale pts v time
  simpa only [one_mul] using det X ξ xp scale pts v time (fun _ _ => 1)


/-- The two archimedean savings on the same original matrix: each filtration
column contributes its boundary order, and multiplying by full-coordinate
monomials uses the projected rank coefficient times the number
of groups. The constant is uniform in all samples and scales. -/
theorem pairedFilteredRelationBound {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (hr : 0 < r) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (j : Fin (r+1)) (distinct : θ (idx 0) ≠ θ (idx j)) (order : Fin ℓ → ℕ)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (Q : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R w : Option (Fin r) → ℝ) (pos : ∀ i, 0 < R i)
    (hw : ∀ i, 0 < w i) (l b l' b' : ℕ)
    (relDegree : ∀ p ∈ S, ∀ m ∈ (map (eval p) Q).support, (∑ i, m (.inl i)) = l' ∧ (∑ i, m (.inr i)) = b')
    (D : ℝ) (hD : 0 < D) (blocks : ℕ) (hb : 0 < blocks) :
    let L := map (C : ℂ →+* MvPolynomial π ℂ) (pairedBoundarySection (θ ∘ idx) 0 j)
    let col := fun t => L^(order t)*P t
    (∀ p ∈ S, ∀ t m, m ∈ (map (eval p) (col t)).support →
      (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = b) →
    let F := pairedTaylorPolynomial (θ ∘ idx) center s Q
    (∀ v ∈ pairedRelationLimits F S, ∃ m, Finsupp.weight w m ≤ D ∧ v m ≠ 0) →
    let q := 1/(r:ℝ)
    let c := (blocks:ℝ)*(D/((r.factorial:ℝ)*∏ i, w i))
    let W := ∑ i, w i
    ∃ C : ℝ, 0 < C ∧ ∀ X ξ : ℝ, 1 ≤ X → ∀ p ∈ S, eval p s = ((X^(-ξ):ℝ):ℂ) → map (eval p) F ≠ 0 →
      ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀) (v : Fin ℓ → ℂ),
        (∀ i, eval p s*v i = (pts i).z) →
        (∀ i j, ‖pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i) j‖ ≤ R j*X^(-w j)) →
        (∀ i, pairedTaylorValue (pts i) idx (map (eval p) Q) = 0) →
        ∀ (u bidx : Fin blocks → Fin (blocks-1) → Fin 5) (label : Fin ℓ → Fin blocks),
        ‖(Matrix.of fun i j => gridCoordinateMonomial (pts i) (u (label j)) (bidx (label j))*
          pairedTaylorValue (pts i) idx (map (eval p) (col j))).det‖ ≤
          C*X^(-ξ*(∑ t, order t : ℕ)-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro L col deg F survives q c W
  obtain ⟨H,K,hn,kp,extract⟩ := pairedFilteredDiagonalDeterminant (A := A) (B := B) hC idx axis j distinct
    center s order P S compact R l b deg
  obtain ⟨E,ep,estimate⟩ := pairedRelationTaylorBlocks (A := A) (B := B) (θ := θ) (ℓ := ℓ) hC hr idx axis
    center s Q S R w pos hw l' b' relDegree D hD H hn blocks hb survives
  refine ⟨K*E,mul_pos kp ep,?_⟩
  intro X ξ hx p hp scale nz pts v time box zeros u bidx label
  have xp := zero_lt_one.trans_le hx
  obtain ⟨G,mass,det⟩ := extract p hp
  let mult i t := gridCoordinateMonomial (pts i) (u (label t)) (bidx (label t))
  have separated := det X ξ xp scale pts v time mult
  have bounded := estimate X hx p hp nz pts v time box zeros G mass u bidx label
  have together := separated.trans (mul_le_mul_of_nonneg_left bounded (mul_nonneg kp.le (Real.rpow_pos_of_pos xp _).le))
  rw [sub_eq_add_neg,Real.rpow_add xp]
  convert together using 1
  ring

end
end SquareFreeQuintic
