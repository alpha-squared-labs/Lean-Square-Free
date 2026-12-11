/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.NormalizedTaylor
public import SquareFreeQuintic.Determinant.Taylor.PairedTaylorDeterminant

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
noncomputable section
open scoped Classical

/-- Coefficientwise limits of the normalized nonzero cleared equations.
The coefficient parameters can include the varying projected relation,
box center and time scaling. -/
def pairedRelationLimits {σ π : Type*} (Q : MvPolynomial σ (MvPolynomial π ℂ)) (S : Set (π → ℂ)) :
    Set ((σ →₀ ℕ) → ℂ) :=
  closure (normalizedTaylorCoefficients '' ((fun p => map (eval p) Q) '' {p ∈ S | map (eval p) Q ≠ 0}))

/-- Normalization rules out an identically zero limiting relation on
the actual finite outer support. In particular a coarse maximum
weight may always be taken; the sharper contact estimates improve it. -/
theorem pairedRelationCoarseOrder {σ π : Type*} [Fintype σ] (Q : MvPolynomial σ (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (w : σ → ℝ) (D : ℝ) (bound : ∀ m ∈ Q.support, Finsupp.weight w m ≤ D) :
    ∀ v ∈ pairedRelationLimits Q S, ∃ m, Finsupp.weight w m ≤ D ∧ v m ≠ 0 := by
  let polys := (fun p => map (eval p) Q) '' {p ∈ S | map (eval p) Q ≠ 0}
  have all (P) (h : P ∈ polys) : P ≠ 0 ∧ P.support ⊆ Q.support := by
    obtain ⟨p,hp,rfl⟩ := h
    exact ⟨hp.2,support_map_subset _ _⟩
  intro v hv
  have normsum := (finiteNormalizedTaylor polys Q.support all (fun _ => 1) (fun _ => zero_le_one) v hv).2.1
  obtain ⟨m,mem,pos⟩ := (sum_pos_iff_of_nonneg (fun m _ => norm_nonneg (v m))).mp (show 0 < ∑ m ∈ Q.support, ‖v m‖ by rw [normsum]; norm_num)
  exact ⟨m,bound m mem,norm_pos_iff.mp pos⟩

/-- A full-coordinate multiplier evaluated at an actual normalized grid point. -/
def gridCoordinateMonomial {A B : Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 5 → ℂ} {C₀ : ℝ}
    (p : PairedDirectionPoint A B θ C₀) {n : ℕ} (u v : Fin n → Fin 5) : ℂ :=
  (∏ j, directionRatios A (integralDirection p.left) (u j))*
    (∏ j, directionRatios B (integralDirection p.right) (v j))

/-- Uniform norm bound for a full-coordinate monomial on balanced points. -/
theorem gridCoordinateMonomialBound {A B : Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 5 → ℂ} {C₀ : ℝ}
    (hC : 1 ≤ C₀) (p : PairedDirectionPoint A B θ C₀) {n : ℕ} (u v : Fin n → Fin 5) :
    ‖gridCoordinateMonomial p u v‖ ≤ (C₀^2)^n*(C₀^2)^n := by
  rw [gridCoordinateMonomial,norm_mul,norm_prod,norm_prod]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · simpa using prod_le_prod₀ (s := (univ : Finset (Fin n))) (fun j _ => norm_nonneg _)
      (fun j _ => (balancedRatioBounds hC p.leftBalance (u j)).2)
  · simpa using prod_le_prod₀ (s := (univ : Finset (Fin n))) (fun j _ => norm_nonneg _)
      (fun j _ => (balancedRatioBounds hC p.rightBalance (v j)).2)

/-- All uniformly bounded analytic columns evaluated at zeros of the
actual paired relation admit the field-degree estimate. This also applies
after the filtration powers have been extracted from polynomial columns. -/
theorem pairedRelationTaylorBlocks {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (hr : 0 < r) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (Q : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (R w : Option (Fin r) → ℝ) (pos : ∀ i, 0 < R i)
    (hw : ∀ i, 0 < w i) (l' b' : ℕ)
    (relDegree : ∀ p ∈ S, ∀ m ∈ (map (eval p) Q).support, (∑ i, m (.inl i)) = l' ∧ (∑ i, m (.inr i)) = b')
    (D : ℝ) (hD : 0 < D) (H : ℝ) (hn : 0 ≤ H) (blocks : ℕ) (hb : 0 < blocks) :
    let F := pairedTaylorPolynomial (θ ∘ idx) center s Q
    (∀ v ∈ pairedRelationLimits F S, ∃ m, Finsupp.weight w m ≤ D ∧ v m ≠ 0) →
    let q := 1/(r:ℝ)
    let c := (blocks:ℝ)*(D/((r.factorial:ℝ)*∏ i, w i))
    let W := ∑ i, w i
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ p ∈ S, map (eval p) F ≠ 0 →
      ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀) (v : Fin ℓ → ℂ),
        (∀ i, eval p s*v i = (pts i).z) →
        (∀ i j, ‖pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i) j‖ ≤ R j*X^(-w j)) →
        (∀ i, pairedTaylorValue (pts i) idx (map (eval p) Q) = 0) →
        ∀ G : Fin ℓ → MvPowerSeries (Option (Fin r)) ℂ,
        (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H) →
        ∀ (u bidx : Fin blocks → Fin (blocks-1) → Fin 5) (label : Fin ℓ → Fin blocks),
        ‖(Matrix.of fun i j => gridCoordinateMonomial (pts i) (u (label j)) (bidx (label j))*
          (∑' m, taylorTerm (G j) (pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i)) m)).det‖ ≤
          C*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro F survives q c W
  let polys := (fun p => map (eval p) F) '' {p ∈ S | map (eval p) F ≠ 0}
  let V := normalizedTaylorCoefficients '' polys
  have all (P) (hp : P ∈ polys) : P ≠ 0 ∧ P.support ⊆ F.support := by
    obtain ⟨p,hp,rfl⟩ := hp
    exact ⟨hp.2,support_map_subset _ _⟩
  let H₀ := ∑ m ∈ F.support, ∏ i, R i^(m i)
  have Hpos : 0 ≤ H₀ := sum_nonneg fun m _ => prod_nonneg fun i _ => pow_nonneg (pos i).le _
  have mass (x) (hx : x ∈ V) := (finiteNormalizedTaylor polys F.support all R (fun i => (pos i).le) x (subset_closure hx)).2.2
  have dim : Fintype.card (Option (Fin r))-1=r := by simp
  let height := (C₀^2)^(blocks-1)*(C₀^2)^(blocks-1)
  obtain ⟨E,ep,uniform⟩ := compactTaylorBlockDeterminant V w hw (by rwa [dim]) R pos H₀ H Hpos hn mass D hD survives ℓ blocks hb height (by dsimp [height]; positivity)
  refine ⟨E,ep,?_⟩
  intro X hX p hp nonzero pts v time box inRel G columns u bidx label
  let z := fun i => pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i)
  let f := map (eval p) F
  have mem : normalizedTaylorCoefficients f ∈ V := ⟨f,⟨p,⟨hp,nonzero⟩,rfl⟩,rfl⟩
  have zeros (i) : (∑' m, taylorTerm (jetSeries (normalizedTaylorCoefficients f)) (z i) m) = 0 := by
    apply normalizedTaylorAtZero
    have eqn := (pairedGridTaylorRow hC (pts i) idx axis center s Q p (v i) (time i) l' b' (relDegree p hp)).2
    change eval (z i) f = _*pairedTaylorValue (pts i) idx (map (eval p) Q) at eqn
    rwa [inRel,mul_zero] at eqn
  have upper := uniform X hX _ (subset_closure mem) G columns z box zeros label
    (fun i j => gridCoordinateMonomial (pts i) (u j) (bidx j)) (fun i j => gridCoordinateMonomialBound hC (pts i) _ _)
  simpa only [dim] using upper

/-- The field-degree block estimate on the actual grid. All choices of
the full-coordinate monomials from the bounded menu share the constant.
Only the projected relation is used to obtain the jet approximations. -/
theorem pairedRelationGridBlockDeterminant {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (hr : 0 < r) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (Q : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R w : Option (Fin r) → ℝ) (pos : ∀ i, 0 < R i)
    (hw : ∀ i, 0 < w i) (l b l' b' : ℕ) (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = b)
    (relDegree : ∀ p ∈ S, ∀ m ∈ (map (eval p) Q).support, (∑ i, m (.inl i)) = l' ∧ (∑ i, m (.inr i)) = b')
    (D : ℝ) (hD : 0 < D) (blocks : ℕ) (hb : 0 < blocks) :
    let F := pairedTaylorPolynomial (θ ∘ idx) center s Q
    (∀ v ∈ pairedRelationLimits F S, ∃ m, Finsupp.weight w m ≤ D ∧ v m ≠ 0) →
    let q := 1/(r:ℝ)
    let c := (blocks:ℝ)*(D/((r.factorial:ℝ)*∏ i, w i))
    let W := ∑ i, w i
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ p ∈ S, map (eval p) F ≠ 0 →
      ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀) (v : Fin ℓ → ℂ),
        (∀ i, eval p s*v i = (pts i).z) →
        (∀ i j, ‖pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i) j‖ ≤ R j*X^(-w j)) →
        (∀ i, pairedTaylorValue (pts i) idx (map (eval p) Q) = 0) →
        ∀ (u bidx : Fin blocks → Fin (blocks-1) → Fin 5) (label : Fin ℓ → Fin blocks),
        ‖(Matrix.of fun i j => gridCoordinateMonomial (pts i) (u (label j)) (bidx (label j))*
          pairedTaylorValue (pts i) idx (map (eval p) (P j))).det‖ ≤
          C*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro F survives q c W
  obtain ⟨H,K,hn,kp,model⟩ := pairedGridTaylorMatrix (A := A) (B := B) (θ := θ) hC idx axis center s P S compact R l b degree
  obtain ⟨E,ep,uniform⟩ := pairedRelationTaylorBlocks (A := A) (B := B) (θ := θ) (ℓ := ℓ) hC hr idx axis
    center s Q S R w pos hw l' b' relDegree D hD H hn blocks hb survives
  refine ⟨K^ℓ*E,mul_pos (pow_pos kp _) ep,?_⟩
  intro X hX p hp nonzero pts v time box inRel u bidx label
  let z := fun i => pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i)
  obtain ⟨G,columns,rows⟩ := model p hp
  obtain ⟨row,rowBound,entry⟩ := rows pts v time
  let d i j := gridCoordinateMonomial (pts i) (u j) (bidx j)
  let N := Matrix.of fun i j => d i (label j)*(∑' m, taylorTerm (G j) (z i) m)
  have det := determinantOfScaledRows (Matrix.of fun i j => d i (label j)*pairedTaylorValue (pts i) idx (map (eval p) (P j)))
    N row K rowBound (fun i j => by
      change d i (label j)*pairedTaylorValue (pts i) idx (map (eval p) (P j)) = row i*(d i (label j)*_)
      rw [entry i j,mul_left_comm])
  have upper := uniform X hX p hp nonzero pts v time box inRel G columns u bidx label
  simpa only [mul_assoc] using det.trans (mul_le_mul_of_nonneg_left upper (pow_nonneg kp.le _))

/-- Relation-type determinant estimate on the actual normalized conjugate
rows. The geometric hypothesis is the order of the limiting relations.
All coefficient-mass, nonzero-limit and denominator estimates come from
the polynomial parameter charts and the balanced grid. -/
theorem pairedRelationGridDeterminant {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (hr : 0 < r) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (Q : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R w : Option (Fin r) → ℝ) (pos : ∀ i, 0 < R i)
    (hw : ∀ i, 0 < w i) (l b l' b' : ℕ) (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = b)
    (relDegree : ∀ p ∈ S, ∀ m ∈ (map (eval p) Q).support, (∑ i, m (.inl i)) = l' ∧ (∑ i, m (.inr i)) = b')
    (D : ℝ) (hD : 0 < D) :
    let F := pairedTaylorPolynomial (θ ∘ idx) center s Q
    (∀ v ∈ pairedRelationLimits F S, ∃ m, Finsupp.weight w m ≤ D ∧ v m ≠ 0) →
    let q := 1/(r:ℝ)
    let c := D/((r.factorial:ℝ)*∏ i, w i)
    let W := ∑ i, w i
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ p ∈ S, map (eval p) F ≠ 0 →
      ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀) (v : Fin ℓ → ℂ),
        (∀ i, eval p s*v i = (pts i).z) →
        (∀ i j, ‖pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i) j‖ ≤ R j*X^(-w j)) →
        (∀ i, pairedTaylorValue (pts i) idx (map (eval p) Q) = 0) →
        ‖(Matrix.of fun i j => pairedTaylorValue (pts i) idx (map (eval p) (P j))).det‖ ≤
          C*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro F survives q c W
  obtain ⟨C,posC,all⟩ := pairedRelationGridBlockDeterminant (A := A) (B := B) (θ := θ) hC hr idx axis
    center s P Q S compact R w pos hw l b l' b' degree relDegree D hD 1 one_pos survives
  refine ⟨C,posC,?_⟩
  intro X hx p hp nonzero pts v time box zeros
  simpa [gridCoordinateMonomial,c,q,W] using all X hx p hp nonzero pts v time box zeros
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)

end
end SquareFreeQuintic
