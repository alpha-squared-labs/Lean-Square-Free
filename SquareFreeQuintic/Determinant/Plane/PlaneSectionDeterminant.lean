/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.PlaneFilteredTaylor

/-! The projected relation controls the Taylor rank for full-coordinate section rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
open scoped Classical
noncomputable section

/-- A projected relation still vanishes in the centered chart when the
pivot used to normalize the chosen triple is not global index zero. -/
theorem planeProjectedTaylorZero {π : Type*} (θ : Fin 5 → ℂ) (idx : Fin 3 ↪ Fin 5)
    (center : Fin 2 → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (Q : MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial π ℂ))
    (p : π → ℂ) (v : Option (Fin 2) → ℂ) (a b : Fin 5 → ℂ) (l k : ℕ)
    (degree : ∀ m ∈ (map (eval p) Q).support, (∑ i, m (.inl i))=l ∧ (∑ i, m (.inr i))=k)
    (left : a (idx 0)≠0) (right : b (idx 0)≠0)
    (coords : ∀ i : Fin 2, a (idx i.succ)/a (idx 0)=eval p (center i)+v (some i))
    (inc : ∀ i, (1-θ 0*(eval p s*v none))*a i^2*b i=1-θ i*(eval p s*v none))
    (rel : eval (Sum.elim (a ∘ idx) (b ∘ idx)) (map (eval p) Q)=0) :
    eval v (map (eval p) (pairedTaylorPolynomial (θ ∘ idx) center s Q))=0 := by
  let u i := a (idx i)/a (idx 0)
  let y i := b (idx i)/b (idx 0)
  have zero : eval (Sum.elim u y) (map (eval p) Q)=0 := by
    have h := scaleGridSection _ l k degree (a ∘ idx) (b ∘ idx) (a (idx 0))⁻¹ (b (idx 0))⁻¹
    simpa [u,y,rel,div_eq_inv_mul] using h
  have normInc (i : Fin 3) : (1-(θ ∘ idx) 0*(eval p s*v none))*(u i)^2*y i =
      1-(θ ∘ idx) i*(eval p s*v none) := by
    simp only [Function.comp_apply,← inc (idx 0),← inc (idx i),u,y]
    field_simp [left,right]
  rw [pairedTaylorEvaluation _ center s Q p v u y l k degree (div_self left) coords normInc,zero,mul_zero]

private theorem projectedZeroOnChart {π : Type*} (θ : Fin 5 → ℂ) (idx : Fin 3 ↪ Fin 5)
    (A : Matrix (Fin 5) (Fin 3) ℂ) (identity : A.submatrix idx id=1)
    (center : Fin 2 → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (Q : MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial π ℂ)) (p : π → ℂ)
    (v : Option (Fin 2) → ℂ) (l k : ℕ)
    (degree : ∀ m ∈ (map (eval p) Q).support, (∑ i,m (.inl i))=l ∧ (∑ i,m (.inr i))=k) :
    let t : Fin 3 → ℂ := ![eval p (center 0)+v (some 0),eval p (center 1)+v (some 1),eval p s*v none]
    let u := planeChartLinear A t
    let ab := planeChartRatios A θ t
    (∀ j, u j≠0) → 1-θ 0*t 2≠0 → ab.2 (idx 0)≠0 →
    eval (Sum.elim (ab.1 ∘ idx) (ab.2 ∘ idx)) (map (eval p) Q)=0 →
    eval v (map (eval p) (pairedTaylorPolynomial (θ ∘ idx) center s Q))=0 := by
  intro t u ab live den right rel
  have selected (j m : Fin 3) : A (idx j) m = if j=m then 1 else 0 := by
    simpa [Matrix.one_apply] using congrFun (congrFun identity j) m
  have coord0 : u (idx 0)=1 := by simp [u,planeChartLinear,selected]
  apply planeProjectedTaylorZero θ idx center s Q p v ab.1 ab.2 l k degree
    (div_ne_zero (live _) (live _)) right _ _ rel
  · intro j
    change (u (idx j.succ)/u 0)/(u (idx 0)/u 0) = _
    rw [coord0]
    have kj : u (idx j.succ) = eval p (center j)+v (some j) := by
      fin_cases j <;> simp [u,planeChartLinear,selected,t]
    rw [kj]; field_simp [live]
  · intro i
    change (1-θ 0*t 2)*(u i/u 0)^2*(((1-θ i*t 2)/(1-θ 0*t 2))*(u 0/u i)^2)=1-θ i*t 2
    generalize hd : 1-θ 0*t 2 = h at den ⊢
    generalize 1-θ i*t 2 = f
    field_simp [den,live]

private theorem fullDeterminantOfRows {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ) (idx : Fin 3 ↪ Fin 5)
    (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (Q : MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (R w : Option (Fin 2) → ℝ)
    (rPos : ∀ j, 0<R j) (weights : ∀ j, 0<w j) (δ : ℝ) (pos : 0<δ) (l' b' : ℕ)
    (factor : (π → ℂ) → Fin ℓ → ℂ) (series :
    ∃ H K : ℝ, 0≤H ∧ 0<K ∧ ∀ p ∈ S, ∀ A : Matrix (Fin 5) (Fin 3) ℂ, (∀ i j, ‖A i j‖≤1) →
      ∃ G : Fin ℓ → MvPowerSeries (Option (Fin 2)) ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m)≤H) ∧
      ∀ v : Option (Fin 2) → ℂ,
        let t : Fin 3 → ℂ := ![eval p (center 0)+v (some 0),eval p (center 1)+v (some 1),eval p s*v none]
        let u := planeChartLinear A t
        let ratios := planeChartRatios A θ t
        (∀ i, δ ≤ ‖u i‖) → δ ≤ ‖1-θ 0*t 2‖ →
        ∃ row : ℂ, ‖row‖≤K ∧ ∀ j, eval (Sum.elim ratios.1 ratios.2) (map (eval p) (P j)) =
          row * (factor p j * ∑' m, taylorTerm (G j) v m))
    (qDegree : ∀ p ∈ S, ∀ m ∈ (map (eval p) Q).support, (∑ i,m (.inl i))=l' ∧ (∑ i,m (.inr i))=b')
    (D : ℝ) (dPos : 0<D) :
    let F := pairedTaylorPolynomial (θ ∘ idx) center s Q
    (∀ f ∈ pairedRelationLimits F S, ∃ m, Finsupp.weight w m≤D ∧ f m≠0) →
    let c := D/(2*∏ j,w j)
    let W := ∑ j,w j
    ∃ K : ℝ, 0<K ∧ ∀ X : ℝ, 1≤X → ∀ p ∈ S, map (eval p) F≠0 →
      ∀ A : Matrix (Fin 5) (Fin 3) ℂ, (∀ i j, ‖A i j‖≤1) →
      A.submatrix idx id=1 → ∀ v : Fin ℓ → Option (Fin 2) → ℂ,
      let t (i : Fin ℓ) : Fin 3 → ℂ :=
        ![eval p (center 0)+v i (some 0),eval p (center 1)+v i (some 1),eval p s*v i none]
      let ab i := planeChartRatios A θ (t i)
      (∀ i j, ‖v i j‖≤R j*X^(-w j)) → (∀ i j, δ≤‖planeChartLinear A (t i) j‖) →
      (∀ i, δ≤‖1-θ 0*t i 2‖) → (∀ i, (ab i).2 (idx 0)≠0) →
      (∀ i, eval (Sum.elim ((ab i).1 ∘ idx) ((ab i).2 ∘ idx)) (map (eval p) Q)=0) →
      ‖(Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (P j))).det‖ ≤
        (∏ j, ‖factor p j‖)*K*X^(-((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(W+2))) := by
  intro F survives c W
  obtain ⟨H,K,hn,kp,rows⟩ := series
  let polys := (fun p => map (eval p) F) '' {p ∈ S | map (eval p) F≠0}
  let V := normalizedTaylorCoefficients '' polys
  have support (f) (hf : f ∈ polys) : f≠0 ∧ f.support ⊆ F.support := by
    obtain ⟨_,hp,rfl⟩ := hf
    exact ⟨hp.2,support_map_subset ..⟩
  let H₀ := ∑ m ∈ F.support, ∏ i, R i^(m i)
  have hp₀ : 0≤H₀ := sum_nonneg fun _ _ => prod_nonneg fun i _ => pow_nonneg (rPos i).le _
  have mass (f) (hf : f ∈ V) := (finiteNormalizedTaylor polys F.support support R (fun i => (rPos i).le)
    f (subset_closure hf)).2.2
  have dim : Fintype.card (Option (Fin 2))-1=2 := by decide
  obtain ⟨E,ep,estimate⟩ := compactTaylorDeterminant V w weights (by rw [dim]; decide) R rPos H₀ H hp₀ hn
    mass D dPos survives ℓ
  refine ⟨K^ℓ*E,mul_pos (pow_pos kp _) ep,?_⟩
  intro X hx p hp nonzero A coeff ident v t ab box low root right rel
  obtain ⟨G,cols,entry⟩ := rows p hp A coeff
  choose mult size entries using fun i => entry (v i) (low i) (root i)
  let f := map (eval p) F
  have mem : normalizedTaylorCoefficients f ∈ V := ⟨f,⟨p,⟨hp,nonzero⟩,rfl⟩,rfl⟩
  have zeros (i) := normalizedTaylorAtZero f (v i) (projectedZeroOnChart θ idx A ident center s Q p (v i)
    l' b' (qDegree p hp) (fun j => norm_pos_iff.mp (pos.trans_le (low i j)))
    (norm_pos_iff.mp (pos.trans_le (root i))) (right i) (rel i))
  have est := estimate X hx _ (subset_closure mem) G cols v box zeros
  let M := Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (P j))
  change ‖M.det‖ ≤ _
  let raw := Matrix.of fun i j => ∑' m,taylorTerm (G j) (v i) m
  have det := determinantOfScaledRows M (Matrix.of fun i j => factor p j*raw i j)
    mult K size (fun i j => entries i j)
  simp only [Matrix.det_mul_row,norm_mul,norm_prod] at det
  have result := det.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left est (prod_nonneg fun j _ => norm_nonneg (factor p j))) (pow_nonneg kp.le _))
  simp only [dim,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat,c,W] at result ⊢
  exact result.trans_eq (by ring)

/-- On a compact polynomial parameter family, one relation on the
selected triple gives the two-dimensional weighted determinant estimate
for the original, full five-pair section evaluations. The remaining
geometric input is the order of the limiting projected relations. -/
theorem planeFullSectionDeterminant {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ) (idx : Fin 3 ↪ Fin 5)
    (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (Q : MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R w : Option (Fin 2) → ℝ)
    (rPos : ∀ j, 0<R j) (weights : ∀ j, 0<w j) (δ : ℝ) (pos : 0<δ) (l b l' b' : ℕ)
    (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i))=l ∧ (∑ i, m (.inr i))=b)
    (qDegree : ∀ p ∈ S, ∀ m ∈ (map (eval p) Q).support, (∑ i,m (.inl i))=l' ∧ (∑ i,m (.inr i))=b')
    (D : ℝ) (dPos : 0<D) :
    let F := pairedTaylorPolynomial (θ ∘ idx) center s Q
    (∀ f ∈ pairedRelationLimits F S, ∃ m, Finsupp.weight w m≤D ∧ f m≠0) →
    let c := D/(2*∏ j,w j)
    let W := ∑ j,w j
    ∃ K : ℝ, 0<K ∧ ∀ X : ℝ, 1≤X → ∀ p ∈ S, map (eval p) F≠0 →
      ∀ A : Matrix (Fin 5) (Fin 3) ℂ, (∀ i j, ‖A i j‖≤1) →
      A.submatrix idx id=1 → ∀ v : Fin ℓ → Option (Fin 2) → ℂ,
      let t (i : Fin ℓ) : Fin 3 → ℂ :=
        ![eval p (center 0)+v i (some 0),eval p (center 1)+v i (some 1),eval p s*v i none]
      let ab i := planeChartRatios A θ (t i)
      (∀ i j, ‖v i j‖≤R j*X^(-w j)) → (∀ i j, δ≤‖planeChartLinear A (t i) j‖) →
      (∀ i, δ≤‖1-θ 0*t i 2‖) → (∀ i, (ab i).2 (idx 0)≠0) →
      (∀ i, eval (Sum.elim ((ab i).1 ∘ idx) ((ab i).2 ∘ idx)) (map (eval p) Q)=0) →
      ‖(Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (P j))).det‖ ≤
        K*X^(-((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(W+2))) := by
  have rows := planeMovingSectionTaylorRows θ center s P S compact R δ pos l b degree
  simpa only [norm_one,Finset.prod_const_one,one_mul] using
    fullDeterminantOfRows θ idx center s P Q S R w rPos weights δ pos l' b' (fun _ _ => 1)
      (by simpa only [one_mul] using rows) qDegree D dPos

/-- A relation on the selected triple controls full-coordinate filtered columns.
The time factor and the Taylor determinant use the same evaluation matrix. -/
theorem planeFullFilteredSectionDeterminant {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ) (idx : Fin 3 ↪ Fin 5)
    (j₀ : Fin 5) (different : θ 0≠θ j₀) (order : Fin ℓ → ℕ)
    (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (Q : MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R w : Option (Fin 2) → ℝ)
    (rPos : ∀ j, 0<R j) (weights : ∀ j, 0<w j) (δ : ℝ) (pos : 0<δ) (l b l' b' : ℕ)
    (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (planeFilteredColumn θ j₀ (order j) (P j))).support →
      (∑ i, m (.inl i))=l ∧ (∑ i, m (.inr i))=b)
    (qDegree : ∀ p ∈ S, ∀ m ∈ (map (eval p) Q).support, (∑ i,m (.inl i))=l' ∧ (∑ i,m (.inr i))=b')
    (D : ℝ) (dPos : 0<D) :
    let F := pairedTaylorPolynomial (θ ∘ idx) center s Q
    (∀ f ∈ pairedRelationLimits F S, ∃ m, Finsupp.weight w m≤D ∧ f m≠0) →
    let c := D/(2*∏ j,w j)
    let W := ∑ j,w j
    ∃ K : ℝ, 0<K ∧ ∀ X : ℝ, 1≤X → ∀ p ∈ S, map (eval p) F≠0 →
      ∀ A : Matrix (Fin 5) (Fin 3) ℂ, (∀ i j, ‖A i j‖≤1) →
      A.submatrix idx id=1 → ∀ v : Fin ℓ → Option (Fin 2) → ℂ,
      let t (i : Fin ℓ) : Fin 3 → ℂ :=
        ![eval p (center 0)+v i (some 0),eval p (center 1)+v i (some 1),eval p s*v i none]
      let ab i := planeChartRatios A θ (t i)
      (∀ i j, ‖v i j‖≤R j*X^(-w j)) → (∀ i j, δ≤‖planeChartLinear A (t i) j‖) →
      (∀ i, δ≤‖1-θ 0*t i 2‖) → (∀ i, (ab i).2 (idx 0)≠0) →
      (∀ i, eval (Sum.elim ((ab i).1 ∘ idx) ((ab i).2 ∘ idx)) (map (eval p) Q)=0) →
      ‖(Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (planeFilteredColumn θ j₀ (order j) (P j)))).det‖ ≤
        (∏ j,‖(eval p s)^(order j)‖)*K*X^(-((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(W+2))) := by
  exact fullDeterminantOfRows θ idx center s (fun j => planeFilteredColumn θ j₀ (order j) (P j)) Q S
    R w rPos weights δ pos l' b' (fun p j => (eval p s)^(order j))
    (planeMovingFilteredSectionTaylorRows θ j₀ different order center s P S compact R δ pos l b degree) qDegree D dPos

end
end SquareFreeQuintic
