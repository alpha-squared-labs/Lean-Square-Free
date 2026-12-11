/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticSeriesValue
public import SquareFreeQuintic.Determinant.Plane.PlaneSectionDeterminant
public import SquareFreeQuintic.Determinant.Plane.PlaneFilteredTaylor

/-! The exceptional plane row. Its original homogeneous pencil
supplies the analytic relation for all five-pair section columns. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section

private theorem rescaleColumn {σ : Type*} [Fintype σ] (G : MvPowerSeries σ ℂ) (l : σ → ℂ)
    (R S : σ → ℝ) (rn : ∀ j,0≤R j) (scale : ∀ j, ‖l j‖*R j≤S j)
    (H : ℝ) (mass : Summable (taylorMajorant G S) ∧ (∑' m,taylorMajorant G S m)≤H) :
    ∃ G' : MvPowerSeries σ ℂ,
      (Summable (taylorMajorant G' R) ∧ (∑' m,taylorMajorant G' R m)≤H) ∧
      ∀ (v : σ → ℂ) m, taylorTerm G' v m=taylorTerm G (fun j => l j*v j) m := by
  let G' := jetSeries (fun m => G.coeff m*∏ j,l j^(m j))
  have bound (m) : taylorMajorant G' R m≤taylorMajorant G S m := by
    change ‖G.coeff m*∏ j,l j^(m j)‖*(∏ j,R j^(m j))≤_
    rw [norm_mul,norm_prod,mul_assoc,←prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply prod_le_prod₀ (fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg (rn j) _))
    intro j _
    rw [norm_pow,←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (rn j)) (scale j) _
  have ns := Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _)
    (prod_nonneg fun j _ => pow_nonneg (rn j) _)) bound mass.1
  refine ⟨G',⟨ns,(ns.tsum_le_tsum bound mass.1).trans mass.2⟩,?_⟩
  intro v m
  change (G.coeff m*∏ j,l j^(m j))*(∏ j,v j^(m j))=_
  simp only [taylorTerm,mul_pow,prod_mul_distrib,mul_assoc]

/-- The determinant constant precedes the chart, the degree-eight pencil,
the center, the scale X, and the samples. The relation used for the
two-dimensional rank bound is obtained from the actual five congruences.
All columns are evaluations on the full five-pair plane chart. -/
theorem planeQuarticFilteredSectionDeterminant {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (j₀ : Fin 5) (ne : (0:Fin 5)≠j₀) (order : Fin ℓ → ℕ) (center : Fin 2 → MvPolynomial π ℂ)
    (scale : MvPolynomial π ℂ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (l b : ℕ)
    (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (planeFilteredColumn θ j₀ (order j) (P j))).support →
      (∑ i,m (.inl i))=l ∧ (∑ i,m (.inr i))=b)
    (δ B w z : ℝ) (dPos : 0<δ) (bn : 0≤B) (sw : 0<w) (tz : 0<z) :
    let R := B/δ
    let r := 1/(8*(1+4*R+2*R^2))
    let radii : Option (Fin 2) → ℝ := Option.elim' (1/2) (fun _ => r)
    let weight : Option (Fin 2) → ℝ := Option.elim' z (fun _ => w)
    let D := z+3*w
    let c := D/(2*z*w^2)
    ∃ E : ℝ, 0<E ∧ ∀ X : ℝ, 1≤X → ∀ p ∈ S,
      ∀ (A : Matrix (Fin 5) (Fin 3) ℂ) (idx : Fin 3 ↪ Fin 5),
      A.submatrix idx id=1 → (∀ i j, ‖A i j‖≤1) →
      ∀ N L : MvPolynomial (Fin 3) ℂ, N.IsHomogeneous 8 → L.IsHomogeneous 8 → L≠0 →
      (∀ i,Prime (planeCoordinateForm A i)) →
      (Pairwise fun i j => ¬planeCoordinateForm A i∣planeCoordinateForm A j) →
      (∀ x : Fin 3 → ℂ, x≠0 → ∃ i j : Fin 5, i<j ∧ ∀ t,t≠i → t≠j → eval x (planeCoordinateForm A t)≠0) →
      (∀ i,planeCoordinateForm A i^2∣N-C (θ i)*L) →
      let s := fun j => eval p (center j)
      (∀ j, ‖s j‖≤B) → (∀ i,δ≤‖planeChartLinear A ![s 0,s 1,0] i‖) →
      ∀ v : Fin ℓ → Option (Fin 2) → ℂ,
      let t (i : Fin ℓ) : Fin 3 → ℂ :=
        ![s 0*(1+v i (some 0)),s 1*(1+v i (some 1)),eval p scale*v i none]
      let ab (i) := planeChartRatios A θ (t i)
      (∀ i j, ‖v i j‖≤radii j*X^(-weight j)) →
      (∀ i j,δ≤‖planeChartLinear A (t i) j‖) → (∀ i,δ≤‖1-θ 0*t i 2‖) →
      (∀ i, let x : Fin 3 → ℂ := ![1,t i 0,t i 1]
        eval x L=t i 2*eval x N) →
      ‖(Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (planeFilteredColumn θ j₀ (order j) (P j)))).det‖ ≤
        (∏ j,‖(eval p scale)^(order j)‖)*E*X^(-((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))) := by
  intro R r radii weight D c
  have rn : 0≤R := div_nonneg bn dPos.le
  obtain ⟨rp,coeffMass⟩ := planeQuarticTaylorMass R rn
  have radPos (j) : 0<radii j := by cases j <;> first | exact rp | norm_num [radii]
  have weightPos (j) : 0<weight j := by cases j <;> first | exact sw | exact tz
  let full : Option (Fin 2) → ℝ := Option.elim' (1/2) (fun _ => B*r)
  obtain ⟨H,K,hn,kp,rows⟩ := planeMovingFilteredSectionTaylorRows θ j₀ (distinct.ne ne) order center scale P S compact full δ dPos l b degree
  let T := {f : (Option (Fin 2) →₀ ℕ) → ℂ | ∃ (u v : Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ),
    let pts : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,v]
    (∀ j,‖u j‖≤R) ∧ (∀ j,‖v j‖≤R) ∧ Function.Injective pts ∧ (∃ b,κ b≠0) ∧ f=planeQuarticTaylorArray pts κ}
  have mass (f) (mem : f∈T) : Summable (taylorMajorant (jetSeries f) radii) ∧
      (∑' m,taylorMajorant (jetSeries f) radii m)≤8 := by
    obtain ⟨u,v,κ,hu,hv,inj,live,rfl⟩ := mem
    exact coeffMass u v κ hu hv inj live
  have survives := planeQuarticSeriesContact R w z rn sw.le tz.le
  have dim : Fintype.card (Option (Fin 2))-1=2 := by decide
  obtain ⟨E,ep,est⟩ := compactTaylorDeterminant T weight weightPos (by rw [dim]; decide) radii radPos
    8 H (by norm_num) hn mass D (by dsimp [D]; positivity) survives ℓ
  refine ⟨K^ℓ*E,mul_pos (pow_pos kp _) ep,?_⟩
  intro X hx p hp A idx ident chart N L nDeg lDeg nz distinctLines separate position root s upper lower v t ab box low units pencil
  obtain ⟨u,u',κ,hu,hv,inj,live,_,rel⟩ := planeQuarticBoxRelation A idx ident chart N L θ nDeg lDeg nz
    distinct distinctLines separate position root s δ B dPos upper lower (eval p scale)
  let pts : Fin 5 → Fin 2 → ℂ := ![0,Pi.single 0 1,Pi.single 1 1,u,u']
  let f := planeQuarticTaylorArray pts κ
  have member : f∈T := ⟨u,u',κ,hu,hv,inj,live,rfl⟩
  have inBox (i j) : ‖v i j‖≤radii j := (box i j).trans
    (mul_le_of_le_one_right (radPos j).le (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr (weightPos j).le)))
  have zeros (i) : (∑' m,taylorTerm (jetSeries f) (v i) m)=0 := by
    let y (j) := v i (some j)
    have atVal := planeQuarticTaylorValue R rn u u' κ hu hv inj live y (v i none)
      (fun j => inBox i (some j)) (inBox i none)
    have same : Option.elim' (v i none) y=v i := by funext j; cases j <;> rfl
    rw [same] at atVal
    apply atVal.trans
    apply (rel y (v i none) ?_).mp (pencil i)
    intro j zero
    have small := planeQuarticPolydisc R rn u u' hu hv y (fun j => inBox i (some j)) j
    have eqn : (∑ k,pts j k*y k) = -1 := by linear_combination zero
    change ‖∑ k,pts j k*y k‖<1 at small
    simp [eqn] at small
  obtain ⟨G,bounds,entry⟩ := rows p hp A chart
  let mlt : Option (Fin 2) → ℂ := Option.elim' 1 s
  have sc (j) : ‖mlt j‖*radii j≤full j := by
    cases j with
    | none => simp [mlt,radii,full]
    | some j => exact mul_le_mul_of_nonneg_right (upper j) rp.le
  choose G' columns adjust using fun j => rescaleColumn (G j) mlt radii full
    (fun j => (radPos j).le) sc H (bounds j)
  let v' (i : Fin ℓ) (j) := mlt j*v i j
  have vt (i) : ![eval p (center 0)+v' i (some 0),eval p (center 1)+v' i (some 1),eval p scale*v' i none]=t i := by
    funext j; fin_cases j <;> simp [t,v',mlt,s] <;> ring
  have entries (i) := entry (v' i) (vt i ▸ low i) (vt i ▸ units i)
  choose a ha ha' using entries
  let M := Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (planeFilteredColumn θ j₀ (order j) (P j)))
  let col (j) := (eval p scale)^(order j)
  let raw := Matrix.of fun i j => ∑' m,taylorTerm (G' j) (v i) m
  have det := determinantOfScaledRows M (Matrix.of fun i j => col j*raw i j)
    a K ha (fun i j => by
      have h := ha' i j
      rw [vt] at h
      simpa only [M,raw,col,Matrix.of_apply,adjust,v'] using h)
  have estimate := est X hx f (subset_closure member) G' columns v box zeros
  have denom : (2:ℝ)*(∏ j,weight j)=2*z*w^2 := by rw [Fintype.prod_option,Fin.prod_univ_two]; dsimp [weight]; ring
  have weights : (∑ j,weight j)=z+2*w := by rw [Fintype.sum_option,Fin.sum_univ_two]; dsimp [weight]; ring
  simp only [Matrix.det_mul_row,norm_mul,norm_prod] at det
  have result := det.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left estimate (prod_nonneg fun j _ => norm_nonneg (col j))) (pow_nonneg kp.le _))
  simp only [dim,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat,denom,weights,c] at result ⊢
  exact result.trans_eq (by dsimp only [col]; ring)

/-- The unfiltered full-section determinant for the same quartic pencil. -/
theorem planeQuarticSectionDeterminant {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (center : Fin 2 → MvPolynomial π ℂ)
    (scale : MvPolynomial π ℂ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (l b : ℕ)
    (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i,m (.inl i))=l ∧ (∑ i,m (.inr i))=b)
    (δ B w z : ℝ) (dPos : 0<δ) (bn : 0≤B) (sw : 0<w) (tz : 0<z) :
    let R := B/δ
    let r := 1/(8*(1+4*R+2*R^2))
    let radii : Option (Fin 2) → ℝ := Option.elim' (1/2) (fun _ => r)
    let weight : Option (Fin 2) → ℝ := Option.elim' z (fun _ => w)
    let D := z+3*w
    let c := D/(2*z*w^2)
    ∃ E : ℝ, 0<E ∧ ∀ X : ℝ, 1≤X → ∀ p ∈ S,
      ∀ (A : Matrix (Fin 5) (Fin 3) ℂ) (idx : Fin 3 ↪ Fin 5),
      A.submatrix idx id=1 → (∀ i j, ‖A i j‖≤1) →
      ∀ N L : MvPolynomial (Fin 3) ℂ, N.IsHomogeneous 8 → L.IsHomogeneous 8 → L≠0 →
      (∀ i,Prime (planeCoordinateForm A i)) →
      (Pairwise fun i j => ¬planeCoordinateForm A i∣planeCoordinateForm A j) →
      (∀ x : Fin 3 → ℂ, x≠0 → ∃ i j : Fin 5, i<j ∧ ∀ t,t≠i → t≠j → eval x (planeCoordinateForm A t)≠0) →
      (∀ i,planeCoordinateForm A i^2∣N-C (θ i)*L) →
      let s := fun j => eval p (center j)
      (∀ j, ‖s j‖≤B) → (∀ i,δ≤‖planeChartLinear A ![s 0,s 1,0] i‖) →
      ∀ v : Fin ℓ → Option (Fin 2) → ℂ,
      let t (i : Fin ℓ) : Fin 3 → ℂ :=
        ![s 0*(1+v i (some 0)),s 1*(1+v i (some 1)),eval p scale*v i none]
      let ab (i) := planeChartRatios A θ (t i)
      (∀ i j, ‖v i j‖≤radii j*X^(-weight j)) →
      (∀ i j,δ≤‖planeChartLinear A (t i) j‖) → (∀ i,δ≤‖1-θ 0*t i 2‖) →
      (∀ i, let x : Fin 3 → ℂ := ![1,t i 0,t i 1]
        eval x L=t i 2*eval x N) →
      ‖(Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (P j))).det‖ ≤
        E*X^(-((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))) := by
  let order (_ : Fin ℓ) := 0
  have deg (p) (hp : p∈S) (j) : bidegree (map (eval p) (planeFilteredColumn θ 1 (order j) (P j))) l b := by
    simpa only [bidegree,planeFilteredColumn,order,pow_zero,one_mul] using degree p hp j
  simpa only [planeFilteredColumn,order,pow_zero,one_mul,norm_one,Finset.prod_const_one] using
    planeQuarticFilteredSectionDeterminant θ distinct 1 (by decide) order center scale P S compact l b deg
      δ B w z dPos bn sw tz

end
end SquareFreeQuintic
