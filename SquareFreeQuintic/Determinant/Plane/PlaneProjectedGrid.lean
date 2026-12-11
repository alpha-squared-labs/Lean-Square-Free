/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.PlaneProjectedWindowLimits
public import SquareFreeQuintic.Determinant.Plane.PlaneSectionDeterminant
public import SquareFreeQuintic.Determinant.Plane.PlaneRelativeGrid
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneUnitSamples

/-! The three nonexceptional fixed rows in the full filtered matrix. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix MvPolynomial Metric Finset
open scoped Classical
noncomputable section
universe u

/-- A bounded coordinate triple of the actual left plane together with
its projected equation in the original two blocks. -/
structure PlaneSectionChart {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F) (l s : ℕ) where
  idx : Fin 3 ↪ Fin 5
  chart : Matrix (Fin 5) (Fin 3) ℂ
  identity : chart.submatrix idx id = 1
  bounded : ∀ i j, ‖chart i j‖ ≤ 1
  coordinates : ∀ i, ∑ j,chart i j • D.a (idx j) = D.a i
  P : BiPoly 3
  sectionEq : sectionEquation D idx P l s

/-- A projected contact estimate gives the determinant bound on all five
filtered pairs in every bounded plane chart and original balanced sample. -/
theorem planePairedFilteredGrid {ℓ : ℕ} (nonempty : 0<ℓ) (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (B : ℝ) (bound : 1≤B) (U : Matrix (Fin 5) (Fin 5) ℂ)
    (j₀ : Fin 5) (ne : (0:Fin 5)≠j₀) (order : Fin ℓ → ℕ) (P : Fin ℓ → BiPoly 5)
    (l b : ℕ) (degree : ∀ j,bidegree (pairedBoundarySection θ 0 j₀^(order j)*P j) l b)
    (leftDegree rightDegree : ℕ) (w ξ D₀ : ℝ) (wp : 0<w) (left : 0≤ξ) (right : ξ<1)
    (positive : 0<D₀)
    (orders : let H := max 1 (B^2)
      ∀ roots : Fin 3 → ℂ, ∀ W : Set (BiPoly 3 × ℂ × (Fin 2 → ℂ)),
      (∀ q∈W, bidegree q.1 leftDegree rightDegree ∧ q.1≠0 ∧ ‖q.2.1‖≤H ∧
        ∀ j, 1/H≤‖q.2.2 j‖ ∧ ‖q.2.2 j‖≤H) →
      ∀ v∈pairedRelationLimits (windowClearedEquation leftDegree rightDegree roots)
        (realizedWindowParameters leftDegree rightDegree W),
        ∃ m,Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 2 => w)) m≤D₀ ∧ v m≠0) :
    let z := 1-ξ
    let c := D₀/(2*z*w^2)
    let saving := (c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2)
    ∃ E : ℝ, 0<E ∧ ∀ X : ℝ, 1≤X → ∀ (mesh : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), D.θ=θ → ∀ _m : PlaneSectionChart D leftDegree rightDegree,
      ∀ (V : Matrix (Fin 5) (Fin 5) ℂ) (base : Fin 4 → ℝ), BalancedDirection U B base →
      ∀ pts : Fin ℓ → PairedDirectionPoint U V D.θ B,
        (∀ i,directionGridCell mesh (pts i).left=directionGridCell mesh base) →
        (∀ i,0≤(pts i).z ∧ (pts i).z≤1/X) →
        (∀ i,Sum.elim (U.mulVec (integralDirection (pts i).left)) (V.mulVec (integralDirection (pts i).right))
          ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) →
        ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _) (pairedBoundarySection θ 0 j₀^(order j)*P j)).det‖ ≤
          E*X^(-(ξ*(∑ j,order j : ℕ)+saving)) := by
  intro z c saving
  let H := max 1 (B^2)
  let δ := min (1/B^2) (1/2)
  let W : Set (BiPoly 3 × ℂ × (Fin 2 → ℂ)) :=
    {q | bidegree q.1 leftDegree rightDegree ∧ q.1≠0 ∧ ‖q.2.1‖≤H ∧ ∀ j, 1/H≤‖q.2.2 j‖ ∧ ‖q.2.2 j‖≤H}
  let S := closure (realizedWindowParameters leftDegree rightDegree W)
  let weight : Option (Fin 2) → ℝ := Option.elim' z (fun _ => w)
  have bp := zero_lt_one.trans_le bound
  have ip : 0<1/B := by positivity
  have zp : 0<z := sub_pos.mpr right
  have compact : IsCompact S := by
    apply (isCompact_closedBall (0:windowEquationParameters 2 leftDegree rightDegree → ℂ) H).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨q,hq,rfl⟩
    exact (windowEquationEncoding q.1 hq.1 hq.2.1 q.2.1 q.2.2 _ (le_max_left ..) hq.2.2.1 (fun j => (hq.2.2.2 j).2)).1
  obtain ⟨C₀,cp,chart⟩ := planeRelativeGridBox U B bound
  let R : Option (Fin 2) → ℝ := Option.elim' 1 (fun _ => B^2*C₀)
  let ctr (j : Fin 2) : MvPolynomial (windowEquationParameters 2 leftDegree rightDegree) ℂ := MvPolynomial.X (.inl (some j))
  let scl : MvPolynomial (windowEquationParameters 2 leftDegree rightDegree) ℂ := MvPolynomial.X (.inl none)
  let Q := windowEquationFamily 2 leftDegree rightDegree
  let L (j) := map (C : ℂ →+* MvPolynomial (windowEquationParameters 2 leftDegree rightDegree) ℂ) (P j)
  have spec (p : windowEquationParameters 2 leftDegree rightDegree → ℂ) (j) :
      map (eval p) (planeFilteredColumn θ j₀ (order j) (L j))=pairedBoundarySection θ 0 j₀^(order j)*P j := by
    simp only [planeFilteredColumn,map_mul,map_pow]
    congr 1
    · congr 1; ext t; simp [coeff_map]
    · ext t; simp [L,coeff_map]
  have contact (idx : Fin 3 ↪ Fin 5) : ∀ v∈pairedRelationLimits (windowClearedEquation leftDegree rightDegree (θ ∘ idx)) S,
      ∃ m,Finsupp.weight weight m≤D₀ ∧ v m≠0 := by
    rw [show S=_ from rfl,pairedRelationLimitsClosure]
    exact orders (θ ∘ idx) W (fun _ h => h)
  choose E ep estimates using fun idx => planeFullFilteredSectionDeterminant θ idx j₀ (distinct.ne ne) order ctr scl L Q S compact R weight
    (fun j => by cases j <;> dsimp [R] <;> positivity) (fun j => by cases j <;> assumption)
    δ (lt_min (by positivity) (by norm_num)) l b leftDegree rightDegree (fun p _ j => spec p j ▸ degree j)
    (fun p _ => windowEquationFamilyDegree 2 leftDegree rightDegree p) D₀ positive (contact idx)
  let seed : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  have cap (idx) := single_le_sum (f := E) (fun j _ => (ep j).le) (mem_univ idx)
  refine ⟨∑ i,E i,(ep seed).trans_le (cap seed),?_⟩
  intro X hx mesh size F _ _ D roots m V base balanced pts cells times points
  subst θ
  let a (y) := U.mulVec (integralDirection y)
  let center (j : Fin 2) := a base (m.idx j.succ)/a base (m.idx 0)
  let scale : ℂ := ((X^(-ξ):ℝ):ℂ)
  let p := windowEquationParameter (l := leftDegree) (s := rightDegree) m.P scale center
  have sample (i j) := chart (m.idx (Fin.succ j)) (m.idx 0) (pts i).left base (pts i).leftBalance balanced mesh X w hx size (cells i)
  have xp := zero_lt_one.trans_le hx
  have sc : ‖scale‖≤H := by
    rw [show ‖scale‖=X^(-ξ) from (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.rpow_nonneg xp.le _))]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr left)).trans (le_max_left ..)
  have bs (j) := ((sample ⟨0,nonempty⟩ j).2.1).trans (le_max_right 1 (B^2))
  have lower (j) : 1/H≤‖center j‖ := by
    have h := (div_le_div₀ (norm_nonneg _) (balanced.conjugate (m.idx j.succ)).1
      (ip.trans_le (balanced.conjugate (m.idx 0)).1) (balanced.conjugate (m.idx 0)).2)
    change 1/H≤‖_/_‖
    rw [norm_div]
    exact (one_div_le_one_div_of_le (sq_pos_of_pos bp) (le_max_right ..)).trans
      (by simpa only [show 1/B^2=(1/B)/B by ring] using h)
  have dg : bidegree m.P leftDegree rightDegree := m.sectionEq.1
  have nz : m.P≠0 := fun v => m.sectionEq.2.1 (v ▸ Ideal.zero_mem _)
  have mem : p∈S := subset_closure ⟨(m.P,scale,center),⟨dg,nz,sc,fun j => ⟨lower j,bs j⟩⟩,rfl⟩
  obtain ⟨κ,kn,pol⟩ := (windowEquationEncoding m.P dg nz scale center H (le_max_left ..) sc bs).2
  have actual : map (eval p) Q=C κ*m.P := pol
  have degreeQ := windowEquationFamilyDegree 2 leftDegree rightDegree p
  have vn : eval p scl≠0 := by
    rw [show eval p scl=scale from eval_X ..]; dsimp only [scale]; exact_mod_cast (Real.rpow_pos_of_pos xp (-ξ)).ne'
  have nonzero := pairedTaylorRelationNonzero D.θ m.idx 1 (D.distinct.ne (m.idx.injective.ne (by decide))) ctr scl Q p vn degreeQ
    (by rw [actual,Ideal.unit_mul_mem_iff_mem _ (kn.isUnit.map C)]; exact m.sectionEq.2.1)
  let v (i : Fin ℓ) : Option (Fin 2) → ℂ := Option.elim' ((X^ξ*(pts i).z:ℝ):ℂ)
    (fun j => a (pts i).left (m.idx j.succ)/a (pts i).left (m.idx 0)-center j)
  have space (i j) : ‖v i (some j)‖≤(B^2*C₀)*X^(-w) := by
    obtain ⟨u,rep,small⟩ := (sample i j).2.2
    change ‖_ - center j‖≤_
    rw [rep,show a base (m.idx j.succ)/a base (m.idx 0)*(1+u)-center j=center j*u from by dsimp [center]; ring,norm_mul,mul_assoc]
    exact mul_le_mul (sample i j).2.1 small (norm_nonneg _) (sq_nonneg _)
  have box (i j) : ‖v i j‖≤R j*X^(-weight j) := by
    cases j with
    | some j => exact space i j
    | none =>
      change ‖((X^ξ*(pts i).z:ℝ):ℂ)‖≤1*X^(-z)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg xp.le _) (times i).1),one_mul,
        show -z=ξ-1 by dsimp [z]; ring,Real.rpow_sub xp,Real.rpow_one,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (times i).2 (Real.rpow_nonneg xp.le _)
  let t (i) : Fin 3 → ℂ := ![eval p (ctr 0)+v i (some 0),eval p (ctr 1)+v i (some 1),eval p scl*v i none]
  have args (i) : t i=![a (pts i).left (m.idx 1)/a (pts i).left (m.idx 0),
      a (pts i).left (m.idx 2)/a (pts i).left (m.idx 0),((pts i).z:ℂ)] := by
    have time : scale*((X^ξ*(pts i).z:ℝ):ℂ)=((pts i).z:ℂ) := by
      dsimp only [scale]; norm_cast; rw [←mul_assoc,←Real.rpow_add xp,neg_add_cancel,Real.rpow_zero,one_mul]
    simp only [Complex.ofReal_mul] at time
    funext j; fin_cases j <;> simp [t,ctr,scl,windowEquationParameter,p,v,time]
  have original i := planeChartSampleRatios D m.idx m.chart m.coordinates bound (pts i) (points i)
  let ab i := planeChartRatios m.chart D.θ (t i)
  have abEq (i) : ab i = (directionRatios U (integralDirection (pts i).left),directionRatios V (integralDirection (pts i).right)) := by
    dsimp only [ab]; rw [args]; exact (original i).2.2
  have relation (i) : eval (Sum.elim ((ab i).1 ∘ m.idx) ((ab i).2 ∘ m.idx)) (map (eval p) Q)=0 := by
    rw [abEq,actual,map_mul]
    apply mul_eq_zero_of_right
    let ai := a (pts i).left
    let bi := V.mulVec (integralDirection (pts i).right)
    have van := projectedSectionAtPoint D m.idx m.P m.sectionEq ai bi (points i)
    have res := scaleGridSection m.P leftDegree rightDegree dg (ai ∘ m.idx) (bi ∘ m.idx) (ai 0)⁻¹ (bi 0)⁻¹
    rw [van,mul_zero] at res
    simpa only [Function.comp_def,directionRatios,div_eq_inv_mul,ai,bi,a] using res
  have low (i j) : δ≤‖planeChartLinear m.chart (t i) j‖ := by
    rw [args]; exact (min_le_left ..).trans ((original i).2.1 j).1
  have root (i) : δ≤‖1-D.θ 0*(t i) 2‖ := by rw [args]; exact (min_le_right ..).trans (pts i).rootDenominator
  have axis (i) : (ab i).2 (m.idx 0)≠0 := by
    rw [abEq]
    exact div_ne_zero (norm_pos_iff.mp (ip.trans_le ((pts i).rightBalance.conjugate _).1))
      (norm_pos_iff.mp (ip.trans_le ((pts i).rightBalance.conjugate _).1))
  have est := estimates m.idx X hx p mem nonzero m.chart m.bounded m.identity v box low root axis relation
  have entry (i j) : eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (planeFilteredColumn D.θ j₀ (order j) (L j)))=
      pairedTaylorValue (pts i) (Function.Embedding.refl _) (pairedBoundarySection D.θ 0 j₀^(order j)*P j) := by
    rw [abEq,spec]; rfl
  change ‖(Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) _).det‖ ≤ _ at est
  have factor : (∏ j, ‖(eval p scl)^(order j)‖)=X^(-ξ*(∑ j,order j : ℕ)) := by
    rw [show eval p scl=scale from eval_X ..]
    simp only [scale,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos xp _),
      Nat.cast_sum,mul_sum,Real.rpow_sum_of_pos xp,Real.rpow_mul_natCast xp.le]
  have prod : 2*(∏ j,weight j)=2*z*w^2 := by rw [Fintype.prod_option,Fin.prod_univ_two]; dsimp [weight]; ring
  have sum : (∑ j,weight j)=z+2*w := by rw [Fintype.sum_option,Fin.sum_univ_two]; dsimp [weight]; ring
  simp only [entry,factor,prod,sum] at est
  rw [neg_add,← neg_mul,Real.rpow_add xp]
  calc
    _ ≤ X^(-ξ*(∑ j,order j : ℕ))*E m.idx*X^(-saving) := est
    _ = E m.idx*(X^(-ξ*(∑ j,order j : ℕ))*X^(-saving)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cap _) (by positivity)

/-- The sharp projected relation for each fixed row gives its determinant
bound on all five filtered pairs. The constant precedes the actual plane
chart, equation, integral cell, branch and sample. -/
theorem planeProjectedFilteredGrid {ℓ : ℕ} (nonempty : 0<ℓ) (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (B : ℝ) (bound : 1≤B) (U : Matrix (Fin 5) (Fin 5) ℂ)
    (j₀ : Fin 5) (ne : (0:Fin 5)≠j₀) (order : Fin ℓ → ℕ) (P : Fin ℓ → BiPoly 5)
    (l b : ℕ) (degree : ∀ j,bidegree (pairedBoundarySection θ 0 j₀^(order j)*P j) l b)
    (leftDegree : ℕ) (w ξ D₀ : ℝ) (wp : 0<w) (left : 0≤ξ) (right : ξ<1)
    (row : planeProjectedRow leftDegree w (1-ξ) D₀) :
    let z := 1-ξ
    let c := D₀/(2*z*w^2)
    let saving := (c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2)
    ∃ E : ℝ, 0<E ∧ ∀ X : ℝ, 1≤X → ∀ (mesh : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), D.θ=θ → ∀ m : PlaneBranchPencilModel D, m.l=leftDegree →
      ∀ (V : Matrix (Fin 5) (Fin 5) ℂ) (base : Fin 4 → ℝ), BalancedDirection U B base →
      ∀ pts : Fin ℓ → PairedDirectionPoint U V D.θ B,
        (∀ i,directionGridCell mesh (pts i).left=directionGridCell mesh base) →
        (∀ i,0≤(pts i).z ∧ (pts i).z≤1/X) →
        (∀ i,Sum.elim (U.mulVec (integralDirection (pts i).left)) (V.mulVec (integralDirection (pts i).right))
          ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) →
        ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _) (pairedBoundarySection θ 0 j₀^(order j)*P j)).det‖ ≤
          E*X^(-(ξ*(∑ j,order j : ℕ)+saving)) := by
  intro z c saving
  have positive : 0<D₀ := by
    rcases row with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> positivity
  obtain ⟨E,ep,estimates⟩ := planePairedFilteredGrid.{u} nonempty θ distinct B bound U j₀ ne order P l b degree
    leftDegree 1 w ξ D₀ wp left right positive
    (fun roots W data => planeProjectedWindowWeights leftDegree w (1-ξ) D₀ wp.le row roots _ (le_max_left ..) W data)
  refine ⟨E,ep,?_⟩
  intro X hx mesh size F _ _ D roots m eqn
  let ch : PlaneSectionChart D leftDegree 1 :=
    ⟨m.idx,m.chart,m.identity,m.bounded,fun i => by
      simpa [planeCoordinateForm,Algebra.smul_def] using m.coordinates i,
      m.P,eqn ▸ m.sectionEq.1⟩
  exact estimates X hx mesh size F D roots ch

end
end SquareFreeQuintic
