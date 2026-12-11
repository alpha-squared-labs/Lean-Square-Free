/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneUnitSamples
public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticDeterminant
public import SquareFreeQuintic.Determinant.Taylor.PairedTaylor

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section
universe u
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem relativeCenter (A : Matrix (Fin 5) (Fin 3) ℂ) (small : ∀ i j, ‖A i j‖≤1)
    (s v : Fin 2 → ℂ) (z : ℂ) (M r : ℝ) (mp : 0<M) (half : r≤1/2)
    (loss : 2*(2*M^2)*r≤(1/M^2)/2) (box : ∀ j, ‖v j‖≤r)
    (upper : ∀ j, ‖s j*(1+v j)‖≤M^2)
    (lower : ∀ i,1/M^2≤‖planeChartLinear A ![s 0*(1+v 0),s 1*(1+v 1),z] i‖) :
    (∀ j, ‖s j‖≤2*M^2) ∧ ∀ i,(1/M^2)/2 ≤ ‖planeChartLinear A ![s 0,s 1,0] i‖ := by
  have bs (j) : ‖s j‖≤2*M^2 := by
    have tri := norm_sub_le ((1:ℂ)+v j) (v j)
    rw [add_sub_cancel_right,norm_one] at tri
    have low : 1/2≤‖1+v j‖ := by linarith [box j]
    have h := upper j
    rw [norm_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left low (norm_nonneg (s j))]
  refine ⟨bs,fun i => ?_⟩
  let t : Fin 3 → ℂ := ![s 0*(1+v 0),s 1*(1+v 1),z]
  let origin : Fin 3 → ℂ := ![s 0,s 1,0]
  have diff : planeChartLinear A t i-planeChartLinear A origin i=
      A i 1*s 0*v 0+A i 2*s 1*v 1 := by simp [planeChartLinear,t,origin]; ring
  have err (k : Fin 3) (j : Fin 2) : ‖A i k*s j*v j‖≤(2*M^2)*r := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul ((mul_le_mul (small i k) (bs j) (norm_nonneg _) zero_le_one).trans (one_mul _).le)
      (box j) (norm_nonneg _) (by positivity)
  have triangle := norm_sub_norm_le (planeChartLinear A t i) (planeChartLinear A origin i)
  rw [diff] at triangle
  have sub := (norm_add_le (A i 1*s 0*v 0) (A i 2*s 1*v 1)).trans (add_le_add (err 1 0) (err 2 1))
  change _ ≤ ‖planeChartLinear A origin i‖
  have lo : 1/M^2 ≤ ‖planeChartLinear A t i‖ := lower i
  linarith

/-- Exceptional quartic row. The constant and relative box radius are uniform
before choosing the branch, its pencil, the center and the samples. The
left and right columns are the actual paired direction coordinates. -/
theorem planeUnitQuarticFilteredDeterminant {π : Type*} {ℓ : ℕ} (nonempty : 0<ℓ) (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (j₀ : Fin 5) (ne : (0:Fin 5)≠j₀) (order : Fin ℓ → ℕ) (M : ℝ) (balanced : 1≤M)
    (center : Fin 2 → MvPolynomial π ℂ) (scale : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (l b : ℕ)
    (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (planeFilteredColumn θ j₀ (order j) (P j))).support →
      (∑ i,m (.inl i))=l ∧ (∑ i,m (.inr i))=b)
    (w z : ℝ) (sw : 0<w) (tz : 0<z) :
    let weight : Option (Fin 2) → ℝ := Option.elim' z (fun _ => w)
    let c := (z+3*w)/(2*z*w^2)
    ∃ r E : ℝ, 0<r ∧ 0<E ∧ ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), D.θ=θ → fullProjections D 2 →
      ∀ m : PlaneBranchPencilModel D, m.l=4 → 2 ≤ m.v → ∀ X : ℝ, 1≤X → ∀ p ∈ S,
      ∀ (U V : Matrix (Fin 5) (Fin 5) ℂ) (pts : Fin ℓ → PairedDirectionPoint U V D.θ M)
        (v : Fin ℓ → Option (Fin 2) → ℂ),
      let a (i) := U.mulVec (integralDirection (pts i).left)
      let b' (i) := V.mulVec (integralDirection (pts i).right)
      (∀ i,Sum.elim (a i) (b' i) ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) →
      (∀ i j,a i (m.idx j.succ)/a i (m.idx 0)=eval p (center j)*(1+v i (some j))) →
      (∀ i,((pts i).z : ℂ)=eval p scale*v i none) →
      (∀ i j, ‖v i j‖≤Option.elim' (1/2) (fun _ => r) j*X^(-weight j)) →
      ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _) (map (eval p) (planeFilteredColumn θ j₀ (order j) (P j)))).det‖ ≤
        (∏ j,‖(eval p scale)^(order j)‖)*E*X^(-((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))) := by
  intro weight c
  let B := 2*M^2
  let δ := min ((1/M^2)/2) (1/2)
  let R := B/δ
  let rr := 1/(8*(1+4*R+2*R^2))
  let r := min rr (min (1/2) (((1/M^2)/2)/(2*B)))
  have mp := zero_lt_one.trans_le balanced
  have bp : 0<B := by dsimp [B]; positivity
  have dp : 0<δ := lt_min (by positivity) (by norm_num)
  have rn : 0≤R := div_nonneg bp.le dp.le
  have rp : 0<r := lt_min (by dsimp [rr]; positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨E,ep,estimate⟩ := planeQuarticFilteredSectionDeterminant θ distinct j₀ ne order center scale P S compact l b degree δ B w z dp bp.le sw tz
  refine ⟨r,E,rp,ep,?_⟩
  intro F _ _ D roots full m quartic high X hx p hp U V pts v a b' point spatial time box
  subst θ
  let s (j) := eval p (center j)
  let t (i) : Fin 3 → ℂ := ![s 0*(1+v i (some 0)),s 1*(1+v i (some 1)),eval p scale*v i none]
  have args (i) : t i = ![a i (m.idx 1)/a i (m.idx 0),a i (m.idx 2)/a i (m.idx 0),((pts i).z : ℂ)] := by
    funext j
    fin_cases j
    · exact (spatial i 0).symm
    · exact (spatial i 1).symm
    · exact (time i).symm
  have sample i := planeUnitBranchSample D m balanced (pts i) (point i)
  have lo (i j) : 1/M^2 ≤ ‖planeChartLinear m.chart (t i) j‖ := args i ▸ ((sample i).2.1 j).1
  let i₀ : Fin ℓ := ⟨0,nonempty⟩
  have upper (j : Fin 2) : ‖s j*(1+v i₀ (some j))‖≤M^2 := by
    rw [← spatial]
    rw [← (sample i₀).1]
    exact ((sample i₀).2.1 _).2
  have offset (j) : ‖v i₀ (some j)‖≤r := (box i₀ (some j)).trans
    (mul_le_of_le_one_right rp.le (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr sw.le)))
  have loss : 2*B*r≤(1/M^2)/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0<2*B)).mp ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨centers,axes⟩ := relativeCenter m.chart m.bounded s (fun j => v i₀ (some j)) _ M r mp
    ((min_le_right ..).trans (min_le_left ..)) loss offset upper (lo i₀)
  obtain ⟨g8,v2,_⟩ := planeUnitBranchQuartic D full m quartic high
  have power (i) : (planeCoordinateForm m.chart i)^2 ∣ m.N-C (D.θ i)*m.L :=
    ⟨m.Q i,by rw [←m.root,v2]⟩
  have upperDet := estimate X hx p hp m.chart m.idx m.identity m.bounded m.N m.L
    (g8 ▸ m.numeratorDegree) (g8 ▸ m.denominatorDegree) (fun e => m.denominator (by rw [e,map_zero]))
    m.prime m.separate m.position power centers (fun i => (min_le_left ..).trans (axes i)) v
  have result := upperDet (fun i j => (box i j).trans (mul_le_mul_of_nonneg_right
    (show Option.elim' (1/2:ℝ) (fun _ : Fin 2 => r) j≤Option.elim' (1/2) (fun _ => rr) j by
      cases j <;> first | rfl | exact min_le_left ..) (Real.rpow_nonneg (zero_le_one.trans hx) _)))
    (fun i j => (min_le_left ..).trans ((by linarith [show 0≤1/M^2 by positivity] : (1/M^2)/2≤1/M^2).trans (lo i j)))
    (fun i => by change δ≤‖1-D.θ 0*t i 2‖; rw [args]; exact (min_le_right ..).trans (pts i).rootDenominator)
    (fun i => by change eval ![1,t i 0,t i 1] m.L=t i 2*eval ![1,t i 0,t i 1] m.N; rw [args]; exact (sample i).2.2.2)
  let ab i := planeChartRatios m.chart D.θ (t i)
  have entry (i j) : eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (planeFilteredColumn D.θ j₀ (order j) (P j))) =
      pairedTaylorValue (pts i) (Function.Embedding.refl _) (map (eval p) (planeFilteredColumn D.θ j₀ (order j) (P j))) := by
    dsimp only [ab]; rw [args,(sample i).2.2.1]; rfl
  change ‖(Matrix.of fun i j => eval (Sum.elim (ab i).1 (ab i).2) (map (eval p) (planeFilteredColumn D.θ j₀ (order j) (P j)))).det‖ ≤ _ at result
  simpa only [entry] using result
/-- The unfiltered quartic determinant on the original branch samples. -/
theorem planeUnitQuarticDeterminant {π : Type*} {ℓ : ℕ} (nonempty : 0<ℓ) (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (M : ℝ) (balanced : 1≤M)
    (center : Fin 2 → MvPolynomial π ℂ) (scale : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (l b : ℕ)
    (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i,m (.inl i))=l ∧ (∑ i,m (.inr i))=b)
    (w z : ℝ) (sw : 0<w) (tz : 0<z) :
    let weight : Option (Fin 2) → ℝ := Option.elim' z (fun _ => w)
    let c := (z+3*w)/(2*z*w^2)
    ∃ r E : ℝ, 0<r ∧ 0<E ∧ ∀ (D : Branch K), D.θ=θ → fullProjections D 2 →
      ∀ m : PlaneBranchPencilModel D, m.l=4 → 2 ≤ m.v → ∀ X : ℝ, 1≤X → ∀ p ∈ S,
      ∀ (U V : Matrix (Fin 5) (Fin 5) ℂ) (pts : Fin ℓ → PairedDirectionPoint U V D.θ M)
        (v : Fin ℓ → Option (Fin 2) → ℂ),
      let a (i) := U.mulVec (integralDirection (pts i).left)
      let b' (i) := V.mulVec (integralDirection (pts i).right)
      (∀ i,Sum.elim (a i) (b' i) ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) →
      (∀ i j,a i (m.idx j.succ)/a i (m.idx 0)=eval p (center j)*(1+v i (some j))) →
      (∀ i,((pts i).z : ℂ)=eval p scale*v i none) →
      (∀ i j, ‖v i j‖≤Option.elim' (1/2) (fun _ => r) j*X^(-weight j)) →
      ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _) (map (eval p) (P j))).det‖ ≤
        E*X^(-((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))) := by
  let order (_ : Fin ℓ) := 0
  have deg (p) (hp : p∈S) (j) : bidegree (map (eval p) (planeFilteredColumn θ 1 (order j) (P j))) l b := by
    simpa only [bidegree,planeFilteredColumn,order,pow_zero,one_mul] using degree p hp j
  obtain ⟨r,E,rp,ep,use⟩ := planeUnitQuarticFilteredDeterminant nonempty θ distinct 1 (by decide) order M balanced center scale
    P S compact l b deg w z sw tz
  exact ⟨r,E,rp,ep,by simpa only [planeFilteredColumn,order,pow_zero,one_mul,norm_one,Finset.prod_const_one] using use K⟩

end
end SquareFreeQuintic
