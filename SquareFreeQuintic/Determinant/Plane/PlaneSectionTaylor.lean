/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneBranchCoordinates
public import SquareFreeQuintic.Determinant.Taylor.Relations.PairedRelationDeterminant

/-! Full five-pair section columns in the three variables of the plane chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
open scoped Classical
noncomputable section

/-- Denominator-cleared numerator of a full-coordinate section in the
centered three-variable chart. Matrix entries, centers, time scaling,
and section coefficients may all vary polynomially over the parameters. -/
def planeFullTaylorPolynomial {π : Type*} (θ : Fin 5 → ℂ)
    (L : Matrix (Fin 5) (Fin 3) (MvPolynomial π ℂ)) (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ)) :
    MvPolynomial (Option (Fin 2)) (MvPolynomial π ℂ) :=
  let u i := C (L i 0)+C (L i 1)*(C (center 0)+X (some 0))+C (L i 2)*(C (center 1)+X (some 1))
  let z := C s*X none
  let b i := (1-C (C (θ i))*z)*(u 0)^2*∏ j ∈ univ.erase i,(u j)^2
  eval₂ C (Sum.elim u b) P

/-- One scalar depending on the point and the bidegree clears every
column. The pivot of the selected triple may differ from global index zero. -/
theorem planeFullTaylorEvaluation {π : Type*} (θ : Fin 5 → ℂ)
    (L : Matrix (Fin 5) (Fin 3) (MvPolynomial π ℂ)) (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (p : π → ℂ) (v : Option (Fin 2) → ℂ) (l b : ℕ)
    (degree : ∀ m ∈ (map (eval p) P).support, (∑ i, m (.inl i))=l ∧ (∑ i, m (.inr i))=b) :
    let t : Fin 3 → ℂ := ![eval p (center 0)+v (some 0),eval p (center 1)+v (some 1),eval p s*v none]
    let A : Matrix (Fin 5) (Fin 3) ℂ := Matrix.of fun i j => eval p (L i j)
    let u := planeChartLinear A t
    let d := (1-θ 0*t 2)*∏ j,(u j)^2
    let ratios := planeChartRatios A θ t
    (∀ i, u i≠0) → (1-θ 0*t 2)≠0 →
      eval v (map (eval p) (planeFullTaylorPolynomial θ L center s P)) =
        (u 0)^l*d^b*eval (Sum.elim ratios.1 ratios.2) (map (eval p) P) := by
  intro t A u d ratios live den
  let φ := (eval v).comp (map (eval p))
  let U (i : Fin 5) : MvPolynomial (Option (Fin 2)) (MvPolynomial π ℂ) :=
    C (L i 0)+C (L i 1)*(C (center 0)+X (some 0))+C (L i 2)*(C (center 1)+X (some 1))
  let Y (i) := (1-C (C (θ i))*(C s*X none))*(U 0)^2*∏ j ∈ univ.erase i,(U j)^2
  have lin (i) : φ (U i)=u i := by simp [φ,U,u,planeChartLinear,A,t]
  have left (i) : φ (U i) = u 0 * ratios.1 i := by
    rw [lin]; change u i = u 0*(u i/u 0); field_simp [live]
  have right (i) : φ (Y i) = d*ratios.2 i := by
    simp only [Y,map_prod,map_pow,map_mul,map_one,map_sub,lin]
    change (1-φ (C (C (θ i)))*(φ (C s)*φ (X none)))*u 0^2*_ = (1-θ 0*t 2)*(∏ j,u j^2)*
      (((1-θ i*t 2)/(1-θ 0*t 2))*(u 0/u i)^2)
    simp only [show φ (C (C (θ i)))=θ i by simp [φ],show φ (C s)=eval p s by simp [φ],
      show φ (X none)=v none by simp [φ],show eval p s*v none=t 2 from rfl]
    rw [← mul_prod_erase univ (fun j => u j^2) (mem_univ i)]
    generalize hd : 1-θ 0*t 2 = h at den ⊢
    generalize 1-θ i*t 2 = f
    field_simp [den,live]
  change φ (eval₂Hom C (Sum.elim U Y) P) = _
  rw [map_eval₂Hom]
  have cf : φ.comp C=eval p := by ext j <;> simp [φ]
  have axes : (fun j => φ (Sum.elim U Y j)) = Sum.elim (fun i => u 0*ratios.1 i) (fun i => d*ratios.2 i) := by
    funext j
    cases j with | inl i => exact left i | inr i => exact right i
  rw [cf,axes,coe_eval₂Hom,eval₂_eq_eval_map]
  exact scaleGridSection _ l b degree ratios.1 ratios.2 (u 0) d

/-- Taylor bounds after extracting a parameter factor from each
denominator-cleared numerator on the plane. The same bounded row factor
works for all columns of the fixed bidegree. -/
theorem planeFactoredSectionTaylorRows {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ)
    (L : Matrix (Fin 5) (Fin 3) (MvPolynomial π ℂ)) (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : Option (Fin 2) → ℝ) (δ : ℝ) (pos : 0<δ)
    (l b : ℕ) (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i))=l ∧ (∑ i, m (.inr i))=b)
    (factor : Fin ℓ → MvPolynomial π ℂ) (Q : Fin ℓ → MvPolynomial (Option (Fin 2)) (MvPolynomial π ℂ))
    (split : ∀ j,planeFullTaylorPolynomial θ L center s (P j)=C (factor j)*Q j) :
    ∃ H K : ℝ, 0≤H ∧ 0<K ∧ ∀ p ∈ S, ∃ G : Fin ℓ → MvPowerSeries (Option (Fin 2)) ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m)≤H) ∧
      ∀ v : Option (Fin 2) → ℂ,
        let t : Fin 3 → ℂ := ![eval p (center 0)+v (some 0),eval p (center 1)+v (some 1),eval p s*v none]
        let A : Matrix (Fin 5) (Fin 3) ℂ := Matrix.of fun i j => eval p (L i j)
        let u := planeChartLinear A t
        let ratios := planeChartRatios A θ t
        (∀ i, δ ≤ ‖u i‖) → δ ≤ ‖1-θ 0*t 2‖ →
        ∃ row : ℂ, ‖row‖≤K ∧ ∀ j, eval (Sum.elim ratios.1 ratios.2) (map (eval p) (P j)) =
          row * (eval p (factor j) * ∑' m, taylorTerm (G j) v m) := by
  choose H nn bound using fun j => polynomialTaylorFamily (Q j) S compact R
  let k := δ^l*(δ*(δ^2)^5)^b
  have kp : 0<k := by dsimp [k]; positivity
  refine ⟨∑ j,H j,k⁻¹,sum_nonneg (fun j _ => nn j),inv_pos.mpr kp,?_⟩
  intro p hp
  let G (j) : MvPowerSeries (Option (Fin 2)) ℂ := (map (eval p) (Q j) : MvPolynomial _ ℂ)
  refine ⟨G,fun j => ⟨(bound j p hp).1,(bound j p hp).2.1.trans (single_le_sum (fun j _ => nn j) (mem_univ _))⟩,?_⟩
  intro v t A u ratios low root
  let d := (1-θ 0*t 2)*∏ j,u j^2
  let denominator := u 0^l*d^b
  have prod : (δ^2)^5 ≤ ∏ j, ‖u j‖^2 := by
    simpa using prod_le_prod₀ (s := (univ : Finset (Fin 5))) (fun _ _ => sq_nonneg δ)
      (fun j _ => pow_le_pow_left₀ pos.le (low j) 2)
  have dBound : δ*(δ^2)^5 ≤ ‖d‖ := by
    rw [show ‖d‖ = ‖1-θ 0*t 2‖*(∏ j,‖u j‖^2) by simp [d,norm_prod,norm_pow]]
    exact mul_le_mul root prod (by positivity) (norm_nonneg _)
  have nonzero : k ≤ ‖denominator‖ := by
    dsimp only [denominator,k]; rw [norm_mul,norm_pow,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ pos.le (low 0) l) (pow_le_pow_left₀ (by positivity) dBound b)
      (by positivity) (by positivity)
  refine ⟨denominator⁻¹,by rw [norm_inv]; exact inv_anti₀ kp nonzero,fun j => ?_⟩
  rw [(bound j p hp).2.2 v]
  have value := planeFullTaylorEvaluation θ L center s (P j) p v l b (degree p hp j)
    (fun i => norm_pos_iff.mp (pos.trans_le (low i))) (norm_pos_iff.mp (pos.trans_le root))
  rw [split j,map_mul,map_C,map_mul,eval_C] at value
  change _=denominator⁻¹*_
  rw [value,inv_mul_cancel_left₀ (norm_pos_iff.mp (kp.trans_le nonzero))]

/-- Uniform Taylor column and row bounds on the three-variable plane
chart, with all five original coordinate pairs in each column. -/
theorem planeFullSectionTaylorRows {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ)
    (L : Matrix (Fin 5) (Fin 3) (MvPolynomial π ℂ)) (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : Option (Fin 2) → ℝ) (δ : ℝ) (pos : 0<δ)
    (l b : ℕ) (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i))=l ∧ (∑ i, m (.inr i))=b) :
    ∃ H K : ℝ, 0≤H ∧ 0<K ∧ ∀ p ∈ S, ∃ G : Fin ℓ → MvPowerSeries (Option (Fin 2)) ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m)≤H) ∧
      ∀ v : Option (Fin 2) → ℂ,
        let t : Fin 3 → ℂ := ![eval p (center 0)+v (some 0),eval p (center 1)+v (some 1),eval p s*v none]
        let A : Matrix (Fin 5) (Fin 3) ℂ := Matrix.of fun i j => eval p (L i j)
        let u := planeChartLinear A t
        let ratios := planeChartRatios A θ t
        (∀ i, δ ≤ ‖u i‖) → δ ≤ ‖1-θ 0*t 2‖ →
        ∃ row : ℂ, ‖row‖≤K ∧ ∀ j, eval (Sum.elim ratios.1 ratios.2) (map (eval p) (P j)) =
          row * ∑' m, taylorTerm (G j) v m := by
  simpa only [map_one,one_mul] using planeFactoredSectionTaylorRows θ L center s P S compact R δ pos l b degree
    (fun _ => 1) (fun j => planeFullTaylorPolynomial θ L center s (P j)) (fun j => by simp)

/-- The coefficient mass and row bound are fixed before the moving
coordinate chart. The fifteen bounded entries are independent compact
parameters, so the choice of a maximum minor costs no uniformity. -/
theorem planeMovingSectionTaylorRows {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ)
    (center : Fin 2 → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : Option (Fin 2) → ℝ) (δ : ℝ) (pos : 0<δ)
    (l b : ℕ) (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i))=l ∧ (∑ i, m (.inr i))=b) :
    ∃ H K : ℝ, 0≤H ∧ 0<K ∧ ∀ p ∈ S, ∀ A : Matrix (Fin 5) (Fin 3) ℂ, (∀ i j, ‖A i j‖≤1) →
      ∃ G : Fin ℓ → MvPowerSeries (Option (Fin 2)) ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m)≤H) ∧
      ∀ v : Option (Fin 2) → ℂ,
        let t : Fin 3 → ℂ := ![eval p (center 0)+v (some 0),eval p (center 1)+v (some 1),eval p s*v none]
        let u := planeChartLinear A t
        let ratios := planeChartRatios A θ t
        (∀ i, δ ≤ ‖u i‖) → δ ≤ ‖1-θ 0*t 2‖ →
        ∃ row : ℂ, ‖row‖≤K ∧ ∀ j, eval (Sum.elim ratios.1 ratios.2) (map (eval p) (P j)) =
          row * ∑' m, taylorTerm (G j) v m := by
  let I := Fin 5 × Fin 3
  let joint (pair : (π → ℂ) × (I → ℂ)) : π ⊕ I → ℂ := Sum.elim pair.1 pair.2
  let T := joint '' (S ×ˢ Metric.closedBall (0 : I → ℂ) 1)
  have cont : Continuous joint := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  have compact' : IsCompact T := (compact.prod (isCompact_closedBall ..)).image cont
  let liftP := (rename (Sum.inl : π → π ⊕ I) (R := ℂ)).toRingHom
  let L : Matrix (Fin 5) (Fin 3) (MvPolynomial (π ⊕ I) ℂ) := Matrix.of fun i j => X (.inr (i,j))
  have spec (p : π → ℂ) (y : I → ℂ) : (eval (joint (p,y))).comp liftP = eval p := by
    ext i <;> simp [joint,liftP]
  have deg (q) (mem : q∈T) (j) :
      ∀ m ∈ (map (eval q) (map liftP (P j))).support, (∑ i,m (.inl i))=l ∧ (∑ i,m (.inr i))=b := by
    obtain ⟨⟨p,y⟩,hp,rfl⟩ := mem
    rw [MvPolynomial.map_map,spec]
    exact degree p hp.1 j
  obtain ⟨H,K,hn,kp,rows⟩ := planeFullSectionTaylorRows θ L (liftP ∘ center) (liftP s)
    (fun j => map liftP (P j)) T compact' R δ pos l b deg
  refine ⟨H,K,hn,kp,?_⟩
  intro p hp A coeff
  let y (i : I) := A i.1 i.2
  let q := joint (p,y)
  have mem : q∈T := by
    refine ⟨(p,y),⟨hp,?_⟩,rfl⟩
    simpa using (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr (fun i : I => coeff i.1 i.2)
  obtain ⟨G,cols,use⟩ := rows q mem
  refine ⟨G,cols,?_⟩
  have cf (g : MvPolynomial π ℂ) : eval q (liftP g) = eval p g := DFunLike.congr_fun (spec p y) g
  have mat : (Matrix.of fun i j => eval q (L i j)) = A := by ext i j; simp [q,joint,y,L]
  simpa only [Function.comp_apply,cf,mat,MvPolynomial.map_map,show (eval q).comp liftP=eval p from spec p y] using use

end
end SquareFreeQuintic
