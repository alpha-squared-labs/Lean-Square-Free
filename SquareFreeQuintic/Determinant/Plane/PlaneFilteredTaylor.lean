/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.PlaneSectionTaylor
public import SquareFreeQuintic.Determinant.Taylor.PairedFiltration

/-! The boundary filtration on the full five-coordinate plane series. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset
noncomputable section

/-- A full five-coordinate column with its specified power of the
boundary section and residual polynomial. -/
def planeFilteredColumn {π : Type*} (θ : Fin 5 → ℂ) (j : Fin 5) (k : ℕ)
    (P : MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ)) :=
  (map (C : ℂ →+* MvPolynomial π ℂ) (pairedBoundarySection θ 0 j))^k * P

/-- In the plane chart the common boundary factor after removing the time
scale contains the square of the global zeroth linear form, even when
the pivot of the chosen three-coordinate chart has a different index. -/
def planeFullBoundaryResidual {π : Type*} (L : Matrix (Fin 5) (Fin 3) (MvPolynomial π ℂ))
    (center : Fin 2 → MvPolynomial π ℂ) : MvPolynomial (Option (Fin 2)) (MvPolynomial π ℂ) :=
  let u i := C (L i 0)+C (L i 1)*(C (center 0)+X (some 0))+C (L i 2)*(C (center 1)+X (some 1))
  X none*(u 0)^2*∏ i,(u i)^2

/-- Exact extraction of the time scale from each filtration factor
in the denominator-cleared full-coordinate Taylor column. -/
theorem planeFullFilteredTaylor {π : Type*} (θ : Fin 5 → ℂ) (j : Fin 5) (different : θ 0≠θ j)
    (L : Matrix (Fin 5) (Fin 3) (MvPolynomial π ℂ)) (center : Fin 2 → MvPolynomial π ℂ)
    (s : MvPolynomial π ℂ) (P : MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ)) (k : ℕ) :
    let F := map (C : ℂ →+* MvPolynomial π ℂ) (pairedBoundarySection θ 0 j)
    planeFullTaylorPolynomial θ L center s (F^k*P) =
      (C s)^k*(planeFullBoundaryResidual L center^k*planeFullTaylorPolynomial θ L center s P) := by
  intro F
  let u (i : Fin 5) : MvPolynomial (Option (Fin 2)) (MvPolynomial π ℂ) :=
    C (L i 0)+C (L i 1)*(C (center 0)+X (some 0))+C (L i 2)*(C (center 1)+X (some 1))
  let z : MvPolynomial (Option (Fin 2)) (MvPolynomial π ℂ) := C s*X none
  let y (i : Fin 5) := (1-C (C (θ i))*z)*(u 0)^2*∏ h ∈ univ.erase i,(u h)^2
  let φ := eval₂Hom C (Sum.elim u y)
  let U := (u 0)^2*∏ i,(u i)^2
  have coord (i) : φ (map (C : ℂ →+* MvPolynomial π ℂ) (productCoordinate i)) =
      (1-C (C (θ i))*z)*U := by
    simp only [productCoordinate,map_mul,map_pow,map_X,φ,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr]
    dsimp only [U,y]
    rw [← mul_prod_erase univ (fun h => (u h)^2) (mem_univ i)]
    ring
  have inv : C (C (θ 0-θ j)⁻¹)*(C (C (θ 0))-C (C (θ j))) =
      (1 : MvPolynomial (Option (Fin 2)) (MvPolynomial π ℂ)) := by
    rw [←map_sub,←map_sub,←map_mul,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr different),map_one,map_one]
  have boundary : φ F=C s*planeFullBoundaryResidual L center := by
    dsimp only [F,pairedBoundarySection]
    rw [map_mul,map_sub,map_mul,map_sub,coord,coord]
    simp only [map_C,φ,eval₂Hom_C]
    calc
      _ = (C (C (θ 0-θ j)⁻¹)*(C (C (θ 0))-C (C (θ j))))*(z*U) := by ring
      _ = _ := by rw [inv,one_mul]; dsimp only [z,U,planeFullBoundaryResidual,u]; ring
  change φ (F^k*P)=(C s)^k*(planeFullBoundaryResidual L center^k*φ P)
  rw [map_mul,map_pow,boundary,mul_pow,mul_assoc]


/-- After removing the time power in each column, the complete plane
chart still has uniformly bounded Taylor coefficients over every bounded
moving plane and center. -/
theorem planeMovingFilteredSectionTaylorRows {π : Type*} {ℓ : ℕ} (θ : Fin 5 → ℂ)
    (j₀ : Fin 5) (different : θ 0≠θ j₀) (k : Fin ℓ → ℕ)
    (center : Fin 2 → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : Option (Fin 2) → ℝ) (δ : ℝ) (pos : 0<δ)
    (l b : ℕ) :
    let F := fun j => planeFilteredColumn θ j₀ (k j) (P j)
    (∀ p ∈ S, ∀ j, bidegree (map (eval p) (F j)) l b) →
    ∃ H K : ℝ, 0≤H ∧ 0<K ∧ ∀ p ∈ S, ∀ A : Matrix (Fin 5) (Fin 3) ℂ, (∀ i j, ‖A i j‖≤1) →
      ∃ G : Fin ℓ → MvPowerSeries (Option (Fin 2)) ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m)≤H) ∧
      ∀ v : Option (Fin 2) → ℂ,
        let t : Fin 3 → ℂ := ![eval p (center 0)+v (some 0),eval p (center 1)+v (some 1),eval p s*v none]
        let u := planeChartLinear A t
        let ratios := planeChartRatios A θ t
        (∀ i, δ ≤ ‖u i‖) → δ ≤ ‖1-θ 0*t 2‖ →
        ∃ row : ℂ, ‖row‖≤K ∧ ∀ j, eval (Sum.elim ratios.1 ratios.2) (map (eval p) (F j)) =
          row * ((eval p s)^(k j)*∑' m, taylorTerm (G j) v m) := by
  intro F degree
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
      ∀ m ∈ (map (eval q) (map liftP (F j))).support, (∑ i,m (.inl i))=l ∧ (∑ i,m (.inr i))=b := by
    obtain ⟨⟨p,y⟩,hp,rfl⟩ := mem
    rw [MvPolynomial.map_map,spec]
    exact degree p hp.1 j
  let residual j := planeFullBoundaryResidual L (liftP ∘ center)^(k j)*
    planeFullTaylorPolynomial θ L (liftP ∘ center) (liftP s) (map liftP (P j))
  have split (j) : planeFullTaylorPolynomial θ L (liftP ∘ center) (liftP s) (map liftP (F j)) =
      C ((liftP s)^(k j))*residual j := by
    have scalar : liftP.comp (C : ℂ →+* MvPolynomial π ℂ)=C := by ext c; simp [liftP]
    simp only [F,planeFilteredColumn,map_mul,map_pow,MvPolynomial.map_map,scalar]
    exact planeFullFilteredTaylor θ j₀ different L (liftP ∘ center) (liftP s) _ _
  obtain ⟨H,K,hn,kp,rows⟩ := planeFactoredSectionTaylorRows θ L (liftP ∘ center) (liftP s)
    (fun j => map liftP (F j)) T compact' R δ pos l b deg (fun j => (liftP s)^(k j)) residual split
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
  simpa only [Function.comp_apply,map_pow,cf,mat,MvPolynomial.map_map,show (eval q).comp liftP=eval p from spec p y] using use

end
end SquareFreeQuintic
