/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.GridBlockPatch
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PatchBounds

/-! The integral obstruction of a smooth projected chart on the original box. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

private theorem projectedMinorValue {F : Type} [Field F] (P : IntegerPatch 4)
    (v : Fin 4 ↪ Fin 8) (z : Fin 8 → F) :
    (gridChartJacobian (fun i => rename v (P.equations i)) (v ∘ Subtype.val) z).det =
      eval (z ∘ v) (MvPolynomial.map (Int.castRingHom F) P.minor) := by
  rw [map_integer_minor]
  let M : Matrix ↥(P.freeᶜ) ↥(P.freeᶜ) (MvPolynomial (Fin 4) F) :=
    Matrix.of fun i j => pderiv j.val (MvPolynomial.map (Int.castRingHom F) (P.equations i))
  change _ = (eval (z ∘ v)) M.det
  refine Eq.trans ?_ ((eval (z ∘ v)).map_det M).symm
  apply congrArg Matrix.det
  ext i j
  simp only [gridChartJacobian,M,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Function.comp_apply]
  rw [map_rename,pderiv_rename v.injective,eval_rename]

/-- Away from a prime divisor of the obstruction, both original axes are
units and the projected patch has the same vanishing and smoothness tests. -/
def gridProjectedGoodAt (P : IntegerPatch 4) (v : Fin 4 ↪ Fin 8)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (u : PrimitiveGridBlock × PrimitiveGridBlock)
    (p : ℕ) [Fact p.Prime] : Prop :=
  gridResidueVector p u.1 a ≠ 0 ∧ gridResidueVector p u.2 b ≠ 0 ∧
    (∀ i, eval (gridAffineRatios vars a b u ∘ v)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (P.equations i)) = 0) ∧
    eval (gridAffineRatios vars a b u ∘ v) (MvPolynomial.map (Int.castRingHom (ZMod p)) P.minor) ≠ 0

/-- Clear the equations and the nonzero minor at the original point.
This also applies to a patch on a proper closed stratum of the projection. -/
theorem boundedGridProjectedPointObstruction (D : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∃ B : ℕ, ∀ (P : IntegerPatch 4) (v : Fin 4 ↪ Fin 8)
      (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
      (u : PrimitiveGridBlock × PrimitiveGridBlock) (H : ℝ),
      1≤H → P.Bounded D H →
      (∀ i, eval (gridAffineRatios vars a b u ∘ v)
        (MvPolynomial.map (Int.castRingHom ℂ) (P.equations i)) = 0) →
      eval (gridAffineRatios vars a b u ∘ v) (MvPolynomial.map (Int.castRingHom ℂ) P.minor) ≠ 0 →
      u.1.val a≠0 ∧ u.2.val b≠0 →
      (∀ j, |(u.1.val j:ℝ)|≤H ∧ |(u.2.val j:ℝ)|≤H) →
      ∃ e : ℤ, e≠0 ∧ |(e:ℝ)|≤C*H^B ∧
        ∀ p : ℕ, ∀ [Fact p.Prime], ¬(p:ℤ)∣e → gridProjectedGoodAt P v vars a b u p := by
  classical
  let S := Fin (D+1) × Fin 5
  let width (n : ℕ) := (n+4).choose 4
  let c (n k : ℕ) : ℝ := k.factorial * (((n+8).choose 8:ℝ)*(n*kernelHeightConstant (width n)))^k
  let power (n k : ℕ) := 2+(2*n*(width n+1)+2*n)*k
  let C := 1+∑ s : S,c s.1.val s.2.val
  let B := ∑ s : S,power s.1.val s.2.val
  have nonneg (n k : ℕ) : 0≤c n k := by unfold c kernelHeightConstant; positivity
  have hC : 1≤C := le_add_of_nonneg_right (sum_nonneg (fun _ _ => nonneg _ _))
  refine ⟨C,hC,B,?_⟩
  intro P v vars a b u H hH bounded eqs smooth axes size
  obtain ⟨d,dD,degree,coeff⟩ := bounded
  let k := Fintype.card ↥(P.freeᶜ)
  have k4 : k≤4 := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin 4 => i∈P.freeᶜ)
  let s : S := (⟨d,by omega⟩,⟨k,by omega⟩)
  have cC : c d k≤C := (single_le_sum (f := fun s : S => c s.1.val s.2.val)
    (fun _ _ => nonneg _ _) (mem_univ s)).trans (by dsimp [C]; linarith)
  have pB : power d k≤B := single_le_sum (f := fun s : S => power s.1.val s.2.val)
    (fun _ _ => Nat.zero_le _) (mem_univ s)
  let G (i : ↥(P.freeᶜ)) := rename v (P.equations i)
  let L := integralKernelHeight (width d) (H^d)
  have L0 : 0≤L := by unfold L integralKernelHeight; positivity
  have dG (i) : (G i).totalDegree≤d := (totalDegree_rename_le _ _).trans (degree i)
  have cG (i m) : |((G i).coeff m : ℝ)|≤L := by
    by_cases z : (G i).coeff m=0
    · simp [z,L0]
    have inside := mem_support_iff.mpr z
    change m∈(rename v (P.equations i)).support at inside
    rw [support_rename_of_injective v.injective] at inside
    obtain ⟨n,_,rfl⟩ := mem_image.mp inside
    simpa only [G,coeff_rename_mapDomain _ v.injective] using coeff i n
  have root (i) : eval (gridAffineRatios vars a b u) (MvPolynomial.map (Int.castRingHom ℂ) (G i))=0 := by
    change eval (gridAffineRatios vars a b u) (MvPolynomial.map (Int.castRingHom ℂ) (rename v (P.equations i))) = 0
    rw [map_rename,eval_rename]
    exact eqs i
  have minor : (gridChartJacobian G (v ∘ Subtype.val) (gridAffineRatios (F := ℂ) vars a b u)).det≠0 := by
    rw [projectedMinorValue P v]
    exact smooth
  obtain ⟨e,live,bd,good⟩ := gridPatchIntegerObstruction G (v ∘ Subtype.val) vars a b u axes d dG
    H L hH L0 size cG root minor
  refine ⟨e,live,?_,?_⟩
  · have hb : L ≤ kernelHeightConstant (width d)*H^(2*d*(width d+1)) := kernel_height_pow_bound _ _ H hH
    calc
      |(e:ℝ)| ≤ H^2*(k.factorial*(((d+8).choose 8:ℝ)*(d*L)*(H^2)^d)^k) := bd
      _ ≤ H^2*(k.factorial*(((d+8).choose 8:ℝ)*(d*(kernelHeightConstant (width d)*H^(2*d*(width d+1))))*(H^2)^d)^k) := by
        gcongr
      _ = c d k*H^(power d k) := by
        simp only [c,power,pow_add,pow_mul,mul_pow]
        ring
      _ ≤ C*H^B := mul_le_mul cC (pow_le_pow_right₀ hH pB) (by positivity) (zero_le_one.trans hC)
  · intro p hp goodP
    obtain ⟨left,right,equations,det⟩ := good p goodP
    refine ⟨left,right,fun i => ?_,?_⟩
    · simpa only [G,map_rename,eval_rename] using equations i
    · rw [projectedMinorValue P v] at det
      exact det

/-- The projected patch on the whole base gives the original pointwise
tests, with one uniform height bound before the box and primes are chosen. -/
theorem boundedGridProjectedObstruction (D : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∃ B : ℕ, ∀ (I : Ideal (MvPolynomial (Fin 8) ℂ)) (P : IntegerPatch 4)
      (v : Fin 4 ↪ Fin 8) (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
      (u : PrimitiveGridBlock × PrimitiveGridBlock) (H : ℝ),
      1≤H → P.Bounded D H → P.On (chartProjectionIdeal I v) →
      (∀ f∈I,eval (gridAffineRatios vars a b u) f=0) →
      eval (gridAffineRatios vars a b u ∘ v) (MvPolynomial.map (Int.castRingHom ℂ) P.minor) ≠ 0 →
      u.1.val a≠0 ∧ u.2.val b≠0 →
      (∀ j, |(u.1.val j:ℝ)|≤H ∧ |(u.2.val j:ℝ)|≤H) →
      ∃ e : ℤ, e≠0 ∧ |(e:ℝ)|≤C*H^B ∧ ∀ p : ℕ, ∀ [Fact p.Prime], ¬(p:ℤ)∣e →
        gridResidueVector p u.1 a≠0 ∧ gridResidueVector p u.2 b≠0 ∧
        (∀ i,eval (gridAffineRatios vars a b u ∘ v)
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (P.equations i))=0) ∧
        eval (gridAffineRatios vars a b u ∘ v) (MvPolynomial.map (Int.castRingHom (ZMod p)) P.minor) ≠ 0 := by
  obtain ⟨C,hC,B,bound⟩ := boundedGridProjectedPointObstruction D
  refine ⟨C,hC,B,?_⟩
  intro I P v vars a b u H hH bounded onI onU smooth axes size
  apply bound P v vars a b u H hH bounded _ smooth axes size
  intro i
  rw [← eval_rename]
  exact onU _ (onI.2.1 i)

end
end SquareFreeQuintic
