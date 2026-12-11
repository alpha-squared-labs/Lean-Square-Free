/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Curves.CurveGridClass
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import SquareFreeQuintic.Counting.Windows.WindowHeights
import Mathlib.Tactic

/-! The dyadic heights and the original ordered pairs used at a curve leaf. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Finset OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- On a dyadic window, the two scales from the balanced factorization
satisfy the size conditions in the endpoint count with one common constant. -/
theorem dyadicCurveComparable {X P p C x y : ℝ} (hX : 0 ≤ X) (hP : 0 < P) (hC : 0 < C)
    (lo : P ≤ p) (hi : p ≤ 2*P)
    (left : comparable C x (p^(1/5:ℝ))) (right : comparable C y (X*p^(-2/5:ℝ))) :
    comparable (2*C) x (P^(1/5:ℝ)) ∧ comparable (2*C) y (X*P^(-2/5:ℝ)) := by
  have hp := hP.trans_le lo
  have leftLower := Real.rpow_le_rpow hP.le lo (by norm_num : (0:ℝ) ≤ 1/5)
  have leftUpper : p^(1/5:ℝ) ≤ 2*P^(1/5:ℝ) := calc
    _ ≤ (2*P)^(1/5:ℝ) := Real.rpow_le_rpow hp.le hi (by norm_num)
    _ = 2^(1/5:ℝ)*P^(1/5:ℝ) := Real.mul_rpow (by norm_num) hP.le
    _ ≤ 2^((1:ℝ))*P^(1/5:ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hP.le _)
    _ = _ := by rw [Real.rpow_one]
  have rightUpper := Real.rpow_le_rpow_of_nonpos hP lo (by norm_num : (-2/5:ℝ) ≤ 0)
  have rightLower : (1/2:ℝ)*P^(-2/5:ℝ) ≤ p^(-2/5:ℝ) := calc
    _ = 2^(-(1:ℝ))*P^(-2/5:ℝ) := by rw [Real.rpow_neg (by norm_num),Real.rpow_one]; norm_num
    _ ≤ 2^(-2/5:ℝ)*P^(-2/5:ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hP.le _)
    _ = (2*P)^(-2/5:ℝ) := (Real.mul_rpow (by norm_num) hP.le).symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hp hi (by norm_num)
  have c₂ : 0 < 2*C := by positivity
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · calc
      _ ≤ P^(1/5:ℝ)/C := div_le_div_of_nonneg_left (Real.rpow_nonneg hP.le _) hC (by linarith)
      _ ≤ _ := (div_le_div_of_nonneg_right leftLower hC.le).trans left.1
  · refine left.2.trans ((mul_le_mul_of_nonneg_left leftUpper hC.le).trans_eq ?_)
    ring
  · calc
      _ = (X*((1/2:ℝ)*P^(-2/5:ℝ)))/C := by field_simp
      _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rightLower hX) hC.le).trans right.1
  · calc
      _ ≤ C*(X*p^(-2/5:ℝ)) := right.2
      _ ≤ C*(X*P^(-2/5:ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rightUpper hX) hC.le
      _ ≤ (2*C)*(X*P^(-2/5:ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem gridCurveRestoreConjugateScales {F : Type} [Field F] [Algebra ℂ F]
    (D : Branch F) (x y : Fin 5 → ℂ) (hx : x 0≠0) (hy : y 0≠0)
    (normalized : Sum.elim (fun i => x i/x 0) (fun i => y i/y 0)
      ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) :
    onBranch D x y := by
  let x₀ (i : Fin 5) := x i/x 0
  let y₀ (i : Fin 5) := y i/y 0
  refine ⟨fun eq => hx (congrFun eq 0),fun eq => hy (congrFun eq 0),?_⟩
  change imageIdeal D (Function.Embedding.refl _) ≤ RingHom.ker (eval (Sum.elim x y))
  have homogeneous : (imageIdeal D (Function.Embedding.refl _)).IsHomogeneous (coneDegreeSpace 5) :=
    coneScaleKernelHomogeneous D.a D.b
  apply homogeneousLe homogeneous
  intro Q l r deg hQ
  have value : (Sum.elim x y : Fin 5 ⊕ Fin 5 → ℂ)=
      Sum.elim (fun i => x 0*x₀ i) (fun i => y 0*y₀ i) := by
    funext i
    rcases i with i|i
    · exact (mul_div_cancel₀ (x i) hx).symm
    · exact (mul_div_cancel₀ (y i) hy).symm
  have zero : eval (Sum.elim x₀ y₀) Q=0 := normalized Q hQ
  change eval (Sum.elim x y) Q=0
  rw [←aeval_eq_eval,value,bidegreeEvalScale Q deg,aeval_eq_eval,zero,mul_zero]

/-- Specializing the parent gives the same two factors and the same
residue class in the curve count. Only the input is rescaled by the
fixed monic normalization factor. -/
theorem gridChartClassCurvePairs {K : Type} [Field K] [NumberField K] {d r : ℕ}
    (F : IntPoly) (T : IntegralEmbeddingChart K 5) (σ : Fin 5 ≃ (K →ₐ[ℚ] ℂ))
    (ord : ∀ i x,T.σ i x=σ i x) (θ : 𝓞 K) (μ m a₀ M : ℕ) (ap : 0<a₀)
    (X P η H J balance C : ℝ) (bp : 0<balance) (l b : Fin 5)
    (G : GridChartTree (ℕ × ℕ) d) (box : GridChartBalancedBox T G θ μ M X η H J balance l b)
    (I : GridChartPiece) [I.1.IsPrime] (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I.1)))
    (coords : GridChartBranchCoordinates T G I l b D) (i : ℕ) (u : G.box) (blocks : Fin r → Finset ℕ)
    (original : ∀ z : G.box, z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
      (box.sample z).1=a₀*z.val.1)
    (balanced : ∀ z : G.box, (Algebra.norm ℤ (box.sample z).2.1).natAbs=z.val.2*m ∧
      ∀ k, comparable C ‖σ k ((box.sample z).2.1:K)‖ (P^(1/5:ℝ)) ∧
        comparable C ‖σ k ((box.sample z).2.2:K)‖ (X*P^(-2/5:ℝ))) :
    (fun p : ℕ×ℕ => (a₀*p.1,p.2)) '' Set.range (fun z : GridChartClass G u i I blocks => z.val.val) ⊆
      curveGridClassPairs T D σ θ μ m (a₀:ℝ) C X P M l b box.cells.1 box.cells.2
        (cumulativeBlockPrimes blocks i) (G.dir u) := by
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  let w := z.val
  let α := (box.sample w).2.1
  let β := (box.sample w).2.2
  let p := G.dir w
  let s := (box.content w).1
  let t := (box.content w).2
  obtain ⟨pair,input⟩ := original w
  obtain ⟨lo,hi,prime,window,_⟩ := pair
  obtain ⟨al,be,inc⟩ := gridChartBalancedIncidence box bp w
  obtain ⟨norm,compare⟩ := balanced w
  refine ⟨?_,?_,prime,window.1,window.2,α,β,?_,norm,compare,?_,?_⟩
  · push_cast
    exact mul_lt_mul_of_pos_left lo (Nat.cast_pos.mpr ap)
  · push_cast
    calc
      (a₀:ℝ)*(w.val.1:ℝ) ≤ (a₀:ℝ)*(2*X) := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ = 2*a₀*X := by ring
  · change α^2*β=(μ:𝓞 K)*(((a₀*w.val.1:ℕ):𝓞 K)-θ)
    rw [←input]
    exact inc
  · let x (k : Fin 5) := T.σ k (α:K)
    let y (k : Fin 5) := T.σ k (β:K)
    have liveX : x 0≠0 := (map_ne_zero _).mpr (by exact_mod_cast al)
    have liveY : y 0≠0 := (map_ne_zero _).mpr (by exact_mod_cast be)
    have ax := G.axes w w.property
    have hit := integralGridBranchImagePoint T I.1 D G.vars G.a G.b l b p ax.1 ax.2
      coords.leftScale coords.rightScale coords.left coords.right z.property.1.1 α β s t al be
      (box.leftRep w) (box.rightRep w)
    have hit' : Sum.elim (fun k => x k/x 0) (fun k => y k/y 0)
        ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) := hit
    simpa only [x,y,ord] using gridCurveRestoreConjugateScales D x y liveX liveY hit'
  · have axes : integralGridAxis T α=l ∧ integralGridAxis T β=b :=
      Prod.ext_iff.mp (congrArg Prod.fst (box.label w))
    have ra (k : Fin 5) : integralGridVector T α k=s*p.1.val k := by
      simpa only [integralGridVector,axes.1] using (box.leftRep w k).symm
    have rb (k : Fin 5) : integralGridVector T β k=t*p.2.val k := by
      simpa only [integralGridVector,axes.2] using (box.rightRep w k).symm
    have sl : s≠0 := by
      intro zero
      have nz : integralGridVector T α 0≠0 := by
        simpa only [integralGridVector,Equiv.swap_apply_left] using integralGridAxisNeZero T α al
      exact nz (by rw [ra,zero,zero_mul])
    have tl : t≠0 := by
      intro zero
      have nz : integralGridVector T β 0≠0 := by
        simpa only [integralGridVector,Equiv.swap_apply_left] using integralGridAxisNeZero T β be
      exact nz (by rw [rb,zero,zero_mul])
    refine ⟨?_,p,z.property.2,⟨s,sl,ra⟩,⟨t,tl,rb⟩⟩
    change integralGridLabel T M (a₀*w.val.1,α,β)=((l,b),box.cells.1,box.cells.2)
    rw [←input]
    exact box.label w

end
end SquareFreeQuintic
