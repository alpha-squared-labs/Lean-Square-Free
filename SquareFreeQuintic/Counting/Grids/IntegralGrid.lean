/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.GridTree
public import SquareFreeQuintic.Counting.Grids.GridCoordinates
public import SquareFreeQuintic.Arithmetic.NumberFields.NumberField
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.EmbeddingCharts

@[expose] public section
namespace SquareFreeQuintic
open Module Filter Finset OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem existsIntegralAxis (T : IntegralEmbeddingChart K 5) (a : 𝓞 K) :
    ∃ o, ∀ j, |(T.coord a j : ℝ)| ≤ |(T.coord a o : ℝ)| := by
  obtain ⟨o,_,h⟩ := univ.exists_max_image (fun j => |(T.coord a j : ℝ)|) univ_nonempty
  exact ⟨o,fun j => h j (mem_univ _)⟩

/-- Use one fixed maximal-axis choice, also when several coordinates tie. -/
def integralGridAxis (T : IntegralEmbeddingChart K 5) (a : 𝓞 K) : Fin 5 :=
  Classical.choose (existsIntegralAxis T a)

def integralGridMatrix (T : IntegralEmbeddingChart K 5) (o : Fin 5) :=
  T.A.submatrix id (Equiv.swap 0 o)

def integralGridDirection (T : IntegralEmbeddingChart K 5) (a : 𝓞 K) (o : Fin 5) (i : Fin 4) : ℝ :=
  (T.coord a (Equiv.swap 0 o i.succ) : ℝ) / (T.coord a o : ℝ)

theorem integralGridMatrixUnit (T : IntegralEmbeddingChart K 5) (o : Fin 5) :
    IsUnit (integralGridMatrix T o).det := by
  rw [integralGridMatrix,Matrix.det_permute']
  exact IsUnit.mul (((Equiv.Perm.sign (Equiv.swap (0 : Fin 5) o)).isUnit).map (Int.castRingHom ℂ)) (Ne.isUnit T.det_ne_zero)

theorem integralGridEmbedding (T : IntegralEmbeddingChart K 5) (a : 𝓞 K) (o : Fin 5)
    (nz : T.coord a o ≠ 0) :
    (integralGridMatrix T o).mulVec (integralDirection (integralGridDirection T a o)) =
      fun i => T.σ i (a : K) / (T.coord a o : ℂ) := by
  let π := Equiv.swap 0 o
  let v := fun j => (T.coord a (π j) : ℂ)
  have d : (T.coord a o : ℂ) ≠ 0 := by exact_mod_cast nz
  have lift : integralDirection (integralGridDirection T a o) = ((T.coord a o : ℂ)⁻¹) • v := by
    funext j
    refine Fin.cases (by simp [integralDirection,v,π,d]) (fun i => ?_) j
    simp [integralGridDirection,integralDirection,v,π,div_eq_inv_mul]
  have embed : (integralGridMatrix T o).mulVec v = fun i => T.σ i (a : K) := by
    rw [← T.embedding]
    funext i
    exact Equiv.sum_comp π (fun j => T.A i j * (T.coord a j : ℂ))
  rw [lift, Matrix.mulVec_smul,embed]
  ext i
  simp [div_eq_inv_mul]

/-- The chosen maximal integral coordinate is nonzero on a nonzero representative. -/
theorem integralGridAxisNeZero (T : IntegralEmbeddingChart K 5) (a : 𝓞 K) (ha : a ≠ 0) :
    T.coord a (integralGridAxis T a) ≠ 0 := by
  intro h
  apply ha
  apply T.B.repr.injective
  apply Finsupp.ext
  intro j
  have hj := Classical.choose_spec (existsIntegralAxis T a) j
  change |(T.coord a j : ℝ)| ≤ |(T.coord a (integralGridAxis T a) : ℝ)| at hj
  rw [h] at hj
  have : (T.coord a j : ℝ) = 0 := abs_nonpos_iff.mp (by simpa using hj)
  simpa [IntegralEmbeddingChart.coord] using (show T.coord a j = 0 by exact_mod_cast this)

private theorem integralGridAxisBound (T : IntegralEmbeddingChart K 5) (a : 𝓞 K) (i : Fin 4) :
    |integralGridDirection T a (integralGridAxis T a) i| ≤ 1 := by
  let o := integralGridAxis T a
  by_cases hz : T.coord a o = 0
  · simp [integralGridDirection,← show o = integralGridAxis T a from rfl,hz]
  have pos : 0 < |(T.coord a o : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  exact (abs_div ..).le.trans ((div_le_one pos).mpr
    (Classical.choose_spec (existsIntegralAxis T a) (Equiv.swap 0 o i.succ)))

/-- One balance constant works for all elements, heights and choices
of maximal axis. The input is the archimedean comparability. -/
theorem integralGridBalance (T : IntegralEmbeddingChart K 5) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : 𝓞 K) (H : ℝ), 0 < H →
      (∀ i, comparable B ‖T.σ i (a : K)‖ H) →
      BalancedDirection (integralGridMatrix T (integralGridAxis T a)) C
        (integralGridDirection T a (integralGridAxis T a)) := by
  obtain ⟨E,hE,coord⟩ := T.coordinates_bound
  let S := ∑ i, ∑ j, ‖T.A i j‖
  let C := max 1 (max S (E*B^2))
  have hC : 1 ≤ C := le_max_left ..
  have pos := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  intro a H hH ha
  let o := integralGridAxis T a
  let x := integralDirection (integralGridDirection T a o)
  have a_ne : a ≠ 0 := by
    rintro rfl
    have lo := (ha 0).1
    simp at lo
    linarith [div_pos hH hB]
  have nz := integralGridAxisNeZero T a a_ne
  have dpos : 0 < |(T.coord a o : ℝ)| := abs_pos.mpr (by exact_mod_cast nz)
  have hT := coord a (B*H) (by positivity) (fun i => (ha i).2) o
  refine ⟨integralGridAxisBound T a,fun i => ⟨?_,?_⟩⟩
  · rw [integralGridEmbedding T a o nz,norm_div]
    have dn : ‖(T.coord a o : ℂ)‖ = |(T.coord a o : ℝ)| := by simp
    rw [dn,le_div_iff₀ dpos,div_mul_eq_mul_div,one_mul,div_le_iff₀ pos]
    calc
      _ ≤ E*(B*H) := hT
      _ = H/B * (E*B^2) := by field_simp
      _ ≤ _ := mul_le_mul (ha i).1 ((le_max_right ..).trans (le_max_right ..)) (by positivity) (norm_nonneg _)
  · have point (j : Fin 5) : ‖x j‖ ≤ 1 := by
      refine Fin.cases (by simp [x,integralDirection]) (fun k => ?_) j
      simpa [x,integralDirection,Real.norm_eq_abs] using integralGridAxisBound T a k
    calc
      ‖(integralGridMatrix T o).mulVec x i‖ ≤ ∑ j, ‖(integralGridMatrix T o) i j‖ := by
        change ‖∑ j, (integralGridMatrix T o) i j * x j‖ ≤ _
        exact norm_sum_le_of_le _ (fun j _ => (norm_mul ..).le.trans
          (mul_le_of_le_one_right (norm_nonneg _) (point j)))
      _ = ∑ j, ‖T.A i j‖ := Equiv.sum_comp (Equiv.swap 0 o) (fun j => ‖T.A i j‖)
      _ ≤ S := single_le_sum (f := fun i => ∑ j, ‖T.A i j‖)
        (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)
      _ ≤ C := (le_max_left ..).trans (le_max_right ..)

/-- Data consumed by the grid. A sample records n, α and β; the
heights of different points may be chosen independently. -/
def balancedIntegralInput (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ : ℕ) (B : ℝ)
    (u : ℕ × 𝓞 K × 𝓞 K) : Prop :=
  u.2.1 ^ 2 * u.2.2 = (μ : 𝓞 K) * ((u.1 : 𝓞 K) - θ) ∧
  ∃ H V : ℝ, 0 < H ∧ 0 < V ∧ ∀ i,
    comparable B ‖T.σ i (u.2.1 : K)‖ H ∧ comparable B ‖T.σ i (u.2.2 : K)‖ V

/-- Every balanced integral representation yields a point of the analytic
incidence chart. The two axes, directions, and the value z = 1/n are retained. -/
theorem balancedIntegralGridPoint (T : IntegralEmbeddingChart K 5) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : 𝓞 K) (μ : ℕ) (u : ℕ × 𝓞 K × 𝓞 K),
      2*‖T.σ 0 (θ : K)‖ < u.1 → balancedIntegralInput T θ μ B u →
      let o := integralGridAxis T u.2.1
      let b := integralGridAxis T u.2.2
      ∃ p : PairedDirectionPoint (integralGridMatrix T o) (integralGridMatrix T b)
          (fun i => T.σ i (θ : K)) C,
        p.left = integralGridDirection T u.2.1 o ∧ p.right = integralGridDirection T u.2.2 b ∧
        p.z = 1/(u.1 : ℝ) := by
  obtain ⟨C,hC,bal⟩ := integralGridBalance T B hB
  refine ⟨C,hC,?_⟩
  rintro θ μ ⟨n,α,β⟩ hn ⟨eqn,H,V,hH,hV,emb⟩
  let o := integralGridAxis T α
  let b := integralGridAxis T β
  have nr : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have nc : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by exact_mod_cast nr : 0 < n))
  have nonzero (a : 𝓞 K) (J : ℝ) (hJ : 0 < J) (ha : comparable B ‖T.σ 0 (a : K)‖ J) : a ≠ 0 := by
    rintro rfl
    have := ha.1
    simp at this
    linarith [div_pos hJ hB]
  have nzx := integralGridAxisNeZero T α (nonzero α H hH (emb 0).1)
  have nzy := integralGridAxisNeZero T β (nonzero β V hV (emb 0).2)
  refine ⟨⟨_,_,1/(n : ℝ),bal α H hH (fun i => (emb i).1),bal β V hV (fun i => (emb i).2),?_,?_⟩,rfl,rfl,rfl⟩
  · have l := norm_sub_norm_le (1 : ℂ) (T.σ 0 (θ : K) * ((1/(n:ℝ) : ℝ) : ℂ))
    simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr nr)] at l
    have t : ‖T.σ 0 (θ : K)‖ / (n : ℝ) ≤ 1/2 := (div_le_iff₀ nr).2 (by dsimp at hn; linarith)
    rw [mul_one_div] at l
    linarith
  · refine ⟨(μ : ℂ)*n / ((T.coord α o : ℂ)^2*(T.coord β b : ℂ)),fun i => ?_⟩
    rw [integralGridEmbedding T α o nzx,integralGridEmbedding T β b nzy]
    have h := congrArg (fun a : 𝓞 K => T.σ i (a : K)) eqn
    change T.σ i ((α : K)^2*(β : K)) = T.σ i ((μ : K)*((n : K)-(θ : K))) at h
    simp only [map_mul,map_pow,map_sub,map_natCast] at h
    rw [div_pow,div_mul_div_comm,h]
    push_cast
    field_simp

/-- The axis labels are retained when both four-dimensional signed cells are counted. -/
def integralGridLabel (T : IntegralEmbeddingChart K 5) (M : ℕ) (u : ℕ × 𝓞 K × 𝓞 K) :
    (Fin 5 × Fin 5) × (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
  let o := integralGridAxis T u.2.1
  let b := integralGridAxis T u.2.2
  ((o,b), directionGridCell M (integralGridDirection T u.2.1 o),
    directionGridCell M (integralGridDirection T u.2.2 b))

/-- Count signed pairs of occupied lattice boxes over all 25 axis choices
for actual balanced integral representations. Neither the implied constant
nor the starting n depends on μ, the sample, the mesh or the layer. -/
theorem integralPairedLayerCount (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : Finset (ℕ × 𝓞 K × 𝓞 K)) (μ M : ℕ) (X w j : ℝ),
      1 < X → 0 < w → 0 ≤ j → M.Prime → X^w < M → (M : ℝ) ≤ 2*X^w →
      (∀ u ∈ s, M ≤ u.1 ∧ 2*‖T.σ 0 (θ : K)‖ < u.1 ∧ balancedIntegralInput T θ μ B u ∧
        X^j ≤ gridLayerRatio M X (4*w) (integralGridLabel T M u).2.1 (integralGridLabel T M u).2.2) →
      ((s.image (integralGridLabel T M)).card : ℝ) ≤ D*X^(4*w-5*j) := by
  classical
  obtain ⟨C,hC,ofIntegral⟩ := balancedIntegralGridPoint T B hB
  let roots := fun i => T.σ i (θ : K)
  let A := integralGridMatrix T
  choose D hD est using fun k : Fin 5 × Fin 5 => incidenceGridLayerEstimate (A k.1) (A k.2)
    (integralGridMatrixUnit T k.1) (integralGridMatrixUnit T k.2) roots C hC
  refine ⟨∑ k, D k, sum_pos (fun k _ => hD k) univ_nonempty,?_⟩
  intro s μ M X w j hX hw hj prime lower upper sample
  rcases s.eq_empty_or_nonempty with empty | ⟨u,hu⟩
  · simpa [empty] using mul_nonneg (sum_nonneg (fun k _ => (hD k).le))
      (Real.rpow_nonneg (zero_lt_one.trans hX).le (4*w-5*j))
  have top := gridLayerExponent_le hX (by positivity : 0 ≤ 4*w) _ _ (sample u hu).2.2.2
  let label := integralGridLabel T M
  let cells := s.image label
  let fibre (k : Fin 5 × Fin 5) := cells.filter (fun v => v.1 = k)
  have count (k : Fin 5 × Fin 5) : ((fibre k).card : ℝ) ≤ D k * X^(4*w-5*j) := by
    let patch := s.filter (fun u => (label u).1 = k)
    have liftAt (v : ℕ × 𝓞 K × 𝓞 K) (mem : v ∈ s) (t : Fin 5 × Fin 5) (axes : (label v).1 = t) :
        ∃ p : PairedDirectionPoint (A t.1) (A t.2) roots C,
          directionGridCell M p.left = (label v).2.1 ∧ directionGridCell M p.right = (label v).2.2 ∧
          0 ≤ p.z ∧ p.z ≤ 1/(M : ℝ) := by
      obtain ⟨mn,nr,bal,_⟩ := sample v mem
      obtain ⟨p,left,right,param⟩ := ofIntegral θ μ v nr bal
      subst t
      refine ⟨p,congrArg _ left,congrArg _ right,?_,?_⟩
      · rw [param]; positivity
      · rw [param]
        exact one_div_le_one_div_of_le (by exact_mod_cast prime.pos) (by exact_mod_cast mn)
    have lift (a : ↥patch) := liftAt a.val (mem_filter.mp a.property).1 k (mem_filter.mp a.property).2
    choose point left right zlo zhi using lift
    let points := patch.attach.image point
    have sub : (fibre k).card ≤ (incidenceGridLayer points M X w j).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro v hv
        obtain ⟨im,tag⟩ := mem_filter.mp hv
        obtain ⟨a,ha,rfl⟩ := mem_image.mp im
        let t : ↥patch := ⟨a,mem_filter.mpr ⟨ha,tag⟩⟩
        have pair : (directionGridCell M (point t).left,directionGridCell M (point t).right) = (label a).2 :=
          Prod.ext (left t) (right t)
        apply mem_image.mpr
        refine ⟨point t,mem_filter.mpr ⟨mem_image_of_mem _ (mem_attach ..),zlo t,zhi t,?_⟩,pair⟩
        rw [left,right]
        exact (sample a ha).2.2.2
      · intro v hv u hu eqn
        exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm) eqn
    exact (Nat.cast_le.mpr sub).trans (est k points M X w j hX hw hj top prime lower upper)
  have total : cells.card = ∑ k, (fibre k).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
  change (cells.card : ℝ) ≤ _
  rw [total,Nat.cast_sum,sum_mul]
  exact sum_le_sum (fun k _ => count k)

/-- Integral coefficients in pivot-first order, before the unimodular basis change. -/
def integralGridVector (T : IntegralEmbeddingChart K 5) (a : 𝓞 K) (k : Fin 5) : ℤ :=
  T.coord a (Equiv.swap 0 (integralGridAxis T a) k)

/-- Both heights in the same actual box. The determinant-product
controls for its two bases are explicit. The height constant is fixed
before either field element, mesh, layer or exponent is chosen. -/
theorem integralPairedCoordinateHeights (T : IntegralEmbeddingChart K 5) (C H : ℝ)
    (hC : 0 < C) (hH : 0 < H) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : ℕ) (X m j τ a t : ℝ) (n : ℕ) (α β : 𝓞 K)
      (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ)), 0 < M → 0 < X → α ≠ 0 → β ≠ 0 →
      (∀ i, ‖T.σ i (α : K)‖ ≤ H*X^(a/5)) → (∀ i, ‖T.σ i (β : K)‖ ≤ H*X^(t/5)) →
      let cells := (integralGridLabel T M (n,α,β)).2
      let L := gridBasisMatrix M cells.1 left
      let R := gridBasisMatrix M cells.2 right
      (∏ i, ‖L i‖) ≤ C*|L.det| → (∏ i, ‖R i‖) ≤ C*|R.det| →
      gridLayerRatio M X m cells.1 cells.2 ≤ X^(j+τ) →
      ∀ i, |(left.repr (integralGridVector T α) i : ℝ)| ≤ D*X^((a-m)/5+j+τ) ∧
        |(right.repr (integralGridVector T β) i : ℝ)| ≤ D*X^((t-m)/5+j+τ) := by
  obtain ⟨E,hE,bound⟩ := T.coordinates_bound
  refine ⟨360*C*(E*H),by have := zero_lt_one.trans_le hE; positivity,?_⟩
  intro M X m j τ a t n α β left right hM hX hα hβ leftHt rightHt cells L R leftProd rightProd edge i
  have block (v : 𝓞 K) (hv : v ≠ 0) (e : ℝ) (emb : ∀ k, ‖T.σ k (v : K)‖ ≤ H*X^(e/5))
      (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) :
      let c := directionGridCell M (integralGridDirection T v (integralGridAxis T v))
      (∏ k, ‖gridBasisMatrix M c b k‖) ≤ C*|(gridBasisMatrix M c b).det| →
      X^(m/5) / gridShortestLength M c ≤ X^(j+τ) →
      |(b.repr (integralGridVector T v) i : ℝ)| ≤ 360*C*(E*H)*X^((e-m)/5+j+τ) := by
    intro c product upper
    apply gridLayerCoordinateHeight hM c b hC.le hX product upper
    · simpa [integralGridVector] using integralGridAxisNeZero T v hv
    · congr 1
    · simpa [integralGridVector,mul_assoc] using bound v (H*X^(e/5)) (by positivity) emb (integralGridAxis T v)
  exact ⟨block α hα a leftHt left leftProd (((le_max_left ..).trans (le_max_right ..)).trans edge),
    block β hβ t rightHt right rightProd (((le_max_right ..).trans (le_max_right ..)).trans edge)⟩

/-- To the initial grid layer of the quintic tree. Balance and the fixed
ideal representatives precede X. Bertrand meshes and the count are
uniform for all 0 < w ≤ wMax < 1 and all nonempty baseline layers. -/
theorem quinticInitialGrid (f : IntPoly) (hf : IrreducibleQuintic f)
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (model : RootModel f θ)
    (A wMax : ℝ) (hA : 1 ≤ A) (hwMax : wMax < 1) :
    ∃ reps : Finset (Ideal (𝓞 K)), ∃ μ : ℕ, 0 < μ ∧ ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
      ∀ᶠ X : ℝ in atTop,
      (∀ n d : ℕ, A*X < n → (n : ℝ) ≤ 2*A*X → 0 < d → d.Coprime f.discr.natAbs →
        (d : ℤ)^2 ∣ f.eval (n : ℤ) → ∃ I ∈ reps, I ≠ ⊥ ∧ ∃ α β : 𝓞 K,
          (Algebra.norm ℤ α).natAbs = d*Ideal.absNorm I ∧ balancedIntegralInput T θ μ B (n,α,β)) ∧
      ∀ w : ℝ, 0 < w → w ≤ wMax → ∃ M : ℕ, M.Prime ∧ X^w < M ∧ (M : ℝ) ≤ 2*X^w ∧
        ∀ (s : Finset (ℕ × 𝓞 K × 𝓞 K)) (j : ℝ), 0 ≤ j →
          (∀ u ∈ s, A*X < u.1 ∧ balancedIntegralInput T θ μ B u ∧
            X^j ≤ gridLayerRatio M X (4*w) (integralGridLabel T M u).2.1 (integralGridLabel T M u).2.2) →
          ((s.image (integralGridLabel T M)).card : ℝ) ≤ D*X^(4*w-5*j) := by
  obtain ⟨reps,μ,hμ,B,hB,bal⟩ := balancedFactorization f hf θ model A hA
  obtain ⟨D,hD,count⟩ := integralPairedLayerCount T θ B hB
  refine ⟨reps,μ,hμ,B,D,hB,hD,?_⟩
  filter_upwards [bal,eventually_gt_atTop (1 : ℝ),eventually_ge_atTop (2*‖T.σ 0 (θ : K)‖),
    (tendsto_rpow_atTop (sub_pos.mpr hwMax)).eventually_ge_atTop 2] with X atX hX root growth
  have pos := zero_lt_one.trans hX
  constructor
  · intro n d lo hi hd cop dvd
    obtain ⟨I,hI,ne,α,β,eqn,norm,emb⟩ := atX n d lo hi hd cop dvd
    exact ⟨I,hI,ne,α,β,norm,eqn,_,_,Real.rpow_pos_of_pos (by exact_mod_cast hd) _,
      mul_pos pos (Real.rpow_pos_of_pos (by exact_mod_cast hd) _),
      fun i => emb (RingHom.equivRatAlgHom K ℂ (T.σ i))⟩
  intro w hw bound
  obtain ⟨M,prime,lo,hi⟩ := existsPrimeGridMesh hX.le hw.le
  refine ⟨M,prime,lo,hi,?_⟩
  intro s j hj points
  have mesh : (M : ℝ) ≤ X := calc
    _ ≤ 2*X^w := hi
    _ ≤ X^(1-wMax)*X^wMax := mul_le_mul growth (Real.rpow_le_rpow_of_exponent_le hX.le bound) (by positivity) (by positivity)
    _ = X := by rw [← Real.rpow_add pos]; simp
  apply count s μ M X w j hX hw hj prime lo hi
  intro u hu
  obtain ⟨lt,h,layer⟩ := points u hu
  have l := (le_mul_of_one_le_left pos.le hA).trans_lt lt
  exact ⟨by exact_mod_cast (mesh.trans l.le),root.trans_lt l,h,layer⟩

end
end SquareFreeQuintic
