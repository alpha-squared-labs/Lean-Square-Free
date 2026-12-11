/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveProjectedWindow
public import SquareFreeQuintic.Counting.Windows.Curves.LaterCurveWindowTerminal

/-! The later windows' curve step on the actual projected counting path. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 2000000 in
/-- One obstruction can be attached to the actual refined curve state
before any block choice. After selecting the primes, the same class either
cuts to dimension zero or contains at most `B*X^ε` ordinary pairs. -/
theorem gridProjectedLaterCurveWindowStep
    {K : Type} [Field K] [NumberField K] (F : IntPoly) (hf : IrreducibleQuintic F)
    (T : IntegralEmbeddingChart K 5) (f : IntPoly) (hf' : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ)
    (σ : Fin 5 ≃ (K →ₐ[ℚ] ℂ)) (ord : ∀ i x,T.σ i x=σ i x)
    (μ m cap a₀ : ℕ) (μp : 0<μ) (mp : 0 < m) (ap : 0<a₀) (H J balance C ε γ : ℝ)
    (hp : 0<H) (bp : 0<balance) (cp : 0<C) (hε : 0<ε) (hγ : 0<γ) :
    ∃ (degree : ℕ) (B : ℝ) (N : ℕ), 0<B ∧ ∀ᶠ X : ℝ in atTop, ∀ η (row : LaterWindowRow),
      η ∈ laterWindowInterval row → ∀ (M : ℕ), 0<M → ∀ (l b : Fin 5) {d r : ℕ}
      (G : GridChartTree (ℕ×ℕ) d) (L : GridChartProjectionCovers G)
      (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
      let P := X^η
      (∀ z : G.box, z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
        (box.sample z).1=a₀*z.val.1) →
      (∀ z : G.box, (Algebra.norm ℤ (box.sample z).2.1).natAbs=z.val.2*m ∧
        ∀ k, comparable C ‖σ k ((box.sample z).2.1:K)‖ (P^(1/5:ℝ)) ∧
          comparable C ‖σ k ((box.sample z).2.2:K)‖ (X*P^(-2/5:ℝ))) →
      ∀ (s : GridProjectedNode) [s.1.1.IsPrime] (u : G.box)
        (label : gridProjectedLabel G L s.1 u = s.2) (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)),
      degree ≤ G.degree i → gridTreeDegree G i ≤ cap → gridChartStateAt G i u (some s.1,V) →
      affineDimension s.1.1=1 →
      (∀ g : MvPolynomial (Fin 8) ℂ, g.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i s.1) v=g) →
      ∃ extra : ℤ, extra≠0 ∧ |(extra:ℝ)|≤X^N ∧ ∀ (blocks : Fin r → Finset ℕ) (bad : ℤ),
        extra ∣ bad → gridChartGoodAway G u (some s.1,V) bad →
        let j := (gridLayerIndex M X (4*laterWindowGridWidth row) 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
        let S := (cumulativeBlockPrimes blocks i).filter (fun p : ℕ => ¬(p:ℤ)∣bad)
        (∀ p ∈ S,p.Prime) →
        X^(laterWindowExponents row η j 0+γ/2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
        let G' := gridProjectedNodeBox G L s
        let u' : G'.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
        let pairs : Set (ℕ×ℕ) := Set.range (fun z : GridChartClass G' u' i s.1 blocks => z.val.val)
        gridProjectedStrictChild G L s u i V blocks ∨ (pairs.ncard:ℝ) ≤ B*X^ε := by
  have a1 : (1:ℝ) ≤ a₀ := by exact_mod_cast ap
  have deg : 3≤f.natDegree := by rw [hf'.1]; decide
  have cutAt (row : LaterWindowRow) := gridChartShortLatticeCurveDropAt T θ μ (2*cap) H J balance γ hp bp hγ
    (4*laterWindowGridWidth row) (by cases row <;> norm_num [laterWindowGridWidth])
    (by cases row <;> norm_num [laterWindowGridWidth]) (laterCurveMinDegree row) (by cases row <;> decide)
  choose cutDegree cut using cutAt
  obtain ⟨B,N,hB,count⟩ := laterCurveTerminal T f deg θ model σ ord
    μ m (2*cap) μp mp (a₀:ℝ) C ε a1 cp hε
  refine ⟨max (max 3 cap) (univ.sup cutDegree),max 6 B,N,hB.trans_le (le_max_right ..),?_⟩
  filter_upwards [eventually_all.mpr cut,count,gridChartConstantInputPairs F hf,eventually_gt_atTop (1:ℝ)] with
    X cut count constant hX
  intro η row window M mesh l b d r G L box P inputs sizes s prime u label i V room capBound state dim span
  let G' := gridProjectedNodeBox G L s
  let u' : G'.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
  let localBox := gridProjectedBalancedBox T G L s box
  let pairs (blocks : Fin r → Finset ℕ) : Set (ℕ×ℕ) :=
    Set.range (fun z : GridChartClass G' u' i s.1 blocks => z.val.val)
  let original (z : G'.box) : G.box := ⟨z.val,(mem_filter.mp z.property).1⟩
  have ample : max 3 (gridTreeDegree G i) ≤ G.degree i :=
    (max_le_max le_rfl capBound).trans ((le_max_left ..).trans room)
  have oneHeight : |((1:ℤ):ℝ)| ≤ X^N := by simpa using one_le_pow₀ (n := N) hX.le
  have pw : X ≤ P := (Real.rpow_one X).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hX.le (laterWindowRange row window).1)
  have xp : 0<X := zero_lt_one.trans hX
  rcases gridChartResolveBalancedParentBeforeBlocks (r := r) f hf' model μp bp localBox u' i s.1 V state ample span with
    strict | ⟨D,poly,roots,⟨coords⟩⟩
  · exact ⟨1,one_ne_zero,oneHeight,fun blocks _ _ _ _ _ => Or.inl
      (gridProjectedStrictChildOfNodeBox G L s u label i V blocks state (strict blocks))⟩
  have root (k : Fin 5) : D.θ k = T.σ k (θ:K) := congrFun roots k
  by_cases time : Transcendental ℂ D.n
  swap
  · refine ⟨1,one_ne_zero,oneHeight,?_⟩
    intro blocks bad _ good j S primes product G'' u'' paired
    right
    have bound := constant P pw a₀ ap T θ model μ M μp η H J balance bp l b G' localBox s.1 D coords root time (pairs blocks)
      (by rintro _ ⟨z,rfl⟩; exact (inputs (original z.val)).1)
      (by rintro _ ⟨z,rfl⟩; exact ⟨z.val.property,(inputs (original z.val)).2,z.property.1.1⟩)
    exact ((Nat.cast_le (α := ℝ)).mpr bound.2).trans
      ((le_max_left ..).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX.le hε.le)))
  let DField := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ s.1.1)
  have rank : Algebra.trdeg ℂ DField=1 := (gridParentDimension s.1.1).trans (congrArg Nat.cast dim)
  have affine : affineDegree s.1.1 ≤ (cap:ℚ) := by
    obtain ⟨Q,eqn,_,_,bd,_,_,_⟩ := state
    obtain rfl := Option.some.inj eqn
    exact bd.trans (by exact_mod_cast capBound)
  obtain ⟨δ,mixed,volume⟩ := gridChartBranchMixedDegrees s.1 D coords dim affine
  have cap' : δ 0+δ 1 ≤ 2*cap := by
    have v : ((δ 0+δ 1:ℕ):ℝ) ≤ ((2*cap:ℕ):ℝ) := by
      simpa [mixedVolume,sum_range_succ,Nat.choose,add_comm] using volume
    exact_mod_cast v
  by_cases terminal : 2*δ 0+δ 1<laterCurveMinDegree row ∨ laterCurveLinearRow row δ
  swap
  · refine ⟨1,one_ne_zero,oneHeight,?_⟩
    intro blocks bad _ good j S primes product
    have j0 : 0 ≤ j := by dsimp only [j]; positivity
    have fits : cutDegree row ≤ G.degree i := (le_sup (mem_univ row)).trans ((le_max_right ..).trans room)
    have comparison := add_le_add (laterCurveHorizontalBudget row η j j0) (le_refl (γ/2))
    have product' := (Real.rpow_le_rpow_of_exponent_le hX.le comparison).trans product
    have child := cut row η M mesh l b G' localBox u' i s.1 V blocks state dim
      fits span bad good S (filter_subset _ _) primes (fun p h => (mem_filter.mp h).2)
      product' D coords δ mixed cap' (le_of_not_gt (fun h => terminal (Or.inl h)))
    exact Or.inl (gridProjectedStrictChildOfNodeBox G L s u label i V blocks state child)
  have rootsOrd : D.θ=(fun k => σ k (θ:K)) := funext fun k => (root k).trans (ord k θ)
  obtain ⟨extra,live,height,bound⟩ := count η row window D δ poly rootsOrd rank mixed cap' terminal
  refine ⟨extra,live,height,?_⟩
  intro blocks bad divides good j S primes product G'' u'' paired
  right
  have cop : IsCoprime ((∏ p ∈ S,p:ℕ):ℤ) extra := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast]
    apply Nat.coprime_prod_left_iff.mpr
    intro p h
    exact (primes p h).coprime_iff_not_dvd.mpr (fun div => (mem_filter.mp h).2 ((Int.natCast_dvd.mpr div).trans divides))
  have enough : X^(laterWindowExponents row η j 0) ≤ ((∏ p ∈ S,p:ℕ):ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)).trans product
  let normPair (q : ℕ×ℕ) := (a₀*q.1,q.2)
  let grid := curveGridClassPairs T D σ θ μ m a₀ C X P M l b box.cells.1 box.cells.2 S (G.dir u)
  have originalPairs := gridChartClassCurvePairs F T σ ord θ μ m a₀ M ap X P η H J balance C bp l b G'
    localBox s.1 D coords i u' blocks (fun z => inputs (original z))
    (fun z => sizes (original z))
  have sub : normPair '' pairs blocks ⊆ grid :=
    originalPairs.trans (curveGridClassPairs_mono_primes T D σ θ μ m a₀ C X P M l b box.cells.1 box.cells.2
      (filter_subset _ _) (G.dir u))
  have injective : Function.Injective normPair := by
    intro a b eq
    have sameRight : (normPair a).2=(normPair b).2 := congrArg Prod.snd eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left ap (congrArg Prod.fst eq)) sameRight
  have finite : grid.Finite := (curvePairsFinite ..).subset (curveGridClassPairs_subset_pairs ..)
  have card := Set.ncard_le_ncard sub finite
  rw [Set.ncard_image_of_injective _ injective] at card
  exact ((Nat.cast_le (α := ℝ)).mpr card).trans
    ((bound M l b box.cells.1 box.cells.2 mesh S primes cop enough (G.dir u)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg xp.le _)))


end
end SquareFreeQuintic
