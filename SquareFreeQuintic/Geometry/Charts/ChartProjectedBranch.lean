/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartProjectionDegree
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
import all SquareFreeQuintic.Geometry.Charts.ChartGenericCoordinates
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay

/-! The degree of the actual projected branch in the two coordinate systems. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Module Matrix Finset Filter Submodule OAI.QuarticPowerFree
open scoped Topology
noncomputable section

private theorem chartAffineBlockHilbert {F : Type*} [Field F] [Algebra ℂ F]
    (v : Fin 4 → F) (m : ℕ) :
    biHilbert (Fin.cases 1 v) (fun _ => 1) m 0 =
      finrank ℂ ((totalSpace m).map (aeval (R := ℂ) v).toLinearMap) := by
  let z : Fin 5 → F := Fin.cases 1 v
  let f := aeval (R := ℂ) z
  let g := aeval (R := ℂ) v
  let substitution : Fin 5 → MvPolynomial (Fin 4) ℂ := Fin.cases 1 X
  let h := aeval (R := ℂ) substitution
  have comp : g.comp h = f := by
    apply MvPolynomial.algHom_ext
    intro i
    exact Fin.cases (by simp [h,f,z,substitution]) (fun j => by simp [g,h,f,z,substitution]) i
  have images : (totalSpace m).map f.toLinearMap = (totalSpace m).map g.toLinearMap := by
    ext s
    constructor
    · rintro ⟨P,hP,rfl⟩
      have degree (i : Fin 5) : (substitution i).totalDegree ≤ 1 := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [substitution]
        · simp [substitution]
      refine ⟨h P,mem_totalSpace.mpr ?_,DFunLike.congr_fun comp P⟩
      simpa only [h,one_mul] using mem_totalSpace.mp (totalSpace_aeval substitution 1 degree P m hP)
    · rintro ⟨P,hP,rfl⟩
      exact ⟨rename Fin.succ P,mem_totalSpace.mpr ((totalDegree_rename_le _ _).trans (mem_totalSpace.mp hP)),
        by simp [f,g,z,aeval_rename,Function.comp_def]⟩
  have words : biMonomialValues z (fun _ => 1) m 0 = productsOfLength z m := by
    ext a
    constructor
    · rintro ⟨e,e',hm,_,rfl⟩
      apply (product_count z m _).mpr
      refine ⟨e,hm,by simp⟩
    · intro ha
      obtain ⟨e,hm,rfl⟩ := (product_count z m a).mp ha
      exact ⟨e,0,hm,by simp,by simp⟩
  change finrank ℂ (span ℂ (biMonomialValues z (fun _ => 1) m 0)) = _
  rw [words, ← total_space_words z 0 rfl m, images]

private theorem chartBlockSpans {F : Type*} [Field F] [Algebra ℂ F]
    (w : Fin 8 → F) (v : Fin 4 → Fin 8) (o : Fin 5)
    (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det) :
    let raw := Fin.cases 1 (w ∘ v)
    let z := fun i => aeval w (gridChartForms o v U i)
    (∀ i, z i = ((U.map (algebraMap ℂ F)).mulVec (raw ∘ Equiv.swap 0 o)) i) ∧
      span ℂ (Set.range z) = span ℂ (Set.range raw) := by
  intro raw z
  let c := algebraMap ℂ F
  let y := raw ∘ Equiv.swap 0 o
  have forward (i) : z i = ((U.map c).mulVec y) i := by
    simp only [z,gridChartForms,aeval_C,map_sum,map_mul,mulVec,dotProduct,Matrix.map_apply]
    apply sum_congr rfl
    intro j _
    dsimp only [y,raw,Function.comp_apply]
    generalize Equiv.swap 0 o j = k
    exact Fin.cases (by simp [c]) (fun l => by simp [c]) k
  have back : (U⁻¹.map c).mulVec z = y := by
    have cancel : U⁻¹.map c * U.map c = 1 := by
      change c.mapMatrix U⁻¹ * c.mapMatrix U = _
      rw [← map_mul,U.nonsing_inv_mul unit,map_one]
    rw [funext forward,mulVec_mulVec,cancel,one_mulVec]
  refine ⟨forward,le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)⟩
  · rintro _ ⟨i,rfl⟩
    rw [forward]
    change (∑ j, c (U i j) * raw ((Equiv.swap 0 o) j)) ∈ span ℂ (Set.range raw)
    exact sum_mem fun j _ => by
      rw [← Algebra.smul_def]
      exact smul_mem _ _ (subset_span (Set.mem_range_self _))
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := (Equiv.swap 0 o).surjective i
    change y j ∈ _
    rw [← congrFun back j]
    change (∑ l, c (U⁻¹ j l) * z l) ∈ span ℂ (Set.range z)
    exact sum_mem fun l _ => by
      rw [← Algebra.smul_def]
      exact smul_mem _ _ (subset_span (Set.mem_range_self _))

/-- For one block, the projected field and every section dimension are
the same in the conjugate coordinates and in the original affine pivot. -/
theorem chartProjectedBlockData (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (v : Fin 4 → Fin 8) (o : Fin 5) (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det)
    (x : Fin 5 → FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)) (x0 : x 0 = 1)
    (u : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)) (live : u ≠ 0)
    (coords : ∀ i, aeval (genericPoint I) (gridChartForms o v U i) = u*x i) :
    let J := chartProjectionIdeal I v
    blockField x = IntermediateField.adjoin ℂ (Set.range (genericPoint I ∘ v)) ∧
      ∀ m, biHilbert x (fun _ => 1) m 0 =
        finrank ℂ ((totalSpace m).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap) := by
  intro J
  let F := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)
  let w := genericPoint I
  let E := IntermediateField.adjoin ℂ (Set.range (w ∘ v))
  let raw : Fin 5 → F := Fin.cases 1 (w ∘ v)
  let z (i : Fin 5) := aeval w (gridChartForms o v U i)
  have pair := chartBlockSpans w v o U unit
  have spans : span ℂ (Set.range z) = span ℂ (Set.range raw) := pair.2
  constructor
  · have rawMem (i) : raw i ∈ E :=
      Fin.cases E.one_mem (fun j => IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)) i
    have zMem (i) : z i ∈ E := by
      have inside : span ℂ (Set.range raw) ≤ E.toSubalgebra.toSubmodule := span_le.mpr (by
        rintro _ ⟨j,rfl⟩
        exact rawMem j)
      exact inside (spans ▸ (subset_span (Set.mem_range_self i) : z i ∈ span ℂ (Set.range z)))
    have z0 : z 0 = u := by simp [z,w,coords 0,x0]
    have norm (i) : z i / z 0 = x i := by
      rw [z0,show z i=u*x i from coords i,mul_comm u, mul_div_cancel_right₀ _ live]
    have nx (i) : x i ∈ blockField x := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
    have nz : z 0 ≠ 0 := z0.trans_ne live
    have normalized (i : Fin 5) :
        ((U.map (algebraMap ℂ F)).mulVec (raw ∘ Equiv.swap 0 o)) i /
          ((U.map (algebraMap ℂ F)).mulVec (raw ∘ Equiv.swap 0 o)) 0 = x i :=
      (congrArg₂ (· / ·) (pair.1 i).symm (pair.1 0).symm).trans (norm i)
    have get := recoverChartBlock (blockField x) o (raw ∘ Equiv.swap 0 o) (by simp [raw,Function.comp_def])
      U unit (fun zero => nz ((pair.1 0).trans zero)) (fun i => (normalized i).symm ▸ nx i)
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact norm i ▸ E.div_mem (zMem i) (zMem 0)
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      simpa [raw,w,Function.comp_def,Equiv.swap_apply_self] using get ((Equiv.swap 0 o) i.succ)
  · intro m
    let f := aeval (R := ℂ) (w ∘ v)
    have ker : RingHom.ker f.toRingHom = J := (chartProjectionKernel I v).symm
    let lift : (MvPolynomial (Fin 4) ℂ ⧸ J) →ₐ[ℂ] F :=
      Ideal.Quotient.liftₐ J f (fun P hp => show P ∈ RingHom.ker f.toRingHom from ker.symm ▸ hp)
    have inj : Function.Injective lift := by
      apply (injective_iff_map_eq_zero lift).mpr
      intro z hz
      obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker ▸ (show P ∈ RingHom.ker f.toRingHom from hz))
    have hf : lift.comp (Ideal.Quotient.mkₐ ℂ J) = f := Ideal.Quotient.liftₐ_comp ..
    have mapped := (Submodule.equivMapOfInjective lift.toLinearMap inj
      ((totalSpace m).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap)).finrank_eq
    rw [← Submodule.map_comp,← AlgHom.comp_toLinearMap,hf] at mapped
    have scaling : biHilbert z (fun _ => 1) m 0 = biHilbert x (fun _ => 1) m 0 :=
      biHilbertScaledImage (AlgHom.id ℂ F) Function.injective_id z (fun _ => 1) x (fun _ => 1)
        u 1 live one_ne_zero coords (by simp) m 0
    have changeSpan : biHilbert z (fun _ => 1) m 0 = biHilbert raw (fun _ => 1) m 0 := by
      rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,spans]
    rw [← scaling,changeSpan,chartAffineBlockHilbert,mapped]

/-- The normalized degree is the positive integer affine degree of the
original projected ideal. Its upper bound comes from the parent. -/
theorem chartProjectedBlockDegree (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (v : Fin 4 → Fin 8) (o : Fin 5) (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det)
    (x : Fin 5 → FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)) (x0 : x 0 = 1)
    (u : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)) (live : u ≠ 0)
    (coords : ∀ i, aeval (genericPoint I) (gridChartForms o v U i) = u*x i)
    (k : ℕ) (dim : Algebra.trdeg ℂ (blockField x) = k) (parent : affineDimension I = k+1) :
    let J := chartProjectionIdeal I v
    affineDimension J=k ∧ ∃ e : ℕ, 0<e ∧ projectedDegree x k e ∧ affineDegree J=(e:ℚ) ∧
      ((k+1:ℕ):ℚ)*(e:ℚ) ≤ (2:ℚ)^(k+1)*affineDegree I := by
  intro J
  obtain ⟨fieldEq,hilb⟩ := chartProjectedBlockData I v o U unit x x0 u live coords
  have base : affineDimension J=k := by
    apply Nat.cast_injective (R := Cardinal)
    exact (chartProjectionDimension I v).trans (fieldEq ▸ dim)
  obtain ⟨e,ep,eJ⟩ := affineDegreeNat J
  have leading : (k.factorial:ℚ)*(coordinateHilbert J).coeff k = e := by
    simpa only [affineDegree,base] using eJ
  have traj := (polynomial_coefficient_limit (coordinateHilbert J) k (le_of_eq base)).const_mul (k.factorial:ℚ)
  rw [leading] at traj
  have coe := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  have limit : Tendsto (fun m : ℕ => (k.factorial:ℝ)*biHilbert x (fun _ => 1) m 0/(m:ℝ)^k)
      atTop (𝓝 (e:ℝ)) := by
    apply (show Tendsto _ _ (𝓝 (e:ℝ)) from by
      simpa only [Rat.cast_natCast] using (coe.continuousAt.tendsto.comp traj)).congr'
    filter_upwards [coordinateHilbert_eventually J] with m hm
    dsimp only [Function.comp_apply]
    rw [hilb,← hm]
    push_cast
    ring
  refine ⟨base,e,ep,⟨dim,limit⟩,eJ,?_⟩
  rw [← eJ]
  exact chartProjectionDegreeBound I v k base parent (gridParentGeneric I).2.1

/-- The two alternatives apply directly to the function field and the two
integer axes of a reconstructed parent of the window tree. -/
theorem gridChartProjectedDegrees {K ι : Type} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K 5) (G : GridChartTree ι d) (C : GridChartPiece) [C.1.IsPrime]
    (l r : Fin 5) (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)))
    (coords : GridChartBranchCoordinates T G C l r D) (k : ℕ) (parent : affineDimension C.1 = k+1) :
    ∀ (s : Bool), let v := G.vars.symm ∘ (if s then Sum.inr else Sum.inl)
      let x := if s then D.b else D.a
      let J := chartProjectionIdeal C.1 v
      Algebra.trdeg ℂ (blockField x) = k →
      affineDimension J=k ∧ ∃ e : ℕ, 0<e ∧ projectedDegree x k e ∧ affineDegree J=(e:ℚ) ∧
        ((k+1:ℕ):ℚ)*(e:ℚ) ≤ (2:ℚ)^(k+1)*affineDegree C.1 := by
  intro s
  cases s
  · exact fun dim => chartProjectedBlockDegree C.1 _ G.a _ (integralGridMatrixUnit T l) D.a D.normalized.1
      coords.leftScale coords.leftNonzero coords.left k dim parent
  · exact fun dim => chartProjectedBlockDegree C.1 _ G.b _ (integralGridMatrixUnit T r) D.b D.normalized.2
      coords.rightScale coords.rightNonzero coords.right k dim parent

/-- A proper section through all the projected rows of the cumulative
class is already a strict cut of the actual parent. -/
theorem gridChartProjectedDrop {ι : Type} {d r : ℕ} (G : GridChartTree ι d)
    (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime]
    (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (state : gridChartStateAt G i u (some C,V)) (v : Fin 4 → Fin 8)
    (spanCols : ∀ f : MvPolynomial (Fin 8) ℂ, f.totalDegree ≤ G.degree i →
      ∃ c, Fintype.linearCombination ℂ (G.columns i C) c = f)
    (P : MvPolynomial (Fin 4) ℂ) (room : P.totalDegree ≤ G.degree i)
    (proper : P ∉ chartProjectionIdeal C.1 v)
    (zero : ∀ z : GridChartClass G u i C A,
      eval (gridAffineRatios G.vars G.a G.b (G.dir z.val) ∘ v) P = 0) :
    gridChartStrictChild G u i C V A := by
  obtain ⟨C',same,prime,dim,degree,_,_,hit⟩ := state
  obtain rfl := Option.some.inj same
  let f := rename v P
  have outside : f ∉ C.1 := proper
  obtain ⟨c,rep⟩ := spanCols f ((totalDegree_rename_le v P).trans room)
  exact (gridChartDropOfSection G u i C V A prime dim degree hit f outside c
    (by rw [rep,sub_self]; exact C.1.zero_mem) (fun z hz patch cls => by
      simpa only [f,eval_rename] using zero ⟨⟨z,hz⟩,patch,cls⟩)).2

/-- A class carried by a lower-dimensional projected stratum has a proper
cut in its actual cumulative kernel at the stratum's degree budget. -/
theorem gridChartProjectedStratumDrop {ι : Type} {d r : ℕ} (G : GridChartTree ι d)
    (u : G.box) (i : ℕ) (C : GridChartPiece) [C.1.IsPrime]
    (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (state : gridChartStateAt G i u (some C,V)) (v : Fin 4 → Fin 8)
    (spanCols : ∀ f : MvPolynomial (Fin 8) ℂ, f.totalDegree ≤ G.degree i →
      ∃ c, Fintype.linearCombination ℂ (G.columns i C) c = f)
    (Q : Ideal (MvPolynomial (Fin 4) ℂ)) [Q.IsPrime]
    (inside : chartProjectionIdeal C.1 v ≤ Q)
    (lt : affineDimension Q < affineDimension (chartProjectionIdeal C.1 v))
    (room : affineDegree Q ≤ G.degree i)
    (rows : ∀ z : GridChartClass G u i C A, ∀ f ∈ Q,
      eval (gridAffineRatios G.vars G.a G.b (G.dir z.val) ∘ v) f = 0) :
    gridChartStrictChild G u i C V A := by
  let J := chartProjectionIdeal C.1 v
  have separate : ∃ f ∈ Q, f.totalDegree ≤ G.degree i ∧ f ∉ J := by
    by_contra! all
    have below : Ideal.span {f : MvPolynomial (Fin 4) ℂ | f ∈ Q ∧ f.totalDegree ≤ G.degree i} ≤ J :=
      Ideal.span_le.mpr fun f hf => all f hf.1 hf.2
    have reverse : Q ≤ J := by
      rw [← chartEquationDegree Q (G.degree i) room]
      exact (inferInstance : J.IsPrime).radical_le_iff.mpr below
    exact (ne_of_lt lt) (congrArg affineDimension (le_antisymm reverse inside))
  obtain ⟨f,mem,deg,proper⟩ := separate
  exact gridChartProjectedDrop G u i C V A state v spanCols f deg proper (fun z => rows z f mem)

end
end SquareFreeQuintic
