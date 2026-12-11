/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.LaterLayerCount

/-! The centre and right-end single-segment bounds on the original polynomial. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 3000000 in
/-- The chosen dyadic interval and its cumulative budget give one
counting constant for the original pairs at every starting point. -/
theorem laterWindowBound
    (F : IntPoly) (hf : IrreducibleQuintic F) (lo hi ε exponent : ℝ) (hlo : 1≤lo)
    (row : LaterWindowRow) (hε : 0<ε) (exp : exponent≤1)
    (rows : ∀ η : ℝ, lo≤η → η≤hi → η ∈ laterWindowInterval row ∧
      ∀ j : ℝ, 0≤j → layerBudget (4*laterWindowGridWidth row) j (laterWindowExponents row η j)+ε≤exponent) :
    WindowBound F lo hi exponent := by
  obtain ⟨a₀,ap,f,monic,hf',values⟩ := positiveMonicReduction F hf
  have a1 : (1:ℝ)≤a₀ := by exact_mod_cast ap
  have fdegree : 1≤f.natDegree := by rw [hf'.1]; decide
  let M := arithmeticModel f hf'.2 fdegree
  let θ := M.integralRoot
  have model : RootModel f θ := by
    have eqRoot : (θ:M.Carrier)=M.root := by simpa [θ,monic.leadingCoeff] using M.integralRoot_eq
    refine ⟨monic,?_,?_⟩
    · apply Eq.symm
      apply minpoly.eq_of_irreducible_of_monic hf'.2 _ (monic.map _)
      rw [eqRoot]
      change (f.map (algebraMap ℤ ℚ)).aeval M.root=0
      rw [Polynomial.aeval_map_algebraMap]
      exact M.root_eq
    · apply (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic (IsAlgebraic.of_finite ℚ _)).mpr
      rw [←M.powerBasis_gen]
      exact M.powerBasis.adjoin_gen_eq_top
  let T := integralEmbeddingChart M.Carrier 5 (M.degree_eq.trans hf'.1)
  let σ : Fin 5 ≃ (M.Carrier →ₐ[ℚ] ℂ) := T.σ.trans (RingHom.equivRatAlgHom M.Carrier ℂ)
  have ord (i : Fin 5) (x : M.Carrier) : T.σ i x=σ i x := rfl
  have disc : f.discr≠0 := (monic.discr_ne_zero_iff_separable_map ℚ).mpr hf'.2.separable
  obtain ⟨reps,μ,μp,C,Cp,factor⟩ := balancedFactorization f hf' θ model a₀ a1
  let norms := (reps.filter (fun I => I≠⊥)).image Ideal.absNorm
  let Norm := ↥norms
  have np (m : Norm) : 0 < m.val := by
    obtain ⟨I,hI,he⟩ := mem_image.mp m.property
    exact he ▸ Nat.pos_of_ne_zero (fun hz => (mem_filter.mp hI).2 (Ideal.absNorm_eq_zero_iff.mp hz))
  let H := C*(2:ℝ)^(1/5:ℝ)
  have Hp : 0<H := by dsimp [H]; positivity
  have C₂p : 0<2*C := by positivity
  choose B Bpos ordinary using fun m : Norm => laterLayerBound F hf T f hf' θ model σ ord
    μ m.val a₀ μp (np m) ap H C C (2*C) ε exponent row Hp Cp Cp C₂p hε exp
  let coefficient := ∑ m : Norm, B m
  have coePos : 0≤coefficient := sum_nonneg (fun m _ => (Bpos m).le)
  refine ⟨coefficient+1,by positivity,?_⟩
  filter_upwards [factor,eventually_all.mpr ordinary,
    eventually_gt_atTop (1:ℝ),eventually_gt_atTop (a₀:ℝ),eventually_gt_atTop (f.discr.natAbs:ℝ)] with
    X chooseFactors regular x1 largeA largeDisc
  intro P lower upper
  have xp : 0<X := zero_lt_one.trans x1
  have pp : 0<P := (Real.rpow_pos_of_pos xp lo).trans_le lower
  have pw : X≤P := ((Real.rpow_one X).symm.trans_le (Real.rpow_le_rpow_of_exponent_le x1.le hlo)).trans lower
  let η := Real.log P/Real.log X
  have logPos := Real.log_pos x1
  have ηlo : lo≤η := (le_div_iff₀ logPos).mpr (by
    simpa only [Real.log_rpow xp] using Real.log_le_log (Real.rpow_pos_of_pos xp lo) lower)
  have ηhi : η≤hi := (div_le_iff₀ logPos).mpr (by
    simpa only [Real.log_rpow xp] using Real.log_le_log pp upper)
  have power : X^η=P := by
    rw [Real.rpow_def_of_pos xp]
    have eqn : Real.log X*η=Real.log P := by dsimp [η]; field_simp
    rw [eqn,Real.exp_log pp]
  obtain ⟨window,budget⟩ := rows η ηlo ηhi
  let pairs := divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P)
  have finite : pairs.Finite := ((Set.finite_Iic (Nat.floor (2*X))).prod (Set.finite_Iic (Nat.floor (2*P)))).subset (by
    rintro u ⟨_,hn,_,⟨_,hp⟩,_⟩
    exact ⟨Nat.le_floor hn,Nat.le_floor hp.le⟩)
  let S := finite.toFinset
  have factors (u : S) : ∃ (m : Norm) (α β : 𝓞 M.Carrier),
      (Algebra.norm ℤ α).natAbs=u.val.2*m.val ∧
      (X≤((a₀*u.val.1:ℕ):ℝ) ∧ balancedIntegralInput T θ μ C (a₀*u.val.1,α,β)) ∧
      (∀ k, ‖T.σ k (α:M.Carrier)‖≤H*X^(η/5) ∧ ‖T.σ k (β:M.Carrier)‖≤C*X^((5-2*η)/5)) ∧
      ∀ k, comparable (2*C) ‖σ k (α:M.Carrier)‖ (P^(1/5:ℝ)) ∧
        comparable (2*C) ‖σ k (β:M.Carrier)‖ (X*P^(-2/5:ℝ)) := by
    have mem : u.val ∈ pairs := finite.mem_toFinset.mp u.property
    obtain ⟨nlo,nhi,prime,⟨plo,phi⟩,dvd⟩ := mem
    have excludeA : ¬u.val.2 ∣ a₀ := fun d => (largeA.trans_le (pw.trans plo)).not_ge
      (Nat.cast_le.mpr (Nat.le_of_dvd ap d))
    have cop : u.val.2.Coprime f.discr.natAbs := prime.coprime_iff_not_dvd.mpr (fun d =>
      (largeDisc.trans_le (pw.trans plo)).not_ge (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr disc) d)))
    have fdiv := (values u.val.2 prime excludeA u.val.1).mp dvd
    have low : (a₀:ℝ)*X < ((a₀*u.val.1:ℕ):ℝ) := by
      push_cast
      exact mul_lt_mul_of_pos_left nlo (Nat.cast_pos.mpr ap)
    have high : ((a₀*u.val.1:ℕ):ℝ)≤2*(a₀:ℝ)*X := by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left nhi (Nat.cast_nonneg (α := ℝ) a₀)]
    obtain ⟨I,hI,live,α,β,inc,norm,balance⟩ := chooseFactors (a₀*u.val.1) u.val.2 low high prime.pos cop
      (by simpa only [Nat.cast_mul] using fdiv)
    let m : Norm := ⟨Ideal.absNorm I,mem_image_of_mem _ (mem_filter.mpr ⟨hI,live⟩)⟩
    have xin : X≤((a₀*u.val.1:ℕ):ℝ) := (le_mul_of_one_le_left xp.le a1).trans low.le
    have primePos : 0<(u.val.2:ℝ) := Nat.cast_pos.mpr prime.pos
    refine ⟨m,α,β,norm,⟨xin,inc,(u.val.2:ℝ)^(1/5:ℝ),X*(u.val.2:ℝ)^(-2/5:ℝ),
      Real.rpow_pos_of_pos primePos _,mul_pos xp (Real.rpow_pos_of_pos primePos _),?_⟩,?_,?_⟩
    · intro k
      rw [ord]
      exact balance (σ k)
    · intro k
      rw [ord,ord]
      exact (dyadicBalancedHeights xp Cp power.le power.ge plo phi.le (balance (σ k)).1 (balance (σ k)).2).2.2
    · intro k
      exact dyadicCurveComparable xp.le pp Cp plo phi.le (balance (σ k)).1 (balance (σ k)).2
  choose colour α β norm bal sizes cmp using factors
  let fibre (m : Norm) := S.attach.filter (fun u => colour u=m)
  have fibreBound (m : Norm) : ((fibre m).card:ℝ)≤B m*X^exponent := by
    let val : S ↪ ℕ×ℕ := ⟨Subtype.val,Subtype.val_injective⟩
    let Q := (fibre m).map val
    have inside (q : Q) : q.val ∈ S := by
      obtain ⟨u,_,eq⟩ := mem_map.mp q.property
      change u.val=q.val at eq
      exact eq ▸ u.property
    let lift (q : Q) : S := ⟨q.val,inside q⟩
    have chosen (q : Q) : lift q ∈ fibre m := by
      obtain ⟨u,hu,eq⟩ := mem_map.mp q.property
      exact (Subtype.ext eq : u=lift q) ▸ hu
    have count := regular m η window budget Q (fun q => (a₀*q.val.1,α (lift q),β (lift q)))
    rw [power] at count
    have le := count
      (fun q => ⟨finite.mem_toFinset.mp (inside q),rfl⟩)
      (fun q => bal (lift q)) (fun q => sizes (lift q)) (fun q => by
        have colourEq := (mem_filter.mp (chosen q)).2
        exact ⟨by simpa only [colourEq] using norm (lift q),cmp (lift q)⟩)
    simpa only [Q,card_map] using le
  change (pairs.ncard:ℝ) ≤ (coefficient+1)*X^exponent
  have fibreSum : S.card=∑ m : Norm,(fibre m).card := by
    rw [←card_attach (s := S)]
    exact card_eq_sum_card_fiberwise (f := colour) (fun _ _ => mem_univ _)
  rw [Set.ncard_eq_toFinset_card pairs finite,show finite.toFinset.card=S.card from rfl,fibreSum,Nat.cast_sum]
  exact (sum_le_sum (fun m _ => fibreBound m)).trans (by
    rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg xp.le _))

/-- Segment bounds in the two central windows, with a stronger bound from exponent 127/80. -/
theorem centralWindowBounds
    (F : IntPoly) (hf : IrreducibleQuintic F) :
    WindowBound F 1.485 1.500 0.99993 ∧ WindowBound F 1.500 (5/3) 0.99990 ∧
      WindowBound F (127/80) (5/3) 0.99888 := by
  constructor
  · apply laterWindowBound F hf 1.485 1.500 0.000025 0.99993 (by norm_num) .centralLeft
      (by norm_num) (by norm_num)
    intro η lo hi
    rw [show (1.500:ℝ)=1.5 by norm_num] at hi
    refine ⟨⟨lo,hi⟩,fun j hj => ?_⟩
    change layerBudget (4*0.152) j (centralLeftLayerExponents j)+0.000025 ≤ _
    rw [centralLeftLayerBudget j hj]
    linarith only [hj]
  constructor
  · apply laterWindowBound F hf 1.500 (5/3) 0.00002 0.99990 (by norm_num) .centralRight
      (by norm_num) (by norm_num)
    intro η lo hi
    rw [show (1.500:ℝ)=1.5 by norm_num] at lo
    exact ⟨⟨lo,hi⟩,fun j hj =>
      (centralLayerExponentBounds (η-3/2) j (by linarith only [lo]) (by linarith only [hi]) hj).2.1⟩
  · apply laterWindowBound F hf (127/80) (5/3) 0.00002 0.99888 (by norm_num) .centralRight
      (by norm_num) (by norm_num)
    intro η lo hi
    exact ⟨⟨by linarith only [lo],hi⟩,fun j hj =>
      (centralLayerExponentBounds (η-3/2) j (by linarith only [lo]) (by linarith only [hi]) hj).2.2
        (by linarith only [lo])⟩

/-- Segment bounds in the right window, strengthened from exponent 1.76. -/
theorem rightWindowBounds
    (F : IntPoly) (hf : IrreducibleQuintic F) :
    WindowBound F (5/3) 2.10 0.9985 ∧ WindowBound F 1.76 2.10 0.97976 := by
  constructor
  · apply laterWindowBound F hf (5/3) 2.10 0.0005 0.9985 (by norm_num) .rightEndpoint
      (by norm_num) (by norm_num)
    intro η lo hi
    exact ⟨⟨lo,hi⟩,fun j hj =>
      (rightEndpointLayerExponentBounds (η-5/3) j (by linarith only [lo]) (by linarith only [hi]) hj).1⟩
  · apply laterWindowBound F hf 1.76 2.10 0.00020 0.97976 (by norm_num) .rightEndpoint
      (by norm_num) (by norm_num)
    intro η lo hi
    exact ⟨⟨by linarith only [lo],hi⟩,fun j hj =>
      (rightEndpointLayerExponentBounds (η-5/3) j (by linarith only [lo]) (by linarith only [hi]) hj).2
        (by linarith only [lo])⟩

end
end SquareFreeQuintic
