/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceSectionHilbert
import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceValuation
import SquareFreeQuintic.Counting.Lattice.PaddedLatticeSum
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import TauCeti.RingTheory.Valuation.LinearIndependent
import Mathlib.Tactic

/-! The intersection inequality, from the actual section spaces. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Submodule
open scoped Topology Pointwise
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem attainedExponents (v : AddValuation K (WithTop (ℤ ×ₗ ℤ)))
    (scalars : ∀ c : ℂ, c ≠ 0 → v (algebraMap ℂ K c) = 0)
    (cancel : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v x = v y → ∃ c : ℂ, v x < v (x-c • y))
    (W : Submodule ℂ K) [Module.Finite ℂ W] :
    ∃ S : Finset (ℤ × ℤ), (∀ e, e ∈ S ↔ ∃ x ∈ W, v x = ↑(toLex e)) ∧ S.card = Module.finrank ℂ W := by
  classical
  let V : Set (ℤ × ℤ) := {e | ∃ x ∈ W, v x = ↑(toLex e)}
  have nonzero {x : K} {e : ℤ × ℤ} (h : v x = ↑(toLex e)) : x ≠ 0 :=
    v.ne_top_iff.mp (h.trans_ne WithTop.coe_ne_top)
  have representatives (S : Finset (ℤ × ℤ)) (inV : (↑S : Set (ℤ × ℤ)) ⊆ V) :
      ∃ f : S → K, (∀ i, f i ∈ W) ∧ (∀ i, v (f i) = ↑(toLex i.val)) ∧ LinearIndependent ℂ f := by
    choose f hW eq using (fun i : S => inV i.property)
    have smulOrder (i : S) (c : ℂ) (hc : c ≠ 0) : v (c • f i) = ↑(toLex i.val) := by
      rw [Algebra.smul_def,v.map_mul,scalars _ hc,zero_add,eq]
    refine ⟨f,hW,eq,v.toValuation.linearIndependent_of_map_smul_ne ?_ ?_⟩
    · intro i c hc
      exact v.toValuation.ne_zero_iff.mpr (nonzero (smulOrder i c hc))
    · intro i j ne a b ha hb h
      have h' : v (a • f i) = v (b • f j) := h
      rw [smulOrder _ _ ha,smulOrder _ _ hb,WithTop.coe_inj] at h'
      exact ne (Subtype.ext (toLex.injective h'))
  have finite : V.Finite := by
    by_contra! inf
    obtain ⟨S,hS,card⟩ := inf.exists_subset_card_eq (Module.finrank ℂ W+1)
    obtain ⟨f,hW,_,li⟩ := representatives S hS
    let g : S → W := fun i => ⟨f i,hW i⟩
    have indep : LinearIndependent ℂ g := LinearIndependent.of_comp W.subtype li
    have le := indep.fintype_card_le_finrank
    rw [Fintype.card_coe,card] at le
    omega
  let S := finite.toFinset
  have mem (e : ℤ × ℤ) : e ∈ S ↔ e ∈ V := finite.mem_toFinset
  obtain ⟨f,hW,eq,li⟩ := representatives S (fun e he => (mem e).mp he)
  let U := span ℂ (Set.range f)
  have sub : U ≤ W := span_le.mpr (Set.range_subset_iff.mpr hW)
  have equal : U = W := by
    refine le_antisymm sub ?_
    intro x hx
    by_contra hxU
    let T := S.filter (fun e : ℤ × ℤ => ∃ w ∈ W, w ∉ U ∧ v w = ↑(toLex e))
    have bad (z : K) (hz : z ∈ W) (outside : z ∉ U) : ∃ e ∈ T, v z = ↑(toLex e) := by
      have nz : z ≠ 0 := fun h => outside (h ▸ U.zero_mem)
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr nz)
      let e := ofLex r
      have order : v z = ↑(toLex e) := by simpa [e] using hr.symm
      exact ⟨e, mem_filter.mpr ⟨(mem e).mpr ⟨z,hz,order⟩,z,hz,outside,order⟩,order⟩
    obtain ⟨e,he,_⟩ := bad x hx hxU
    obtain ⟨p,hp,maximal⟩ := T.exists_max_image toLex ⟨e,he⟩
    obtain ⟨hpS,w,hw,hout,hv⟩ := mem_filter.mp hp
    let i : S := ⟨p,hpS⟩
    have coeff : f i ∈ U := subset_span (Set.mem_range_self i)
    obtain ⟨c,larger⟩ := cancel (nonzero hv) (nonzero (eq i)) (hv.trans (eq i).symm)
    have still : w-c • f i ∉ U := by
      intro h
      exact hout (by simpa [sub_add_cancel] using U.add_mem h (U.smul_mem c coeff))
    obtain ⟨q,hq,order⟩ := bad _ (W.sub_mem hw (W.smul_mem c (hW i))) still
    rw [hv,order,WithTop.coe_lt_coe] at larger
    exact (maximal q hq).not_gt larger
  refine ⟨S,mem,?_⟩
  rw [← equal,finrank_span_eq_card li,Fintype.card_coe]

private def surfaceSections (D : Branch K) (a b : ℕ) : Submodule ℂ K :=
  span ℂ (biMonomialValues D.a D.b a b)

private theorem surfaceSections_mul (D : Branch K) (a b c d : ℕ) :
    surfaceSections D a b * surfaceSections D c d = surfaceSections D (a+c) (b+d) := by
  simp only [surfaceSections,biMonomialSpanPowers,pow_add]
  ac_rfl

private theorem surfaceSections_finite (D : Branch K) (a b : ℕ) : Module.Finite ℂ (surfaceSections D a b) := by
  apply Module.Finite.of_fg
  rw [surfaceSections,biMonomialSpanPowers]
  exact ((fg_span (Set.finite_range D.a)).pow a).mul ((fg_span (Set.finite_range D.b)).pow b)

private theorem surfaceSections_one (D : Branch K) (a b : ℕ) : (1 : K) ∈ surfaceSections D a b := by
  have l : (1 : Submodule ℂ K) ≤ span ℂ (Set.range D.a) :=
    one_le.mpr (subset_span ⟨0,D.normalized.1⟩)
  have r : (1 : Submodule ℂ K) ≤ span ℂ (Set.range D.b) :=
    one_le.mpr (subset_span ⟨0,D.normalized.2⟩)
  apply Submodule.one_le.mp
  rw [surfaceSections,biMonomialSpanPowers]
  simpa only [one_pow,mul_one] using mul_le_mul' (pow_le_pow_left' l a) (pow_le_pow_left' r b)

private theorem diagonalSections_mono (D : Branch K) : Monotone (fun a => surfaceSections D a a) := by
  intro a b h
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  change surfaceSections D a a ≤ surfaceSections D (a+c) (a+c)
  rw [← surfaceSections_mul]
  exact le_mul_of_one_le_right' (Submodule.one_le.mpr (surfaceSections_one D c c))

private theorem diagonalSectionOfAdjoin (D : Branch K) {x : K}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range D.a ∪ Set.range D.b)) : ∃ m, x ∈ surfaceSections D m m := by
  let L : Submodule ℂ K := span ℂ (Set.range D.a)
  let R : Submodule ℂ K := span ℂ (Set.range D.b)
  have lo : (1 : K) ∈ L := subset_span ⟨0,D.normalized.1⟩
  have ro : (1 : K) ∈ R := subset_span ⟨0,D.normalized.2⟩
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    refine ⟨1,?_⟩
    rw [surfaceSections,biMonomialSpanPowers,pow_one,pow_one]
    rcases hy with hy | hy
    · simpa only [mul_one] using mul_mem_mul (show y ∈ L from subset_span hy) ro
    · simpa only [one_mul] using mul_mem_mul lo (show y ∈ R from subset_span hy)
  | algebraMap c =>
    refine ⟨0,?_⟩
    rw [surfaceSections,biMonomialSpanPowers,pow_zero,pow_zero,one_mul]
    exact Submodule.mem_one.mpr ⟨c,rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨i,hi⟩ := hy
    obtain ⟨j,hj⟩ := hz
    exact ⟨max i j, (surfaceSections D _ _).add_mem (diagonalSections_mono D (le_max_left _ _) hi)
      (diagonalSections_mono D (le_max_right _ _) hj)⟩
  | mul y z _ _ hy hz =>
    obtain ⟨i,hi⟩ := hy
    obtain ⟨j,hj⟩ := hz
    exact ⟨i+j, surfaceSections_mul D i i j j ▸ mul_mem_mul hi hj⟩

private theorem diagonalSectionDenominator (D : Branch K) {x : K} (hx : x ≠ 0) :
    ∃ (m : ℕ) (b : K), b ≠ 0 ∧ b ∈ surfaceSections D m m ∧ b*x ∈ surfaceSections D m m := by
  have mem : x ∈ IntermediateField.adjoin ℂ (Set.range D.a ∪ Set.range D.b) := by rw [D.generated]; exact trivial
  obtain ⟨a,ha,b,hb,eq⟩ := IntermediateField.mem_adjoin_iff_div.mp mem
  have nz : b ≠ 0 := by rintro rfl; exact hx (by simp [eq])
  have prod : b*x = a := by rw [mul_comm b,eq,div_mul_cancel₀ _ nz]
  obtain ⟨i,hi⟩ := diagonalSectionOfAdjoin D ha
  obtain ⟨j,hj⟩ := diagonalSectionOfAdjoin D hb
  exact ⟨max i j,b,nz,diagonalSections_mono D (le_max_right _ _) hj,
    prod.symm ▸ diagonalSections_mono D (le_max_left _ _) hi⟩

private theorem diagonalSectionSquare (D : Branch K) (v : AddValuation K (WithTop (ℤ ×ₗ ℤ)))
    {x y : K} (vx : v x = ↑(toLex (1,0) : ℤ ×ₗ ℤ)) (vy : v y = ↑(toLex (0,1) : ℤ ×ₗ ℤ)) :
    ∃ (c : ℕ) (p : ℤ × ℤ), ∀ e f : ℤ, (e=0 ∨ e=1) → (f=0 ∨ f=1) →
      ∃ z ∈ surfaceSections D c c, v z = ↑(toLex (p + (e,f))) := by
  obtain ⟨m,a,anz,ha,hax⟩ := diagonalSectionDenominator D (v.ne_top_iff.mp (vx.trans_ne WithTop.coe_ne_top))
  obtain ⟨n,b,bnz,hb,hby⟩ := diagonalSectionDenominator D (v.ne_top_iff.mp (vy.trans_ne WithTop.coe_ne_top))
  obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (mul_ne_zero anz bnz))
  refine ⟨m+n,ofLex q,fun e f he hf => ⟨(a*x^e)*(b*y^f),?_ ,?_⟩⟩
  · have first : a*x^e ∈ surfaceSections D m m := by
      rcases he with rfl | rfl
      · simpa using ha
      · simpa using hax
    have later : b*y^f ∈ surfaceSections D n n := by
      rcases hf with rfl | rfl
      · simpa using hb
      · simpa using hby
    exact surfaceSections_mul D m m n n ▸ mul_mem_mul first later
  · have first : v (a*x^e) = v a + ↑(toLex (e,0) : ℤ ×ₗ ℤ) := by
      rcases he with rfl | rfl
      · change v (a*x^(0:ℤ)) = v a + (0 : WithTop (ℤ ×ₗ ℤ))
        simp
      · rw [zpow_one,v.map_mul,vx]
    have later : v (b*y^f) = v b + ↑(toLex (0,f) : ℤ ×ₗ ℤ) := by
      rcases hf with rfl | rfl
      · change v (b*y^(0:ℤ)) = v b + (0 : WithTop (ℤ ×ₗ ℤ))
        simp
      · rw [zpow_one,v.map_mul,vy]
    rw [v.map_mul,first,later,add_add_add_comm,← v.map_mul,hq.symm,← WithTop.coe_add,← WithTop.coe_add]
    congr 1
    have blocks : toLex (e,0) + toLex (0,f) = toLex (e,f) := by
      rw [← toLex_add]
      exact congrArg toLex (Prod.ext (add_zero _) (zero_add _))
    rw [blocks,toLex_add,toLex_ofLex]

private theorem surfaceHilbertSquareRoot (D : Branch K) (dim : Algebra.trdeg ℂ K = 2)
    (tn : Transcendental ℂ D.n) :
    ∃ c : ℕ, ∀ n : ℕ, Real.sqrt (biHilbert D.a D.b n n : ℝ) + Real.sqrt (biHilbert D.a D.b n (2*n) : ℝ) ≤
      Real.sqrt (biHilbert D.a D.b (2*n+c) (3*n+c) : ℝ) := by
  classical
  obtain ⟨v,scalars,cancel,⟨x,vx⟩,⟨y,vy⟩⟩ := twoPlaceValuation tn.isFunctionField_adjoin
    (branchSurfaceFunctionField D tn dim)
  obtain ⟨c,p,padding⟩ := diagonalSectionSquare D v vx vy
  have grids (a b : ℕ) : ∃ S : Finset (ℤ × ℤ), (∀ e, e ∈ S ↔ ∃ z ∈ surfaceSections D a b, v z = ↑(toLex e)) ∧
      S.card = biHilbert D.a D.b a b := by
    let _ := surfaceSections_finite D a b
    exact attainedExponents v scalars cancel (surfaceSections D a b)
  have nonempty {a b : ℕ} {S : Finset (ℤ × ℤ)}
      (mem : ∀ e, e ∈ S ↔ ∃ z ∈ surfaceSections D a b, v z = ↑(toLex e)) : S.Nonempty := by
    exact ⟨(0,0),(mem _).mpr ⟨1,surfaceSections_one D a b,v.map_one⟩⟩
  refine ⟨c,fun n => ?_⟩
  obtain ⟨A,ha,ca⟩ := grids n n
  obtain ⟨B,hb,cb⟩ := grids n (2*n)
  obtain ⟨S,hs,cs⟩ := grids (2*n+c) (3*n+c)
  let C := S.image (· - p)
  have cc : C.card = S.card := Finset.card_image_of_injective _ (fun _ _ eq => sub_left_inj.mp eq)
  have included : ∀ i ∈ A, ∀ j ∈ B, ∀ e f : ℤ, (e=0 ∨ e=1) → (f=0 ∨ f=1) →
      (i.1+j.1+e,i.2+j.2+f) ∈ C := by
    intro i hi j hj e f he hf
    obtain ⟨u,hu,vu⟩ := (ha _).mp hi
    obtain ⟨w,hw,vw⟩ := (hb _).mp hj
    obtain ⟨z,hz,vz⟩ := padding e f he hf
    have product : (u*w)*z ∈ surfaceSections D (2*n+c) (3*n+c) := by
      have raw := mul_mem_mul (mul_mem_mul hu hw) hz
      rw [surfaceSections_mul,surfaceSections_mul] at raw
      simpa only [show n+n=2*n by omega,show n+2*n=3*n by omega] using raw
    refine Finset.mem_image.mpr ⟨i+j+(p+(e,f)), (hs _).mpr ⟨_,product,?_⟩,?_⟩
    · rw [v.map_mul,v.map_mul,vu,vw,vz,← WithTop.coe_add,← WithTop.coe_add,← toLex_add,← toLex_add]
    · ext <;> change _ + _ + (_ + _) - _ = _ + _ + _ <;> ring
  simpa only [cc,ca,cb,cs] using paddedLatticeSum A B C (nonempty ha) (nonempty hb) included

private theorem shiftedSurfaceHilbertLimit (D : Branch K) (dim : Algebra.trdeg ℂ K = 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (c : ℕ) :
    Tendsto (fun n : ℕ => 2*(biHilbert D.a D.b (2*n+c) (3*n+c) : ℝ)/(n:ℝ)^2) atTop
      (𝓝 (4*(d 0:ℝ)+12*d 1+9*d 2)) := by
  obtain ⟨M,L,R,C,h⟩ := branchSurfaceHilbertPolynomial D dim mixed
  apply (quadraticLimit _ (4*d 0*c+10*d 1*c+6*d 2*c+2*L+3*R)
    (((d 0:ℝ)+2*d 1+d 2)*c^2+(L+R)*c+C)).congr'
  filter_upwards [eventually_gt_atTop M] with n hn
  rw [h _ _ (by omega) (by omega)]
  push_cast
  ring

/-- The Hodge index inequality `H² * J² ≤ (HJ)²` for the mixed Hilbert
coefficients of an incidence surface with nonconstant time. A rank-two
valuation identifies section dimensions with finite lattice counts for
the planar Brunn–Minkowski inequality. -/
theorem branchSurfaceHodgeIndex (D : Branch K) (dim : Algebra.trdeg ℂ K = 2) (tn : Transcendental ℂ D.n)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) : d 0*d 2 ≤ d 1^2 := by
  obtain ⟨c,comparison⟩ := surfaceHilbertSquareRoot D dim tn
  let X := (d 0:ℝ)+2*d 1+d 2
  let Y := (d 0:ℝ)+4*d 1+4*d 2
  let Z := 4*(d 0:ℝ)+12*d 1+9*d 2
  have x : Tendsto (fun n : ℕ => 2*(biHilbert D.a D.b n n : ℝ)/(n:ℝ)^2) atTop (𝓝 X) := by
    simpa [mixedVolume,Finset.sum_range_succ,Nat.choose,X] using mixed 1 1 (by decide) (by decide)
  have y : Tendsto (fun n : ℕ => 2*(biHilbert D.a D.b n (2*n) : ℝ)/(n:ℝ)^2) atTop (𝓝 Y) := by
    convert mixed 1 2 (by decide) (by decide) using 1 <;> simp [mixedVolume,Finset.sum_range_succ,Nat.choose,Y]; ring
  have z : Tendsto (fun n : ℕ => 2*(biHilbert D.a D.b (2*n+c) (3*n+c) : ℝ)/(n:ℝ)^2) atTop (𝓝 Z) :=
    shiftedSurfaceHilbertLimit D dim mixed c
  have limit : Real.sqrt X + Real.sqrt Y ≤ Real.sqrt Z := by
    apply le_of_tendsto_of_tendsto ((Real.continuous_sqrt.continuousAt.tendsto.comp x).add
      (Real.continuous_sqrt.continuousAt.tendsto.comp y)) (Real.continuous_sqrt.continuousAt.tendsto.comp z)
    apply Eventually.of_forall
    intro n
    have scaled (m : ℕ) : Real.sqrt (2*(m:ℝ)/(n:ℝ)^2) = Real.sqrt 2 * Real.sqrt (m:ℝ)/(n:ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (Nat.cast_nonneg n)]
    simp only [Function.comp_apply,scaled,← add_div,← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (comparison n) (Real.sqrt_nonneg _)) (Nat.cast_nonneg n)
  have hx := Real.sq_sqrt (show 0 ≤ X by dsimp [X]; positivity)
  have hy := Real.sq_sqrt (show 0 ≤ Y by dsimp [Y]; positivity)
  have hz := Real.sq_sqrt (show 0 ≤ Z by dsimp [Z]; positivity)
  have cross : Real.sqrt X*Real.sqrt Y ≤ (d 0:ℝ)+3*d 1+2*d 2 := by
    have sq := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y)) limit 2
    dsimp [X,Y,Z] at hx hy hz sq ⊢
    nlinarith only [hx,hy,hz,sq]
  have sq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y)) cross 2
  rw [mul_pow,hx,hy] at sq
  dsimp [X,Y] at sq
  exact_mod_cast (show (d 0:ℝ)*d 2 ≤ (d 1:ℝ)^2 by nlinarith only [sq])

end
end SquareFreeQuintic
