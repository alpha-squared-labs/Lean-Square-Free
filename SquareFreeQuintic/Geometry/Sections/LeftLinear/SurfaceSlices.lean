/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceJets
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Topology.Algebra.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic

/-! External quintics. Coordinates 0, 1, 2 are x, y and the reference
coordinate. The Newton substitutions apply to the limit section. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
open scoped PowerSeries Topology
noncomputable section

/-- The external limit coefficient of aᵢ bⱼ bₖ, including both weights. -/
def surfaceEdgeWeight (d q : Fin 3 → ℂ) (c : Fin 18) : ℂ :=
  q (surfaceMonomial c).2.1 * q (surfaceMonomial c).2.2 *
    ∑ i, (surfaceEdgeCoefficient c i : ℂ) * d i

/-- The polynomial in y after clearing x⁴y⁴, evaluated at a chosen x. -/
def surfaceSliceAt {R : Type*} [CommRing R] (φ : ℂ →+* R) (w : Fin 18 → ℂ) (x : R) : R[X] :=
  ∑ c, monomial (surfaceBoundaryColumn c 1).val (φ (w c)*x^(surfaceBoundaryColumn c 0).val)

private theorem sliceMap {R S : Type*} [CommRing R] [CommRing S] (φ : ℂ →+* R)
    (f : R →+* S) (w : Fin 18 → ℂ) (x : R) :
    (surfaceSliceAt φ w x).map f = surfaceSliceAt (f.comp φ) w (f x) := by
  simp [surfaceSliceAt,Polynomial.map_sum]

private theorem sliceDegree {R : Type*} [CommRing R] (φ : ℂ →+* R) (w : Fin 18 → ℂ) (x : R) :
    (surfaceSliceAt φ w x).natDegree ≤ 5 := by
  apply natDegree_sum_le_of_forall_le
  intro c _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (surfaceBoundaryColumn c 1).isLt)

private def weight (p k : ℕ) (c : Fin 18) :=
  p*(surfaceBoundaryColumn c 0).val + k*(surfaceBoundaryColumn c 1).val

/-- Divide the substituted polynomial by zᵐ term by term. Exactness requires
all terms of weight below m to have zero coefficient. -/
private def newtonChart (w : Fin 18 → ℂ) (p k m : ℕ) : ℂ⟦X⟧[X] :=
  ∑ c, monomial (surfaceBoundaryColumn c 1).val
    (PowerSeries.C (w c) * PowerSeries.X^(weight p k c - m))

private theorem chartIdentity (w : Fin 18 → ℂ) (p k m : ℕ)
    (below : ∀ c, weight p k c < m → w c = 0) :
    (surfaceSliceAt PowerSeries.C w (PowerSeries.X^p)).comp (C (PowerSeries.X^k)*X) =
      C (PowerSeries.X^m)*newtonChart w p k m := by
  simp only [surfaceSliceAt,newtonChart,Polynomial.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : weight p k c < m
  · simp [below c h]
  rw [monomial_comp]
  simp only [mul_pow,← map_pow,← C_mul_X_pow_eq_monomial,← mul_assoc,← C_mul]
  apply congrArg (fun s : ℂ⟦X⟧ => C s * X^(surfaceBoundaryColumn c 1).val)
  rw [mul_assoc,← pow_mul,← pow_mul,← pow_add,mul_assoc (PowerSeries.X^m),mul_left_comm,← pow_add,← weight,
    Nat.add_sub_of_le (Nat.le_of_not_lt h)]

private theorem chartResidue (w : Fin 18 → ℂ) (p k m : ℕ)
    (below : ∀ c, weight p k c < m → w c = 0) :
    (newtonChart w p k m).map PowerSeries.constantCoeff =
      ∑ c ∈ Finset.univ.filter (fun c => weight p k c = m),
        monomial (surfaceBoundaryColumn c 1).val (w c) := by
  simp only [newtonChart,Polynomial.map_sum,map_monomial,map_mul,map_pow,
    PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  rcases lt_trichotomy (weight p k c) m with h | h | h
  · simp [below c h,h.ne]
  · simp [h]
  · simp [h.ne',zero_pow (Nat.sub_ne_zero_of_lt h)]

private theorem binomialSimpleRoots {n : ℕ} (hn : 0 < n) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let F := C a * X^n + C b
    ∃ e : Fin n ↪ ℂ, ∀ i, F.IsRoot (e i) ∧ F.derivative.eval (e i) ≠ 0 := by
  classical
  intro F
  have deg : F.natDegree = n := by
    dsimp only [F]
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [ha,hn])]
    simp [ha]
  have deriv (u : ℂ) (h : F.IsRoot u) : F.derivative.eval u ≠ 0 := by
    have nz : u ≠ 0 := by rintro rfl; simp [F,IsRoot,zero_pow hn.ne',hb] at h
    simp [F,derivative_mul,derivative_pow,ha,nz,hn.ne']
  have sep : F.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ F F.derivative).mpr
    intro u
    simpa [aeval_def] using (or_iff_not_imp_left.mpr fun h => deriv u (not_ne_iff.mp h) :
      F.eval u ≠ 0 ∨ F.derivative.eval u ≠ 0)
  let Z := F.roots.toFinset
  have size : Fintype.card Z = n := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots sep),
      splits_iff_card_roots.mp (IsAlgClosed.splits F),deg]
  let e := (Fintype.equivFinOfCardEq size).symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e,fun i => ?_⟩
  have h : F.IsRoot (e i) := isRoot_of_mem_roots (Multiset.mem_toFinset.mp
    (((Fintype.equivFinOfCardEq size).symm i).property))
  exact ⟨h,deriv _ h⟩

private theorem rootsInCharts {o n : ℕ} (hsize : o+n = 5) (w : Fin 18 → ℂ) (p k m : ℕ)
    (hk : 0 < k) (hn : 0 < n) (below : ∀ c, weight p k c < m → w c = 0)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (initial : (newtonChart w p k m).map PowerSeries.constantCoeff = C a*X^n + C b)
    (outer : ∃ e : Fin o ↪ ℂ, ∀ i, e i ≠ 0 ∧
      ((surfaceSliceAt PowerSeries.C w (PowerSeries.X^p)).map PowerSeries.constantCoeff).IsRoot (e i) ∧
      ((surfaceSliceAt PowerSeries.C w (PowerSeries.X^p)).map PowerSeries.constantCoeff).derivative.eval (e i) ≠ 0) :
    let G := surfaceSliceAt PowerSeries.C w (PowerSeries.X^p)
    ∃ e : Fin 5 ↪ ℂ⟦X⟧, ∀ i, G.IsRoot (e i) ∧ G.derivative.eval (e i) ≠ 0 := by
  intro G
  obtain ⟨s,hs⟩ := binomialSimpleRoots hn a b ha hb
  obtain ⟨e,he⟩ := outer
  obtain ⟨f,hf⟩ := simpleRootsFromScaledCharts G (newtonChart w p k m) e s
    (PowerSeries.X^k) (PowerSeries.X^m) (pow_ne_zero _ PowerSeries.X_ne_zero)
    (by simp [hk.ne']) (pow_ne_zero _ PowerSeries.X_ne_zero) he
    (fun i => initial ▸ hs i) (chartIdentity w p k m below)
  let perm := (finCongr hsize).symm.trans finSumFinEquiv.symm
  exact ⟨perm.toEmbedding.trans f,fun i => hf (perm i)⟩

private theorem outerRoot (w : Fin 18 → ℂ) (p : ℕ) (hp : 0 < p)
    (ha : w 6 ≠ 0) (hb : w 12 ≠ 0) :
    let F := (surfaceSliceAt PowerSeries.C w (PowerSeries.X^p)).map PowerSeries.constantCoeff
    ∃ e : Fin 1 ↪ ℂ, ∀ i, e i ≠ 0 ∧ F.IsRoot (e i) ∧ F.derivative.eval (e i) ≠ 0 := by
  intro F
  have atZero : F = X^4 * (C (w 6)*X + C (w 12)) := by
    let s := Finset.univ.filter (fun c : Fin 18 => (surfaceBoundaryColumn c 0).val = 0)
    have hs : s = {6,12} := by decide
    have sum : F = ∑ c ∈ s, monomial (surfaceBoundaryColumn c 1).val (w c) := by
      simp only [F,surfaceSliceAt,Polynomial.map_sum,map_monomial,map_mul,map_pow,
        PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,zero_pow hp.ne',s,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : (surfaceBoundaryColumn c 0).val = 0 <;> simp [h]
    rw [sum,hs]
    simp only [Finset.sum_insert (by decide : (6:Fin 18) ∉ ({12} : Finset (Fin 18))),Finset.sum_singleton,
      show (surfaceBoundaryColumn 6 1).val = 5 by decide,show (surfaceBoundaryColumn 12 1).val = 4 by decide,
      ← C_mul_X_pow_eq_monomial]
    ring
  let r := -w 12 / w 6
  have rn : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have eqn : w 6*r + w 12 = 0 := by dsimp [r]; field_simp; ring
  refine ⟨⟨fun _ => r,fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => ⟨rn,?_,?_⟩⟩
  · change F.IsRoot r
    simp [atZero,IsRoot,eqn]
  · change F.derivative.eval r ≠ 0
    simp [atZero,derivative_mul,eqn,rn,ha]

/-- The three multi-edge cases. In these coordinates xy is an edge. With
two edges, the common vertex is either x or y. The base change x=zᵖ
makes all five simple roots integral over the power series ring. -/
theorem surfaceExternalNewtonRoots (d q : Fin 3 → ℂ) (ha : d 0 ≠ 0)
    (hbc : d 1 ≠ 0 ∨ d 2 ≠ 0) (hx : q 0 ≠ 0) (hy : q 1 ≠ 0) :
    ∃ p ∈ ({1,4,5} : Finset ℕ),
      let G := surfaceSliceAt PowerSeries.C (surfaceEdgeWeight d q) (PowerSeries.X^p)
      ∃ e : Fin 5 ↪ ℂ⟦X⟧, ∀ i, G.IsRoot (e i) ∧ G.derivative.eval (e i) ≠ 0 := by
  let w := surfaceEdgeWeight d q
  have coeffs : w 3 = q 1*q 1*d 0 ∧ w 6 = -(q 0*q 0*d 0) ∧
      w 12 = -(q 0*q 0*d 1) ∧ w 13 = 0 ∧ w 15 = -(q 1*q 1*d 2) := by
    norm_num [w,surfaceEdgeWeight,Fin.sum_univ_three,surfaceMonomial,surfaceEdgeCoefficient]
  obtain ⟨h3,h6,h12,h13,h15⟩ := coeffs
  have h6n : w 6 ≠ 0 := by simp [h6,hx,ha]
  by_cases hb : d 1 = 0
  · have hc := hbc.resolve_left (not_not.mpr hb)
    refine ⟨5,by decide,?_⟩
    have low : ∀ c, weight 5 4 c < 20 → w c = 0 := by
      have indices : ∀ c, weight 5 4 c < 20 → c = 12 ∨ c = 13 := by decide
      intro c h; rcases indices c h with rfl | rfl <;> simp [h12,hb,h13]
    apply rootsInCharts (o := 0) (n := 5) (by decide) w 5 4 20 (by decide) (by decide) low
      (w 6) (w 15) h6n (by simp [h15,hy,hc])
    · rw [chartResidue _ _ _ _ low,show (Finset.univ.filter (fun c => weight 5 4 c = 20)) = {6,15} by decide]
      simp [← C_mul_X_pow_eq_monomial,show (surfaceBoundaryColumn 6 1).val = 5 by decide,
        show (surfaceBoundaryColumn 15 1).val = 0 by decide]
    · exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  have hn : w 12 ≠ 0 := by simp [h12,hb,hx]
  by_cases hc : d 2 = 0
  · refine ⟨4,by decide,?_⟩
    have low : ∀ c, weight 4 5 c < 20 → w c = 0 := by
      have indices : ∀ c, weight 4 5 c < 20 → c = 13 ∨ c = 15 := by decide
      intro c h; rcases indices c h with rfl | rfl <;> simp [h13,h15,hc]
    apply rootsInCharts (o := 1) (n := 4) (by decide) w 4 5 20 (by decide) (by decide) low
      (w 12) (w 3) hn (by simp [h3,ha,hy]) _ (outerRoot w 4 (by decide) h6n hn)
    rw [chartResidue _ _ _ _ low,show (Finset.univ.filter (fun c => weight 4 5 c = 20)) = {3,12} by decide]
    simp [← C_mul_X_pow_eq_monomial,show (surfaceBoundaryColumn 3 1).val = 0 by decide,
      show (surfaceBoundaryColumn 12 1).val = 4 by decide,add_comm]
  · refine ⟨1,by decide,?_⟩
    have lower : ∀ c, 4 ≤ weight 1 1 c := by decide
    have low : ∀ c, weight 1 1 c < 4 → w c = 0 := fun c h => ((lower c).not_gt h).elim
    apply rootsInCharts (o := 1) (n := 4) (by decide) w 1 1 4 (by decide) (by decide) low
      (w 12) (w 15) hn (by simp [h15,hy,hc]) _ (outerRoot w 1 (by decide) h6n hn)
    rw [chartResidue _ _ _ _ low,show (Finset.univ.filter (fun c => weight 1 1 c = 4)) = {12,13,15} by decide]
    simp [← C_mul_X_pow_eq_monomial,show (surfaceBoundaryColumn 12 1).val = 4 by decide,
      show (surfaceBoundaryColumn 15 1).val = 0 by decide,h13]

/-- Formal degrees stay fixed when taking the resultant in a family. -/
private def quinticTest {R : Type*} [CommRing R] (F : R[X]) :=
  F.coeff 5 * F.coeff 0 * F.resultant F.derivative 5 4

private theorem quinticTestMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (F : R[X]) :
    quinticTest (F.map f) = f (quinticTest F) := by
  unfold quinticTest
  rw [Polynomial.derivative_map,resultant_map_map,coeff_map,coeff_map,map_mul,map_mul]

private theorem quinticTestSpec {K : Type*} [Field K] [CharZero K] (F : K[X]) (d : F.natDegree ≤ 5) :
    quinticTest F ≠ 0 ↔ F.natDegree = 5 ∧ F.coeff 0 ≠ 0 ∧ F.Separable := by
  have test (h : F.natDegree = 5) : F.resultant F.derivative 5 4 ≠ 0 ↔ F.Separable := by
    have nz : F ≠ 0 := by intro z; simp [z] at h
    have dh : F.derivative.natDegree = 4 := by simp [natDegree_derivative,h]
    rw [← h,← dh]
    exact ⟨fun hr => by
      by_contra hs
      exact hr (resultant_eq_zero_iff.mpr ⟨Or.inl nz,hs⟩),fun hs => resultant_ne_zero F F.derivative hs⟩
  constructor
  · intro ht
    obtain ⟨⟨a,b⟩,res⟩ := mul_ne_zero_iff.mp ht |>.imp_left mul_ne_zero_iff.mp
    have h := le_antisymm d (le_natDegree_of_ne_zero a)
    exact ⟨h,b,(test h).mp res⟩
  · rintro ⟨h,b,hs⟩
    have nz : F ≠ 0 := fun z => b (by simp [z])
    have a : F.coeff 5 ≠ 0 := by rw [← h,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz
    exact mul_ne_zero (mul_ne_zero a b) ((test h).mpr hs)

/-- Lift a fixed-degree fibre test from a residue field to any field
containing the coefficient ring. -/
theorem quinticFromResidue {R k L : Type*} [CommRing R] [Field k] [CharZero k] [Field L] [CharZero L]
    (F : R[X]) (π : R →+* k) (j : R →+* L) (hj : Function.Injective j)
    (hd : F.natDegree ≤ 5) (deg : (F.map π).natDegree = 5) (bot : (F.map π).coeff 0 ≠ 0)
    (sep : (F.map π).Separable) :
    (F.map j).natDegree = 5 ∧ (F.map j).coeff 0 ≠ 0 ∧ (F.map j).Separable := by
  exact fullDegreeFromResidue (n := 4) F π j hj hd deg bot sep

private theorem sliceConstant (w : Fin 18 → ℂ) : ((surfaceSliceAt C w X).coeff 0).coeff 5 = w 3 := by
  have onlyTerm : ∀ c : Fin 18, (surfaceBoundaryColumn c 1).val = 0 →
      (surfaceBoundaryColumn c 0).val = 5 → c = 3 := by decide
  simp only [surfaceSliceAt,finsetSum_coeff]
  rw [Finset.sum_eq_single 3]
  · rw [coeff_monomial_apply,ite_eq_left (by decide),show (surfaceBoundaryColumn 3 0).val = 5 by decide,
      coeff_C_mul_X_pow]
    simp
  · intro c _ h
    rw [coeff_monomial_apply]
    split_ifs with e
    · rw [coeff_C_mul_X_pow]; simp [Ne.symm (fun h' => h (onlyTerm c e h'))]
    · simp
  · simp

private theorem multiEdgeTest (d q : Fin 3 → ℂ) (ha : d 0 ≠ 0) (hbc : d 1 ≠ 0 ∨ d 2 ≠ 0)
    (hx : q 0 ≠ 0) (hy : q 1 ≠ 0) :
    quinticTest (surfaceSliceAt C (surfaceEdgeWeight d q) X) ≠ 0 := by
  classical
  let w := surfaceEdgeWeight d q
  let F := surfaceSliceAt C w X
  let L := FractionRing ℂ⟦X⟧
  let j := algebraMap ℂ⟦X⟧ L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have : CharZero ℂ⟦X⟧ := charZero_of_injective_ringHom (PowerSeries.C_injective (R := ℂ))
  have : CharZero L := charZero_of_injective_ringHom hj
  obtain ⟨p,_,e,he⟩ := surfaceExternalNewtonRoots d q ha hbc hx hy
  let π : ℂ[X] →+* ℂ⟦X⟧ := eval₂RingHom PowerSeries.C (PowerSeries.X^p)
  let f := j.comp π
  have ev : F.map π = surfaceSliceAt PowerSeries.C w (PowerSeries.X^p) := by
    simp [F,sliceMap,π]
  let G := F.map f
  have eqn : G = (surfaceSliceAt PowerSeries.C w (PowerSeries.X^p)).map j := by
    change F.map (j.comp π) = _
    rw [← ev,Polynomial.map_map]
  let roots := e.trans ⟨j,hj⟩
  have simple (i : Fin 5) : G.IsRoot (roots i) ∧ G.derivative.eval (roots i) ≠ 0 := by
    rw [eqn]
    simp only [roots,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,IsRoot,
      derivative_map,eval_map_apply]
    exact ⟨(map_eq_zero_iff j hj).mpr (he i).1, (fun hh => (he i).2 ((map_eq_zero_iff j hj).mp hh))⟩
  have gn : G ≠ 0 := by intro h; simpa [h] using (simple 0).2
  have sub : (Finset.univ.map roots).val ⊆ G.roots := by
    intro x hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (show x ∈ Finset.univ.map roots from hh)
    exact (mem_roots gn).mpr (simple i).1
  have deg : G.natDegree = 5 := le_antisymm (natDegree_map_le.trans (sliceDegree ..))
    (by simpa using card_le_degree_of_subset_roots sub)
  have sep : G.Separable := separableOfSimpleRootCount _ roots simple (by simp [deg])
  have res := resultant_ne_zero G G.derivative sep
  change G.resultant G.derivative G.natDegree G.derivative.natDegree ≠ 0 at res
  rw [natDegree_derivative,deg] at res
  have hn : F.resultant F.derivative 5 4 ≠ 0 := fun h => res (by
    change (F.map f).resultant (F.map f).derivative 5 4 = 0
    rw [derivative_map,resultant_map_map,h,map_zero])
  have top : F.coeff 5 ≠ 0 := by
    intro h
    have z : G.coeff 5 = 0 := by simp [G,coeff_map,h]
    rw [← deg,coeff_natDegree] at z
    exact gn (leadingCoeff_eq_zero.mp z)
  have bot : F.coeff 0 ≠ 0 := by
    intro h
    have zero := sliceConstant w
    change (F.coeff 0).coeff 5 = w 3 at zero
    simp [h,w,surfaceEdgeWeight,surfaceMonomial,surfaceEdgeCoefficient,Fin.sum_univ_three,
      ha,hy] at zero
  exact mul_ne_zero (mul_ne_zero top bot) hn

private theorem singleEdgeTest (d q : Fin 3 → ℂ) (ha : d 0 = 0) (hb : d 1 = 0) (hc : d 2 ≠ 0)
    (hy : q 1 ≠ 0) (hr : q 2 ≠ 0) (hd : q 1 ≠ q 2) :
    quinticTest (surfaceSliceAt C (surfaceEdgeWeight d q) X) ≠ 0 := by
  let r := q 1/q 2
  let F : ℂ[X] := (5-X)*X^4 + 10*C r*X^2*(1-X) + (C r)^2*(1-5*X)
  have rn : r ≠ 0 := div_ne_zero hy hr
  have r1 : r ≠ 1 := fun hh => hd ((div_eq_one_iff_eq hr).mp hh)
  obtain ⟨deg,bot,sep⟩ := singleEdgeSectionSeparable r rn r1
  change F.natDegree = 5 at deg
  change F.coeff 0 ≠ 0 at bot
  change F.Separable at sep
  let scalar := -(d 2*q 2^2)
  have nz : scalar ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc (pow_ne_zero _ hr))
  let w := surfaceEdgeWeight d q
  have eqn : surfaceSliceAt (RingHom.id ℂ) w 1 = C scalar * F := by
    let S : Finset (Fin 18) := {9,10,11,15,16,17}
    have support : ∀ c ∉ S, surfaceEdgeCoefficient c 2 = 0 := by decide
    rw [surfaceSliceAt,← Finset.sum_subset (Finset.subset_univ S) (fun c _ h => by
      simp [w,surfaceEdgeWeight,Fin.sum_univ_three,ha,hb,support c h])]
    apply Polynomial.funext
    intro y
    norm_num [S,w,surfaceEdgeWeight,Fin.sum_univ_three,surfaceEdgeCoefficient,surfaceMonomial,
      surfaceBoundaryColumn,ha,hb,← C_mul_X_pow_eq_monomial,scalar,F,r,map_div₀]
    field_simp [hr]
    ring
  have ht : quinticTest (surfaceSliceAt (RingHom.id ℂ) w 1) ≠ 0 := by
    apply (quinticTestSpec _ (sliceDegree ..)).mpr
    rw [eqn]
    exact ⟨(natDegree_C_mul nz).trans deg,by simp only [coeff_C_mul]; exact mul_ne_zero nz bot,
      Separable.unit_mul (isUnit_C.mpr nz.isUnit) sep⟩
  have ev : (surfaceSliceAt C w X).map (evalRingHom 1) = surfaceSliceAt (RingHom.id ℂ) w 1 := by
    simp [surfaceSliceAt,Polynomial.map_sum]
  rw [← ev,quinticTestMap] at ht
  exact fun zero => ht (by change _ = 0 at zero; rw [zero,map_zero])

private theorem testEventually (w : ℕ → Fin 18 → ℂ) (v : Fin 18 → ℂ)
    (hw : ∀ c, Tendsto (fun t => w t c) atTop (𝓝 (v c)))
    (hv : quinticTest (surfaceSliceAt C v X) ≠ 0) :
    ∀ᶠ t in atTop, quinticTest (surfaceSliceAt C (w t) X) ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x : ℂ, (quinticTest (surfaceSliceAt C v X)).eval x ≠ 0 := by
    by_contra! h
    exact hv (Polynomial.funext fun x => (h x).trans (eval_zero.symm))
  let F (w : Fin 18 → ℂ) := surfaceSliceAt (RingHom.id ℂ) w x
  have specialize (u : Fin 18 → ℂ) :
      quinticTest (F u) = (quinticTest (surfaceSliceAt C u X)).eval x := by
    have e : F u = (surfaceSliceAt C u X).map (evalRingHom x) := by simp [F,surfaceSliceAt,Polynomial.map_sum]
    exact e ▸ quinticTestMap (evalRingHom x) _
  have hc (k : ℕ) : Tendsto (fun t => (F (w t)).coeff k) atTop (𝓝 ((F v).coeff k)) := by
    simp only [F,surfaceSliceAt,finsetSum_coeff,coeff_monomial_apply,RingHom.id_apply]
    apply tendsto_finsetSum
    intro c _
    split_ifs with h
    · exact (hw c).mul_const _
    · exact tendsto_const_nhds
  have hRes := Polynomial.tendsto_resultant (m := 5) (n := 4)
    (fun i _ => hc i) (fun i _ => by simpa only [coeff_derivative] using (hc (i+1)).mul_const ((i:ℂ)+1) :
      ∀ i ≤ 4, Tendsto (fun t => (F (w t)).derivative.coeff i) atTop (𝓝 ((F v).derivative.coeff i)))
  have htest := ((hc 5).mul (hc 0)).mul hRes
  change Tendsto (fun t => quinticTest (F (w t))) atTop (𝓝 (quinticTest (F v))) at htest
  filter_upwards [htest.eventually_ne ((specialize v).trans_ne hx)] with t ht
  rw [specialize] at ht
  exact fun zero => ht (by rw [zero,eval_zero])

/-- The eighteen actual coefficients in the outside chart of a moving section. -/
def surfaceSliceWeights (P : BiPoly 3) (z q : Fin 3 → ℂ) (s : ℂ) (c : Fin 18) :=
  s * externalCoefficient P z q (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))

/-- In the chart (x,y,1), the recovered polynomial evaluates to the actual
bihomogeneous section times the clearing factor x⁴y⁴ and the moving scale. -/
theorem surfaceSliceAt_eval {K : Type*} [Field K] (φ : ℂ →+* K)
    (P : BiPoly 3) (hP : bidegree P 1 2) (z q : Fin 3 → ℂ) (hz : ∀ i, z i ≠ 0)
    (s : ℂ) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    let u := (![x,y,1] : Fin 3 → K)
    (surfaceSliceAt φ (surfaceSliceWeights P z q s) x).eval y =
      x^4*y^4*φ s * MvPolynomial.eval₂Hom φ
        (Sum.elim (fun i => φ (z i)*u i) (fun i => φ (q i)/(φ (z i)*u i)^2)) P := by
  intro u
  have hu : ∀ i, u i ≠ 0 := by intro i; fin_cases i <;> simp [u,hx,hy]
  rw [surfaceLaurentExpansionHom φ P hP z q u hz hu,Finset.mul_sum]
  simp only [surfaceSliceAt,eval_finsetSum,eval_monomial,surfaceSliceWeights,map_mul]
  apply Finset.sum_congr rfl
  intro c _
  let e := surfaceBoundaryColumn c
  have shift (a : K) (ha : a ≠ 0) (i : Fin 3) :
      a^4*a^(exponent (l := 1) (s := 2) e i) = a^(e i).val := by
    rw [← zpow_natCast a 4,← zpow_add₀ ha]
    simp [exponent]
  simp only [Fin.prod_univ_three,show u 0 = x from rfl,show u 1 = y from rfl,
    show u 2 = 1 from rfl,one_zpow,mul_one]
  rw [← shift x hx 0,← shift y hy 1]
  ring

/-- Each of the four edge cases gives separable specialized quintics
with nonzero endpoints over ℂ(x) for all sufficiently late sections. -/
theorem surfaceExternalGeneric (P : ℕ → BiPoly 3) (hP : ∀ t, bidegree (P t) 1 2)
    (z : ℕ → Fin 3 → ℂ) (q : Fin 3 → ℂ) (hq : ∀ i, q i ≠ 0) (hd : q 1 ≠ q 2)
    (scale : ℕ → ℂ) (v : ExponentBox 3 1 2 → ℂ) (d : Fin 3 → ℂ)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 1) (s := 2) e)) atTop (𝓝 (v e)))
    (edges : ∀ c, v (surfaceBoundaryColumn c) = ∑ i, (surfaceEdgeCoefficient c i : ℂ)*d i)
    (shape : (d 0 ≠ 0 ∧ (d 1 ≠ 0 ∨ d 2 ≠ 0)) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 ≠ 0)) :
    ∀ᶠ t in atTop, let G := (surfaceSliceAt C (surfaceSliceWeights (P t) (z t) q (scale t)) X).map
                    (algebraMap ℂ[X] (FractionRing ℂ[X]))
                  G.natDegree = 5 ∧ G.coeff 0 ≠ 0 ∧ G.Separable := by
  let w t := surfaceSliceWeights (P t) (z t) q (scale t)
  have lim (c : Fin 18) : Tendsto (fun t => w t c) atTop (𝓝 (surfaceEdgeWeight d q c)) := by
    simpa only [w,surfaceSliceWeights,surfaceEdgeWeight,← edges] using surfaceExternalLimit P hP z q scale v hv c
  have good : quinticTest (surfaceSliceAt C (surfaceEdgeWeight d q) X) ≠ 0 := by
    rcases shape with ⟨a,bc⟩ | ⟨a,b,c⟩
    · exact multiEdgeTest d q a bc (hq 0) (hq 1)
    · exact singleEdgeTest d q a b c (hq 1) (hq 2) hd
  let f := algebraMap ℂ[X] (FractionRing ℂ[X])
  filter_upwards [testEventually w _ lim good] with t ht
  apply (quinticTestSpec _ (natDegree_map_le.trans (sliceDegree ..))).mp
  rw [quinticTestMap]
  exact fun h => ht ((map_eq_zero_iff f (IsFractionRing.injective _ _)).mp h)

private theorem surfaceWeightScale (P : BiPoly 3) (z q : Fin 3 → ℂ) (s : ℂ)
    (hz : ∀ i, z i ≠ 0) (hs : s ≠ 0) (c : Fin 18) :
    let r := (surfaceBoundaryColumn c 0).val
    let t := (surfaceBoundaryColumn c 1).val
    surfaceSliceWeights P (fun _ => 1) q 1 c * (z 0/z 2)^r =
      (z 0^4/(s*z 1)) * (surfaceSliceWeights P z q s c * (z 1/z 2)^(5-t)) := by
  intro r t
  let e := exponent (l := 1) (s := 2) (surfaceBoundaryColumn c)
  have scalar : (z 0/z 2)^r = (z 0^4/(s*z 1)) * (s * (∏ i, z i ^ e i) * (z 1/z 2)^(5-t)) := by
    fin_cases c <;> norm_num [r,t,e,exponent,surfaceBoundaryColumn,surfaceMonomial,Fin.prod_univ_three] <;>
      field_simp [hz,hs]
  unfold surfaceSliceWeights externalCoefficient
  simp only [one_zpow,Finset.prod_const_one,one_mul]
  change _ * (z 0/z 2)^r = _ * (s * ((∏ i, z i ^ e i) * _) * _)
  rw [scalar]
  ring

/-- Undo all three nonzero torus-center rescalings before taking the
completion. The change in y rescales roots, and the change in x amounts
to a polynomial substitution in the shared parameter. -/
theorem surfaceUnscaledExternal (P : BiPoly 3) (z q : Fin 3 → ℂ) (hz : ∀ i, z i ≠ 0) (s : ℂ) :
    let k := FractionRing ℂ[X]
    let inc := algebraMap ℂ[X] k
    let F := (surfaceSliceAt C (surfaceSliceWeights P z q s) X).map inc
    let G := (surfaceSliceAt C (surfaceSliceWeights P (fun _ => 1) q 1) X).map inc
    F.natDegree = 5 → F.coeff 0 ≠ 0 → F.Separable → G.natDegree = 5 ∧ G.coeff 0 ≠ 0 ∧ G.Separable := by
  intro k inc F G deg bot sep
  let φ := inc.comp C
  let x := inc X
  let b := surfaceSliceWeights P z q s
  let a := surfaceSliceWeights P (fun _ => 1) q 1
  let c := z 0^4/(s*z 1)
  let u := z 1/z 2
  let v := z 0/z 2
  have hs : s ≠ 0 := by
    rintro rfl
    apply bot
    simp [F,surfaceSliceAt,surfaceSliceWeights]
  have cn : φ c ≠ 0 := (map_ne_zero φ).mpr (div_ne_zero (pow_ne_zero _ (hz 0)) (mul_ne_zero hs (hz 1)))
  have un : φ u ≠ 0 := (map_ne_zero φ).mpr (div_ne_zero (hz 1) (hz 2))
  let π := eval₂RingHom φ (φ v*x)
  let R := surfaceSliceAt C a X
  have eqn : R.map π = C (φ c) * F.scaleRoots (φ u) := by
    have f : F = surfaceSliceAt φ b x := sliceMap .. 
    have f' : R.map π = surfaceSliceAt φ a (φ v*x) := by
      dsimp only [R]
      rw [sliceMap]
      congr 1
      · ext; simp [π]
      · simp [π]
    ext j
    rw [f',coeff_C_mul,coeff_scaleRoots,deg,f]
    simp only [surfaceSliceAt,finsetSum_coeff,coeff_monomial_apply,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · subst j
      have eqc := congrArg φ (surfaceWeightScale P z q s hz hs i)
      change φ (a i * v^_) = φ (c * (b i * u^_)) at eqc
      simp only [map_mul,map_pow] at eqc
      rw [mul_pow,← mul_assoc,eqc]
      ring
    · ring
  have good : quinticTest (R.map π) ≠ 0 := by
    apply (quinticTestSpec _ (natDegree_map_le.trans (sliceDegree ..))).mpr
    rw [eqn]
    exact ⟨by rw [natDegree_C_mul cn,natDegree_scaleRoots,deg],by
      rw [coeff_C_mul,coeff_scaleRoots]; exact mul_ne_zero cn (mul_ne_zero bot (pow_ne_zero _ un)),
      by simpa only [mul_comm (C (φ c))] using (sep.scaleRoots un.isUnit).mul_unit (isUnit_C.mpr cn.isUnit)⟩
  rw [quinticTestMap] at good
  apply (quinticTestSpec _ (natDegree_map_le.trans (sliceDegree ..))).mp
  rw [quinticTestMap]
  exact fun h => good (by rw [(map_eq_zero_iff inc (IsFractionRing.injective _ _)).mp h,map_zero])

/-- Cleared (1,2) section in y over any coefficient ring, with the full
quadratic dependence on the three weights. -/
def surfaceFibrePolynomial {R : Type*} [CommRing R] (φ : ℂ →+* R)
    (b : Fin 18 → ℂ) (q : Fin 3 → R) (x : R) : R[X] :=
  ∑ c, monomial (surfaceBoundaryColumn c 1).val
    (φ (b c)*x^(surfaceBoundaryColumn c 0).val*q (surfaceMonomial c).2.1*q (surfaceMonomial c).2.2)

theorem surfaceFibrePolynomial_map {R S : Type*} [CommRing R] [CommRing S] (φ : ℂ →+* R)
    (b : Fin 18 → ℂ) (q : Fin 3 → R) (x : R) (f : R →+* S) :
    (surfaceFibrePolynomial φ b q x).map f = surfaceFibrePolynomial (f.comp φ) b (f ∘ q) (f x) := by
  simp [surfaceFibrePolynomial,Polynomial.map_sum]

private theorem surfaceFibreConstantWeights {K : Type*} [Field K] (φ : ℂ →+* K)
    (P : BiPoly 3) (hp : bidegree P 1 2) (z q : Fin 3 → ℂ) (s : ℂ) (x : K) :
    let b c := s * boundaryCoefficient P z (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
    surfaceFibrePolynomial φ b (φ ∘ q) x = surfaceSliceAt φ (surfaceSliceWeights P z q s) x := by
  intro b
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (monomial (surfaceBoundaryColumn c 1).val)
  simp only [b,Function.comp_apply,surfaceSliceWeights,surfaceExternalWeight P hp,map_mul]
  ring

/-- Evaluation at free n after a base change. Both sides are polynomials in n,
and agree at the infinite set of constant complex specializations. -/
theorem surfacePencil_eval {K : Type*} [Field K] (φ : ℂ →+* K) (P : BiPoly 3)
    (hp : bidegree P 1 2) (z θ : Fin 3 → ℂ) (hz : ∀ i, z i ≠ 0)
    (s : ℂ) (n x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    let b c := s * boundaryCoefficient P z (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
    let u := (![x,y,1] : Fin 3 → K)
    (surfaceFibrePolynomial φ b (fun i => n-φ (θ i)) x).eval y =
      x^4*y^4*φ s * MvPolynomial.eval₂Hom φ
        (Sum.elim (fun i => φ (z i)*u i) (fun i => (n-φ (θ i))/(φ (z i)*u i)^2)) P := by
  intro b u
  let a i := φ (z i)*u i
  let ψ := C.comp φ
  let F := (surfaceFibrePolynomial ψ b (fun i => X-C (φ (θ i))) (C x)).eval (C y)
  let G := C (x^4*y^4*φ s) * MvPolynomial.eval₂Hom ψ
    (Sum.elim (fun i => C (a i)) (fun i => (X-C (φ (θ i)))*C ((a i)^2)⁻¹)) P
  have fc (t : K) : (evalRingHom t).comp ψ = φ := RingHom.ext (fun c => by simp [ψ])
  have left (t : K) : F.eval t = (surfaceFibrePolynomial φ b (fun i => t-φ (θ i)) x).eval y := by
    have h := eval_map_apply (p := surfaceFibrePolynomial ψ b (fun i => X-C (φ (θ i))) (C x)) (evalRingHom t) (C y)
    simpa only [F,surfaceFibrePolynomial_map,fc,coe_evalRingHom,eval_C,Function.comp_def,eval_sub,eval_X] using h.symm
  have right (t : K) : G.eval t = x^4*y^4*φ s * MvPolynomial.eval₂Hom φ
      (Sum.elim a (fun i => (t-φ (θ i))/(a i)^2)) P := by
    change (evalRingHom t) (_ * _) = _
    rw [map_mul,MvPolynomial.map_eval₂Hom,fc]
    congr 2
    · simp
    · apply congrArg (MvPolynomial.eval₂Hom φ); funext i; cases i <;> simp [div_eq_mul_inv]
  have e : F = G := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective φ.injective).mono
    rintro _ ⟨c,rfl⟩
    change F.eval (φ c) = G.eval (φ c)
    rw [left,right]
    let q i := c-θ i
    have eq : (fun i => φ c-φ (θ i)) = φ ∘ q := funext fun i => (map_sub φ c (θ i)).symm
    rw [eq,surfaceFibreConstantWeights φ P hp z q s x]
    simpa only [q,a,u,map_sub] using surfaceSliceAt_eval φ P hp z (fun i => c-θ i) hz s x y hx hy
  exact (left n).symm.trans ((congrArg (eval n) e).trans (right n))

end
end SquareFreeQuintic
