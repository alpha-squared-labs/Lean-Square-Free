/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetKernel
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.Topology.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-! External specializations for the low-bidegree sections. -/

@[expose] public section
open Polynomial Filter
open scoped PowerSeries Topology
namespace SquareFreeQuintic
noncomputable section

/-- A full-degree separable specialization with nonzero constant term gives
the same three properties after any injective map to a characteristic-zero field. -/
theorem fullDegreeFromResidue {R k L : Type*} [CommRing R] [Field k] [CharZero k] [Field L] [CharZero L]
    (F : R[X]) (π : R →+* k) (j : R →+* L) (hj : Function.Injective j) {n : ℕ}
    (hd : F.natDegree ≤ n+1) (deg : (F.map π).natDegree = n+1) (bot : (F.map π).coeff 0 ≠ 0)
    (sep : (F.map π).Separable) :
    (F.map j).natDegree = n+1 ∧ (F.map j).coeff 0 ≠ 0 ∧ (F.map j).Separable := by
  have dF : F.natDegree = n+1 := le_antisymm hd (deg ▸ natDegree_map_le)
  have dj : (F.map j).natDegree = n+1 := (natDegree_map_eq_of_injective hj F).trans dF
  have db : (F.map j).coeff 0 ≠ 0 := by
    rw [coeff_map] at bot ⊢
    exact fun h => bot (by rw [(map_eq_zero_iff j hj).mp h,map_zero])
  refine ⟨dj,db,?_⟩
  have hr := resultant_ne_zero (F.map π) (F.map π).derivative sep
  change (F.map π).resultant (F.map π).derivative (F.map π).natDegree (F.map π).derivative.natDegree ≠ 0 at hr
  rw [natDegree_derivative,deg,Nat.add_one_sub_one,derivative_map,resultant_map_map] at hr
  by_contra hs
  have hn : F.map j ≠ 0 := fun h => db (by rw [h,coeff_zero])
  have hz := (resultant_eq_zero_iff (f := F.map j) (g := (F.map j).derivative)).mpr ⟨Or.inl hn,hs⟩
  change (F.map j).resultant (F.map j).derivative (F.map j).natDegree (F.map j).derivative.natDegree = 0 at hz
  rw [natDegree_derivative,dj,Nat.add_one_sub_one,derivative_map,resultant_map_map] at hz
  exact hr (by rw [(map_eq_zero_iff j hj).mp hz,map_zero])

/-- Dehomogenized derivative in the other coordinate of a binary quartic. -/
private def polarQuartic (P : ℂ[X]) := C (4:ℂ)*P - X*P.derivative

private theorem polarQuartic_coeff (P : ℂ[X]) (k : ℕ) :
    (polarQuartic P).coeff k = (4-(k:ℂ))*P.coeff k := by
  cases k with
  | zero => simp [polarQuartic]
  | succ k =>
    simp [polarQuartic,coeff_C_mul,coeff_derivative]
    ring

private theorem polarQuartic_degree {P : ℂ[X]} (d : P.natDegree ≤ 4) :
    (polarQuartic P).natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [polarQuartic_coeff]
  by_cases h : k = 4
  · simp [h]
  · simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < k by omega)]

/-- If quartics converge coefficientwise to a separable cubic with nonzero
constant term, all sufficiently late members have at least three distinct,
nonzero, simple roots. The fourth root can go to infinity. -/
theorem cubicSliceSimpleRootsEventually (P : ℕ → ℂ[X]) (F : ℂ[X])
    (dP : ∀ t, (P t).natDegree ≤ 4) (dF : F.natDegree = 3) (sF : F.Separable) (h0 : F.coeff 0 ≠ 0)
    (hc : ∀ k ≤ 4, Tendsto (fun t => (P t).coeff k) atTop (𝓝 (F.coeff k))) :
    ∀ᶠ t in atTop, ∃ a : Fin 3 ↪ ℂ, ∀ i, a i ≠ 0 ∧ (P t).IsRoot (a i) ∧
      (P t).derivative.eval (a i) ≠ 0 := by
  classical
  let Q := polarQuartic F
  have lead : F.coeff 3 ≠ 0 := by
    rw [← dF,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun zero => by simp [zero] at dF)
  have hQ3 : Q.coeff 3 ≠ 0 := by norm_num [Q,polarQuartic_coeff,lead]
  have dQ := le_antisymm (polarQuartic_degree (P := F) (by omega)) (le_natDegree_of_ne_zero hQ3)
  have dder : F.derivative.natDegree = 2 := by simp [natDegree_derivative,dF]
  have coprime : IsCoprime F.derivative Q := by
    obtain ⟨u,v,hu⟩ := sF
    refine ⟨v + C (1/4 : ℂ)*u*X,C (1/4 : ℂ)*u,?_⟩
    have scalar : C (1/4:ℂ) * C 4 = (1 : ℂ[X]) := by rw [← C_mul]; norm_num
    change _ + _ * (C 4*F-X*F.derivative) = 1
    calc
      _ = (C (1/4:ℂ)*C 4)*(u*F) + v*F.derivative := by ring
      _ = 1 := by rw [scalar,one_mul,hu]
  have atLimit : resultant F.derivative Q 3 3 ≠ 0 := by
    have hres := resultant_ne_zero F.derivative Q coprime
    change F.derivative.resultant Q F.derivative.natDegree Q.natDegree ≠ 0 at hres
    rw [dder,dQ] at hres
    change F.derivative.resultant Q (2+1) 3 ≠ 0
    rw [resultant_add_left_deg _ _ _ _ _ dder.le]
    simpa [hQ3] using hres
  have hres := Polynomial.tendsto_resultant (f := fun t => (P t).derivative)
    (g := fun t => polarQuartic (P t)) (f₀ := F.derivative) (g₀ := Q) (m := 3) (n := 3)
    (fun k hk => by simpa only [coeff_derivative] using (hc (k+1) (by omega)).mul_const ((k:ℂ)+1))
    (fun k hk => by simpa only [Q,polarQuartic_coeff] using
      (tendsto_const_nhds (x := 4-(k:ℂ))).mul (hc k (by omega)))
  filter_upwards [hres.eventually_ne atLimit,(hc 0 (by decide)).eventually_ne h0,
    (hc 3 (by decide)).eventually_ne lead] with t ht hz h3
  let G := P t
  let R := G.derivative.resultant (polarQuartic G) 3 3
  have hR : R ≠ 0 := ht
  have dG : G.derivative.natDegree ≤ 3 := (natDegree_derivative_le _).trans
    (Nat.sub_le_sub_right (dP t) 1)
  obtain ⟨u,v,_,_,hb⟩ := exists_mul_add_mul_eq_C_resultant G.derivative (polarQuartic G)
    dG (polarQuartic_degree (dP t)) (Or.inl (by decide))
  have sep : G.Separable := by
    refine ⟨C R⁻¹ * (4*v),C R⁻¹ * (u-X*v),?_⟩
    calc
      _ = C R⁻¹ * (G.derivative*u + polarQuartic G*v) := by unfold polarQuartic; rw [C_ofNat]; ring
      _ = 1 := by rw [hb]; change C R⁻¹ * C R = 1; rw [← C_mul,inv_mul_cancel₀ hR,C_1]
  let Z := G.roots.toFinset
  have size : 3 ≤ Fintype.card Z := by
    change _ ≤ Fintype.card (↥G.roots.toFinset)
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots sep),
      splits_iff_card_roots.mp (IsAlgClosed.splits G)]
    exact le_natDegree_of_ne_zero h3
  obtain ⟨b⟩ : Nonempty (Fin 3 ↪ Z) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using size
  refine ⟨b.trans (Function.Embedding.subtype _),fun i => ?_⟩
  let x := (b i).val
  have hx : G.IsRoot x := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (b i).property)
  change x ≠ 0 ∧ G.IsRoot x ∧ G.derivative.eval x ≠ 0
  refine ⟨fun he => hz (by simpa [IsRoot,he,coeff_zero_eq_eval_zero,G] using hx),hx,?_⟩
  simpa [aeval_def] using sep.aeval_derivative_ne_zero (x := x) (by simpa [aeval_def] using hx)


/-- A residue root with nonzero derivative lifts to a simple root, including
when the leading coefficient of the original polynomial is a nonunit. -/
theorem liftSimpleSeriesRoot {K : Type*} [Field K] (G : K⟦X⟧[X]) {a : K}
    (ha : (G.map PowerSeries.constantCoeff).IsRoot a)
    (hd : (G.map PowerSeries.constantCoeff).derivative.eval a ≠ 0) :
    ∃ u : K⟦X⟧, G.IsRoot u ∧ PowerSeries.constantCoeff u = a ∧ G.derivative.eval u ≠ 0 := by
  let residue := PowerSeries.constantCoeff (R := K)
  have reduce (P : K⟦X⟧[X]) (u : K⟦X⟧) : residue (P.eval u) = (P.map residue).eval (residue u) :=
    (eval_map_apply ..).symm
  have memIdeal (u : K⟦X⟧) : u ∈ Ideal.span {PowerSeries.X} ↔ residue u = 0 := by
    rw [← PowerSeries.ker_constantCoeff, RingHom.mem_ker]
  have unit : IsUnit (G.derivative.eval (PowerSeries.C a)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (residue _)
    rw [reduce,← derivative_map]
    simpa [residue] using hd.isUnit
  obtain ⟨u,hu,he⟩ := G.exists_isRoot_sub_mem (J := Ideal.span {PowerSeries.X})
    (a₀ := PowerSeries.C a) ((memIdeal _).mpr (by
      rw [reduce]; simpa [residue] using ha)) (unit.map _)
  have hc : residue u = a := by
    exact sub_eq_zero.mp (by simpa [residue] using (memIdeal _).mp he)
  refine ⟨u,hu,hc,fun zero => hd ?_⟩
  change (G.map residue).derivative.eval a = 0
  rw [← hc,derivative_map,← reduce,zero,map_zero]

/-- Lift the nonzero roots in the outer chart and the roots in y=t v,
where t has positive order. The chart identity gives simplicity by the
chain rule even if the constant factor l has positive order. -/
theorem simpleRootsFromScaledCharts {K ι κ : Type*} [Field K]
    (G H : K⟦X⟧[X]) (a : ι ↪ K) (b : κ ↪ K)
    (t l : K⟦X⟧) (ht : t ≠ 0) (h₀ : PowerSeries.constantCoeff t = 0) (hl : l ≠ 0)
    (ha : ∀ i, a i ≠ 0 ∧ (G.map PowerSeries.constantCoeff).IsRoot (a i) ∧
      (G.map PowerSeries.constantCoeff).derivative.eval (a i) ≠ 0)
    (hb : ∀ i, (H.map PowerSeries.constantCoeff).IsRoot (b i) ∧
      (H.map PowerSeries.constantCoeff).derivative.eval (b i) ≠ 0)
    (chart : G.comp (C t * X) = C l * H) :
    ∃ y : (ι ⊕ κ) ↪ K⟦X⟧, ∀ i, G.IsRoot (y i) ∧ G.derivative.eval (y i) ≠ 0 := by
  choose u hu hcu hdu using fun i => liftSimpleSeriesRoot G (ha i).2.1 (ha i).2.2
  choose v hv hcv hdv using fun i => liftSimpleSeriesRoot H (hb i).1 (hb i).2
  let y := Sum.elim u (fun i => t*v i)
  have inj : Function.Injective y := by
    intro i j eqn
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have he := congrArg PowerSeries.constantCoeff (show u i = u j from eqn)
        exact congrArg Sum.inl (a.injective (by simpa [hcu] using he))
      | inr j =>
        have he := congrArg PowerSeries.constantCoeff (show u i = t*v j from eqn)
        exact ((ha i).1 (by simpa [h₀,hcu] using he)).elim
    | inr i =>
      cases j with
      | inl j =>
        have he := congrArg PowerSeries.constantCoeff (show u j = t*v i from eqn.symm)
        exact ((ha j).1 (by simpa [h₀,hcu] using he)).elim
      | inr j =>
        have he := congrArg PowerSeries.constantCoeff (mul_left_cancel₀ ht (show t*v i = t*v j from eqn))
        exact congrArg Sum.inr (b.injective (by simpa [hcv] using he))
  refine ⟨⟨y,inj⟩,?_⟩
  intro i
  cases i with
  | inl i => exact ⟨hu i,hdu i⟩
  | inr i =>
    have root := congrArg (eval (v i)) chart
    have deriv := congrArg (fun Q : K⟦X⟧[X] => Q.derivative.eval (v i)) chart
    have vr : H.eval (v i) = 0 := hv i
    change G.IsRoot (t*v i) ∧ G.derivative.eval (t*v i) ≠ 0
    constructor
    · simpa [IsRoot,eval_comp,vr] using root
    · intro hz
      simp [derivative_comp,derivative_mul,eval_comp,hz,hl,hdv i] at deriv

/-- Hensel lifting in the two charts y and y = x v. The two roots over y=0
have zero constant term. The other three have distinct nonzero constants. -/
theorem fiveSimpleRootsFromCharts {K : Type*} [Field K]
    (G H : K⟦X⟧[X]) (a : Fin 3 ↪ K) (b : Fin 2 ↪ K)
    (ha : ∀ i, a i ≠ 0 ∧ (G.map PowerSeries.constantCoeff).IsRoot (a i) ∧
      (G.map PowerSeries.constantCoeff).derivative.eval (a i) ≠ 0)
    (hb : ∀ i, (H.map PowerSeries.constantCoeff).IsRoot (b i) ∧
      (H.map PowerSeries.constantCoeff).derivative.eval (b i) ≠ 0)
    (chart : G.comp (C PowerSeries.X * X) = C (PowerSeries.X ^ 2) * H) :
    ∃ y : (Fin 3 ⊕ Fin 2) ↪ K⟦X⟧, ∀ i, G.IsRoot (y i) ∧ G.derivative.eval (y i) ≠ 0 := by
  exact simpleRootsFromScaledCharts G H a b PowerSeries.X (PowerSeries.X^2) PowerSeries.X_ne_zero
    (by simp) (pow_ne_zero _ PowerSeries.X_ne_zero) ha hb chart

/-- A family of distinct simple roots leaves room for at most one further
root when the degree is at most one more than the size of the family. -/
theorem separableOfSimpleRootCount {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [Nonempty ι] (F : K[X])
    (z : ι ↪ K) (hz : ∀ i, F.IsRoot (z i) ∧ F.derivative.eval (z i) ≠ 0)
    (deg : F.natDegree ≤ Fintype.card ι + 1) : F.Separable := by
  classical
  have ne : F ≠ 0 := by rintro rfl; simpa using (hz (Classical.arbitrary ι)).2
  apply PerfectField.separable_iff_squarefree.mpr
  intro p hp
  obtain ⟨q,hq⟩ := hp
  have nz : p ≠ 0 ∧ q ≠ 0 := by
    constructor <;> intro h <;> apply ne <;> simp [hq,h]
  have vals (i) : q.IsRoot (z i) := by
    have h1 := (hz i).1
    have h2 := (hz i).2
    rw [hq] at h1 h2
    by_cases zero : p.eval (z i) = 0
    · simp [derivative_mul,zero] at h2
    · simpa [IsRoot,zero] using h1
  let roots := Finset.univ.map z
  have size : roots.card = Fintype.card ι := by simp [roots]
  have sub : roots.val ⊆ q.roots := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (show x ∈ roots from hx)
    exact (Polynomial.mem_roots nz.2).mpr (vals i)
  have h5 := Polynomial.card_le_degree_of_subset_roots sub
  rw [size] at h5
  rw [hq,natDegree_mul (mul_ne_zero nz.1 nz.1) nz.2,natDegree_mul nz.1 nz.1] at deg
  have d0 : p.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero d0] at nz ⊢
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hh => nz.1 (by rw [hh,C_0])))

/-- Five distinct simple roots exhaust the possible repeated factors of a
polynomial of degree at most six. The remaining factor has degree at most one. -/
theorem separableOfFiveSimpleRoots {K : Type*} [Field K] [CharZero K] (F : K[X])
    (z : (Fin 3 ⊕ Fin 2) ↪ K) (hz : ∀ i, F.IsRoot (z i) ∧ F.derivative.eval (z i) ≠ 0)
    (deg : F.natDegree ≤ 6) : F.Separable := by
  exact separableOfSimpleRootCount F z hz (by simpa using deg)

/-- Transfer the five simple formal branches to the fraction field and apply
the degree-six bound. -/
theorem separableExternalChart {K : Type*} [Field K] [CharZero K]
    (G H : K⟦X⟧[X]) (a : Fin 3 ↪ K) (b : Fin 2 ↪ K) (deg : G.natDegree ≤ 6)
    (ha : ∀ i, a i ≠ 0 ∧ (G.map PowerSeries.constantCoeff).IsRoot (a i) ∧
      (G.map PowerSeries.constantCoeff).derivative.eval (a i) ≠ 0)
    (hb : ∀ i, (H.map PowerSeries.constantCoeff).IsRoot (b i) ∧
      (H.map PowerSeries.constantCoeff).derivative.eval (b i) ≠ 0)
    (chart : G.comp (C PowerSeries.X * X) = C (PowerSeries.X ^ 2) * H) :
    (G.map (algebraMap K⟦X⟧ (FractionRing K⟦X⟧))).Separable := by
  obtain ⟨y,hy⟩ := fiveSimpleRootsFromCharts G H a b ha hb chart
  let ι := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have : CharZero K⟦X⟧ := charZero_of_injective_ringHom (PowerSeries.C_injective (R := K))
  have : CharZero (FractionRing K⟦X⟧) := charZero_of_injective_ringHom hi
  apply separableOfFiveSimpleRoots _ (y.trans ⟨ι,hi⟩) _ (natDegree_map_le.trans deg)
  intro i
  change (G.map ι).eval (ι (y i)) = 0 ∧ (G.map ι).derivative.eval (ι (y i)) ≠ 0
  rw [derivative_map,eval_map_apply,eval_map_apply]
  exact ⟨map_eq_zero_iff ι hi |>.mpr (hy i).1,fun h => (hy i).2 ((map_eq_zero_iff ι hi).mp h)⟩

private theorem quadraticChartRoots {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    let Q := C u * X^2 + C v
    ∃ b : Fin 2 ↪ ℂ, ∀ i, Q.IsRoot (b i) ∧ Q.derivative.eval (b i) ≠ 0 := by
  intro Q
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-v/u) (by decide : 0 < 2)
  have eqn : r^2*u = -v := (eq_div_iff hu).mp hr
  have hr0 : r ≠ 0 := by rintro rfl; simp [hv] at eqn
  have hd : r ≠ -r := fun hh => hr0 (by linear_combination hh / 2)
  let b : Fin 2 → ℂ := ![r,-r]
  have inj : Function.Injective b := by intro i j; fin_cases i <;> fin_cases j <;> simp [b,hd,hd.symm]
  refine ⟨⟨b,inj⟩,fun i => ?_⟩
  have der (z : ℂ) : Q.derivative.eval z = u*(2*z) := by simp [Q,derivative_mul,derivative_pow]
  change Q.eval (b i) = 0 ∧ Q.derivative.eval (b i) ≠ 0
  rw [der]
  fin_cases i <;> constructor
  · simp [Q,b]; linear_combination eqn
  · simp [b,hu,hr0]
  · simp [Q,b]; linear_combination eqn
  · simp [b,hu,hr0]

/-- The external specialization is separable for all late sections once the
axis coefficients and the exact two-chart identity are known. Only the axis
quartics are assumed to converge; the full polynomials G need not converge. -/
theorem movingExternalSeparable (G H : ℕ → ℂ⟦X⟧[X]) (S : ℕ → ℂ[X]) (u v : ℕ → ℂ)
    (F : ℂ[X]) (hF : F.natDegree = 3) (hsep : F.Separable) (hF0 : F.coeff 0 ≠ 0)
    (hd : ∀ t, (S t).natDegree ≤ 4) (hlim : ∀ k ≤ 4,
      Tendsto (fun t => (S t).coeff k) atTop (𝓝 (F.coeff k)))
    (nonzero : ∀ᶠ t in atTop, u t ≠ 0 ∧ v t ≠ 0)
    (deg : ∀ t, (G t).natDegree ≤ 6)
    (axis : ∀ t, (G t).map PowerSeries.constantCoeff = X^2*S t)
    (origin : ∀ t, (H t).map PowerSeries.constantCoeff = C (u t)*X^2 + C (v t))
    (chart : ∀ t, (G t).comp (C PowerSeries.X * X) = C (PowerSeries.X^2) * H t) :
    ∀ᶠ t in atTop, ((G t).map (algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧))).Separable := by
  filter_upwards [cubicSliceSimpleRootsEventually S F hd hF hsep hF0 hlim,nonzero] with t ha hn
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := quadraticChartRoots hn.1 hn.2
  apply separableExternalChart (G t) (H t) a b (deg t) _ _ (chart t)
  · intro i
    obtain ⟨hne,hr,hs⟩ := ha i
    change (S t).eval (a i) = 0 at hr
    rw [axis]
    exact ⟨hne,by simp [Polynomial.IsRoot,hr],by simp [derivative_mul,hr,hne,hs]⟩
  · simpa only [origin] using hb

/-- The two displayed Newton charts. U and V incorporate the nonzero
external weights in the x and y rows. W contains the two other rows. -/
def externalChartPolynomial (U V W : ℂ⟦X⟧[X]) : ℂ⟦X⟧[X] :=
  X^2*U + C (PowerSeries.X^2)*V + C (PowerSeries.X^2)*X^2*W

private def blownUpChart (U V W : ℂ⟦X⟧[X]) : ℂ⟦X⟧[X] :=
  let L := C PowerSeries.X * X
  X^2*(U.comp L) + V.comp L + C (PowerSeries.X^2)*X^2*(W.comp L)

/-- The degree bound, both initial forms and divisibility by x² after the
substitution y=xv follow from the row formula, including in families with
unbounded coefficients in W. -/
theorem externalRowCharts (U V W : ℂ⟦X⟧[X]) (hU : U.natDegree ≤ 4)
    (hV : V.natDegree ≤ 4) (hW : W.natDegree ≤ 4) :
    let G := externalChartPolynomial U V W
    ∃ H : ℂ⟦X⟧[X], G.natDegree ≤ 6 ∧
      G.map PowerSeries.constantCoeff = X^2 * U.map PowerSeries.constantCoeff ∧
      H.map PowerSeries.constantCoeff =
        C (PowerSeries.constantCoeff (U.coeff 0))*X^2 + C (PowerSeries.constantCoeff (V.coeff 0)) ∧
      G.comp (C PowerSeries.X * X) = C (PowerSeries.X^2)*H := by
  intro G
  refine ⟨blownUpChart U V W,?_,?_,?_,?_⟩
  · unfold G externalChartPolynomial
    compute_degree; omega
  · simp [G,externalChartPolynomial]
  · simp [blownUpChart,Polynomial.map_comp,comp_zero,coeff_zero_eq_eval_zero]
  · simp only [G,externalChartPolynomial,blownUpChart,add_comp,mul_comp,pow_comp,X_comp,C_comp,map_pow]
    ring

theorem movingExternalRowsSeparable (U V W : ℕ → ℂ⟦X⟧[X]) (F : ℂ[X])
    (deg : ∀ t, (U t).natDegree ≤ 4 ∧ (V t).natDegree ≤ 4 ∧ (W t).natDegree ≤ 4)
    (hF : F.natDegree = 3) (hsep : F.Separable) (h0 : F.coeff 0 ≠ 0)
    (hlim : ∀ k ≤ 4, Tendsto (fun t => PowerSeries.constantCoeff ((U t).coeff k)) atTop (𝓝 (F.coeff k)))
    (v0 : ∀ᶠ t in atTop, PowerSeries.constantCoeff ((V t).coeff 0) ≠ 0) :
    ∀ᶠ t in atTop, ((externalChartPolynomial (U t) (V t) (W t)).map
      (algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧))).Separable := by
  choose H hdeg haxis horigin hchart using fun t =>
    externalRowCharts (U t) (V t) (W t) (deg t).1 (deg t).2.1 (deg t).2.2
  exact movingExternalSeparable _ H (fun t => (U t).map PowerSeries.constantCoeff) _ _ F hF hsep h0
    (fun t => natDegree_map_le.trans (deg t).1) (by simpa only [coeff_map] using hlim)
    (((hlim 0 (by decide)).eventually_ne h0).and v0) hdeg haxis horigin hchart


/-- The outside specialization for the single edge in the (1,2) surface
case. Its finite critical parameter on the nonzero torus is r=1. -/
theorem singleEdgeSectionSeparable {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ≠ 0) (hr₁ : r ≠ 1) :
    let F : K[X] := (5-X)*X^4 + 10*C r*X^2*(1-X) + (C r)^2*(1-5*X)
    F.natDegree = 5 ∧ F.coeff 0 ≠ 0 ∧ F.Separable := by
  intro F
  refine ⟨by dsimp [F]; compute_degree <;> norm_num,by simp [F,coeff_zero_eq_eval_zero,hr],?_⟩
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) F F.derivative).mpr
  intro y
  by_contra! h
  let R := algebraMap K (AlgebraicClosure K) r
  have rne : R ≠ 0 := (_root_.map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hr
  have f : (5-y)*y^4 + 10*R*y^2*(1-y) + R^2*(1-5*y) = 0 := by
    simpa [F,R,map_ofNat] using h.1
  have df : 20*y^3-5*y^4 + 20*R*y - 30*R*y^2 - 5*R^2 = 0 := by
    have hd := h.2
    norm_num [F,derivative_mul,derivative_pow,map_ofNat] at hd
    dsimp [R]
    linear_combination hd
  have yn : y ≠ 0 := by rintro rfl; simp [rne] at f
  let v := R/y^2
  have vy : R = v*y^2 := (div_mul_cancel₀ R (pow_ne_zero 2 yn)).symm
  rw [vy] at f df
  have p : 5+10*v+v^2 - y*(1+10*v+5*v^2) = 0 := by
    apply (mul_eq_zero.mp (show (5+10*v+v^2 - y*(1+10*v+5*v^2))*y^4 = 0 by linear_combination f)).resolve_right
    exact pow_ne_zero 4 yn
  have q : 4+4*v - y*(1+6*v+v^2) = 0 := by
    apply (mul_eq_zero.mp (show (4+4*v - y*(1+6*v+v^2))*y^3 = 0 by linear_combination df / 5)).resolve_right
    exact pow_ne_zero 3 yn
  have vv : (v-1)^4 = 0 := by
    linear_combination (1+6*v+v^2)*p - (1+10*v+5*v^2)*q
  have v1 : v = 1 := sub_eq_zero.mp (by simpa using vv)
  rw [v1] at p vy
  have y1 : y = 1 := by linear_combination -p / 16
  exact hr₁ ((algebraMap K (AlgebraicClosure K)).injective (by simpa [R,y1] using vy))

end
end SquareFreeQuintic
