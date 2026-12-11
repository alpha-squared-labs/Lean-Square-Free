/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetInterpolation
public import SquareFreeQuintic.Geometry.Sections.SectionSpecialization
import Mathlib.Tactic

/-! Laurent coefficients on the boundary torus and their moving limits.
The projective-chart comparisons here apply to arbitrary biforms. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
open scoped BigOperators Topology PowerSeries
noncomputable section

abbrev BiPoly (h : ℕ) := MvPolynomial (Fin h ⊕ Fin h) ℂ

def bidegree {h : ℕ} (P : BiPoly h) (l s : ℕ) : Prop :=
  ∀ m ∈ P.support, (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = s

/-- Coefficient of exponent e in P(a_i,b_i=a_i⁻²), translated to the torus centre z. -/
def boundaryCoefficient {h : ℕ} (P : BiPoly h) (z : Fin h → ℂ) (e : Fin h → ℤ) : ℂ :=
  (∏ i, z i ^ e i) * ∑ m ∈ P.support.filter (fun m =>
    ∀ i, (m (.inl i) : ℤ) - 2*(m (.inr i) : ℤ) = e i), P.coeff m

/-- Coefficients after substituting a_i = z_i u_i, b_i = q_i/(z_i u_i)^2
in a bihomogeneous representative and collecting each Laurent exponent. -/
def externalCoefficient {h : ℕ} (P : BiPoly h) (z q : Fin h → ℂ) (e : Fin h → ℤ) : ℂ :=
  (∏ i, z i ^ e i) * ∑ m ∈ P.support.filter (fun m =>
    ∀ i, (m (.inl i) : ℤ) - 2*(m (.inr i) : ℤ) = e i),
      (∏ i, q i ^ m (.inr i)) * P.coeff m

/-- A pole in a section of second degree one determines its b-row uniquely.
This also covers simple poles, which occur in the leading edge in y. -/
theorem externalCoefficientAtPole {h l : ℕ} (P : BiPoly h) (hP : bidegree P l 1)
    (z q : Fin h → ℂ) (e : Fin h → ℤ) (i : Fin h) (hi : e i < 0) :
    externalCoefficient P z q e = q i * boundaryCoefficient P z e := by
  classical
  unfold externalCoefficient boundaryCoefficient
  rw [mul_left_comm (q i)]
  apply congrArg (fun x : ℂ => (∏ j, z j ^ e j) * x)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
  have htotal := (hP m hm).2
  let J (j : Fin h) := m (.inr j)
  change ∑ j, J j = 1 at htotal
  have hp : 0 < J i := by
    have h := he i
    change (m (.inl i) : ℤ) - 2*(J i : ℤ) = e i at h
    omega
  rw [← Finset.add_sum_erase _ J (Finset.mem_univ i)] at htotal
  have hji : J i = 1 := by omega
  have hj (j : Fin h) (hne : j ≠ i) : J j = 0 := by
    have le := Finset.single_le_sum (f := J) (fun _ _ => Nat.zero_le _) (Finset.mem_erase_of_ne_of_mem hne (Finset.mem_univ j))
    omega
  change (∏ j, q j ^ J j) * P.coeff m = _
  rw [Finset.prod_eq_single i (fun j _ h => by simp [hj j h]) (by simp),hji,pow_one]

theorem externalPoleLimit {h l : ℕ} (P : ℕ → BiPoly h) (hP : ∀ t, bidegree (P t) l 1)
    (z : ℕ → Fin h → ℂ) (q : Fin h → ℂ) (scale : ℕ → ℂ) (e : Fin h → ℤ)
    (i : Fin h) (hi : e i < 0) {v : ℂ}
    (hv : Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t) e) atTop (𝓝 v)) :
    Tendsto (fun t => scale t * externalCoefficient (P t) (z t) q e) atTop (𝓝 (q i*v)) := by
  simpa only [externalCoefficientAtPole _ (hP _) _ q e i hi,mul_left_comm (scale _)] using hv.const_mul (q i)


abbrev ExponentBox (h l s : ℕ) := Fin h → Fin (l+2*s+1)
def exponent {h l s : ℕ} (e : ExponentBox h l s) (i : Fin h) : ℤ := (e i).val - 2*(s : ℤ)

def HasJet {h l s : ℕ} (v : ExponentBox h l s → ℂ) (order : ℕ) : Prop :=
  ∃ u : Fin h → ℕ, (∑ i, u i) ≤ order ∧
    (∑ e, v e * ∏ i, ((Ring.choose (exponent (l := l) (s := s) e i) (u i) : ℤ) : ℂ)) ≠ 0

/-- Apply an integer row-recovery certificate to the complex coefficients
of a boundary limit. Each selected row has order at most the contact bound. -/
theorem boundaryKernelOfCertificate {h l s n m k o : ℕ}
    (col : Fin n → ExponentBox h l s) (inj : Function.Injective col)
    (row : Fin m → Fin h → ℕ) (bound : ∀ r, ∑ i, row r i ≤ o)
    (entry : Fin m → Fin n → ℤ)
    (jet : ∀ r c, entry r c = ∏ i, Ring.choose (exponent (l := l) (s := s) (col c) i) (row r i))
    (B : Fin n → Fin k → ℤ) (sample : Fin k → Fin n) (rec : Fin n → Fin m → ℤ)
    (p : ℤ) (hp : p ≠ 0)
    (certificate : ∀ c d, (∑ r, rec c r * entry r d) +
      p * ∑ i, B c i * (if d = sample i then 1 else 0) = (if d = c then p else 0))
    (v : ExponentBox h l s → ℂ) (supp : ∀ e ∉ Set.range col, v e = 0)
    (v0 : v ≠ 0) (hjet : ¬ HasJet (l := l) (s := s) v o) :
    ∃ d : Fin k → ℂ, d ≠ 0 ∧ ∀ c, v (col c) = ∑ i, (B c i : ℂ)*d i := by
  classical
  let w := v ∘ col
  have hj (r : Fin m) : (∑ c, (entry r c : ℂ)*w c) = 0 := by
    have vanish := not_ne_iff.mp (fun hh => hjet ⟨row r,bound r,hh⟩)
    refine Eq.trans ?_ vanish
    apply Fintype.sum_of_injective col inj
    · intro e he; simp [supp e he]
    · intro c; simp [w,jet,mul_comm]
  have cert (c d : Fin n) : (∑ r, (rec c r : ℂ)*(entry r d : ℂ)) +
      (p : ℂ)*(∑ i, (B c i : ℂ)*(if d = sample i then 1 else 0)) = (if d = c then (p:ℂ) else 0) := by
    exact_mod_cast certificate c d
  have form (c : Fin n) : w c = ∑ i, (B c i : ℂ)*w (sample i) := by
    have eqn := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
      (fun d _ => congrArg (· * w d) (cert c d))
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at eqn
    have zero : (∑ d, ∑ r, (rec c r : ℂ)*(entry r d : ℂ)*w d) = 0 := by
      rw [Finset.sum_comm]
      simp only [mul_assoc,← Finset.mul_sum,hj,mul_zero,Finset.sum_const_zero]
    rw [zero,zero_add] at eqn
    simp only [mul_assoc,← Finset.mul_sum] at eqn
    simp only [Finset.sum_mul] at eqn
    rw [Finset.sum_comm] at eqn
    simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at eqn
    exact mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp) eqn.symm
  refine ⟨w ∘ sample,?_,form⟩
  intro zero
  apply v0
  funext e
  by_cases he : e ∈ Set.range col
  · obtain ⟨c,rfl⟩ := he
    change w c = 0
    simpa only [show ∀ i, w (sample i) = 0 from fun i => congrFun zero i,mul_zero,
      Finset.sum_const_zero] using form c
  · exact supp e he

/-- A fixed set of shifted exponents supporting all the monomials before passage
to the limit still supports every coordinatewise limit of boundary restrictions. -/
theorem boundaryLimitSupported {h l s : ℕ} (S : Set (ExponentBox h l s)) (P : ℕ → BiPoly h)
    (z : ℕ → Fin h → ℂ) (scale : ℕ → ℂ) (v : ExponentBox h l s → ℂ)
    (hS : ∀ t m, m ∈ (P t).support → ∀ e : ExponentBox h l s,
      (∀ i, (m (.inl i) : ℤ) - 2*(m (.inr i) : ℤ) = exponent (l := l) (s := s) e i) → e ∈ S)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := l) (s := s) e)) atTop (𝓝 (v e))) : ∀ e ∉ S, v e = 0 := by
  classical
  intro e he
  apply tendsto_nhds_unique (hv e)
  have vanish (t : ℕ) : boundaryCoefficient (P t) (z t) (exponent (l := l) (s := s) e) = 0 := by
    unfold boundaryCoefficient
    rw [Finset.filter_eq_empty_iff.mpr (fun m hm h => he (hS t m hm e h))]
    simp
  simpa only [vanish,mul_zero] using (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))

/-- The omitted shifted exponent is determined by homogeneity:
the four shifted entries of every (4,1) monomial sum to ten. -/
def homogeneousJetColumn (c : jetColumns) : ExponentBox 4 4 1 :=
  Fin.cons (α := fun _ => Fin 7)
    (Fin.ofNat 7 (10 - ((c.val 0).val + (c.val 1).val + (c.val 2).val))) c.val

theorem quarticBoundaryLimitSupport (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ)
    (hv : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e))) :
    ∀ e ∉ Set.range homogeneousJetColumn, v e = 0 := by
  apply boundaryLimitSupported _ P z scale v _ hv
  intro t m hm e he
  obtain ⟨ha,hb⟩ := hP t m hm
  let I (i : Fin 4) := m (.inl i)
  let J (i : Fin 4) := m (.inr i)
  change ∑ i, I i = 4 at ha
  change ∑ i, J i = 1 at hb
  change ∀ i, (I i : ℤ) - 2 * J i = (e i).val - 2 * (1 : ℤ) at he
  have hcol : (fun i : Fin 3 => ((e i.succ).val : ℤ) - 2) ∈ laurentSupport 3 4 1 := by
    rw [Fin.sum_univ_succ] at ha hb
    exact ⟨_,_,show ∑ i : Fin 3, I i.succ ≤ 4 by omega,
      show ∑ i : Fin 3, J i.succ ≤ 1 by omega,fun i => by simpa using (he i.succ).symm⟩
  let c : jetColumns := ⟨fun i => e i.succ,hcol⟩
  refine ⟨c,funext fun i => Fin.cases ?_ (fun _ => rfl) i⟩
  apply Fin.ext
  change (10 - ((e 1).val + (e 2).val + (e 3).val)) % 7 = (e 0).val
  simp only [Fin.sum_univ_four] at ha hb
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have hsum : (e 0).val + (e 1).val + (e 2).val + (e 3).val = 10 := by omega
  rw [show 10 - ((e 1).val + (e 2).val + (e 3).val) = (e 0).val by omega,
    Nat.mod_eq_of_lt (e 0).isLt]

private theorem projectiveTaylorRow (v : ExponentBox 4 4 1 → ℂ)
    (hs : ∀ e ∉ Set.range homogeneousJetColumn, v e = 0) (u : Fin 3 → ℕ) :
    ∑ c : jetColumns, v (homogeneousJetColumn c) * (jetTaylorEntry u c : ℂ) =
      ∑ e, v e * ∏ i, ((Ring.choose (exponent (l := 4) (s := 1) e i)
        (Fin.cons (α := fun _ => ℕ) 0 u i) : ℤ) : ℂ) := by
  apply Fintype.sum_of_injective homogeneousJetColumn
  · intro a b h
    exact Subtype.ext (funext fun i => congrFun h i.succ)
  · intro e he
    simp [hs e he]
  · intro c
    rw [Fin.prod_univ_succ]
    simp [jetTaylorEntry,homogeneousJetColumn,exponent]

/-- A nonzero homogeneous limit without a jet through degree seven is on
the explicit exceptional line. Its eighth coefficient in this chart is 3a. -/
theorem quarticBoundaryJetAlternative (v : ExponentBox 4 4 1 → ℂ)
    (hs : ∀ e ∉ Set.range homogeneousJetColumn, v e = 0) (hv : v ≠ 0) :
    HasJet (l := 4) (s := 1) v 7 ∨ ∃ a : ℂ, a ≠ 0 ∧
      (∀ c, v (homogeneousJetColumn c) = a * (orderSevenExceptionalVector c : ℂ)) ∧
      (∑ e, v e * ∏ i, ((Ring.choose (exponent (l := 4) (s := 1) e i)
        (![0,1,2,5] i) : ℤ) : ℂ)) = 3*a := by
  classical
  by_cases h : HasJet (l := 4) (s := 1) v 7
  · exact Or.inl h
  right
  let A := orderSevenIntegerMatrix.map (Int.castRingHom ℂ)
  let w : jetColumns → ℂ := fun c => (orderSevenExceptionalVector c : ℂ)
  have hker : v ∘ homogeneousJetColumn ∈ LinearMap.ker A.mulVecLin := by
    ext row
    let u (i) := (row.val i).val
    have wt : (∑ i, Fin.cons (α := fun _ => ℕ) 0 u i) ≤ 7 := by
      simpa [Fin.sum_univ_succ] using row.property
    have vanish := not_ne_iff.mp (fun hn => h ⟨Fin.cons (α := fun _ => ℕ) 0 u,wt,hn⟩)
    change (∑ c : jetColumns, (jetTaylorEntry u c : ℂ) * v (homogeneousJetColumn c)) = 0
    simp_rw [mul_comm (jetTaylorEntry u _ : ℂ)]
    rwa [projectiveTaylorRow v hs u]
  obtain ⟨_,line,eighth⟩ := orderSevenExceptionalLine ℂ
  change LinearMap.ker A.mulVecLin = Submodule.span ℂ {w} at line
  rw [line,Submodule.mem_span_singleton] at hker
  obtain ⟨a,ha⟩ := hker
  have eqn (c : jetColumns) : v (homogeneousJetColumn c) = a*w c := (congrFun ha c).symm
  have nonzero : a ≠ 0 := by
    rintro rfl
    apply hv
    funext e
    by_cases he : e ∈ Set.range homogeneousJetColumn
    · obtain ⟨c,rfl⟩ := he
      simpa using eqn c
    · exact hs e he
  refine ⟨a,nonzero,eqn,?_⟩
  have row := projectiveTaylorRow v hs ![1,2,5]
  change (∑ e, v e * ∏ i, ((Ring.choose (exponent (l := 4) (s := 1) e i)
    (Fin.cons (α := fun _ => ℕ) 0 ![1,2,5] i) : ℤ) : ℂ)) = 3*a
  rw [← row]
  simp_rw [eqn,mul_assoc]
  rw [← Finset.mul_sum]
  change a * (∑ c : jetColumns, (orderSevenExceptionalVector c : ℂ) * _) = 3*a
  rw [eighth,mul_comm]


private def diagonalIndex {h : ℕ} (k : Fin h) : ExponentBox h 1 1 := fun j => if j = k then 1 else 2

/-- Any nonzero moving limit of diagonal bilinear equations has a nonzero
first derivative in at least one of the homogeneous variables. -/
theorem diagonalBoundaryJet {h : ℕ} (P : ℕ → BiPoly h) (c : ℕ → Fin h → ℂ)
    (hP : ∀ t, P t = ∑ i, MvPolynomial.C (c t i) * MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i))
    (z : ℕ → Fin h → ℂ) (scale : ℕ → ℂ) (v : ExponentBox h 1 1 → ℂ)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 1) (s := 1) e)) atTop (𝓝 (v e))) (hv : v ≠ 0) :
    HasJet (l := 1) (s := 1) v 1 := by
  classical
  have hs : ∀ e ∉ Set.range (diagonalIndex (h := h)), v e = 0 := by
    apply boundaryLimitSupported _ P z scale v _ hlim
    intro t m hm e he
    rw [hP] at hm
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    rw [MvPolynomial.C_mul_X_eq_monomial,MvPolynomial.X,MvPolynomial.monomial_mul_monomial] at hi
    obtain rfl : m = _ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hi)
    refine ⟨i,funext fun j => Fin.ext ?_⟩
    have hj := he j
    by_cases eqn : j = i
    · subst j
      simp [exponent] at hj
      simp [diagonalIndex]
      omega
    · simp [exponent,eqn] at hj
      simp [diagonalIndex,eqn]
      omega
  obtain ⟨e,he⟩ := Function.ne_iff.mp hv
  obtain ⟨k,rfl⟩ : e ∈ Set.range diagonalIndex := by
    by_contra hn
    exact he (hs e hn)
  let u := (Pi.single k 1 : Fin h → ℕ)
  refine ⟨u,by simp [u],?_⟩
  have ht (e : ExponentBox h 1 1) : (∏ i, ((Ring.choose (exponent (l := 1) (s := 1) e i) (u i) : ℤ) : ℂ)) =
      (exponent (l := 1) (s := 1) e k : ℂ) := by
    rw [Finset.prod_eq_single k]
    · simp [u]
    · intro j _ hj; simp [u,Pi.single_eq_of_ne hj]
    · simp
  simp_rw [ht]
  rw [Finset.sum_eq_single (diagonalIndex k)]
  · simpa [diagonalIndex,exponent] using he
  · intro e _ hne
    by_cases hh : e ∈ Set.range diagonalIndex
    · obtain ⟨j,rfl⟩ := hh
      have hkj : k ≠ j := fun eqn => hne (eqn ▸ rfl)
      simp [diagonalIndex,exponent,hkj]
    · simp [hs e hh]
  · simp

/-- The unrestricted bound is eight even for moving (4,1) sections. In the
exceptional case its exact coefficient and its projective direction are retained. -/
theorem quarticBoundaryLimitJets (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e))) (hv : v ≠ 0) :
    HasJet (l := 4) (s := 1) v 8 ∧
      (¬ HasJet (l := 4) (s := 1) v 7 → ∃ a : ℂ, a ≠ 0 ∧
        ∀ c, v (homogeneousJetColumn c) = a * (orderSevenExceptionalVector c : ℂ)) := by
  rcases quarticBoundaryJetAlternative v (quarticBoundaryLimitSupport P hP z scale v hlim) hv with
    h | ⟨a,ha,hc,hr⟩
  · obtain ⟨u,hu,hn⟩ := h
    exact ⟨⟨u,by omega,hn⟩,fun hex => (hex ⟨u,hu,hn⟩).elim⟩
  · exact ⟨⟨![0,1,2,5],by decide,hr.trans_ne (mul_ne_zero (by norm_num) ha)⟩,fun _ => ⟨a,ha,hc⟩⟩

/-- At beta=2 multiply the whole external Laurent equation by beta² as well
as by x²y². On either axis the contribution of the fixed beta coordinate
is then 2 to the shifted exponent, an ordinary integer. -/
def quarticPoleWeight (i j : Fin 4) (k : ℕ) (e : ExponentBox 4 4 1) : ℤ :=
  if (e i).val = 0 ∧ (e j).val = k+2 then (2:ℤ)^(e 3).val else 0

private theorem liftAlternantPermutation (b : Bool) (σ : Equiv.Perm (Fin 4)) :
    homogeneousJetColumn (jetAlternantColumn b σ) = fun j => jetAlternantPowers b (σ j) := by
  ext i
  refine Fin.cases ?_ (fun k => rfl) i
  let d (j : Fin 4) := (jetAlternantPowers b j).val
  have he : (∑ j, d j) = 10 := by cases b <;> decide
  have h := Equiv.sum_comp σ d
  rw [he,Fin.sum_univ_four] at h
  change (10-(d (σ 1)+d (σ 2)+d (σ 3)))%7 = d (σ 0)
  rw [show 10-(d (σ 1)+d (σ 2)+d (σ 3)) = d (σ 0) by omega,
    Nat.mod_eq_of_lt (jetAlternantPowers b (σ 0)).isLt]

private theorem exceptionalPoleColumn (i : Fin 4) :
    ∃ c, (homogeneousJetColumn c i).val = 0 ∧ orderSevenExceptionalVector c ≠ 0 := by
  classical
  let σ := Equiv.swap i 0
  let c := jetAlternantColumn true σ
  have hi : jetAlternantPowers true (σ i) = 0 := by simp [σ,jetAlternantPowers]
  have inj : Function.Injective (jetAlternantPowers true) := by decide
  have miss : ∀ j, jetAlternantPowers false j ≠ 0 := by decide
  have same (τ : Equiv.Perm (Fin 4)) : jetAlternantColumn true τ = c ↔ τ = σ := by
    refine ⟨fun h => Equiv.ext (fun j => inj ?_),fun h => h ▸ rfl⟩
    have eq := congrArg (fun v => homogeneousJetColumn v j) h
    simpa only [c,liftAlternantPermutation] using eq
  have other (τ : Equiv.Perm (Fin 4)) : jetAlternantColumn false τ ≠ c := by
    intro h
    have eq := congrArg (fun v => homogeneousJetColumn v i) h
    exact miss (τ i) (by simpa only [c,liftAlternantPermutation,hi] using eq)
  refine ⟨c,by simp only [c,liftAlternantPermutation]; change (jetAlternantPowers true (σ i)).val = 0; rw [hi]; decide,?_⟩
  simp [orderSevenExceptionalVector,jetAlternantCoefficient,same,other]

/-- Every one of the four original rows contains a nonzero monomial with
no factor of its own a-coordinate, uniformly for all sufficiently late
members of an exceptional sequence. -/
theorem exceptionalFourPoleRows (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e)))
    (he : ∀ c, v (homogeneousJetColumn c) = a*(orderSevenExceptionalVector c : ℂ)) :
    ∀ᶠ t in atTop, ∀ i : Fin 4, ∃ m ∈ (P t).support, m (.inr i) = 1 ∧ m (.inl i) = 0 := by
  classical
  rw [Filter.eventually_all]
  intro i
  obtain ⟨c,hc,hn⟩ := exceptionalPoleColumn i
  let d := homogeneousJetColumn c
  have hd : v d ≠ 0 := (he c).trans_ne (mul_ne_zero ha (by exact_mod_cast hn))
  filter_upwards [(hlim d).eventually_ne hd] with t ht
  let e := exponent (l := 4) (s := 1) d
  have hneg : e i = -2 := by simp [e,d,exponent,hc]
  have hs : ((P t).support.filter (fun m => ∀ j, (m (.inl j):ℤ)-2*(m (.inr j):ℤ) = e j)).Nonempty := by
    by_contra! h
    exact ht (by change scale t*boundaryCoefficient (P t) (z t) e = 0; simp [boundaryCoefficient,h])
  obtain ⟨m,hm⟩ := hs
  obtain ⟨hm,hm'⟩ := Finset.mem_filter.mp hm
  have hle := (Finset.single_le_sum (f := fun j => m (.inr j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (hP t m hm).2.le
  have diff := (hm' i).trans hneg
  exact ⟨m,hm,by omega,by omega⟩

private theorem alternantPoleSum (b : Bool) (w : ExponentBox 4 4 1 → ℤ) :
    ∑ c : jetColumns, jetAlternantCoefficient b c * w (homogeneousJetColumn c) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) * w (fun j => jetAlternantPowers b (σ j)) := by
  classical
  simp only [jetAlternantCoefficient,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [liftAlternantPermutation]

/-- Coefficients of the two principal parts after setting the last two
coordinates to 1 and 2 and clearing beta². They are opposite cubics. -/
theorem exceptionalPoleSums (k : Fin 5) :
    (∑ c : jetColumns, orderSevenExceptionalVector c * quarticPoleWeight 0 1 k (homogeneousJetColumn c)) =
      (![24,-28,0,4,0] : Fin 5 → ℤ) k ∧
    (∑ c : jetColumns, orderSevenExceptionalVector c * quarticPoleWeight 1 0 k (homogeneousJetColumn c)) =
      (![(-24),28,0,-4,0] : Fin 5 → ℤ) k := by
  simp only [orderSevenExceptionalVector,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
    alternantPoleSum]
  fin_cases k <;> decide +kernel

def externalPoleSliceCoeff (P : BiPoly 4) (z q : Fin 4 → ℂ) (scale : ℂ)
    (i j : Fin 4) (k : ℕ) : ℂ :=
  ∑ e : ExponentBox 4 4 1, scale * externalCoefficient P z q (exponent (l := 4) (s := 1) e) *
    (quarticPoleWeight i j k e : ℂ)

/-- The exceptional line forces convergence of both external axis slices.
The common scaling of the determinant is retained, as are the q_i factors. -/
theorem exceptionalPoleSliceLimits (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ) (q : Fin 4 → ℂ) (a : ℂ)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e)))
    (he : ∀ c, v (homogeneousJetColumn c) = a*(orderSevenExceptionalVector c : ℂ)) (k : Fin 5) :
    Tendsto (fun t => externalPoleSliceCoeff (P t) (z t) q (scale t) 0 1 k) atTop
      (𝓝 (q 0*a*((![24,-28,0,4,0] : Fin 5 → ℤ) k : ℂ))) ∧
    Tendsto (fun t => externalPoleSliceCoeff (P t) (z t) q (scale t) 1 0 k) atTop
      (𝓝 (q 1*a*((![(-24),28,0,-4,0] : Fin 5 → ℤ) k : ℂ))) := by
  classical
  have hs := quarticBoundaryLimitSupport P hP z scale v hlim
  have proj (i j : Fin 4) :
      Tendsto (fun t => externalPoleSliceCoeff (P t) (z t) q (scale t) i j k) atTop
        (𝓝 (q i*a*((∑ c : jetColumns, orderSevenExceptionalVector c *
          quarticPoleWeight i j k (homogeneousJetColumn c) : ℤ) : ℂ))) := by
    let w := quarticPoleWeight i j k
    have sums : Tendsto (fun t => externalPoleSliceCoeff (P t) (z t) q (scale t) i j k) atTop
        (𝓝 (∑ e, q i * v e * (w e : ℂ))) := by
      apply tendsto_finsetSum
      intro e _
      by_cases he0 : (e i).val = 0
      · have neg : exponent (l := 4) (s := 1) e i < 0 := by simp [exponent,he0]
        exact (externalPoleLimit P hP z q scale _ i neg (hlim e)).mul_const (w e : ℂ)
      · simpa only [w,quarticPoleWeight,he0,false_and,ite_false,Int.cast_zero,mul_zero] using
          (tendsto_const_nhds (x := (0:ℂ)) (f := (atTop : Filter ℕ)))
    convert sums using 2
    push_cast
    rw [Finset.mul_sum]
    apply Fintype.sum_of_injective homogeneousJetColumn
    · intro c d eqn; exact Subtype.ext (funext fun i => congrFun eqn i.succ)
    · intro e h; simp [hs e h]
    · intro c; rw [he]; ring
  simpa only [(exceptionalPoleSums k).1,(exceptionalPoleSums k).2] using And.intro (proj 0 1) (proj 1 0)


open MvPolynomial in
/-- Laurent expansion after base change, including evaluation at a function-field point. -/
theorem externalLaurentExpansionHom {K : Type*} [Field K] (φ : ℂ →+* K) {h l s : ℕ} (P : BiPoly h) (hP : bidegree P l s)
    (z q : Fin h → ℂ) (x : Fin h → K) (hz : ∀ i, z i ≠ 0) (hx : ∀ i, x i ≠ 0) :
    eval₂Hom φ (Sum.elim (fun i => φ (z i)*x i) (fun i => φ (q i) / (φ (z i)*x i)^2)) P =
      ∑ e : ExponentBox h l s, φ (externalCoefficient P z q (exponent (l := l) (s := s) e)) *
        ∏ i, x i ^ exponent (l := l) (s := s) e i := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,externalCoefficient,Finset.sum_filter,map_mul,map_prod,map_zpow₀]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ExponentBox h l s)))]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hl,hs⟩ := hP m hm
  have bounds (i : Fin h) : m (.inl i) ≤ l ∧ m (.inr i) ≤ s := by
    constructor
    · exact (Finset.single_le_sum (f := fun j => m (.inl j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hl.le
    · exact (Finset.single_le_sum (f := fun j => m (.inr j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs.le
  let e : ExponentBox h l s := fun i => ⟨m (.inl i) + 2*(s-m (.inr i)),by have := bounds i; omega⟩
  have matchExp (i : Fin h) : (m (.inl i) : ℤ) - 2*(m (.inr i) : ℤ) = exponent (l := l) (s := s) e i := by
    have := bounds i
    simp only [exponent,e]
    omega
  rw [Finset.sum_eq_single e]
  · simp only [ite_eq_left matchExp,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
    have factors (i : Fin h) : (φ (z i)*x i) ^ m (.inl i) * (φ (q i) / (φ (z i)*x i)^2)^m (.inr i) =
        φ (z i) ^ exponent (l := l) (s := s) e i * φ (q i) ^ m (.inr i) * x i ^ exponent (l := l) (s := s) e i := by
      rw [← matchExp,zpow_sub₀ ((map_ne_zero φ).mpr (hz i)),zpow_sub₀ (hx i),zpow_natCast,zpow_natCast,
        show (2:ℤ)*(m (.inr i):ℤ) = ((2*m (.inr i):ℕ):ℤ) by push_cast; ring]
      simp only [zpow_natCast,div_pow,mul_pow,pow_mul]
      ring
    rw [← Finset.prod_mul_distrib,Finset.prod_congr rfl (fun i _ => factors i),Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    simp only [map_mul,map_prod,map_pow]
    ring
  · intro f _ hne
    have diff : ¬ ∀ i, (m (.inl i) : ℤ)-2*(m (.inr i) : ℤ) = exponent (l := l) (s := s) f i := by
      intro hm
      apply hne
      funext i
      apply Fin.ext
      have heq := (hm i).symm.trans (matchExp i)
      unfold exponent at heq
      omega
    simp [diff]
  · simp

open MvPolynomial in
/-- Evaluation of the collected Laurent coefficients is the literal external
substitution in the original bihomogeneous equation, at every torus point. -/
theorem externalLaurentExpansion {h l s : ℕ} (P : BiPoly h) (hP : bidegree P l s)
    (z q x : Fin h → ℂ) (hz : ∀ i, z i ≠ 0) (hx : ∀ i, x i ≠ 0) :
    eval (Sum.elim (fun i => z i*x i) (fun i => q i / (z i*x i)^2)) P =
      ∑ e : ExponentBox h l s, externalCoefficient P z q (exponent (l := l) (s := s) e) *
        ∏ i, x i ^ exponent (l := l) (s := s) e i := by
  exact externalLaurentExpansionHom (RingHom.id ℂ) P hP z q x hz hx

private abbrev Box := ExponentBox 4 4 1

private def seriesTerm (d : Box → ℂ) (e : Box) (x y : ℕ) : ℂ⟦X⟧[X] :=
  monomial y (PowerSeries.C (d e * (2:ℂ)^(e 3).val) * PowerSeries.X^x)

/-- Fix the last two torus coordinates at 1 and 2. Clear x²y² and the fixed
factor 2²; the remaining x variable embeds in the power series ring. -/
def clearedExternalSection (P : BiPoly 4) (z q : Fin 4 → ℂ) (scale : ℂ) : ℂ⟦X⟧[X] :=
  let d (e : ExponentBox 4 4 1) := scale * externalCoefficient P z q (exponent (l := 4) (s := 1) e)
  ∑ e : ExponentBox 4 4 1, monomial (e 1).val
    (PowerSeries.C (d e * (2:ℂ)^(e 3).val) * PowerSeries.X^(e 0).val)

private def sliceRow (d : Box → ℂ) (axis : Fin 3) : ℂ⟦X⟧[X] :=
  ∑ e : Box, if (if (e 0).val < 2 then (0 : Fin 3) else if (e 1).val < 2 then 1 else 2) = axis then
    seriesTerm d e ((e 0).val - (if axis = 0 then 0 else 2)) ((e 1).val - (if axis = 1 then 0 else 2))
  else 0

theorem noDoublePole {l : ℕ} (P : BiPoly 4) (hP : bidegree P l 1) (z q : Fin 4 → ℂ)
    (e : ExponentBox 4 l 1) (hx : (e 0).val < 2) (hy : (e 1).val < 2) :
    externalCoefficient P z q (exponent (l := l) (s := 1) e) = 0 := by
  unfold externalCoefficient
  rw [Finset.filter_eq_empty_iff.mpr (fun m hm h => ?_)]
  · simp
  have sum := (hP m hm).2
  rw [Fin.sum_univ_four] at sum
  have x := h 0
  have y := h 1
  simp only [exponent] at x y
  omega

private theorem rows_eq_section (P : BiPoly 4) (hP : bidegree P 4 1) (z q : Fin 4 → ℂ) (s : ℂ) :
    let d (e : Box) := s * externalCoefficient P z q (exponent (l := 4) (s := 1) e)
    externalChartPolynomial (sliceRow d 0) (sliceRow d 1) (sliceRow d 2) = clearedExternalSection P z q s := by
  intro d
  change externalChartPolynomial (sliceRow d 0) (sliceRow d 1) (sliceRow d 2) =
    ∑ e, seriesTerm d e (e 0).val (e 1).val
  simp only [externalChartPolynomial,sliceRow,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have yshift (i j : ℕ) : X^2 * seriesTerm d e i j = seriesTerm d e i (j+2) :=
    X_pow_mul_monomial ..
  have xshift (i j : ℕ) : C (PowerSeries.X^2) * seriesTerm d e i j = seriesTerm d e (i+2) j := by
    unfold seriesTerm
    rw [C_mul_monomial,pow_add]
    congr 1
    ring
  by_cases x : (e 0).val < 2 <;> by_cases y : (e 1).val < 2
  · have hw : d e = 0 := by simp [d,noDoublePole P hP z q e x y]
    simp [seriesTerm,x,hw]
  · simp [x,yshift,Nat.sub_add_cancel (Nat.le_of_not_gt y)]
  · simp [x,y,xshift,Nat.sub_add_cancel (Nat.le_of_not_gt x),-map_pow]
  · simp [x,y,mul_assoc,yshift,xshift,Nat.sub_add_cancel (Nat.le_of_not_gt x),
      Nat.sub_add_cancel (Nat.le_of_not_gt y),-map_pow]

private theorem sliceRow_degree (d : Box → ℂ) (axis : Fin 3) : (sliceRow d axis).natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [sliceRow,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e _
  have hn := (e 1).isLt
  fin_cases axis <;> by_cases x : (e 0).val < 2 <;> by_cases y : (e 1).val < 2 <;>
    simp [x,y,seriesTerm,coeff_monomial,show (e 1).val - 2 ≠ k by omega];
    simp [show (e 1).val ≠ k by omega]

private theorem residue_seriesTerm (d : Box → ℂ) (e : Box) (a b k : ℕ) :
    PowerSeries.constantCoeff ((seriesTerm d e a b).coeff k) =
      if a = 0 ∧ b = k then d e * (2:ℂ)^(e 3).val else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = k <;>
    simp [seriesTerm,coeff_monomial,ha,hb]

private theorem sliceRow_constant (d : Box → ℂ) (hd : ∀ e : Box, (e 0).val < 2 → (e 1).val < 2 → d e = 0)
    (k : ℕ) :
    PowerSeries.constantCoeff ((sliceRow d 0).coeff k) = ∑ e, d e * (quarticPoleWeight 0 1 k e : ℂ) ∧
    PowerSeries.constantCoeff ((sliceRow d 1).coeff 0) = ∑ e, d e * (quarticPoleWeight 1 0 0 e : ℂ) := by
  constructor <;> simp only [sliceRow,finsetSum_coeff,map_sum] <;> apply Finset.sum_congr rfl <;> intro e _
  · by_cases x : (e 0).val < 2
    · simp only [x,ite_true,Fin.zero_ne_one,ite_false,Nat.sub_zero,residue_seriesTerm,quarticPoleWeight]
      by_cases y : (e 1).val < 2
      · simp [hd e x y]
      · have iff : (e 1).val-2 = k ↔ (e 1).val = k+2 := by omega
        simp only [iff]
        split_ifs <;> push_cast <;> simp
    · have ne : (e 0).val ≠ 0 := by omega
      by_cases y : (e 1).val < 2 <;> simp [x,y,ne,quarticPoleWeight]
  · by_cases x : (e 0).val < 2
    · have ne : (e 0).val ≠ 0+2 := by omega
      simp [x,ne,quarticPoleWeight]
    · by_cases y : (e 1).val < 2
      · have iff : (e 0).val-2 = 0 ↔ (e 0).val = 2 := by omega
        simp only [x,y,ite_false,ite_true,show (1 : Fin 3) ≠ 0 by decide,Nat.sub_zero,residue_seriesTerm,
          quarticPoleWeight,zero_add,iff,show ((e 0).val = 2 ∧ (e 1).val = 0) ↔ ((e 1).val = 0 ∧ (e 0).val = 2) from and_comm]
        split_ifs <;> push_cast <;> simp
      · have ne : (e 1).val ≠ 0 := by omega
        simp [x,y,ne,quarticPoleWeight]

/-- Under exactly the exceptional-line assumption on the normalized boundary
coefficients, the specialized, cleared equation itself is separable for all
sufficiently late sections. The first chart is tested at beta = 2. -/
theorem exceptionalExternalSeparable (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (q : Fin 4 → ℂ) (hq : q 0 ≠ 0 ∧ q 1 ≠ 0)
    (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e)))
    (he : ∀ c, v (homogeneousJetColumn c) = a*(orderSevenExceptionalVector c : ℂ)) :
    ∀ᶠ t in atTop, ((clearedExternalSection (P t) (z t) q (scale t)).map
      (algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧))).Separable := by
  let d (t : ℕ) (e : Box) := scale t * externalCoefficient (P t) (z t) q (exponent (l := 4) (s := 1) e)
  let row (j : Fin 3) (t : ℕ) := sliceRow (d t) j
  have zero (t : ℕ) (e : Box) (hx : (e 0).val < 2) (hy : (e 1).val < 2) : d t e = 0 := by
    simp [d,noDoublePole _ (hP t) _ _ e hx hy]
  have cf (t k : ℕ) :
      PowerSeries.constantCoeff ((row 0 t).coeff k) = externalPoleSliceCoeff (P t) (z t) q (scale t) 0 1 k ∧
      PowerSeries.constantCoeff ((row 1 t).coeff 0) = externalPoleSliceCoeff (P t) (z t) q (scale t) 1 0 0 :=
    sliceRow_constant (d t) (zero t) k
  let c := q 0*a*4
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hq.1 ha) (by norm_num)
  let F : ℂ[X] := C c * (X^3 - C 7 * X + C 6)
  have degree : F.natDegree = 3 := by
    rw [show F = _ from rfl,natDegree_C_mul hc]
    compute_degree <;> norm_num
  have sep : F.Separable := by
    let r : Fin 3 → ℂ := ![1,2,-3]
    have inj : Function.Injective r := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [r]
    have eqn : F = (∏ i, (X - C (r i))) * C c := by
      simp [F,r,Fin.prod_univ_three,Polynomial.C_ofNat]
      ring
    rw [eqn]
    exact ((separable_prod_X_sub_C_iff).mpr inj).mul_unit (isUnit_C.mpr hc.isUnit)
  have f0 : F.coeff 0 ≠ 0 := by simp [F,coeff_X_pow,hc]
  have coeff (k : Fin 5) : F.coeff k = q 0*a*((![24,-28,0,4,0] : Fin 5 → ℤ) k : ℂ) := by
    simp only [F,coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_C]
    fin_cases k <;> norm_num [c] <;> ring
  have limits := exceptionalPoleSliceLimits P hP z scale v q a hlim he
  have limit (k : ℕ) (hk : k ≤ 4) : Tendsto (fun t => PowerSeries.constantCoeff ((row 0 t).coeff k)) atTop
      (𝓝 (F.coeff k)) := by
    have nk : k < 5 := by omega
    simp_rw [(cf _ k).1]
    rw [coeff ⟨k,nk⟩]
    exact (limits ⟨k,nk⟩).1
  have nz : ∀ᶠ t in atTop, PowerSeries.constantCoeff ((row 1 t).coeff 0) ≠ 0 := by
    simp_rw [(cf _ 0).2]
    exact (limits 0).2.eventually_ne (mul_ne_zero (mul_ne_zero hq.2 ha) (by norm_num))
  have hs := movingExternalRowsSeparable (row 0) (row 1) (row 2) F
    (fun t => ⟨sliceRow_degree _ _,sliceRow_degree _ _,sliceRow_degree _ _⟩) degree sep f0 limit nz
  filter_upwards [hs] with t ht
  simpa only [row,d,rows_eq_section _ (hP t)] using ht


end
end SquareFreeQuintic
