/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import SquareFreeQuintic.Geometry.Sections.MovingBoundary
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! Fixed slices and the two shared variables of the external chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
open scoped PowerSeries BigOperators Topology
noncomputable section

private def sexticPolar {R : Type*} [CommRing R] (F : R[X]) := 6*F - X*F.derivative

private theorem sexticPolar_coeff {R : Type*} [CommRing R] (F : R[X]) (k : ℕ) :
    (sexticPolar F).coeff k = (6-(k:R))*F.coeff k := by
  change (C 6*F - X*F.derivative).coeff k = _
  cases k with
  | zero => simp
  | succ k => simp [coeff_C_mul,coeff_derivative]; ring

private theorem sexticPolar_degree {R : Type*} [CommRing R] (F : R[X]) (h : F.natDegree ≤ 6) :
    (sexticPolar F).natDegree ≤ 5 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [sexticPolar_coeff]
  by_cases eq : k = 6
  · simp [eq]
  · simp [coeff_eq_zero_of_natDegree_lt (show F.natDegree < k by omega)]

private theorem sexticPolar_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (F : R[X]) :
    (sexticPolar F).map f = sexticPolar (F.map f) := by
  simp [sexticPolar,derivative_map]

/-- One full-degree input suffices for padding a coprime resultant to (5,5). -/
private theorem paddedResultant {K : Type*} [Field K] (A B : K[X]) (hc : IsCoprime A B)
    (ha : A.natDegree ≤ 5) (hb : B.natDegree ≤ 5)
    (full : A.coeff 5 ≠ 0 ∨ B.coeff 5 ≠ 0) : A.resultant B 5 5 ≠ 0 := by
  have h := resultant_ne_zero A B hc
  change A.resultant B A.natDegree B.natDegree ≠ 0 at h
  rcases full with full | full
  · have a := le_antisymm ha (le_natDegree_of_ne_zero full)
    rw [a] at h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hb
    calc
      A.resultant B 5 5 = A.coeff 5 ^ k * A.resultant B 5 B.natDegree := by
        conv_lhs => arg 4; rw [hk]
        exact resultant_add_right_deg _ _ _ _ _ le_rfl
      _ ≠ 0 := mul_ne_zero (pow_ne_zero _ full) h
  · have b := le_antisymm hb (le_natDegree_of_ne_zero full)
    rw [b] at h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ha
    calc
      A.resultant B 5 5 = (-1) ^ (5*k) * B.coeff 5 ^ k * A.resultant B A.natDegree 5 := by
        conv_lhs => arg 3; rw [hk]
        exact resultant_add_left_deg _ _ _ _ _ le_rfl
      _ ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero _ full)) h

/-- Homogenize to degree six before testing a single slice. A separable quintic
slice has a single simple point at infinity; a separable sextic has none. -/
theorem separableSexticFromSlice {R K L : Type*} [CommRing R] [Field K] [CharZero K] [Field L]
    (π : R →+* K) (ι : R →+* L) (hi : Function.Injective ι)
    (F : R[X]) (deg : F.natDegree ≤ 6) (h5 : 5 ≤ (F.map π).natDegree)
    (hs : (F.map π).Separable) : (F.map ι).Separable := by
  let f := F.map π
  have df : f.natDegree ≤ 6 := natDegree_map_le.trans deg
  have fne : f ≠ 0 := by intro h; change 5 ≤ f.natDegree at h5; simp [h] at h5
  have full : f.derivative.coeff 5 ≠ 0 ∨ (sexticPolar f).coeff 5 ≠ 0 := by
    by_cases h : f.natDegree = 6
    · left
      rw [coeff_derivative,show 5+1=6 by decide,← h,coeff_natDegree]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr fne) (by norm_num)
    · right
      change 5 ≤ f.natDegree at h5
      have d : f.natDegree = 5 := by omega
      rw [sexticPolar_coeff,show (6:K)-(5:ℕ) = 1 by norm_num,one_mul,← d,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr fne
  have hc : IsCoprime f.derivative (sexticPolar f) := by
    obtain ⟨u,v,hu⟩ := hs
    refine ⟨v + C (1/6 : K)*u*X,C (1/6 : K)*u,?_⟩
    have scalar : C (1/6:K) * (6:K[X]) = 1 := by
      change C _ * C _ = 1
      rw [← C_mul]; norm_num
    calc
      _ = (C (1/6:K)*6)*(u*f) + v*f.derivative := by unfold sexticPolar; ring
      _ = 1 := by rw [scalar,one_mul]; exact hu
  have res := paddedResultant _ _ hc ((natDegree_derivative_le _).trans
    (Nat.sub_le_sub_right df 1)) (sexticPolar_degree _ df) full
  let r := F.derivative.resultant (sexticPolar F) 5 5
  have hr : r ≠ 0 := by
    intro he
    apply res
    calc
      _ = π r := by
        dsimp only [f,r]
        rw [derivative_map, ← sexticPolar_map π F, resultant_map_map]
      _ = 0 := (congrArg π he).trans (map_zero π)
  let g := F.map ι
  have dg : g.natDegree ≤ 6 := natDegree_map_le.trans deg
  obtain ⟨u,v,_,_,hb⟩ := exists_mul_add_mul_eq_C_resultant g.derivative (sexticPolar g)
    (m := 5) (n := 5) ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right dg 1))
    (sexticPolar_degree _ dg) (Or.inl (by decide))
  have hn : ι r ≠ 0 := fun h => hr ((map_eq_zero_iff ι hi).mp h)
  rw [show g.derivative.resultant (sexticPolar g) 5 5 = ι r by
    dsimp only [g,r]
    rw [derivative_map, ← sexticPolar_map ι F, resultant_map_map]] at hb
  refine ⟨C (ι r)⁻¹*(6*v),C (ι r)⁻¹*(u-X*v),?_⟩
  change _ * g + _ * g.derivative = 1
  calc
    _ = C (ι r)⁻¹ * (g.derivative*u + sexticPolar g*v) := by unfold sexticPolar; ring
    _ = 1 := by rw [hb,← C_mul,inv_mul_cancel₀ hn,C_1]

/-- The finite polynomial G(x,y) of the external chart before completing in x. -/
def externalAffinePolynomial (P : BiPoly 4) (z q : Fin 4 → ℂ) (scale β : ℂ) : ℂ[X][X] :=
  ∑ e : ExponentBox 4 4 1, monomial (e 1).val
    (C (scale * externalCoefficient P z q (exponent (l := 4) (s := 1) e) * β^(e 3).val) * X^(e 0).val)

/-- The formal calculation proves separability over the rational function
field in the shared variable x, before taking its completion. -/
theorem exceptionalExternalRational (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (q : Fin 4 → ℂ) (hq : q 0 ≠ 0 ∧ q 1 ≠ 0)
    (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e)))
    (he : ∀ c, v (homogeneousJetColumn c) = a*(orderSevenExceptionalVector c : ℂ)) :
    ∀ᶠ t in atTop, ((externalAffinePolynomial (P t) (z t) q (scale t) 2).map
      (algebraMap ℂ[X] (FractionRing ℂ[X]))).Separable := by
  let γ : ℂ[X] →+* ℂ⟦X⟧ := coeToPowerSeries.ringHom
  let ι := algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)
  have inj : Function.Injective (ι.comp γ) := (IsFractionRing.injective ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)).comp (Polynomial.coe_injective ℂ)
  let j : FractionRing ℂ[X] →+* FractionRing ℂ⟦X⟧ := IsFractionRing.lift inj
  have eqn : j.comp (algebraMap ℂ[X] (FractionRing ℂ[X])) = ι.comp γ := by
    apply RingHom.ext
    intro f
    exact IsFractionRing.lift_algebraMap (K := FractionRing ℂ[X]) (g := ι.comp γ) inj f
  filter_upwards [exceptionalExternalSeparable P hP z q hq scale v ha hlim he] with t ht
  rw [← separable_map j,Polynomial.map_map,eqn,← Polynomial.map_map]
  have lift : (externalAffinePolynomial (P t) (z t) q (scale t) 2).map γ = clearedExternalSection (P t) (z t) q (scale t) := by
    simp only [externalAffinePolynomial, clearedExternalSection, Polynomial.map_sum,
      map_monomial, map_mul, map_pow, γ, coeToPowerSeries.ringHom_apply, coe_C, coe_X]
  rwa [lift]

/-- Keep β as well as x in the coefficient ring. From the innermost variable
outwards, the polynomial variables are x, β, y. -/
def externalParameterPolynomial (P : BiPoly 4) (z q : Fin 4 → ℂ) (scale : ℂ) (l : ℕ := 4) : ℂ[X][X][X] :=
  ∑ e : ExponentBox 4 l 1, monomial (e 1).val (monomial (e 3).val
    (C (scale * externalCoefficient P z q (exponent (l := l) (s := 1) e)) * X^(e 0).val))

theorem externalParameterPolynomial_slice (P : BiPoly 4) (z q : Fin 4 → ℂ) (s β : ℂ) :
    (externalParameterPolynomial P z q s).map (evalRingHom (C β)) = externalAffinePolynomial P z q s β := by
  simp only [externalParameterPolynomial,externalAffinePolynomial,Polynomial.map_sum,map_monomial,
    coe_evalRingHom,eval_monomial,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro e _
  apply congrArg (fun c : ℂ[X] => monomial (e 1).val c)
  ring

/-- Evaluate the unspecialized three-variable equation after any extension of
the complex coefficient field. The two shared variables stay independent until
the chosen point is substituted. -/
theorem externalParameterPolynomial_eval₂ {K : Type*} [Field K] (φ : ℂ →+* K) {l : ℕ}
    (P : BiPoly 4) (hP : bidegree P l 1) (z q : Fin 4 → ℂ) (hz : ∀ i, z i ≠ 0)
    (s : ℂ) (x y β : K) (hx : x ≠ 0) (hy : y ≠ 0) (hβ : β ≠ 0) :
    let u := (![x,y,1,β] : Fin 4 → K)
    (externalParameterPolynomial P z q s l).eval₂ (eval₂RingHom (eval₂RingHom φ x) β) y =
      β^2*x^2*y^2*φ s * MvPolynomial.eval₂Hom φ
        (Sum.elim (fun i => φ (z i)*u i) (fun i => φ (q i)/(φ (z i)*u i)^2)) P := by
  intro u
  have hu : ∀ i, u i ≠ 0 := by intro i; fin_cases i <;> simp [u,hx,hy,hβ]
  rw [externalLaurentExpansionHom φ P hP z q u hz hu,Finset.mul_sum]
  simp only [externalParameterPolynomial,eval₂_finsetSum,eval₂_monomial,coe_eval₂RingHom,
    eval₂_C,eval₂_pow,eval₂_X,map_mul]
  apply Finset.sum_congr rfl
  intro e _
  have shift (c : K) (hc : c ≠ 0) (i : Fin 4) :
      c^2*c^(exponent (l := l) (s := 1) e i) = c^(e i).val := by
    rw [← zpow_natCast c 2,← zpow_add₀ hc]
    simp [exponent]
  simp only [Fin.prod_univ_four,show u 0 = x from rfl,show u 1 = y from rfl,
    show u 2 = 1 from rfl,show u 3 = β from rfl,one_zpow,mul_one]
  rw [← shift x hx 0,← shift y hy 1,← shift β hβ 3]
  ring

theorem externalAffinePolynomial_eval (P : BiPoly 4) (hP : bidegree P 4 1)
    (z q : Fin 4 → ℂ) (hz : ∀ i, z i ≠ 0) (scale x y β : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hβ : β ≠ 0) :
    let u := (![x,y,1,β] : Fin 4 → ℂ)
    ((externalAffinePolynomial P z q scale β).map (evalRingHom x)).eval y =
      β^2*x^2*y^2*scale * MvPolynomial.eval
        (Sum.elim (fun i => z i*u i) (fun i => q i/(z i*u i)^2)) P := by
  intro u
  rw [← externalParameterPolynomial_slice,eval_map,eval₂_map]
  convert externalParameterPolynomial_eval₂ (RingHom.id ℂ) P hP z q hz scale x y β hx hy hβ using 2
  · apply RingHom.ext
    intro p
    change (evalRingHom x) (p.eval₂ (RingHom.id _) (C β)) = p.eval₂ (evalRingHom x) β
    rw [hom_eval₂]
    simp
  · rfl

set_option maxRecDepth 8192 in
private theorem affineAxisCoefficients (P : BiPoly 4) (z q : Fin 4 → ℂ) (s : ℂ) :
    let F := externalAffinePolynomial P z q s 2
    ((F.coeff 5).coeff 0 = externalPoleSliceCoeff P z q s 0 1 3) ∧
    ((F.coeff 0).coeff 2 = externalPoleSliceCoeff P z q s 1 0 0) := by
  intro F
  have cf (i j k m : ℕ) (d : ℂ) :
      (((monomial j (C d*X^i) : ℂ[X][X]).coeff m).coeff k) = if i = k ∧ j = m then d else 0 := by
    by_cases hy : j = m
    · rw [coeff_monomial_apply,ite_eq_left hy,coeff_C_mul_X_pow]
      simp [hy,eq_comm]
    · rw [coeff_monomial_apply,ite_eq_right hy,coeff_zero]
      simp [hy]
  constructor <;>
    (simp only [F,externalAffinePolynomial,finsetSum_coeff,externalPoleSliceCoeff]
     apply Finset.sum_congr rfl
     intro e _
     simp only [cf,quarticPoleWeight,Nat.reduceAdd,Int.cast_ite,Int.cast_pow,Int.cast_ofNat,
       Int.cast_zero,mul_ite,mul_zero,and_comm])

/-- In the two shared variables the external equation is separable. Its constant
term is nonzero and its degree is five or six, so the projective closure of
the degree-six form also has at most a simple point at infinity. -/
theorem exceptionalExternalGeneric (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (q : Fin 4 → ℂ) (hq : q 0 ≠ 0 ∧ q 1 ≠ 0)
    (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e)))
    (he : ∀ c, v (homogeneousJetColumn c) = a*(orderSevenExceptionalVector c : ℂ)) :
    ∀ᶠ t in atTop, let G := (externalParameterPolynomial (P t) (z t) q (scale t)).map
                    (algebraMap ℂ[X][X] (FractionRing ℂ[X][X]))
                  5 ≤ G.natDegree ∧ G.natDegree ≤ 6 ∧ G.coeff 0 ≠ 0 ∧ G.Separable := by
  let κ := algebraMap ℂ[X] (FractionRing ℂ[X])
  let ι := algebraMap ℂ[X][X] (FractionRing ℂ[X][X])
  let π := κ.comp (evalRingHom (C (2:ℂ)))
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hk : Function.Injective κ := IsFractionRing.injective _ _
  have hl := exceptionalPoleSliceLimits P hP z scale v q a hlim he
  have htop := (hl 3).1.eventually_ne (mul_ne_zero (mul_ne_zero hq.1 ha) (by norm_num))
  have hbot := (hl 0).2.eventually_ne (mul_ne_zero (mul_ne_zero hq.2 ha) (by norm_num))
  filter_upwards [exceptionalExternalRational P hP z q hq scale v ha hlim he,htop,hbot] with t hs ht hb
  let F := externalParameterPolynomial (P t) (z t) q (scale t)
  let B := externalAffinePolynomial (P t) (z t) q (scale t) 2
  have slice : F.map π = B.map κ := by
    dsimp only [F,B,π]
    rw [← externalParameterPolynomial_slice,Polynomial.map_map]
  have deg : F.natDegree ≤ 6 := by
    apply natDegree_sum_le_of_forall_le
    intro e _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (e 1).isLt)
  have bounds := affineAxisCoefficients (P t) (z t) q (scale t)
  have coeffNe (i j : ℕ) (hn : (B.coeff i).coeff j ≠ 0) : (F.map π).coeff i ≠ 0 := by
    rw [slice,coeff_map]
    intro zero
    have eq := (map_eq_zero_iff κ hk).mp zero
    exact hn (by simp [eq])
  have top := coeffNe 5 0 (bounds.1.trans_ne ht)
  have bot := coeffNe 0 2 (bounds.2.trans_ne hb)
  have genericNe (k : ℕ) (hn : (F.map π).coeff k ≠ 0) : (F.map ι).coeff k ≠ 0 := by
    rw [coeff_map] at hn ⊢
    exact fun h => hn (by rw [(map_eq_zero_iff ι hi).mp h,map_zero])
  exact ⟨le_natDegree_of_ne_zero (genericNe 5 top),natDegree_map_le.trans deg,genericNe 0 bot,
    separableSexticFromSlice π ι hi F deg (le_natDegree_of_ne_zero top) (slice ▸ hs)⟩

set_option maxRecDepth 8192 in
/-- In the complementary chart, y is the coordinate of the newly added
index. At its own root its weight vanishes, and the cleared polynomial
has a double zero at y = 0 before cancellation in the rational map. -/
theorem complementarySectionDoubleZero {l : ℕ} (P : BiPoly 4) (hP : bidegree P l 1)
    (z q : Fin 4 → ℂ) (hq : q 1 = 0) (scale : ℂ) :
    X^2 ∣ externalParameterPolynomial P z q scale l := by
  rw [X_pow_dvd_iff]
  intro k hk
  simp only [externalParameterPolynomial,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : (e 1).val = k
  · have neg : exponent (l := l) (s := 1) e 1 < 0 := by
      simp only [exponent,he]; omega
    simp [he,externalCoefficientAtPole P hP z q _ 1 neg,hq]
  · simp [he]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- Reading the coefficient of y⁰ at a specified x,β exponent. Homogeneity
recovers the omitted reference exponent. The pole fixes the b-row, so this
one coefficient cannot cancel against another monomial of the section. -/
theorem complementaryDenominatorUnit {l : ℕ} (P : BiPoly 4) (hP : bidegree P l 1)
    (z : Fin 4 → ℂ) (hz : ∀ i, z i ≠ 0) (s : ℂ) (hs : s ≠ 0)
    (row : ∃ m ∈ P.support, m (.inr 1) = 1 ∧ m (.inl 1) = 0) :
    (externalParameterPolynomial P z (fun _ => 1) s l).coeff 0 ≠ 0 := by
  classical
  obtain ⟨m,hm,hb,ha⟩ := row
  have digits (d) (hd : d ∈ P.support) (h : d (.inr 1) = 1) :
      d (.inr 0) = 0 ∧ d (.inr 2) = 0 ∧ d (.inr 3) = 0 := by
    have h' := (hP d hd).2
    rw [Fin.sum_univ_four] at h'
    omega
  have dm := digits m hm hb
  let E (i : Fin 4) : Fin (l+2*1+1) := ⟨if i = 1 then 0 else m (.inl i)+2,by
    have u := (Finset.single_le_sum (f := fun j => m (.inl j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hP m hm).1.le
    split <;> omega⟩
  let fits (d : (Fin 4 ⊕ Fin 4) →₀ ℕ) (e : ExponentBox 4 l 1) :=
    ∀ i, (d (.inl i):ℤ)-2*(d (.inr i):ℤ) = exponent (l := l) (s := 1) e i
  have fm : fits m E := by
    intro i; fin_cases i <;> simp [E,exponent,dm.1,dm.2.1,dm.2.2,ha,hb]
  have uniq (d) (hd : d ∈ P.support) (e : ExponentBox 4 l 1) (hf : fits d e)
      (h0 : (e 0).val = (E 0).val) (h1 : (e 1).val = 0) (h3 : (e 3).val = (E 3).val) :
      d = m ∧ e = E := by
    have h (i) := hf i
    simp only [exponent] at h
    have k := h 1
    have u := (Finset.single_le_sum (f := fun j => d (.inr j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)).trans (hP d hd).2.le
    have one : d (.inr 1) = 1 := by omega
    have dd := digits d hd one
    have dl := (hP d hd).1
    have ml := (hP m hm).1
    simp only [Fin.sum_univ_four] at dl ml
    have h₀ := h 0
    have h₃ := h 3
    change (e 0).val = m (.inl 0)+2 at h0
    change (e 3).val = m (.inl 3)+2 at h3
    have eq : d = m := by
      ext i
      cases i with
      | inl i => fin_cases i <;> dsimp <;> omega
      | inr i => fin_cases i <;> dsimp <;> omega
    refine ⟨eq,funext fun i => Fin.ext ?_⟩
    have heq := (hf i).symm.trans (eq ▸ fm i)
    simp only [exponent] at heq
    omega
  let W (e : ExponentBox 4 l 1) := externalCoefficient P z (fun _ => 1) (exponent (l := l) (s := 1) e)
  have nz : W E ≠ 0 := by
    simp only [W,externalCoefficient,one_pow,Finset.prod_const_one,one_mul]
    apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i))
    rw [Finset.sum_eq_single m]
    · exact MvPolynomial.mem_support_iff.mp hm
    · intro d hd hne
      obtain ⟨hd,hf⟩ := Finset.mem_filter.mp hd
      exact (hne (uniq d hd E hf rfl rfl rfl).1).elim
    · intro h; exact (h (Finset.mem_filter.mpr ⟨hm,fm⟩)).elim
  have cf (e : ExponentBox 4 l 1) :
      ((((monomial (e 1).val (monomial (e 3).val (C (s*W e)*X^(e 0).val)) : ℂ[X][X][X]).coeff 0).coeff
        (E 3).val).coeff (E 0).val) =
      if (e 0).val = (E 0).val ∧ (e 1).val = 0 ∧ (e 3).val = (E 3).val then s*W e else 0 := by
    rw [C_mul_X_pow_eq_monomial]
    by_cases h1 : (e 1).val = 0
    · rw [coeff_monomial_apply,ite_eq_left h1]
      by_cases h3 : (e 3).val = (E 3).val
      · rw [coeff_monomial_apply,ite_eq_left h3,coeff_monomial_apply]
        simp only [h1,h3,eq_self,and_self,and_true]
      · rw [coeff_monomial_apply,ite_eq_right h3,coeff_zero]
        simp only [h3,and_false,ite_false]
    · rw [coeff_monomial_apply,ite_eq_right h1,coeff_zero,coeff_zero]
      simp only [h1,false_and,and_false,ite_false]
  intro zero
  have eq := congrArg (fun B : ℂ[X][X] => (B.coeff (E 3).val).coeff (E 0).val) zero
  simp only [externalParameterPolynomial,finsetSum_coeff,coeff_zero] at eq
  change (∑ e : ExponentBox 4 l 1, ((((monomial (e 1).val (monomial (e 3).val (C (s*W e)*X^(e 0).val)) : ℂ[X][X][X]).coeff 0).coeff (E 3).val).coeff (E 0).val)) = 0 at eq
  simp_rw [cf] at eq
  rw [Finset.sum_eq_single E] at eq
  · rw [ite_eq_left (show (E 0).val = (E 0).val ∧ (E 1).val = 0 ∧ (E 3).val = (E 3).val from ⟨rfl,rfl,rfl⟩)] at eq
    exact (mul_ne_zero hs nz) eq
  · intro e _ he
    split_ifs with h
    · have empty : (P.support.filter (fun d => fits d e)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun d hd hf => he (uniq d hd e hf h.1 h.2.1 h.2.2).2
      have w0 : W e = 0 := by
        unfold W externalCoefficient
        change _ * ∑ d ∈ P.support.filter (fun d => fits d e), _ = _
        rw [empty]; simp
      rw [w0,mul_zero]
    · rfl
  · simp

end
end SquareFreeQuintic
