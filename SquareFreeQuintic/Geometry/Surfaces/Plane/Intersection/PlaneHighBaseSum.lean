/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneProperBaseChange
import Mathlib.Tactic

/-! The global base-length difference. Each coordinate-line
restriction and each of the ten line crossings is
counted in the same affine chart as the pencil. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k]

private abbrev Corner := {t : Fin 5 × Fin 5 // t.1 < t.2}
private abbrev Tag := Unit ⊕ (Fin 5 ⊕ Corner)

/-- Sum over all five coordinate lines and over their ten ordered-by-index pairs.
Only the two possible incident lines contribute at the chosen point. -/
theorem planeLocalLineSums {x : Fin 2 → k} (a : Fin 5 → MvPolynomial (Fin 2) k)
    (L : Fin 5 → MvPolynomial (Fin 2) k) {i j : Fin 5} (ij : i < j)
    (outside : ∀ t, t ≠ i → t ≠ j → eval x (a t) ≠ 0) :
    (∑ t, planeAffinePointLength x (a t) (L t)) =
      planeAffinePointLength x (a i) (L i) + planeAffinePointLength x (a j) (L j) ∧
    (∑ c : {t : Fin 5 × Fin 5 // t.1 < t.2}, planeAffinePointLength x (a c.val.1) (a c.val.2)) =
      planeAffinePointLength x (a i) (a j) := by
  classical
  constructor
  · have restrict := sum_subset (s₁ := {i,j}) (s₂ := univ) (f := fun t => planeAffinePointLength x (a t) (L t))
      (subset_univ _) (by
        intro t _ miss
        simp only [mem_insert,mem_singleton,not_or] at miss
        exact planeAffinePointLengthOff (fun z => outside _ miss.1 miss.2 z.1))
    simpa [sum_pair,ij.ne] using restrict.symm
  · let c : Corner := ⟨(i,j),ij⟩
    apply sum_eq_single c
    · intro z _ ne
      apply planeAffinePointLengthOff
      intro ⟨hz,hw⟩
      have index (t) (zero : eval x (a t) = 0) : t=i ∨ t=j := by
        by_contra! miss
        exact outside _ miss.1 miss.2 zero
      have ord := z.property
      apply ne
      apply Subtype.ext; apply Prod.ext
      · rcases index _ hz with h|h <;> rcases index _ hw with h'|h' <;> change z.val.1=i <;> omega
      · rcases index _ hz with h|h <;> rcases index _ hw with h'|h' <;> change z.val.2=j <;> omega
    · simp

/-- Projective absence of triple crossings holds in every normalized
affine chart of the form used for the simultaneous Bézout sum. -/
theorem planeChartLinePosition (a : Fin 5 → MvPolynomial (Fin 3) k) (a₀ b₀ : k)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i < j ∧
      ∀ t, t ≠ i → t ≠ j → eval z (a t) ≠ 0) (x : Fin 2 → k) :
    ∃ i j : Fin 5, i < j ∧ ∀ t, t ≠ i → t ≠ j → eval x (planeBezoutChart a₀ b₀ (a t)) ≠ 0 := by
  let φ := planeBezoutChart a₀ b₀
  let z : Fin 3 → k := ![1-a₀*x 0-b₀*x 1,x 0,x 1]
  have nz : z ≠ 0 := by
    intro h
    have h1 : x 0 = 0 := congrFun h 1
    have h2 : x 1 = 0 := congrFun h 2
    have h0 := congrFun h 0
    simp [z,h1,h2] at h0
  obtain ⟨i,j,ij,others⟩ := position z nz
  have ev (H : MvPolynomial (Fin 3) k) : eval x (φ H) = eval z H := by
    change ((aeval x).comp φ) H = (aeval z) H
    apply DFunLike.congr_fun _ H
    apply MvPolynomial.algHom_ext
    intro t
    fin_cases t <;> simp [φ,planeBezoutChart,z,aeval_eq_eval]
  exact ⟨i,j,ij,fun t hi hj => (ev _).symm ▸ others t hi hj⟩

/-- When aᵢ²Qᵢ=N−θᵢL, the full five-generated net has its base
locus inside that of the pencil. The two base lengths differ
by 10g−40, computed from the actual points and local ideals. -/
theorem planeHighBaseTotal [IsAlgClosed k] {g : ℕ} (N L : MvPolynomial (Fin 3) k)
    (a Q : Fin 5 → MvPolynomial (Fin 3) k) (θ : Fin 5 → k)
    (degree : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g) (positive : 0 < g)
    (live : N ≠ 0) (proper : IsRelPrime N L) (distinct : Function.Injective θ)
    (lines : ∀ i, (a i).IsHomogeneous 1) (prime : ∀ i, Prime (a i))
    (separate : Pairwise fun i j => ¬a i ∣ a j)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i < j ∧
      ∀ t, t ≠ i → t ≠ j → eval z (a t) ≠ 0)
    (root : ∀ t, a t^2*Q t = N-C (θ t)*L) :
    ∃ a₀ b₀ : k, ∃ pts : Finset (Fin 2 → k),
      let φ := planeBezoutChart a₀ b₀
      (∀ z : Fin 3 → k, z ≠ 0 → eval z N = 0 → eval z L = 0 → z 0+a₀*z 1+b₀*z 2 ≠ 0) ∧
      (∀ x, x ∈ pts ↔ eval x (φ N) = 0 ∧ eval x (φ L) = 0) ∧
      (∀ x, (∀ t, eval x (φ (Q t)) = 0) → x ∈ pts) ∧
      let base := fun x : Fin 2 → k =>
        let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
        Module.length S (S ⧸ Ideal.span (Set.range (fun t => algebraMap _ S (φ (Q t)))))
      (g^2 : ℕ) + (40 : ℕ∞) = (∑ x ∈ pts, base x) + 10*g := by
  classical
  let F : Tag → MvPolynomial (Fin 3) k := Sum.elim (fun _ => N) (Sum.elim a (fun z => a z.val.1))
  let G : Tag → MvPolynomial (Fin 3) k := Sum.elim (fun _ => L) (Sum.elim (fun _ => L) (fun z => a z.val.2))
  let d : Tag → ℕ := Sum.elim (fun _ => g) (fun _ => 1)
  let e : Tag → ℕ := Sum.elim (fun _ => g) (Sum.elim (fun _ => g) (fun _ => 1))
  have cop (t : Fin 5) : IsRelPrime (a t) L := by
    apply (prime t).irreducible.isRelPrime_iff_not_dvd.mpr
    intro divides
    have dn : a t ∣ N := by
      have diff : a t ∣ N-C (θ t)*L := root t ▸ (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
      convert dvd_add diff (dvd_mul_of_dvd_right divides (C (θ t))) using 1; ring
    exact (prime t).not_isUnit (proper dn divides)
  have df (t) : (F t).IsHomogeneous (d t) := by
    rcases t with _|t; exact degree; rcases t with i|c; exact lines i; exact lines c.val.1
  have dg (t) : (G t).IsHomogeneous (e t) := by
    rcases t with _|t; exact lDeg; rcases t with i|c; exact lDeg; exact lines c.val.2
  have hd (t) : 0 < d t := by cases t <;> simp [d,positive]
  have he (t) : 0 < e t := by rcases t with _|(_|_) <;> simp [e,positive]
  have first (t) : F t ≠ 0 := by rcases t with _|(i|c); exact live; exact (prime i).ne_zero; exact (prime c.val.1).ne_zero
  have good (t) : IsRelPrime (F t) (G t) := by
    rcases t with _|(i|c); exact proper; exact cop i
    exact (prime c.val.1).irreducible.isRelPrime_iff_not_dvd.mpr (separate c.property.ne)
  obtain ⟨a₀,b₀,pts,inside,covers,sum⟩ := planeCommonBezoutPoints df dg hd he first good
  let φ := planeBezoutChart a₀ b₀
  let A := φ ∘ a
  let T := φ ∘ Q
  have roots (t) : A t^2*T t=φ N-C (θ t)*φ L := by
    simpa [A,T] using congrArg φ (root t)
  have evroot (x : Fin 2 → k) (t) : (eval x (A t))^2 * eval x (T t) = eval x (φ N)-θ t*eval x (φ L) := by
    simpa using congrArg (eval x) (roots t)
  have paired {x : Fin 2 → k} {i j : Fin 5} (ij : i ≠ j)
      (hi : eval x (φ N)-θ i*eval x (φ L)=0) (hj : eval x (φ N)-θ j*eval x (φ L)=0) :
      eval x (φ N)=0 ∧ eval x (φ L)=0 := by
    have prod : (θ i-θ j)*eval x (φ L)=0 := by linear_combination hj-hi
    have z := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr (distinct.ne ij))
    exact ⟨by simpa [z] using hi,z⟩
  have members (x) : x ∈ pts ↔ eval x (φ N)=0 ∧ eval x (φ L)=0 := by
    rw [covers]
    constructor
    · rintro ⟨tag,fz,gz⟩
      rcases tag with _|(i|c)
      · exact ⟨fz,gz⟩
      · change eval x (A i)=0 at fz; change eval x (φ L)=0 at gz
        exact ⟨by simpa [fz,gz] using (evroot x i).symm,gz⟩
      · change eval x (A c.val.1)=0 at fz; change eval x (A c.val.2)=0 at gz
        exact paired c.property.ne (by simpa [fz] using (evroot x c.val.1).symm)
          (by simpa [gz] using (evroot x c.val.2).symm)
    · exact fun h => ⟨.inl (),h⟩
  have residual (x : Fin 2 → k) (all : ∀ t, eval x (φ (Q t)) = 0) : x ∈ pts := by
    have vanish (t : Fin 5) : eval x (φ N)-θ t*eval x (φ L)=0 := by
      rw [← evroot]; change _ * eval x (φ (Q t)) = 0; rw [all,mul_zero]
    exact (members x).mpr (paired (i := 0) (j := 1) (by decide) (vanish 0) (vanish 1))
  refine ⟨a₀,b₀,pts,inside (.inl ()),members,residual,?_⟩
  let base (x : Fin 2 → k) :=
    let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
    Module.length S (S ⧸ Ideal.span (Set.range (fun t => algebraMap _ S (T t))))
  let cross (x : Fin 2 → k) (c : Corner) := planeAffinePointLength x (A c.val.1) (A c.val.2)
  let line (x : Fin 2 → k) (i : Fin 5) := planeAffinePointLength x (A i) (φ L)
  let pen (x : Fin 2 → k) := planeAffinePointLength x (φ N) (φ L)
  have localSum (x : Fin 2 → k) : pen x + 4 * ∑ c, cross x c = base x + 2 * ∑ i, line x i := by
    obtain ⟨i,j,ij,outside⟩ := planeChartLinePosition a a₀ b₀ position x
    have properPair := sum (.inl ())
    have loss := planeHighPointBaseLoss x (φ N) (φ L) A T θ i j ij.ne (distinct.ne ij.ne)
      properPair.1 properPair.2.1 outside roots
    have sums := planeLocalLineSums A (fun _ => φ L) ij outside
    change pen x + 4 • cross x ⟨(i,j),ij⟩ = base x + 2 • line x i + 2 • line x j at loss
    rw [show ∑ c, cross x c = cross x ⟨(i,j),ij⟩ from sums.2,
      show ∑ t, line x t = line x i + line x j from sums.1,mul_add]
    simpa only [nsmul_eq_mul,add_assoc,Nat.cast_ofNat] using loss
  have total := sum_congr (s₁ := pts) rfl (fun x _ => localSum x)
  have pencil : (∑ x ∈ pts, pen x) = ((g*g : ℕ) : ℕ∞) := (sum (.inl ())).2.2.1.symm
  have eachLine (i : Fin 5) : (∑ x ∈ pts, line x i) = (g : ℕ∞) := by
    simpa only [one_mul] using (show (∑ x ∈ pts, line x i) = ((1*g : ℕ) : ℕ∞) from
      (sum (.inr (.inl i))).2.2.1.symm)
  have eachCross (c : Corner) : (∑ x ∈ pts, cross x c) = 1 := (sum (.inr (.inr c))).2.2.1.symm
  have nc : Fintype.card Corner = 10 := by decide
  simp only [sum_add_distrib,← mul_sum,pencil] at total
  rw [sum_comm (f := cross),sum_comm (f := line)] at total
  simp only [eachCross,eachLine,sum_const,card_univ,nc,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at total
  change ((g^2 : ℕ) : ℕ∞) + 40 = (∑ x ∈ pts, base x)+10*g
  simpa only [pow_two,Nat.cast_mul,mul_one,← mul_assoc,show (4:ℕ∞)*10=40 by norm_num,
    show (2:ℕ∞)*5=10 by norm_num] using total

end
end SquareFreeQuintic
