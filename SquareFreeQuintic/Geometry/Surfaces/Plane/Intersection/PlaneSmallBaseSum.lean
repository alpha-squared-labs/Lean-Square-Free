/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneHighBaseSum
import Mathlib.Tactic

/-! The v=0 and v=1 total base lengths on the common projective chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k]

private abbrev Corner := {c : Fin 5 × Fin 5 // c.1 < c.2}
private abbrev Tag := Unit ⊕ (Fin 5 ⊕ (Fin 5 ⊕ Corner))

/-- The union of all auxiliary pair supports is exactly the union of the
pencil and residual bases, including points on only one of the systems. -/
private theorem smallSupports (n l : k) (a q θ : Fin 5 → k) (v : ℕ) (small : v ≤ 1)
    (distinct : Function.Injective θ) (root : ∀ t, a t^v*q t=n-θ t*l) :
    let F : Tag → k := Sum.elim (fun _ => n) (Sum.elim a (Sum.elim a (fun c => a c.val.1)))
    let G : Tag → k := Sum.elim (fun _ => l) (Sum.elim q
      (Sum.elim (fun i => if v=0 then q i else l) (fun c => a c.val.2)))
    (∃ t, F t=0 ∧ G t=0) ↔
      (n=0 ∧ l=0) ∨ (∀ i, q i*∏ t ∈ univ.erase i, a t^(2-v)=0) := by
  intro F G
  classical
  have power {t} (h : a t=0) : a t^(2-v)=0 := by rw [h,zero_pow (by omega)]
  have zeroAt {i j : Fin 5} (ne : j ≠ i) (az : a j=0) :
      q i*∏ t ∈ univ.erase i, a t^(2-v)=0 := by
    rw [prod_eq_zero (mem_erase_of_ne_of_mem ne (mem_univ j)) (power az),mul_zero]
  have own (i) (ai : a i=0) (qi : q i=0) :
      ∀ j, q j*∏ t ∈ univ.erase j, a t^(2-v)=0 := by
    intro j
    by_cases eqn : i=j
    · subst j; rw [qi,zero_mul]
    · exact zeroAt eqn ai
  constructor
  · rintro ⟨tag,fz,gz⟩
    rcases tag with _|(i|(i|c))
    · exact Or.inl ⟨fz,gz⟩
    · exact Or.inr (own i fz gz)
    · change a i=0 at fz
      change (if v=0 then q i else l)=0 at gz
      split at gz
      · exact Or.inr (own i fz gz)
      · rename_i nz
        have one : v=1 := by omega
        exact Or.inl ⟨by simpa [one,fz,gz] using (root i).symm,gz⟩
    · right
      intro j
      by_cases h : c.val.1 = j
      · exact zeroAt (h ▸ c.property.ne') gz
      · exact zeroAt h fz
  · rintro (pen|base)
    · exact ⟨.inl (),pen⟩
    by_cases incident : ∃ i, a i=0
    · obtain ⟨i,ai⟩ := incident
      by_cases two : ∃ j, i≠j ∧ a j=0
      · obtain ⟨j,ne,aj⟩ := two
        rcases lt_or_gt_of_ne ne with h|h
        · exact ⟨.inr (.inr (.inr ⟨(i,j),h⟩)),ai,aj⟩
        · exact ⟨.inr (.inr (.inr ⟨(j,i),h⟩)),aj,ai⟩
      · have others : (∏ t ∈ univ.erase i, a t^(2-v)) ≠ 0 := by
          apply prod_ne_zero_iff.mpr
          intro t ht
          exact pow_ne_zero _ (fun z => two ⟨t,(mem_erase.mp ht).1.symm,z⟩)
        exact ⟨.inr (.inl i),ai,(mul_eq_zero.mp (base i)).resolve_right others⟩
    · have vanish (t) : n-θ t*l=0 := by
        have nonzero : (∏ j ∈ univ.erase t, a j^(2-v)) ≠ 0 :=
          prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (fun z => incident ⟨j,z⟩))
        rw [← root,(mul_eq_zero.mp (base t)).resolve_right nonzero,mul_zero]
      have kill : (θ 0-θ 1)*l=0 := by linear_combination vanish 1-vanish 0
      have lz := (mul_eq_zero.mp kill).resolve_left (sub_ne_zero.mpr (distinct.ne (by decide)))
      exact ⟨.inl (),(show n=0 by simpa [lz] using vanish 0),lz⟩

/-- On the union of the actual two base loci the full five-generated
residual ideal has total length g²+10g+40 if v=0 and g²+15
if v=1. Each pair of lines contributes at its own crossing. -/
theorem planeSmallBaseTotal [IsAlgClosed k] {g v : ℕ} (N L : MvPolynomial (Fin 3) k)
    (a Q : Fin 5 → MvPolynomial (Fin 3) k) (θ : Fin 5 → k)
    (nDeg : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g) (small : v≤1) (degree : v<g)
    (live : N ≠ 0) (proper : IsRelPrime N L) (distinct : Function.Injective θ)
    (lines : ∀ i, (a i).IsHomogeneous 1) (prime : ∀ i, Prime (a i))
    (separate : Pairwise fun i j => ¬a i ∣ a j) (exactOrder : ∀ t, ¬a t ∣ Q t)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i < j ∧
      ∀ t, t ≠ i → t ≠ j → eval z (a t) ≠ 0)
    (root : ∀ t, a t^v*Q t = N-C (θ t)*L) :
    let B := fun t => Q t * ∏ j ∈ univ.erase t, a j^(2-v)
    ∃ a₀ b₀ : k, ∃ pts : Finset (Fin 2 → k),
      let φ := planeBezoutChart a₀ b₀
      (∀ z : Fin 3 → k, z ≠ 0 → ((eval z N=0 ∧ eval z L=0) ∨ ∀ t, eval z (B t)=0) →
        z 0+a₀*z 1+b₀*z 2 ≠ 0) ∧
      (∀ x, x ∈ pts ↔ (eval x (φ N)=0 ∧ eval x (φ L)=0) ∨ ∀ t, eval x (φ (B t))=0) ∧
      let base := fun x : Fin 2 → k =>
        let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
        Module.length S (S ⧸ Ideal.span (Set.range (fun t => algebraMap _ S (φ (B t)))))
      (∑ x ∈ pts, base x) = ((g^2 + (if v=0 then 10*g+40 else 15) : ℕ) : ℕ∞) := by
  intro B
  classical
  let W i := if v=0 then Q i else L
  let F : Tag → MvPolynomial (Fin 3) k := Sum.elim (fun _ => N) (Sum.elim a (Sum.elim a (fun c => a c.val.1)))
  let G : Tag → MvPolynomial (Fin 3) k := Sum.elim (fun _ => L) (Sum.elim Q (Sum.elim W (fun c => a c.val.2)))
  let d : Tag → ℕ := Sum.elim (fun _ => g) (fun _ => 1)
  let e : Tag → ℕ := Sum.elim (fun _ => g) (Sum.elim (fun _ => g-v)
    (Sum.elim (fun _ => if v=0 then g-v else g) (fun _ => 1)))
  have qDeg (t) : (Q t).IsHomogeneous (g-v) := by
    apply planeHomogeneousQuotient (pow_ne_zero _ (prime t).ne_zero)
      (show (a t^v).IsHomogeneous v by simpa using (lines t).pow v)
    rw [root]
    exact nDeg.sub (lDeg.C_mul _)
  have df (t) : (F t).IsHomogeneous (d t) := by
    rcases t with _|(i|(i|c))
    · exact nDeg
    · exact lines i
    · exact lines i
    · exact lines c.val.1
  have dg (t) : (G t).IsHomogeneous (e t) := by
    rcases t with _|(i|(i|c))
    · exact lDeg
    · exact qDeg i
    · by_cases h : v=0
      · simpa [G,e,W,h] using qDeg i
      · simpa [G,e,W,h] using lDeg
    · exact lines c.val.2
  have positive : 0<g := by omega
  have hd (t) : 0<d t := by cases t <;> simp [d,positive]
  have he (t) : 0<e t := by
    rcases t with _|(_|(_|_)) <;> simp [e,positive,Nat.sub_pos_of_lt degree]
    split <;> omega
  have nonzero (t) : F t ≠ 0 := by
    rcases t with _|(i|(i|c))
    · exact live
    · exact (prime i).ne_zero
    · exact (prime i).ne_zero
    · exact (prime c.val.1).ne_zero
  have own (i) := (prime i).irreducible.isRelPrime_iff_not_dvd.mpr (exactOrder i)
  have cop (t) : IsRelPrime (F t) (G t) := by
    rcases t with _|(i|(i|c))
    · exact proper
    · exact own i
    · change IsRelPrime (a i) (W i)
      by_cases h : v=0
      · simpa [W,h] using own i
      rw [show W i = L by simp [W,h]]
      apply (prime i).irreducible.isRelPrime_iff_not_dvd.mpr
      intro divides
      have dn : a i ∣ N := by
        have diff : a i ∣ N-C (θ i)*L := root i ▸ (dvd_pow_self _ h).trans (dvd_mul_right _ _)
        convert dvd_add diff (dvd_mul_of_dvd_right divides (C (θ i))) using 1; ring
      exact (prime i).not_isUnit (proper dn divides)
    · exact (prime c.val.1).irreducible.isRelPrime_iff_not_dvd.mpr (separate c.property.ne)
  obtain ⟨a₀,b₀,pts,inside,covers,totals⟩ := planeCommonBezoutPoints df dg hd he nonzero cop
  let φ := planeBezoutChart a₀ b₀
  let A := φ ∘ a
  let T := φ ∘ Q
  have supports (ev : MvPolynomial (Fin 3) k →ₐ[k] k) :
      (∃ t, ev (F t)=0 ∧ ev (G t)=0) ↔ (ev N=0 ∧ ev L=0) ∨ ∀ t, ev (B t)=0 := by
    have val (t) : ev (a t)^v*ev (Q t)=ev N-θ t*ev L := by simpa using congrArg ev (root t)
    have h := smallSupports (ev N) (ev L) (ev ∘ a) (ev ∘ Q) θ v small distinct val
    have right (i) : ev (B i)=ev (Q i)*∏ t ∈ univ.erase i,ev (a t)^(2-v) := by simp [B]
    simp_rw [right]
    apply Iff.trans _ h
    apply exists_congr
    intro t
    rcases t with _|(i|(i|c)) <;> simp [F,G,W,apply_ite ev,Function.comp_def]
  refine ⟨a₀,b₀,pts,?_,?_,?_⟩
  · intro z nz base
    obtain ⟨t,fz,gz⟩ := (supports (aeval z)).mpr base
    exact inside t z nz fz gz
  · intro x
    exact (covers x).trans (supports ((aeval x).comp φ))
  let base (x : Fin 2 → k) :=
    let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
    Module.length S (S ⧸ Ideal.span (Set.range (fun i => algebraMap _ S (φ (B i)))))
  let cross (x : Fin 2 → k) (c : Corner) := planeAffinePointLength x (A c.val.1) (A c.val.2)
  let ownLen (x : Fin 2 → k) (i : Fin 5) := planeAffinePointLength x (A i) (T i)
  let line (x : Fin 2 → k) (i : Fin 5) := planeAffinePointLength x (A i) (φ (W i))
  let pen (x : Fin 2 → k) := planeAffinePointLength x (φ N) (φ L)
  have localSum (x : Fin 2 → k) :
      (v=0 → base x=pen x + 2*∑ i,ownLen x i + 4*∑ c,cross x c) ∧
      (v=1 → base x+∑ i,line x i=pen x+∑ i,ownLen x i+2*∑ c,cross x c) := by
    obtain ⟨i,j,ij,outside⟩ := planeChartLinePosition a a₀ b₀ position x
    have penPair := totals (.inl ())
    have eqns (t) : A t^v*T t=φ N-C (θ t)*φ L := by simpa [A,T] using congrArg φ (root t)
    have h := planeSmallPointBaseLength x (φ N) (φ L) A T θ v i j ij.ne (distinct.ne ij.ne)
      penPair.1 penPair.2.1 (fun t => (totals (.inr (.inl t))).1) (fun t => (totals (.inr (.inl t))).2.1)
      (totals (.inr (.inr (.inr ⟨(i,j),ij⟩)))).2.1 outside eqns
    have gen (t) : φ (B t)=T t*∏ s ∈ univ.erase t,A s^(2-v) := by simp [B,T,A]
    have localBase : base x = _ := congrArg (fun f : Fin 5 → MvPolynomial (Fin 2) k =>
      let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
      Module.length S (S ⧸ Ideal.span (Set.range (algebraMap _ S ∘ f)))) (funext gen)
    have hs := planeLocalLineSums A T ij outside
    have hl := planeLocalLineSums A (φ ∘ W) ij outside
    rw [localBase,show ∑ t,ownLen x t = _ from hs.1,show ∑ c,cross x c = _ from hs.2,
      show ∑ t,line x t = _ from hl.1]
    refine ⟨h.1,fun one => ?_⟩
    simpa only [Function.comp_apply,W,one,ite_false,one_ne_zero] using h.2 one
  have penTotal : (∑ x ∈ pts, pen x) = ((g*g : ℕ) : ℕ∞) := (totals (.inl ())).2.2.1.symm
  have ownTotal (i : Fin 5) : (∑ x ∈ pts, ownLen x i) = ((g-v : ℕ) : ℕ∞) := by
    simpa only [one_mul] using (show (∑ x ∈ pts, ownLen x i) = ((1*(g-v) : ℕ) : ℕ∞) from
      (totals (.inr (.inl i))).2.2.1.symm)
  have crossTotal (c : Corner) : (∑ x ∈ pts, cross x c) = 1 := (totals (.inr (.inr (.inr c)))).2.2.1.symm
  have nc : Fintype.card Corner=10 := by decide
  change (∑ x ∈ pts, base x) = _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with zero|one
  · have total := sum_congr (s₁ := pts) rfl (fun x _ => (localSum x).1 zero)
    simp only [sum_add_distrib,← mul_sum,penTotal] at total
    rw [sum_comm (f := ownLen),sum_comm (f := cross)] at total
    simpa only [zero,Nat.sub_zero,ownTotal,crossTotal,sum_const,card_univ,nc,
      Fintype.card_fin,nsmul_eq_mul,ite_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_two,
      mul_one,← mul_assoc,show (2:ℕ∞)*5=10 by norm_num,show (4:ℕ∞)*10=40 by norm_num,add_assoc] using total
  · have lineTotal (i : Fin 5) : (∑ x ∈ pts, line x i) = (g : ℕ∞) := by
      simpa only [one,ite_false,one_ne_zero,one_mul] using
        (show (∑ x ∈ pts, line x i) = ((1*(if v=0 then g-v else g) : ℕ) : ℕ∞) from
          (totals (.inr (.inr (.inl i)))).2.2.1.symm)
    have total := sum_congr (s₁ := pts) rfl (fun x _ => (localSum x).2 one)
    simp only [sum_add_distrib,← mul_sum,penTotal] at total
    rw [sum_comm (f := ownLen),sum_comm (f := cross),sum_comm (f := line)] at total
    simp only [ownTotal,lineTotal,crossTotal,sum_const,card_univ,nc,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,mul_one] at total
    apply ENat.add_left_injective_of_ne_top (n := ((5*g : ℕ) : ℕ∞)) (ENat.natCast_ne_top _)
    convert total using 1 <;> push_cast <;> try rfl
    rw [one]
    push_cast
    have eqn : g-1+1=g := by omega
    exact_mod_cast (show (g^2+15)+5*g=g*g+5*(g-1)+2*10 by nlinarith)

end
end SquareFreeQuintic
