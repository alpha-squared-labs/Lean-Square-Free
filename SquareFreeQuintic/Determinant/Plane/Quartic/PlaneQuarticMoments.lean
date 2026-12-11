/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Cubic moments of the five moving coefficient points. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- A coordinate moment of the five points, indexed by a word in the
two coordinate directions. Repeated letters give repeated powers. -/
def planeDirectionMoment (p : Fin 5 → Fin 2 → ℂ) (c : Fin 5 → ℂ) (w : List (Fin 2)) : ℂ :=
  ∑ i, c i*(w.map (p i)).prod

private def anchors (u v : Fin 2 → ℂ) : Fin 5 → Fin 2 → ℂ :=
  ![0,Pi.single 0 1,Pi.single 1 1,u,v]

/-- The three fixed coefficient points are the origin and the two unit
directions. For any four coordinate factors there is a monic quartic
vanishing at all five points with polynomially bounded lower terms. -/
private theorem reduceFour (u v : Fin 2 → ℂ) (c : Fin 5 → ℂ) (i j k h : Fin 2) (w : List (Fin 2)) :
    let M := planeDirectionMoment (anchors u v) c
    let e : ℂ := if i=j then 1 else 0
    let a := u k
    let b := v h
    M (i::j::k::h::w) =
      (e*M (i::k::h::w)+a*M (i::j::h::w)+b*M (i::j::k::w)) -
      (e*a*M (i::h::w)+e*b*M (i::k::w)+a*b*M (i::j::w)) + e*a*b*M (i::w) := by
  intro M e a b
  let p := anchors u v
  have vanish (t : Fin 5) : p t i*(p t j-e)*(p t k-a)*(p t h-b)=0 := by
    fin_cases t
    · simp [p,anchors]
    · fin_cases i <;> fin_cases j <;> simp [p,anchors,e]
    · fin_cases i <;> fin_cases j <;> simp [p,anchors,e]
    · simp [p,anchors,a]
    · simp [p,anchors,b]
  simp only [M,planeDirectionMoment,List.map_cons,List.prod_cons,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  linear_combination c t*(w.map (p t)).prod*(vanish t)

/-- A bound for all moments of degrees one through three above a fixed
tail controls a quartic moment by a constant uniform in the two moving
points. Coincidences among the five points are allowed. -/
theorem planeQuarticMomentBound (u v : Fin 2 → ℂ) (c : Fin 5 → ℂ)
    (R H : ℝ) (boundU : ∀ j, ‖u j‖≤R) (boundV : ∀ j, ‖v j‖≤R)
    (w : List (Fin 2)) (i j k h : Fin 2) :
    let M := planeDirectionMoment ![0,Pi.single 0 1,Pi.single 1 1,u,v] c
    (∀ a : List (Fin 2), 1≤a.length → a.length≤3 → ‖M (a++w)‖≤H) →
    ‖M (i::j::k::h::w)‖ ≤ (1+4*R+2*R^2)*H := by
  intro M prior
  let e : ℂ := if i=j then 1 else 0
  let a := u k
  let b := v h
  have eBound : ‖e‖≤1 := by unfold e; split <;> simp
  have one (x : Fin 2) : ‖M (x::w)‖≤H := prior [x] (by simp) (by simp)
  have two (x y : Fin 2) : ‖M (x::y::w)‖≤H := prior [x,y] (by simp) (by simp)
  have three (x y z : Fin 2) : ‖M (x::y::z::w)‖≤H := prior [x,y,z] (by simp) (by simp)
  have term {x y : ℂ} {A B : ℝ} (hx : ‖x‖≤A) (hy : ‖y‖≤B) : ‖x*y‖≤A*B := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have sum3 {x y z : ℂ} {A B C : ℝ} (hx : ‖x‖≤A) (hy : ‖y‖≤B) (hz : ‖z‖≤C) :
      ‖x+y+z‖≤A+B+C := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hx hy)) hz)
  have t₁ := sum3 (term eBound (three i k h)) (term (boundU k) (three i j h)) (term (boundV h) (three i j k))
  have t₂ := sum3 (term (term eBound (boundU k)) (two i h)) (term (term eBound (boundV h)) (two i k))
    (term (term (boundU k) (boundV h)) (two i j))
  have t₃ := term (term (term eBound (boundU k)) (boundV h)) (one i)
  rw [show M (i::j::k::h::w) = _ from reduceFour u v c i j k h w]
  exact (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add t₁ t₂)) t₃).trans_eq (by ring))

/-- A cubic moment bound controls every higher moment exponentially with
one base for the entire bounded family of moving points. -/
theorem planeQuarticMomentGrowth (u v : Fin 2 → ℂ) (c : Fin 5 → ℂ) (R H : ℝ)
    (hu : ∀ j, ‖u j‖≤R) (hv : ∀ j, ‖v j‖≤R) :
    let M := planeDirectionMoment ![0,Pi.single 0 1,Pi.single 1 1,u,v] c
    (∀ a : List (Fin 2), a.length≤3 → ‖M a‖≤H) →
    ∀ a, ‖M a‖≤H*(1+4*R+2*R^2)^a.length := by
  intro M init a
  let C := 1+4*R+2*R^2
  have hn : 0≤H := (norm_nonneg _).trans (init [] (by decide))
  have rn := (norm_nonneg _).trans (hu 0)
  have big : 1≤C := by dsimp [C]; nlinarith [sq_nonneg R]
  generalize he : a.length=n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases small : n≤3
    · exact (init a (he.trans_le small)).trans (le_mul_of_one_le_right hn (one_le_pow₀ big))
    · obtain ⟨i,a,rfl⟩ := List.exists_cons_of_ne_nil (show a≠[] by rintro rfl; simp at he; omega)
      obtain ⟨j,a,rfl⟩ := List.exists_cons_of_ne_nil (show a≠[] by rintro rfl; simp at he; omega)
      obtain ⟨k,a,rfl⟩ := List.exists_cons_of_ne_nil (show a≠[] by rintro rfl; simp at he; omega)
      obtain ⟨h,a,rfl⟩ := List.exists_cons_of_ne_nil (show a≠[] by rintro rfl; simp at he; omega)
      have len : a.length+4=n := by simpa using he
      have prior (b : List (Fin 2)) (_ : 1≤b.length) (hb : b.length≤3) :
          ‖M (b++a)‖≤H*C^(a.length+3) := by
        have le : (b++a).length≤a.length+3 := by rw [List.length_append]; omega
        exact (ih _ (by omega) _ rfl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ big le) hn)
      apply (planeQuarticMomentBound u v c R _ hu hv a i j k h prior).trans_eq
      change C*(H*C^(a.length+3))=H*C^n
      rw [← len,pow_succ C (a.length+3)]
      ring

private theorem finiteWords (n : ℕ) : {w : List (Fin 2) | w.length≤n}.Finite := by
  let f (z : Σ j : Fin (n+1), Fin j.val → Fin 2) := List.ofFn z.2
  apply (Set.finite_range f).subset
  intro w le
  exact ⟨⟨⟨w.length,by change w.length≤n at le; omega⟩,w.get⟩,List.ofFn_get w⟩

private theorem affineProduct (p : Fin 5 → Fin 2 → ℂ) (c : Fin 5 → ℂ)
    (j : Fin 5 → Fin 2) (r : Fin 5 → ℂ) (s : Finset (Fin 5)) (w : List (Fin 2))
    (van : ∀ a : List (Fin 2), a.length≤s.card → planeDirectionMoment p c (a++w)=0) :
    (∑ i,c i*(w.map (p i)).prod*∏ t ∈ s,(p i (j t)-r t))=0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simpa [planeDirectionMoment] using van [] (by simp)
  | @insert t s fresh ih =>
    have h₁ := ih (j t::w) (fun a ha => by
      simpa [List.append_assoc] using van (a++[j t]) (by simp [fresh,ha]))
    have h₀ := ih w (fun a ha => van a (by simpa [fresh] using Nat.le_succ_of_le ha))
    rw [show (∑ i,c i*(w.map (p i)).prod*∏ k ∈ insert t s,(p i (j k)-r k)) =
      (∑ i,c i*((j t::w).map (p i)).prod*∏ k ∈ s,(p i (j k)-r k)) -
        r t*(∑ i,c i*(w.map (p i)).prod*∏ k ∈ s,(p i (j k)-r k)) by
          simp only [prod_insert fresh,List.map_cons,List.prod_cons,mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          ring,h₁,h₀]
    ring

/-- Evaluations of the degree-at-most-four monomials separate any
nonzero weight vector on five distinct points. -/
theorem planeFivePointMomentSeparation (p : Fin 5 → Fin 2 → ℂ) (distinct : Function.Injective p)
    (c : Fin 5 → ℂ) (live : c≠0) : ∃ w : List (Fin 2), w.length≤4 ∧ planeDirectionMoment p c w≠0 := by
  classical
  obtain ⟨t,ct⟩ := Function.ne_iff.mp live
  have pick (k : Fin 5) : ∃ j : Fin 2, k≠t → p t j≠p k j := by
    by_cases h : k=t
    · exact ⟨0,fun ne => False.elim (ne h)⟩
    obtain ⟨j,nz⟩ := Function.ne_iff.mp (distinct.ne (Ne.symm h))
    exact ⟨j,fun _ => nz⟩
  choose j diff using pick
  let r (k) := p k (j k)
  by_contra! all
  have zero := affineProduct p c j r (univ.erase t) [] (fun a ha => by
    simpa using all a (by simpa using ha))
  simp only [List.map_nil,List.prod_nil,mul_one] at zero
  rw [sum_eq_single t] at zero
  · exact mul_ne_zero ct (prod_ne_zero_iff.mpr (fun k hk => sub_ne_zero.mpr (diff k (ne_of_mem_erase hk)))) zero
  · intro i _ ne
    have z : (∏ k ∈ univ.erase t,(p i (j k)-r k))=0 := prod_eq_zero (mem_erase_of_ne_of_mem ne (mem_univ _)) (sub_self _)
    rw [z,mul_zero]
  · simp

/-- Common moment norm for the constant and linear time coefficients. -/
def planeQuarticMomentScale (p : Fin 5 → Fin 2 → ℂ) (κ : Bool → Fin 5 → ℂ) : ℝ :=
  sSup {x | ∃ (b : Bool) (w : List (Fin 2)), w.length≤4 ∧ ‖planeDirectionMoment p (κ b) w‖=x}

/-- The maximum over both time slices and all moments through degree four
is positive and attained before taking limits. -/
theorem planeQuarticMomentNormalization (p : Fin 5 → Fin 2 → ℂ) (distinct : Function.Injective p)
    (κ : Bool → Fin 5 → ℂ) (live : ∃ b, κ b≠0) :
    let N := planeQuarticMomentScale p κ
    0<N ∧ (∀ (b : Bool) (a : List (Fin 2)), a.length≤4 → ‖planeDirectionMoment p (κ b) a‖≤N) ∧
      ∃ (b : Bool) (w : List (Fin 2)), w.length≤4 ∧ ‖planeDirectionMoment p (κ b) w‖=N := by
  classical
  obtain ⟨b,hb⟩ := live
  obtain ⟨w,deg,nz⟩ := planeFivePointMomentSeparation p distinct _ hb
  let words := (finiteWords 4).toFinset
  let T := (univ : Finset Bool) ×ˢ words
  have mem (j) (a : List (Fin 2)) : (j,a)∈T ↔ a.length≤4 := by simp [T,words]
  let value (v : Bool × List (Fin 2)) := ‖planeDirectionMoment p (κ v.1) v.2‖
  obtain ⟨z,hz,maximal⟩ := T.exists_max_image value ⟨(b,w),(mem b w).mpr deg⟩
  have maxEq : planeQuarticMomentScale p κ=value z := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨z.1,z.2,(mem _ _).mp hz,rfl⟩,?_⟩
    rintro x ⟨b,a,ha,rfl⟩
    exact maximal (b,a) ((mem b a).mpr ha)
  dsimp only
  rw [maxEq]
  exact ⟨(norm_pos_iff.mpr nz).trans_le (maximal (b,w) ((mem b w).mpr deg)),
    fun i a ha => maximal (i,a) ((mem i a).mpr ha),z.1,z.2,(mem _ _).mp hz,rfl⟩

/-- In every coefficientwise limit normalized to have some moment of
degree at most four of norm at least one, a degree-at-most-three moment
survives with a uniform positive lower bound. -/
theorem planeQuarticLimitCubicMoment (R : ℝ) (positive : 0≤R) :
    let S := {M : List (Fin 2) → ℂ | ∃ (u v : Fin 2 → ℂ) (c : Fin 5 → ℂ),
      (∀ j, ‖u j‖≤R) ∧ (∀ j, ‖v j‖≤R) ∧ M=planeDirectionMoment ![0,Pi.single 0 1,Pi.single 1 1,u,v] c ∧
        ∃ w, w.length≤4 ∧ 1≤‖M w‖}
    ∀ M ∈ closure S, ∃ w, w.length≤3 ∧ 1/(1+4*R+2*R^2) ≤ ‖M w‖ := by
  intro S
  classical
  let C := 1+4*R+2*R^2
  have big : 1≤C := by dsimp [C]; nlinarith [sq_nonneg R]
  have cp := zero_lt_one.trans_le big
  let T := (finiteWords 3).toFinset
  have mem (w : List (Fin 2)) : w∈T ↔ w.length≤3 := Set.Finite.mem_toFinset _
  have closed : IsClosed (⋃ w ∈ T, {M : List (Fin 2) → ℂ | 1/C ≤ ‖M w‖}) :=
    isClosed_biUnion_finset (fun w _ => isClosed_le continuous_const (continuous_apply w).norm)
  have incl : S ⊆ ⋃ w ∈ T, {M : List (Fin 2) → ℂ | 1/C ≤ ‖M w‖} := by
    rintro M ⟨u,v,c,hu,hv,rfl,w,deg,large⟩
    let M := planeDirectionMoment ![0,Pi.single 0 1,Pi.single 1 1,u,v] c
    obtain ⟨z,hz,maximal⟩ := T.exists_max_image (fun w => ‖M w‖) ⟨[],(mem []).mpr (by decide)⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨z,hz,?_⟩
    change 1/C≤‖M z‖
    apply (div_le_iff₀ cp).mpr
    by_cases short : w.length≤3
    · exact (large.trans (maximal w ((mem w).mpr short))).trans (le_mul_of_one_le_right (norm_nonneg _) big)
    · obtain ⟨i,j,k,h,rfl⟩ : ∃ i j k h : Fin 2, w=[i,j,k,h] := by
        obtain ⟨i,w,rfl⟩ := List.exists_cons_of_ne_nil (show w≠[] by rintro rfl; simp at short)
        obtain ⟨j,w,rfl⟩ := List.exists_cons_of_ne_nil (show w≠[] by rintro rfl; simp at short)
        obtain ⟨k,w,rfl⟩ := List.exists_cons_of_ne_nil (show w≠[] by rintro rfl; simp at short)
        obtain ⟨h,w,rfl⟩ := List.exists_cons_of_ne_nil (show w≠[] by rintro rfl; simp at short)
        have nil : w=[] := by apply List.length_eq_zero_iff.mp; simp at deg; omega
        exact ⟨i,j,k,h,by rw [nil]⟩
      have bound := planeQuarticMomentBound u v c R ‖M z‖ hu hv [] i j k h
        (fun a _ ha => by simpa [M] using maximal a ((mem a).mpr ha))
      exact large.trans (bound.trans_eq (mul_comm ..))
  intro M hm
  obtain ⟨w,hw,value⟩ := Set.mem_iUnion₂.mp (closure_minimal incl closed hm)
  exact ⟨w,(mem w).mp hw,value⟩

end
end SquareFreeQuintic
