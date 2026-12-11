/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreSchemeMultiplicityBound
public import SquareFreeQuintic.Counting.Windows.Fibres.FibreBoundaryWindowVolumes
import Mathlib.Tactic

/-! The two numerical surface rows for the very same moving weights and limit cycle. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree Fin.NatCast
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ

/-- The two direction-surface thresholds for the mixed degrees
of a branch and the local multiplicity of the centre. -/
def fibreCentreWindowAt (d : ℕ → ℕ) (e M mo : ℕ) : Prop :=
  ∀ α : ℝ,let T (t : ℝ) := (4/3)*((α+(5-2*α)*t)/5)/(mixedVolume 3 d 1 t)^(1/3:ℝ) - (0.15605^2/mo)^(1/3:ℝ)
    T (1/2)<(if e=6 ∧ M=10 then 0.06725 else 0.0652) ∧ (e=6 → M=10 → 1.33≤α → T (3/5)<0.0652)

private theorem fibreCentreMovingWindowData (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0<e) (surf : ∀ n,projectedDegree (D n).a 2 e)
    (d : ℕ → ℕ → ℕ) (dim : ∀ n,Algebra.trdeg ℂ (K n)=3) (mixed : ∀ n,MixedDegrees (D n) 3 (d n)) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
      (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
      (T : Finset (PrimeSpectrum A)) (Z : FibreCentreSurfaceCycle T Q.val),
      let I := fun n => fibreCentreSurfaceIdeal (D (k n)).a
      let J := fibreCentreCoefficientIdeal I
      let M := ∑ j,∑ i,m i j
      StrictMono k ∧ (∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ n,(P n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (I n) (P n).val) ∧
      (∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      (∀ b,∀ᶠ n in atTop,fibreCentreHilbert (I n) b=fibreCentreHilbert J b) ∧
      (∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      (∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
        0<Z.weight p ∧ (Z.degree p:ℚ)=affineDegree p.val.asIdeal) ∧
      (∑ p,Z.weight p*Z.degree p)=e ∧ affineDimension J=3 ∧
      (∀ mo : ℕ, 0 < mo → mo≤e → (e<M → mo≤e-1) → ∀ n,fibreCentreWindowAt (d (k n)) e M mo) ∧
      ∀ o : Fin 5 → ℂ,(∀ j,o j≠0) → (∃ mo,fibreCentreCycleMultiplicity Z o mo) ∧
        ∀ mo,fibreCentreCycleMultiplicity Z o mo → mo≤e ∧ (e<M → mo≤e-1) ∧
          (0 < mo → ∀ n,fibreCentreWindowAt (d (k n)) e M mo) := by
  classical
  let State := Equiv.Perm (Fin 5) × (Fin 5 → Fin 2 → Fin (6*e+1))
  let good (n : ℕ) (s : State) :=
    (∀ i j,fibreBoundaryPivotWeight (D n).a (s.1 i)
      {a : Fin 4 | (s.1 i).succAbove a≠s.1 (i+((j.val+1:ℕ):Fin 5))} 1 ((s.2 i j).val)) ∧
    ∀ mo : ℕ, 0 < mo → mo≤e → (e<∑ j,∑ i,(s.2 i j).val → mo≤e-1) →
      fibreCentreWindowAt (d n) e (∑ j,∑ i,(s.2 i j).val) mo
  have choice (n : ℕ) : ∃ s,good n s := by
    obtain ⟨ρ,μ,m,_,pivot,vol,budget⟩ := directionBranchFibreWindow (D n) e (d n) (dim n) (mixed n) (surf n) he
    let M := ∑ j,∑ i,m i j
    have nn : 0 ≤ mixedVolume 3 (d n) 1 1 := by unfold mixedVolume; positivity
    have eqn := vol 1
    change (e:ℝ)*_ - 20*μ*_ - 6*_*M=mixedVolume 3 (d n) 1 1 at eqn
    norm_num at eqn
    have total : M≤6*e := by exact_mod_cast (by linarith [show (0:ℝ)≤μ by positivity] : (M:ℝ)≤6*e)
    have small (i j) : m i j≤6*e := (single_le_sum (f := fun i => m i j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      ((single_le_sum (f := fun j => ∑ i,m i j) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans total)
    refine ⟨(ρ,fun i j => ⟨m i j,Nat.lt_succ_of_le (small i j)⟩),pivot,?_⟩
    intro mo pos le drop α
    apply budget mo α (by exact_mod_cast pos) (by exact_mod_cast le)
    intro heavy
    have gap : mo+1≤e := by have := drop heavy; omega
    have gap' : (mo:ℝ)+1≤e := by exact_mod_cast gap
    linarith
  choose state valid using choice
  have occurs : ∃ᶠ n in atTop,∃ s : State,state n=s := Frequently.of_forall fun n => ⟨_,rfl⟩
  obtain ⟨s,freq⟩ := frequently_exists.mp occurs
  obtain ⟨a,ma,fixed⟩ := extraction_of_frequently_atTop freq
  have stable (n) : good (a n) s := fixed n ▸ valid (a n)
  obtain ⟨b,_,_,P,Q,mb,_,forms,conv,hq,live,_,hilb,dj,gj,_,_⟩ := fibreCentreMovingHilbertIdeal
    (fun n => K (a n)) (fun n => D (a n)) e he (fun n => surf (a n))
  let k := a ∘ b
  let m (i j) := (s.2 i j).val
  have pivot (n) := (stable (b n)).1
  obtain ⟨T,Z,top,data,degree,bounds⟩ := fibreCentrePrescribedCentreBound (fun n => K (k n)) (fun n => D (k n))
    e he (fun n => surf (k n)) P Q forms conv hq live s.1 m (fun i j _ => Eventually.of_forall (fun n => pivot n i j)) dj gj
  refine ⟨k,s.1,m,P,Q,T,Z,ma.comp mb,pivot,forms,conv,hilb,top,data,degree,dj,?_,?_⟩
  · intro mo pos size drop n
    exact (stable (b n)).2 mo pos size drop
  intro o ou
  obtain ⟨existsMo,bound⟩ := bounds o ou
  refine ⟨existsMo,fun mo hm => ⟨(bound mo hm).1,(bound mo hm).2,fun pos n => ?_⟩⟩
  exact (stable (b n)).2 mo pos (bound mo hm).1 (bound mo hm).2

/-- With the original mixed Hilbert degrees, each member of one subsequence
satisfies the two threshold inequalities for every positive multiplicity of
an all-nonzero centre on its common limit. The ten actual weights are fixed. -/
theorem fibreCentreMovingWindow (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0<e) (surf : ∀ n,projectedDegree (D n).a 2 e)
    (d : ℕ → ℕ → ℕ) (dim : ∀ n,Algebra.trdeg ℂ (K n)=3) (mixed : ∀ n,MixedDegrees (D n) 3 (d n)) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
      (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
      (T : Finset (PrimeSpectrum A)) (Z : FibreCentreSurfaceCycle T Q.val),
      let I := fun n => fibreCentreSurfaceIdeal (D (k n)).a
      let J := fibreCentreCoefficientIdeal I
      let M := ∑ j,∑ i,m i j
      StrictMono k ∧ (∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ n,(P n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (I n) (P n).val) ∧
      (∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      (∀ b,∀ᶠ n in atTop,fibreCentreHilbert (I n) b=fibreCentreHilbert J b) ∧
      (∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      (∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
        0<Z.weight p ∧ (Z.degree p:ℚ)=affineDegree p.val.asIdeal) ∧
      (∑ p,Z.weight p*Z.degree p)=e ∧
      ∀ o : Fin 5 → ℂ,(∀ j,o j≠0) → (∃ mo,fibreCentreCycleMultiplicity Z o mo) ∧
        ∀ mo,fibreCentreCycleMultiplicity Z o mo → mo≤e ∧ (e<M → mo≤e-1) ∧
          (0 < mo → ∀ n,fibreCentreWindowAt (d (k n)) e M mo) := by
  obtain ⟨k,ρ,m,P,Q,T,Z,incr,pivot,forms,limit,hilb,top,data,total,_,_,centre⟩ :=
    fibreCentreMovingWindowData K D e he surf d dim mixed
  exact ⟨k,ρ,m,P,Q,T,Z,incr,pivot,forms,limit,hilb,top,data,total,centre⟩

/-- The common centre bound and the numerical threshold hold on the same
subsequence. The threshold also holds with the uniform multiplicity cap
itself in place of the multiplicity of a particular centre. -/
theorem fibreCentreDirectionTaylorInput (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (he : 0 < e) (surf : ∀ n,projectedDegree (D n).a 2 e)
    (d : ℕ → ℕ → ℕ) (dim : ∀ n,Algebra.trdeg ℂ (K n)=3) (mixed : ∀ n,MixedDegrees (D n) 3 (d n)) :
    ∃ (k : ℕ → ℕ) (m : Fin 5 → Fin 2 → ℕ) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      let I := fun n => fibreCentreSurfaceIdeal (D (k n)).a
      let J := fibreCentreCoefficientIdeal I
      let M := ∑ j,∑ i,m i j
      let cap := if e < M then e-1 else e
      StrictMono k ∧ affineDimension J=3 ∧ fibreCentreSchemeCentreBound J Q.val e m ∧
        (0 < cap → ∀ n,fibreCentreWindowAt (d (k n)) e M cap) := by
  obtain ⟨k,_,m,_,Q,T,Z,incr,_,_,_,_,top,data,total,dimJ,budget,centre⟩ :=
    fibreCentreMovingWindowData K D e he surf d dim mixed
  refine ⟨k,m,Q,incr,dimJ,⟨T,Z,top,data,total,?_⟩,?_⟩
  · intro o unit
    obtain ⟨occurs,bounds⟩ := centre o unit
    exact ⟨occurs,fun mo h => ⟨(bounds mo h).1,(bounds mo h).2.1⟩⟩
  · let M := ∑ j,∑ i,m i j
    intro pos
    by_cases heavy : e < M
    · simp only [M,heavy,ite_true] at pos ⊢
      exact budget (e-1) pos (Nat.sub_le ..) (fun _ => le_rfl)
    · simp only [M,heavy,ite_false] at pos ⊢
      exact budget e pos le_rfl (fun h => (heavy h).elim)

end
end SquareFreeQuintic
