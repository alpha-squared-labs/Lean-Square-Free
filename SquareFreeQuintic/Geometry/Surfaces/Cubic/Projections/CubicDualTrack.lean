/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicMixedContribution
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalLayerDegree
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalLinear
public import SquareFreeQuintic.Geometry.Sections.Crossed.CubicCrossed
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicMixedContribution
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentDegrees
import Mathlib.Tactic

/-! Mixed and right intersection bounds for a nondegenerate cubic left image with two (2,1) tracks. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial
open scoped Topology
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

set_option maxHeartbeats 900000 in
/-- Two omitted vertices whose cofactor systems have degree at least two
raise the mixed degree by at least four over the retained left system. -/
theorem cubicSpanWindowTwoHigherVertexDegrees (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (eqn : sectionEquation D I P l 1)
    (one : Module.finrank (pairedField D I) K=1)
    (p : Fin 2 ↪ Fin 5) (omitted : ∀ i,p i ∉ univ.image I)
    (Q : ∀ i,CubicExceptionalArc D (p i)) (s : Fin 2 → ℕ)
    (R : ∀ i,CubicExceptionalCofactorSystem (Q i) (s i)) (large : ∀ i,2 ≤ s i) :
    l+6 ≤ d 1 := by
  classical
  obtain ⟨e,_,e₂,e₁,_,retainedRay⟩ := cubicSpanWindowMixedContribution D full mixed three unit I eqn one
  choose m localHilbert using fun u => cubicExceptionalLayerDegree D (p u) (Q u) I (omitted u) (R u)
  let M := univ.sup m
  have enough (n : ℕ) (u : Fin 2) (k : ℕ) (hk : M ≤ k) :
      2*n+1 ≤ biHilbert
        (cubicRetainedLeft (fun i => ((Q u).left i).coeff 1) (univ.image I))
        (fun i => ((Q u).right i).coeff 0) k n := by
    have hM : m u ≤ M := le_sup (mem_univ u)
    rw [localHilbert u k (hM.trans hk) n]
    have h := Nat.mul_le_mul_left n (large u)
    omega
  have extra (A B : ℕ) (ha : 0<A) (hb : 0<B) :
      mixedVolume 2 e A B+8*A*B ≤ mixedVolume 2 d A B := by
    let gap (k : ℕ) := 4*((A:ℝ)*k-M)*(2*(B:ℝ)*k+1)/(k:ℝ)^2
    have lim : Tendsto gap atTop (𝓝 (8*(A:ℝ)*B)) := by
      apply (quadraticLimit (8*(A:ℝ)*B) (4*A-8*(M:ℝ)*B) (-4*(M:ℝ))).congr
      intro k
      dsimp only [gap]
      congr 1
      ring
    have fullRay : Tendsto (fun k : ℕ => 2*(biHilbert D.a D.b (A*k) (B*k):ℝ)/(k:ℝ)^2)
        atTop (𝓝 (mixedVolume 2 d A B)) := by
      simpa only [MixedDegrees,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat] using mixed A B ha hb
    apply le_of_tendsto_of_tendsto ((retainedRay A B ha hb).add lim) fullRay
    filter_upwards [eventually_ge_atTop M] with k hk
    have hK : M ≤ A*k := hk.trans (by simpa using Nat.mul_le_mul_right k ha)
    have count := cubicExceptionalHilbertAugmentationOfRows D (univ.image I) p omitted Q
      M (A*k-M) (B*k) (2*(B*k)+1) (enough (B*k))
    rw [Nat.add_sub_of_le hK,Fintype.card_fin] at count
    have realCount :
        (biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b (A*k) (B*k):ℝ)+
          2*((A*k-M:ℕ):ℝ)*(2*((B*k:ℕ):ℝ)+1) ≤ (biHilbert D.a D.b (A*k) (B*k):ℝ) := by
      exact_mod_cast (by simpa only [Nat.mul_assoc] using count)
    dsimp only [gap]
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    push_cast [Nat.cast_sub hK] at realCount
    linarith only [realCount]
  have compare := quadraticComparison (e 2) (2*e 1+8) (e 0) (d 2) (2*d 1) (d 0)
    (fun B pos => by
      have h := extra 1 B one_pos pos
      rw [volumeTwo,volumeTwo] at h
      norm_num at h
      nlinarith only [h])
  have lower := compare.2 (by exact_mod_cast e₂)
  have increase : e 1+4 ≤ d 1 := by
    exact_mod_cast (show (e 1:ℝ)+4 ≤ d 1 by linarith only [lower])
  omega

private theorem crossedShapeUnderRootTransport (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : sectionEquation D I P 2 1) (u w : Fin 5)
    (uo : u ∉ univ.image I)
    (good : ∀ p ≠ w,∃ Q : CubicExceptionalArc D p,Nonempty (CubicExceptionalCofactorSystem Q 1)) :
    cubicCrossedNoSquares P ∧ ∀ i,cubicCrossedPure P i ≠ 0 := by
  obtain ⟨σ,π,τ,move,hc,_,action⟩ := branchRootTransport D u w
  let J := I.trans π.toEmbedding
  let P' := MvPolynomial.map σ.toRingHom P
  have sec := conjugateSectionEquation D I P hp π (Equiv.refl _) σ τ hc
    (fun i => (action i).1) (fun i => (action i).2.1) (fun i => (action i).2.2)
  have pol : conjugateBiSection σ.toRingEquiv (Equiv.refl _) P=P' := by
    change rename (fun i => (Equiv.sumCongr (Equiv.refl _).symm (Equiv.refl _).symm) i) _ = _
    have same : (fun i : Fin 3 ⊕ Fin 3 => (Equiv.sumCongr (Equiv.refl _).symm (Equiv.refl _).symm) i)=id := by
      funext i
      cases i <;> rfl
    rw [same,rename_id_apply]
    rfl
  rw [pol] at sec
  have sec' : sectionEquation D J P' 2 1 := sec
  have away (i : Fin 3) : J i ≠ w := by
    intro h
    have h' : I i=u := π.injective (h.trans move.symm)
    exact uo (mem_image.mpr ⟨i,mem_univ _,h'⟩)
  obtain ⟨squares,pure⟩ := cubicCrossedShapeOfLinearVertices D full J P' sec' (fun i => good _ (away i))
  have coeff (i j k : Fin 3) :
      cubicCrossedCoefficient P' i j k=σ (cubicCrossedCoefficient P i j k) :=
    coeff_map _ _ _
  refine ⟨fun i j ne => σ.injective ?_,fun i h => pure i ?_⟩
  · rw [←coeff, map_zero]
    exact squares i j ne
  · unfold cubicCrossedPure at h ⊢
    rw [coeff,h,map_zero]

set_option maxHeartbeats 800000 in
/-- Cubic case. If both orbits are birational (2,1), then the actual
mixed degrees satisfy `HJ ≥ 8` and `J² ≥ 4`. Under the opposite
mixed bound, at most one vertex has cofactor degree above
one. Conjugation moves every ordered triple off that vertex. -/
theorem cubicSpanWindowDualTrack (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (rows : ∀ I : Fin 3 ↪ Fin 5,∃ P : BiPoly 3,sectionEquation D I P 2 1 ∧
      Module.finrank (pairedField D I) K=1) :
    8 ≤ d 1 ∧ 4 ≤ d 2 := by
  classical
  have unit (I : Fin 3 ↪ Fin 5) : ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1 := by
    obtain ⟨P,hP,one⟩ := rows I
    exact ⟨2,1,P,hP,by rw [one,mul_one]⟩
  let I₀ : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨P,hp,one⟩ := rows I₀
  have j := (surfaceProjectionIntersectionBounds D I₀ full mixed hp).2.1
  rw [one,one_mul] at j
  refine ⟨?_,j⟩
  by_contra! small
  let Q (p : Fin 5) := Classical.choice (cubicSpanWindowExceptionalArc D full mixed three unit p)
  choose deg pos sys using fun p => cubicExceptionalPositiveSystem D p (Q p)
  have onlyOne (p q : Fin 5) (pq : p ≠ q) (hi : deg p ≠ 1) : deg q=1 := by
    by_contra hj
    let S := (univ.erase p).erase q
    have hq : q ∈ (univ : Finset (Fin 5)).erase p := mem_erase.mpr ⟨pq.symm,mem_univ _⟩
    have card : S.card=3 := by
      rw [show S=(univ.erase p).erase q from rfl,card_erase_of_mem hq,
        card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin]
    obtain ⟨I,inS⟩ := enumerateAxes S card
    obtain ⟨P,hP,one⟩ := rows I
    let o : Fin 2 ↪ Fin 5 := ⟨![p,q],by
      intro i j eq
      fin_cases i <;> fin_cases j
      · rfl
      · exact (pq eq).elim
      · exact (pq eq.symm).elim
      · rfl⟩
    have outside (i : Fin 2) : o i ∉ univ.image I := by
      intro mem
      obtain ⟨r,_,eq⟩ := mem_image.mp mem
      have h := (inS _).mp ⟨r,eq⟩
      fin_cases i
      · exact (notMem_erase p univ) (mem_erase.mp h).2
      · exact (notMem_erase q _) h
    have big (i : Fin 2) : 2 ≤ deg (o i) := by
      fin_cases i
      · change 2 ≤ deg p
        have h := pos p
        omega
      · change 2 ≤ deg q
        have h := pos q
        omega
    have lower := cubicSpanWindowTwoHigherVertexDegrees D full mixed three unit I hP one o outside
      (fun i => Q (o i)) (deg ∘ o) (fun i => Classical.choice (sys (o i))) big
    omega
  have system (p : Fin 5) (eq : deg p=1) :
      ∃ A : CubicExceptionalArc D p,Nonempty (CubicExceptionalCofactorSystem A 1) :=
    ⟨Q p,eq ▸ sys p⟩
  apply cubicCrossedSectionImpossible D full
  intro I
  obtain ⟨P,hP,one⟩ := rows I
  refine ⟨P,hP,one,?_⟩
  by_cases all : ∀ i : Fin 3,deg (I i)=1
  · exact cubicCrossedShapeOfLinearVertices D full I P hP (fun i => system _ (all i))
  · obtain ⟨i,hi⟩ := not_forall.mp all
    have omitted : ∃ u : Fin 5,u ∉ univ.image I := by
      by_contra! h
      have eq : univ.image I=univ := eq_univ_of_forall h
      have count := congrArg Finset.card eq
      simp [card_image_of_injective _ I.injective] at count
    obtain ⟨u,uo⟩ := omitted
    exact crossedShapeUnderRootTransport D full I P hP u (I i) uo
      (fun q hq => system q (onlyOne (I i) q hq.symm hi))

end
end SquareFreeQuintic
