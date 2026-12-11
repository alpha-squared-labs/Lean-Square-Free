/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis
public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeDeterminant
import all SquareFreeQuintic.Counting.Windows.Sections.WindowSectionCut

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Module Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem rawShortCoordinates {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (axis : Fin 5) (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) (α : 𝓞 K) :
    (shortConjugateMatrix T axis b).mulVec (fun i => T.σ i (α:K)) =
      fun i => (b.repr (fun j => T.coord α (Equiv.swap 0 axis j)) i:ℂ) := by
  let x := fun j => T.coord α (Equiv.swap 0 axis j)
  have value : (integralGridMatrix T axis).mulVec (fun i => (x i:ℂ))=fun i => T.σ i (α:K) := by
    funext i
    rw [←congrFun (T.embedding α) i]
    exact Equiv.sum_comp (Equiv.swap 0 axis) (fun j => T.A i j * (T.coord α j:ℂ))
  rw [←value,shortConjugateMatrix,mulVec_mulVec,Matrix.nonsing_inv_mul_cancel_right _ _ (integralGridMatrixUnit T axis)]
  funext i
  exact ((Int.castRingHom ℂ).map_mulVec (shortBasisMatrix b) x i).symm.trans
    (congrArg (fun z : Fin 5 → ℤ => (z i:ℂ)) (shortBasisMatrixValue b x))

/-- A strict finite short-coordinate margin produces the original good-class
section at a scale uniform over the two bases, heights, and integral samples. -/
theorem shortLatticeSectionOfDimension (r : ℕ) (hr : 0 < r)
    {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (μ : ℕ) (H : ℝ) {A B ℓ : ℕ} (pos : 0 < ℓ)
    (e : Fin ℓ → FilteredSectionIndex 5 A B) (menu : ∀ j,e j ∈ filteredSectionMenu 5 A B)
    (δ : ℝ) (gap : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ u v ρ : ℝ,
      shortLatticeColumnExponent ℓ A B (∑ j,((e j).1.val:ℝ)) u v+δ ≤ ρ*monomialWeight r ℓ →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime), X^ρ≤((∏ p ∈ S,p:ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i,pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p∈S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := 8-r) p base pts) →
      ∀ (l b : Fin 5) (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ))
        (s t : Fin N → ℤ) (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      let x := fun i k => T.coord (α i) (Equiv.swap 0 l k)
      let y := fun i k => T.coord (β i) (Equiv.swap 0 b k)
      (∀ i, α i≠0 ∧ β i≠0 ∧ α i^2*β i=(μ:𝓞 K)*((n i:𝓞 K)-θ)) →
      (∀ i k,s i*(pts i).1.val k=x i k) → (∀ i k,t i*(pts i).2.val k=y i k) →
      (∀ i k, |(left.repr (x i) k:ℝ)|≤H*X^u) →
      (∀ i k, |(right.repr (y i) k:ℝ)|≤H*X^v) →
      ∀ (F : Type*) [Field F] [Algebra ℂ F] (D : Branch F),
      LinearIndependent ℂ (fun k => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1
        (shortConjugateMatrix T l left) (shortConjugateMatrix T b right) (e k))) →
      ∃ Q : BiPoly 5, bidegree Q A B ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 := by
  classical
  filter_upwards [shortLatticeMinorVanishes (A := A) (B := B) (ℓ := ℓ) T θ μ hr H δ gap] with
    X cut u v ρ margin S prime product N base pts same regular l b left right s t n α β x y data ra rb ha hb F _ _ D ind
  let U := shortConjugateMatrix T l left
  let V := shortConjugateMatrix T b right
  let cols := fun k => shortFilteredPolynomial (1 : Matrix (Fin 5) (Fin 5) ℂ) 1 U V (e k)
  let P := fun k => shortLatticeColumn (integralConjugateMatrix T l) (integralConjugateMatrix T b)
    (shortBasisMatrix left) (shortBasisMatrix right) (e k)
  let cloud := fun i : Fin N => ((fun z => T.σ z (α i:K)/T.σ 0 (α i:K)),(fun z => T.σ z (β i:K)/T.σ 0 (β i:K)))
  let points := univ.image cloud
  let σ := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  let φ := σ.comp (algebraMap (𝓞 (gridCoefficientField K)) (gridCoefficientField K))
  have degrees (k) : bidegree (cols k) A B := shortFilteredPolynomialDegree _ _ _ _ _ (menu k)
  have entry (i k) :
      φ (eval (Sum.elim (fun z => ((s i*(pts i).1.val z:ℤ):𝓞 (gridCoefficientField K)))
                        (fun z => ((t i*(pts i).2.val z:ℤ):𝓞 (gridCoefficientField K)))) (P k)) =
      (T.σ 0 (α i:K)^A*T.σ 0 (β i:K)^B)*eval (Sum.elim (cloud i).1 (cloud i).2) (cols k) := by
    let aa := fun z => T.σ z (α i:K)
    let bb := fun z => T.σ z (β i:K)
    have nz (g : 𝓞 K) (hg : g≠0) : T.σ 0 (g:K)≠0 := (map_ne_zero _).mpr (by exact_mod_cast hg)
    have scale := scaleGridSection (cols k) _ _ (degrees k) (cloud i).1 (cloud i).2 (aa 0) (bb 0)
    have la : (fun z => aa 0*(cloud i).1 z)=aa := funext fun z => mul_div_cancel₀ _ (nz _ (data i).1)
    have rb' : (fun z => bb 0*(cloud i).2 z)=bb := funext fun z => mul_div_cancel₀ _ (nz _ (data i).2.1)
    rw [←scale,la,rb']
    have h := shortLatticeIntegralValue T θ l b left right (e k) σ (n i) μ (α i) (β i) (data i).2.2
    have raw : φ (eval (Sum.elim (fun z => ((s i*(pts i).1.val z:ℤ):𝓞 (gridCoefficientField K)))
                            (fun z => ((t i*(pts i).2.val z:ℤ):𝓞 (gridCoefficientField K)))) (P k)) =
        eval₂ φ (Sum.elim (fun z => (x i z:ℂ)) (fun z => (y i z:ℂ))) (P k) := by
      simp only [mapIntegralBlockEval,ra,rb]
    rw [raw,h]
    change _=eval₂ (RingHom.id ℂ) _ (shortFilteredPolynomial 1 1 U V (e k))
    rw [shortFilteredPolynomialEval]
    simp only [RingHom.mapMatrix_apply,RingHom.coe_id,Matrix.map_id,one_mulVec]
    dsimp only [U,V,aa,bb]
    rw [rawShortCoordinates T l left (α i),rawShortCoordinates T b right (β i)]
    have row (z : Fin 5) := congrArg (fun a : 𝓞 K => T.σ z (a:K)) (data i).2.2
    simp only [map_mul,map_pow,map_sub,map_natCast] at row
    congr 1
    rw [row 1,row 0]; change (μ:ℂ)*(T.σ 0 (θ:K)-T.σ 1 (θ:K))=_; ring
  obtain ⟨Q,deg,live,zero⟩ := sectionCutOfMinors D (Function.Embedding.refl _) _ _ pos cols points degrees
    (genericIndependence D cols ind) (by
      intro sel
      choose pick _ rep using fun i => mem_image.mp (sel i).property
      let mat := gridSectionMatrix (pts ∘ pick) (s ∘ pick) (t ∘ pick) P
      have vanish : mat.det=0 := by
        apply cut u v ρ S prime product e menu margin
          base (pts ∘ pick) (fun i => same (pick i)) _ l b left right (s ∘ pick) (t ∘ pick) (n ∘ pick) (α ∘ pick) (β ∘ pick)
          (fun i => (data (pick i)).2.2) (fun i => ra (pick i)) (fun i => rb (pick i)) (fun i => ha (pick i)) (fun i => hb (pick i))
        intro p hp
        obtain ⟨vars,a,b,G,na,nb,z,jac,rows⟩ := regular p hp
        exact ⟨vars,a,b,G,na,nb,z,jac,fun i => rows (pick i)⟩
      let row := fun i => T.σ 0 (α (pick i):K)^A*T.σ 0 (β (pick i):K)^B
      let N := Matrix.of fun i k => eval (Sum.elim (sel i).val.1 (sel i).val.2) (cols k)
      have matEq : φ.mapMatrix mat=Matrix.of (fun i k => row i*N i k) := by
        apply Matrix.ext
        intro i k
        simpa only [mat,gridSectionMatrix,RingHom.mapMatrix_apply,Matrix.map_apply,Function.comp_apply,N,row,Matrix.of_apply,←rep] using entry (pick i) k
      have det := congrArg Matrix.det matEq
      rw [← RingHom.map_det,vanish,map_zero,Matrix.det_mul_column] at det
      have prod : (∏ i,row i)≠0 := prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero
        (pow_ne_zero _ ((map_ne_zero _).mpr (by exact_mod_cast (data (pick i)).1)))
        (pow_ne_zero _ ((map_ne_zero _).mpr (by exact_mod_cast (data (pick i)).2.1))))
      exact (mul_eq_zero.mp det.symm).resolve_left prod)
  exact ⟨Q,deg,live,fun i => zero (cloud i) (mem_image_of_mem cloud (mem_univ i))⟩

/-- The short-coordinate section for the good classes of a surface. -/
theorem shortLatticeSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (μ : ℕ) (H : ℝ) {A B ℓ : ℕ} (pos : 0 < ℓ)
    (e : Fin ℓ → FilteredSectionIndex 5 A B) (menu : ∀ j,e j ∈ filteredSectionMenu 5 A B)
    (δ : ℝ) (gap : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ u v ρ : ℝ,
      shortLatticeColumnExponent ℓ A B (∑ j,((e j).1.val:ℝ)) u v+δ ≤ ρ*monomialWeight 2 ℓ →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime), X^ρ≤((∏ p ∈ S,p:ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i,pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p∈S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := 2) (k := 6) p base pts) →
      ∀ (l b : Fin 5) (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ))
        (s t : Fin N → ℤ) (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      let x := fun i k => T.coord (α i) (Equiv.swap 0 l k)
      let y := fun i k => T.coord (β i) (Equiv.swap 0 b k)
      (∀ i, α i≠0 ∧ β i≠0 ∧ α i^2*β i=(μ:𝓞 K)*((n i:𝓞 K)-θ)) →
      (∀ i k,s i*(pts i).1.val k=x i k) → (∀ i k,t i*(pts i).2.val k=y i k) →
      (∀ i k, |(left.repr (x i) k:ℝ)|≤H*X^u) →
      (∀ i k, |(right.repr (y i) k:ℝ)|≤H*X^v) →
      ∀ (F : Type*) [Field F] [Algebra ℂ F] (D : Branch F),
      LinearIndependent ℂ (fun k => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1
        (shortConjugateMatrix T l left) (shortConjugateMatrix T b right) (e k))) →
      ∃ Q : BiPoly 5, bidegree Q A B ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 :=
  shortLatticeSectionOfDimension 2 (by decide) T θ μ H pos e menu δ gap

/-- The horizontal column budget gives a fixed gap on all nonnegative
layers of the original short grid. -/
theorem horizontalMenuLayerMargin (E : HorizontalSurfaceMenu) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η j : ℝ, 0 ≤ j →
      shortLatticeColumnExponent E.count (E.degree*2) E.degree (∑ i,((E.columns i).1.val:ℝ))
        (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)+δ ≤
        (0.0837+j)*monomialWeight 2 E.count := by
  have bound := sum_le_sum (s := univ) (f := fun k => ((E.columns k).1.val:ℝ)) (g := fun _ => (E.degree:ℝ))
    (fun k _ => by exact_mod_cast (Nat.le_of_lt_succ (E.columns k).1.isLt).trans (min_le_right ..))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  exact horizontalLayerMargin _ E.margin (sub_nonneg.mpr bound)

/-- A finite horizontal menu with independent generic values gives a
proper section through every sampled point of the original good class. -/
theorem horizontalMenuSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (μ : ℕ) (H : ℝ) (E : HorizontalSurfaceMenu) :
    ∀ᶠ X : ℝ in atTop, ∀ η j ρ : ℝ, 0≤j → 0.0837+j≤ρ →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime), X^ρ≤((∏ p ∈ S,p:ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i,pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p∈S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := 2) (k := 6) p base pts) →
      ∀ (l b : Fin 5) (left right : Basis (Fin 5) ℤ (Fin 5 → ℤ))
        (s t : Fin N → ℤ) (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      let x := fun i k => T.coord (α i) (Equiv.swap 0 l k)
      let y := fun i k => T.coord (β i) (Equiv.swap 0 b k)
      (∀ i, α i≠0 ∧ β i≠0 ∧ α i^2*β i=(μ:𝓞 K)*((n i:𝓞 K)-θ)) →
      (∀ i k,s i*(pts i).1.val k=x i k) → (∀ i k,t i*(pts i).2.val k=y i k) →
      (∀ i k, |(left.repr (x i) k:ℝ)|≤H*X^(leftWindowGridWeight η+j)) →
      (∀ i k, |(right.repr (y i) k:ℝ)|≤H*X^(leftWindowGridWeight (5-2*η)+j)) →
      ∀ (F : Type*) [Field F] [Algebra ℂ F] (D : Branch F),
      LinearIndependent ℂ (fun k => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1
        (shortConjugateMatrix T l left) (shortConjugateMatrix T b right) (E.columns k))) →
      ∃ Q : BiPoly 5, bidegree Q (E.degree*2) E.degree ∧ Q ∉ imageIdeal D (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (fun z => T.σ z (α i:K)/T.σ 0 (α i:K))
                            (fun z => T.σ z (β i:K)/T.σ 0 (β i:K))) Q=0 := by
  obtain ⟨δ,gap,margin⟩ := horizontalMenuLayerMargin E
  filter_upwards [shortLatticeSection T θ μ H E.positive E.columns E.admissible δ gap] with
    X cut η j ρ hj stage S prime product N base pts same regular l b left right s t n α β x y data ra rb ha hb F _ _ D ind
  exact cut _ _ ρ ((margin η j hj).trans (mul_le_mul_of_nonneg_right stage (Nat.cast_nonneg _)))
    S prime product base pts same regular l b left right s t n α β data ra rb ha hb F D ind

end
end SquareFreeQuintic
