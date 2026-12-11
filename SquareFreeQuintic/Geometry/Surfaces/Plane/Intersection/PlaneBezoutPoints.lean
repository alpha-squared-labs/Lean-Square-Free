/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneProjectiveBezout
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Data.ENat.BigOperators
import Mathlib.Tactic

/-! The two Bézout totals indexed by actual affine points of a common
chart. At a point of only one pair the other length is zero. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k]
private abbrev R (k : Type*) [Field k] := MvPolynomial (Fin 2) k

/-- Intersection multiplicity at the point x in the ambient affine plane. -/
def planeAffinePointLength (x : Fin 2 → k) (f g : MvPolynomial (Fin 2) k) : ℕ∞ :=
  let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
  planeLocalIntersection (algebraMap _ S f) (algebraMap _ S g)

theorem planeAffinePointLengthOff {x : Fin 2 → k} {f g : MvPolynomial (Fin 2) k} (off : ¬ (eval x f = 0 ∧ eval x g = 0)) :
    planeAffinePointLength x f g = 0 := by
  let m := (vanishingIdeal k {x} : Ideal (R k))
  let S := Localization.AtPrime m
  let ρ := algebraMap (R k) S
  have unit (h : R k) (good : eval x h ≠ 0) : IsUnit (ρ h) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S m h).mpr (fun mem =>
      good ((mem_vanishingIdeal_singleton_iff x h).mp mem))
  have top : Ideal.span ({ρ f,ρ g} : Set S) = ⊤ := by
    by_cases z : eval x f = 0
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp : ρ g ∈ ({ρ f,ρ g} : Set S)))
        (unit g (fun zg => off ⟨z,zg⟩))
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (unit f z)
  change Module.length S (S ⧸ Ideal.span ({ρ f,ρ g} : Set S)) = 0
  rw [top,Module.length_quotient]; simp

/-- The length of an affine ideal at a closed point. -/
def planePointIdealLength {r : ℕ} (x : Fin r → k) (I : Ideal (MvPolynomial (Fin r) k)) : ℕ∞ :=
  let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin r) k))
  Module.length S (S ⧸ I.map (algebraMap _ S))

/-- A finite affine coordinate algebra has dimension equal to the sum of the
ambient local colengths over its closed support. -/
theorem planeAffineIdealPoints {r : ℕ} [IsAlgClosed k] (I : Ideal (MvPolynomial (Fin r) k))
    [Module.Finite k (MvPolynomial (Fin r) k ⧸ I)] :
    ∃ pts : Finset (Fin r → k), (∀ x,x∈pts ↔ I≤vanishingIdeal k {x}) ∧
      (Module.finrank k (MvPolynomial (Fin r) k ⧸ I) : ℕ∞)=∑ x ∈ pts,planePointIdealLength x I := by
  classical
  let A := MvPolynomial (Fin r) k ⧸ I
  let q := Ideal.Quotient.mk I
  let _ : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have coords (p : PrimeSpectrum A) : ∃ x : Fin r → k, p.asIdeal.comap q = vanishingIdeal k {x} :=
    eq_vanishingIdeal_singleton_of_isMaximal k (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
  choose coord identify using coords
  have inject : Function.Injective coord := by
    intro p p' eqn
    apply PrimeSpectrum.ext
    apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
    rw [identify,eqn,← identify]
  have uniqueCoord {x y : Fin r → k}
      (eqn : (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin r) k)) = vanishingIdeal k {y}) : x = y := by
    funext j
    have mem : X j - C (x j) ∈ (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin r) k)) :=
      (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp)
    rw [eqn,mem_vanishingIdeal_singleton_iff] at mem
    simpa [sub_eq_zero,eq_comm] using mem
  obtain ⟨pts,cover,total⟩ := planeIntersectionDegreeSum k A
  refine ⟨pts.image coord,fun x => ?_,?_⟩
  · constructor
    · rintro mem
      obtain ⟨p,_,rfl⟩ := mem_image.mp mem
      rw [←identify]; exact I.mk_ker.ge.trans (Ideal.ker_le_comap _)
    · intro le
      let m := (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin r) k))
      let iso := I.primeSpectrumQuotientOrderIsoZeroLocus
      let z : PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin r) k) I := ⟨⟨m,inferInstance⟩,le⟩
      let p := iso.symm z
      have back : p.asIdeal.comap q = m := congrArg (fun t : PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin r) k) I =>
        t.val.asIdeal) (iso.apply_symm_apply z)
      exact mem_image.mpr ⟨p,cover p,uniqueCoord ((identify p).symm.trans back)⟩
  · rw [sum_image (g := coord) inject.injOn]
    apply total.trans
    apply sum_congr rfl
    intro p _
    have congrLength (P Q : Ideal (MvPolynomial (Fin r) k)) [P.IsPrime] [Q.IsPrime] (eqn : P=Q) :
        (let S := Localization.AtPrime P; Module.length S (S ⧸ I.map (algebraMap _ S))) =
        (let S := Localization.AtPrime Q; Module.length S (S ⧸ I.map (algebraMap _ S))) := by subst Q; rfl
    exact (planeLocalizedIdealLength I p).symm.trans (congrLength _ _ (identify p))

/-- The support of the affine Bézout sum consists precisely of the
common zeros in k². Its terms use the same ambient local ring for any
other pair evaluated at that point. -/
theorem planeAffineBezoutPoints [IsAlgClosed k] {f g : MvPolynomial (Fin 2) k}
    (hf : f ≠ 0) (rel : IsRelPrime (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g)) :
    ∃ pts : Finset (Fin 2 → k), (∀ x, x ∈ pts ↔ eval x f = 0 ∧ eval x g = 0) ∧
      ((f.totalDegree*g.totalDegree : ℕ) : ℕ∞) = ∑ x ∈ pts, planeAffinePointLength x f g := by
  classical
  let I := Ideal.span ({f,g} : Set (R k))
  let _ : Module.Finite k (R k ⧸ I) := (planeAffineBezout hf rel).1
  obtain ⟨pts,cover,degree⟩ := planeAffineIdealPoints I
  refine ⟨pts,fun x => ?_,?_⟩
  · rw [cover]
    simp [I,Ideal.span_le,Set.insert_subset_iff]
  · rw [←(planeAffineBezout hf rel).2]
    apply degree.trans
    apply sum_congr rfl
    intro x _
    let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (R k))
    have eqn : I.map (algebraMap _ S)=Ideal.span {algebraMap _ S f,algebraMap _ S g} := by
      simp only [I,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    exact congrArg (fun J : Ideal S => Module.length S (S ⧸ J)) eqn

/-- For a finite family of proper projective plane pairs a single finite
set of k-points in one chart computes every degree product, with the
pointwise lengths extended by zero. -/
theorem planeCommonBezoutPoints [IsAlgClosed k] {ι : Type*} [Finite ι]
    {d e : ι → ℕ} {F G : ι → MvPolynomial (Fin 3) k}
    (df : ∀ i, (F i).IsHomogeneous (d i)) (dg : ∀ i, (G i).IsHomogeneous (e i))
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hf : ∀ i, F i ≠ 0)
    (proper : ∀ i, IsRelPrime (F i) (G i)) :
    ∃ a b : k, ∃ pts : Finset (Fin 2 → k),
      (∀ i (v : Fin 3 → k), v ≠ 0 → eval v (F i) = 0 → eval v (G i) = 0 → v 0+a*v 1+b*v 2 ≠ 0) ∧
      (∀ x, x ∈ pts ↔ ∃ i, eval x (planeBezoutChart a b (F i)) = 0 ∧
        eval x (planeBezoutChart a b (G i)) = 0) ∧
      ∀ i, let f := planeBezoutChart a b (F i)
           let g := planeBezoutChart a b (G i)
           f ≠ 0 ∧ IsRelPrime f g ∧ ((d i * e i : ℕ) : ℕ∞) = ∑ x ∈ pts, planeAffinePointLength x f g ∧
             d i * e i = ∑ x ∈ pts, (planeAffinePointLength x f g).toNat := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨a,b,charts⟩ := planeProjectiveBezoutChart df dg hd he hf proper
  let f i := planeBezoutChart a b (F i)
  let g i := planeBezoutChart a b (G i)
  have each (i : ι) : ∃ pts : Finset (Fin 2 → k), (∀ x, x ∈ pts ↔ eval x (f i) = 0 ∧ eval x (g i) = 0) ∧
      ((d i * e i : ℕ) : ℕ∞) = ∑ x ∈ pts, planeAffinePointLength x (f i) (g i) := by
    obtain ⟨_,fd,gd,rel⟩ := charts i
    change (f i).totalDegree = d i at fd
    change (g i).totalDegree = e i at gd
    have nz : f i ≠ 0 := by intro z; rw [z,totalDegree_zero] at fd; exact (hd i).ne' fd.symm
    rw [← fd,← gd] at rel ⊢
    exact planeAffineBezoutPoints nz rel
  choose pts zeros degree using each
  let all := univ.biUnion pts
  refine ⟨a,b,all,fun i => (charts i).1,fun x => ?_,fun i => ?_⟩
  · simp [all,zeros,f,g]
  · have total : ((d i * e i : ℕ) : ℕ∞) = ∑ x ∈ all, planeAffinePointLength x (f i) (g i) := by
      refine (degree i).trans (sum_subset (subset_biUnion_of_mem pts (mem_univ i)) ?_)
      intro x _ outside
      exact planeAffinePointLengthOff (fun zero => outside ((zeros i x).mpr zero))
    have finite (x) (hx : x ∈ all) : planeAffinePointLength x (f i) (g i) ≠ ⊤ := by
      have le := single_le_sum_of_canonicallyOrdered (f := fun x => planeAffinePointLength x (f i) (g i)) hx
      rw [← total] at le
      exact (le.trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨_,fd,gd,rel⟩ := charts i
    have nz : f i ≠ 0 := by intro z; change (f i).totalDegree = _ at fd; rw [z,totalDegree_zero] at fd; exact (hd i).ne' fd.symm
    rw [← fd,← gd] at rel
    refine ⟨nz,planeRelPrimeOfTopForms nz rel,total,?_⟩
    simpa only [ENat.toNat_sum finite,ENat.toNat_natCast] using congrArg ENat.toNat total


/-- Subtract the local lengths at the union of the
pencil and net base loci from the global
intersection length to obtain the residual length. -/
theorem planePencilNetBezout [IsAlgClosed k] {g h : ℕ} (N L : MvPolynomial (Fin 3) k)
    (B : Fin 5 → MvPolynomial (Fin 3) k) (u w : Fin 5 → k)
    (nDeg : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g) (bDeg : ∀ i, (B i).IsHomogeneous h)
    (pg : 0 < g) (ph : 0 < h) (live : N ≠ 0) (proper : IsRelPrime N L)
    (sectionLive : (∑ i, u i • B i) ≠ 0) (sectionProper : IsRelPrime (∑ i, u i • B i) (∑ i, w i • B i)) :
    ∃ a b : k, ∃ base moving : Finset (Fin 2 → k),
      let chart := planeBezoutChart a b
      let pencil := fun x => (planeAffinePointLength x (chart N) (chart L)).toNat
      let net := fun x => (planeAffinePointLength x (chart (∑ i, u i • B i)) (chart (∑ i, w i • B i))).toNat
      (∀ v : Fin 3 → k, v ≠ 0 → ((eval v N = 0 ∧ eval v L = 0) ∨
        (eval v (∑ i, u i • B i) = 0 ∧ eval v (∑ i, w i • B i) = 0)) → v 0+a*v 1+b*v 2 ≠ 0) ∧
      (∀ x, x ∈ base ↔ (eval x (chart N) = 0 ∧ eval x (chart L) = 0) ∨ ∀ i, eval x (chart (B i)) = 0) ∧
      (∀ x, x ∈ moving ↔ x ∉ base ∧ eval x (chart (∑ i, u i • B i)) = 0 ∧
        eval x (chart (∑ i, w i • B i)) = 0) ∧
      (∑ x ∈ base, pencil x) = g^2 ∧
      (∑ x ∈ moving, net x) + (∑ x ∈ base, net x) = h^2 ∧
      ∀ l v : ℕ, g+2=l+3*min v 2 → h+5*min v 2=g+8 →
        (v=0 → (∑ x ∈ base, net x)=(∑ x ∈ base, pencil x)+10*g+40) →
        (v=1 → (∑ x ∈ base, net x)=(∑ x ∈ base, pencil x)+15) →
        (2≤v → (∑ x ∈ base, pencil x)+40=(∑ x ∈ base, net x)+10*g) →
        (∑ x ∈ moving, net x)+12*min v 2=6*l+12 := by
  classical
  let F := ![N,∑ i, u i • B i]
  let G := ![L,∑ i, w i • B i]
  let d := ![g,h]
  have degree (v : Fin 5 → k) : (∑ i, v i • B i).IsHomogeneous h :=
    (homogeneousSubmodule _ k h).sum_mem (fun i _ => (homogeneousSubmodule _ k h).smul_mem _ (bDeg i))
  obtain ⟨a,b,pts,inside,covers,totals⟩ := planeCommonBezoutPoints (F := F) (G := G) (d := d) (e := d)
    (fun i => by fin_cases i; exact nDeg; exact degree u) (fun i => by fin_cases i; exact lDeg; exact degree w)
    (fun i => by fin_cases i; exact pg; exact ph) (fun i => by fin_cases i; exact pg; exact ph)
    (fun i => by fin_cases i; exact live; exact sectionLive) (fun i => by fin_cases i; exact proper; exact sectionProper)
  let φ := planeBezoutChart a b
  let Z (x : Fin 2 → k) := eval x (φ N) = 0 ∧ eval x (φ L) = 0
  let W (x : Fin 2 → k) := eval x (φ (F 1)) = 0 ∧ eval x (φ (G 1)) = 0
  let base (x : Fin 2 → k) := Z x ∨ ∀ i, eval x (φ (B i)) = 0
  let p (x : Fin 2 → k) := (planeAffinePointLength x (φ N) (φ L)).toNat
  let q (x : Fin 2 → k) := (planeAffinePointLength x (φ (F 1)) (φ (G 1))).toNat
  have both (x) : x ∈ pts ↔ Z x ∨ W x := by
    rw [covers]
    constructor
    · rintro ⟨i,hi⟩; fin_cases i; exact Or.inl hi; exact Or.inr hi
    · rintro (hit|hit); exact ⟨0,hit⟩; exact ⟨1,hit⟩
  have baseIn (x) (hx : base x) : x ∈ pts := by
    apply (both x).mpr
    rcases hx with hz|all
    · exact Or.inl hz
    · right
      have zero (v : Fin 5 → k) : eval x (φ (∑ i, v i • B i)) = 0 := by
        simp only [map_sum,smul_eq_C_mul,map_mul,all,mul_zero,sum_const_zero]
      exact ⟨zero u,zero w⟩
  have hb (x) : x ∈ pts.filter base ↔ base x :=
    ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨baseIn x hx,hx⟩⟩
  have hm (x) : x ∈ pts.filter (fun t => ¬base t) ↔ x ∉ pts.filter base ∧ W x := by
    rw [hb,mem_filter,both]
    change (Z x ∨ W x) ∧ ¬(Z x ∨ _) ↔ ¬(Z x ∨ _) ∧ W x
    tauto
  have partition (weight : (Fin 2 → k) → ℕ) := sum_filter_add_sum_filter_not pts base weight
  have zero : (∑ x ∈ pts.filter (fun t => ¬base t), p x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have off : ¬Z x := fun z => (mem_filter.mp hx).2 (Or.inl z)
    simp [p,planeAffinePointLengthOff off]
  have pencil := (totals 0).2.2.2
  have net := (totals 1).2.2.2
  change g*g = ∑ x ∈ pts, p x at pencil
  change h*h = ∑ x ∈ pts, q x at net
  have first : (∑ x ∈ pts.filter base, p x) = g^2 := by
    have eqn := partition p
    rw [zero,add_zero,← pencil] at eqn
    simpa only [pow_two] using eqn
  have second : (∑ x ∈ pts.filter (fun t => ¬base t), q x) + (∑ x ∈ pts.filter base, q x) = h^2 := by
    rw [add_comm,partition,← net,pow_two]
  refine ⟨a,b,_,_,?_,hb,hm,first,second,fun l v deg mixed =>
    planeSelfIntersectionFromLengths l g v h _ _ _ deg mixed first second⟩
  intro v hv hit
  exact hit.elim (fun z => inside 0 v hv z.1 z.2) (fun z => inside 1 v hv z.1 z.2)

end
end SquareFreeQuintic
