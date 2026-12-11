/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelPoints
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelPoints
import Mathlib.Tactic

/-! The standard cubic charts over a ring, with their three free coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The three free coordinates of the standard chart. The first must be a
unit. The chart with `second = true` is available on the scroll. -/
def cubicModelChartIndices (cone flip second : Bool) : Fin 3 → Fin 5 :=
  let I : Fin 3 → Fin 5 := if second then ![2,3,0] else if cone then ![0,1,4] else ![0,1,2]
  if flip then cubicModelReverse cone ∘ I else I

private abbrev unreflectedChartIndices (cone second : Bool) := cubicModelChartIndices cone false second

/-- The base parameter is the second chart coordinate divided by the first. -/
def cubicModelChartBase {R : Type*} [CommRing R] (w : Fin 3 → R) (live : IsUnit (w 0)) : R :=
  ↑(live.unit⁻¹)*w 1

/-- Reconstruction of the standard cubic point from three chart coordinates. -/
def cubicModelChartPoint {R : Type*} [CommRing R] (cone flip second : Bool)
    (w : Fin 3 → R) (live : IsUnit (w 0)) : Fin 5 → R :=
  cubicModelPoint cone (if flip then cubicModelChartBase w live else 1) (if flip then 1 else cubicModelChartBase w live)
    (if second then w 2 else w 0) (if second then w 0 else w 2)

theorem cubicModelChartPoint_restrict {R : Type*} [CommRing R] (cone flip second : Bool)
    (valid : second=true → cone=false) (w : Fin 3 → R) (live : IsUnit (w 0)) :
    cubicModelChartPoint cone flip second w live ∘ cubicModelChartIndices cone flip second=w := by
  have ratio : w 0*cubicModelChartBase w live=w 1 := leftRatio _ _ live
  have forward : cubicModelChartPoint cone false second w live ∘ unreflectedChartIndices cone second=w := by
    cases cone <;> cases second
    · funext j; fin_cases j <;> simp [cubicModelChartPoint,cubicModelPoint,cubicModelChartIndices,ratio]
    · funext j; fin_cases j <;> simp [cubicModelChartPoint,cubicModelPoint,cubicModelChartIndices,ratio]
    · funext j; fin_cases j <;> simp [cubicModelChartPoint,cubicModelPoint,cubicModelChartIndices,ratio]
    · cases valid rfl
  cases flip
  · exact forward
  · change (cubicModelPoint cone (cubicModelChartBase w live) 1 _ _ ∘ cubicModelReverse cone) ∘ _=w
    rw [cubicModelReverse_point]
    exact forward

theorem cubicModelChartPoint_restore {R : Type*} [CommRing R] (cone flip second : Bool)
    (valid : second=true → cone=false) (z : Fin 5 → R) (eqn : cubicModelEquations cone z)
    (live : IsUnit (z (cubicModelChartIndices cone flip second 0))) :
    cubicModelChartPoint cone flip second (z ∘ cubicModelChartIndices cone flip second) live=z := by
  have forward (y : Fin 5 → R) (h : cubicModelEquations cone y)
      (u : IsUnit (y (unreflectedChartIndices cone second 0))) :
      cubicModelChartPoint cone false second (y ∘ unreflectedChartIndices cone second) u=y := by
    cases cone <;> cases second
    · exact cubicModelChartFirst false y h u
    · exact cubicModelScrollChart y h u
    · exact cubicModelChartFirst true y h u
    · cases valid rfl
  cases flip
  · exact forward z eqn live
  · let y := z ∘ cubicModelReverse cone
    have e := forward y (cubicModelReverse_equations cone z eqn) live
    have restore : y ∘ cubicModelReverse cone=z :=
      funext fun j => congrArg z (cubicModelReverse_involutive cone j)
    have eq := congrArg (fun a : Fin 5 → R => a ∘ cubicModelReverse cone) e
    change cubicModelPoint cone 1 (cubicModelChartBase (y ∘ unreflectedChartIndices cone second) live) _ _ ∘
      cubicModelReverse cone=y ∘ cubicModelReverse cone at eq
    rw [restore,cubicModelReverse_point] at eq
    exact eq

/-- A standard cubic chart with a unit pivot is an open part of affine
three-space, with the stated three coordinates. The equivalence works over
every coefficient ring and its inverse is the polynomial ruling formula
using the inverse of the pivot. -/
def cubicModelChartEquiv {R : Type*} [CommRing R] (cone flip second : Bool)
    (valid : second=true → cone=false) :
    {z : Fin 5 → R // cubicModelEquations cone z ∧ IsUnit (z (cubicModelChartIndices cone flip second 0))} ≃
      {w : Fin 3 → R // IsUnit (w 0)} where
  toFun z := ⟨z.val ∘ cubicModelChartIndices cone flip second,z.property.2⟩
  invFun w :=
    ⟨cubicModelChartPoint cone flip second w.val w.property,cubicModelPoint_equations ..,
      by
        change IsUnit ((cubicModelChartPoint cone flip second w.val w.property ∘ cubicModelChartIndices cone flip second) 0)
        rw [cubicModelChartPoint_restrict cone flip second valid w.val w.property]
        exact w.property⟩
  left_inv z := Subtype.ext (cubicModelChartPoint_restore cone flip second valid z.val z.property.1 z.property.2)
  right_inv w := Subtype.ext (cubicModelChartPoint_restrict cone flip second valid w.val w.property)

end
end SquareFreeQuintic
