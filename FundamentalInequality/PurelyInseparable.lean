/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Unique extension of valuations across purely inseparable field extensions

Write `q` for the exponential characteristic of `K`. For each `x : L`, some power
`x ^ q ^ n` lies in the image of `K`. Its value in the base field determines whether
`x` belongs to the valuation ring of any extension. The relative perfect closure of
the base valuation ring in `L` realizes this membership condition.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 6, Corollary 6.57
  (uniqueness of the extension of a valuation to a purely inseparable extension).
-/

public section

open ValuativeRel

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K]
  [IsPurelyInseparable K L]

/-- Two extensions of the same base relation agree on a purely inseparable field extension. -/
theorem ValuativeExtension.eq_of_isPurelyInseparable
    (w₁ w₂ : ValuativeRel L)
    (h₁ : letI := w₁; ValuativeExtension K L) (h₂ : letI := w₂; ValuativeExtension K L) :
    w₁ = w₂ := by
  let v (w : ValuativeRel L) := @valuation L _ w
  have heq : (v w₁).IsEquiv (v w₂) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    let q := ringExpChar K
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K q x
    have le_one_iff (w : ValuativeRel L) (hw : letI := w; ValuativeExtension K L) :
        v w x ≤ 1 ↔ a ≤ᵥ 1 := by
      let := w
      rw [← pow_le_one_iff_of_nonneg (zero_le : 0 ≤ v w x) (expChar_pow_pos K q n).ne',
        ← map_pow, ← ha, ← (v w).map_one, ← map_one (algebraMap K L)]
      exact ((v w).vle_iff_le).symm.trans (hw.vle_iff_vle a 1)
    exact (le_one_iff w₁ h₁).trans (le_one_iff w₂ h₂).symm
  ext x y
  have vle (w : ValuativeRel L) : w.vle x y ↔ v w x ≤ v w y := by
    let := w
    exact (v w).vle_iff_le
  exact (vle w₁).trans ((heq x y).trans (vle w₂).symm)

/-- A base relation extends uniquely across a purely inseparable field extension. -/
theorem ValuativeExtension.existsUnique_of_isPurelyInseparable (K L : Type*)
    [Field K] [Field L] [Algebra K L] [ValuativeRel K] [IsPurelyInseparable K L] :
    ∃! w : ValuativeRel L, letI := w; ValuativeExtension K L := by
  let q := ringExpChar K
  let A := (valuation K).valuationSubring
  let f := algebraMap K L
  let := (f.comp A.toSubring.subtype).toAlgebra
  let := expChar_of_injective_algebraMap f.injective q
  let S := Subalgebra.perfectClosure A L q
  let B : ValuationSubring L := .ofSubring S.toSubring fun x ↦ by
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K q x
    rcases A.mem_or_inv_mem a with h | h
    · exact Or.inl ⟨n, ⟨a, h⟩, ha⟩
    · exact Or.inr ⟨n, ⟨a⁻¹, h⟩, by
        change f a⁻¹ = x⁻¹ ^ q ^ n
        rw [map_inv₀, inv_pow, ← ha]⟩
  have hrest : (B.valuation.comap f).IsEquiv (valuation K) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro a
    rw [Valuation.comap_apply, B.valuation_le_one_iff]
    change f a ∈ S ↔ a ∈ A
    refine ⟨?_, fun ha ↦ S.algebraMap_mem ⟨a, ha⟩⟩
    rintro ⟨n, b, hb⟩
    change f (b : K) = (f a) ^ q ^ n at hb
    have hb_eq : (b : K) = a ^ q ^ n := f.injective (hb.trans (map_pow f a _).symm)
    apply (pow_le_one_iff_of_nonneg (zero_le : 0 ≤ valuation K a) (expChar_pow_pos K q n).ne').mp
    rw [← map_pow, ← hb_eq]
    exact b.property
  let w := ValuativeRel.ofValuation B.valuation
  have hw : letI := w; ValuativeExtension K L :=
    ⟨fun a b ↦ (hrest a b).trans (valuation K).vle_iff_le.symm⟩
  exact ⟨w, hw, fun w' hw' ↦ ValuativeExtension.eq_of_isPurelyInseparable w' w hw' hw⟩
