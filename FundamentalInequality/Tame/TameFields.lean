/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.Maximal

/-!
# Tame fields (Kuhlmann, §13.9)

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

variable (K) in
/-- A henselian valued field `(K, v)` is a **tame field** if `K̃ / K` is a tame extension
(Kuhlmann, §13.9). -/
def IsTameField : Prop :=
  IsTame K (⊤ : IntermediateField K K̃)

variable (K) in
/-- A henselian valued field `(K, v)` is **separably tame** if `K^sep / K` is a tame extension
(Kuhlmann, §13.9). -/
def IsSeparablyTameField : Prop :=
  IsTame K (separableClosure K K̃)

variable (K) in
/-- A henselian valued field `(K, v)` is **purely wild** if `K̃ / K` is a purely wild extension
(Kuhlmann, §13.9). -/
def IsPurelyWildField : Prop :=
  IsPurelyWild K (⊤ : IntermediateField K K̃)

/-- **Kuhlmann, Lemma 13.33**: a henselian valued field `K` is a tame field if and only if
`K^r = K̃`. -/
theorem isTameField_iff_absoluteRamificationField_eq_top :
    IsTameField K ↔ absoluteRamificationField K = ⊤ := by
  rw [IsTameField, isTame_iff_le_absoluteRamificationField, top_le_iff]

/-- Every algebraic extension `L / K` of a tame field `K` is a tame extension
(Kuhlmann, Lemma 13.33). -/
theorem IsTameField.isTame (hK : IsTameField K) (L : IntermediateField K K̃) :
    IsTame K L :=
  hK.of_le le_top

/-- **Kuhlmann, Lemma 13.33**: every algebraic extension `L` of a tame field `K` (equipped with
the unique extension of the valuation) is a tame field. -/
theorem IsTameField.intermediateField (hK : IsTameField K) (L : IntermediateField K K̃) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    haveI : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
    IsTameField L := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have : ValuativeExtension K L := ValuativeExtension.valuativeExtension_of_intermediateField L
  have : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  rw [isTameField_iff_absoluteRamificationField_eq_top]
  have hKr : absoluteRamificationField K = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp hK
  have hram_top : ∀ y : K̃, y ∈ ramificationField L (L := K̃) := by
    have hram := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L
    rw [hKr, sup_top_eq] at hram
    intro y
    change y ∈ (ramificationField L (L := K̃)).restrictScalars K
    rw [hram]
    trivial
  have : Algebra.IsAlgebraic L K̃ := Algebra.IsAlgebraic.tower_top (K := K) L
  have : IsAlgClosure L K̃ := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure L ≃ₐ[L] K̃ := IsAlgClosure.equiv L (AlgebraicClosure L) K̃
  have hcomap : ValuativeRel.comap e.toRingHom = absoluteValuativeRel L := by
    let w : extensions L (AlgebraicClosure L) :=
      ⟨ValuativeRel.comap e.toRingHom, by
        let := ValuativeRel.comap e.toRingHom
        exact ⟨fun a b ↦ by
          rw [ValuativeRel.comap_vle_iff]
          change e (algebraMap L (AlgebraicClosure L) a) ≤ᵥ
              e (algebraMap L (AlgebraicClosure L) b) ↔ _
          rw [e.commutes a, e.commutes b, ValuativeRel.comap_vle_iff]⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian L w).symm
  rw [eq_top_iff]
  intro x _
  let := absoluteValuativeRel L
  change x ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationField L
  rw [ValuationSubring.mem_ramificationField_iff]
  have hy : e x ∈ (valuation K̃).valuationSubring.ramificationField L := hram_top (e x)
  rw [ValuationSubring.mem_ramificationField_iff] at hy
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · let τ : K̃ ≃ₐ[L] K̃ := (e.symm.trans σ).trans e
    have hτ : τ ∈ (valuation K̃).valuationSubring.ramificationGroup L := by
      rw [ValuationSubring.mem_ramificationGroup_iff]
      intro z hz
      set a : AlgebraicClosure L := e.symm z
      have ha : a ≠ 0 := by
        intro h0
        exact hz (by simpa [a] using congrArg e h0)
      have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hσ) a ha
      have hlt : valuation (AlgebraicClosure L) (σ a / a - 1) < 1 :=
        mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hnu
      rw [mem_nonunits_valuationSubring_iff_valuation_lt_one,
        ← map_one (valuation K̃), ← not_le, ← (valuation K̃).vle_iff_le]
      have hdiv : τ z / z - 1 = e (σ a / a - 1) := by
        simp [τ, a, map_sub, map_div₀, map_one]
      rw [hdiv]
      rw [← map_one (valuation (AlgebraicClosure L)), ← not_le,
        ← (valuation (AlgebraicClosure L)).vle_iff_le] at hlt
      change ¬ (absoluteValuativeRel L).vle 1 (σ a / a - 1) at hlt
      rw [← hcomap, ValuativeRel.comap_vle_iff, map_one] at hlt
      exact hlt
    have hfix : τ (e x) = e x := hy.1 τ hτ
    exact e.injective (by simpa [τ] using hfix)
  · rw [IsSeparable, ← minpoly.algEquiv_eq e x]
    exact hy.2

/-- **Kuhlmann, Lemma 13.35** (defectless part): every tame field is defectless.
(Henselianity is the standing `[IsHenselian K]` hypothesis on `IsTameField`.) -/
theorem IsTameField.isDefectless (hK : IsTameField K) : IsDefectless K :=
  ⟨fun L _ ↦ (hK L le_top inferInstance).2.2⟩

/-- **Kuhlmann, Lemma 13.35** (perfect part): every tame field is perfect.
(Henselianity is the standing `[IsHenselian K]` hypothesis on `IsTameField`.) -/
theorem IsTameField.perfectField (hK : IsTameField K) : PerfectField K := by
  have hKr : absoluteRamificationField K = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp hK
  refine ⟨fun {f} hf ↦ ?_⟩
  have hdeg : (f.map (algebraMap K K̃)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K K̃).injective]
    exact fun h0 ↦ hf.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap K K̃)) hdeg
  have hsep : IsSeparable K α := by
    let := absoluteValuativeRel K
    have hmem : α ∈ (valuation K̃).valuationSubring.ramificationField K := by
      change α ∈ absoluteRamificationField K
      rw [hKr]
      trivial
    exact (ValuationSubring.mem_ramificationField_iff.mp hmem).2
  have hα' : Polynomial.aeval α f = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hα
  have hdvd : minpoly K α ∣ f := minpoly.dvd K α hα'
  have hmin_irred : Irreducible (minpoly K α) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  rcases hdvd with ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with hu | ⟨u, rfl⟩
  · exact (hmin_irred.not_isUnit hu).elim
  · exact hsep.of_dvd ⟨↑u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩

end ValuativeRel
