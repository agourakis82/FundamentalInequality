/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.FrobeniusDefectless

/-!
# Ramification index under Frobenius

Frobenius identifies the value-group quotient of a finite subextension of
`K^{1/p} / K` with the value-group quotient of its image over `K^p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A nonzero lift of a value-group class. -/
noncomputable def valueGroupLift
    {L : Type*} [Field L] [ValuativeRel L]
    (q : (ValueGroupWithZero L)ˣ) : L :=
  (valuation_surjective (K := L) (q : ValueGroupWithZero L)).choose

theorem valueGroupLift_ne_zero
    {L : Type*} [Field L] [ValuativeRel L]
    (q : (ValueGroupWithZero L)ˣ) :
    valueGroupLift q ≠ 0 := by
  intro h0
  have hspec :=
    (valuation_surjective (K := L) (q : ValueGroupWithZero L)).choose_spec
  change valuation L (valueGroupLift q) = (q : ValueGroupWithZero L) at hspec
  rw [h0, map_zero] at hspec
  exact q.ne_zero hspec.symm

theorem valuation_valueGroupLift
    {L : Type*} [Field L] [ValuativeRel L]
    (q : (ValueGroupWithZero L)ˣ) :
    valuation L (valueGroupLift q) = (q : ValueGroupWithZero L) :=
  (valuation_surjective (K := L) (q : ValueGroupWithZero L)).choose_spec

/-- Send a value-group class of `L / K` to the corresponding class of the
Frobenius image over `K^p`. -/
noncomputable def frobeniusQuotientMap
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    valueGroupQuotient K L →
      valueGroupQuotient (pthPowers K p) (frobeniusImage L hL) :=
  letI := algebraicClosureValuativeRel K
  letI := intermediateValuativeRel L
  haveI := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  letI := pthPowersValuativeRel K p
  letI := pthPowersIntermediateValuativeRel M
  haveI := valuativeExtension_pthPowersIntermediate M
  fun q ↦
    let x : L := valueGroupLift (L := L) q.out
    have hx : x ≠ 0 := valueGroupLift_ne_zero q.out
    have hφ : frobeniusImageEquiv L hL x ≠ 0 := by
      intro h0
      have : frobeniusImageElt L hL x = 0 := congrArg Subtype.val h0
      have : pthRootFieldEquiv ⟨x.1, hL x.2⟩ = 0 := this
      have hx0 : (⟨x.1, hL x.2⟩ : pthRootField K) = 0 :=
        (pthRootFieldEquiv (K := K) (p := p)).injective (by simp [this])
      exact hx (Subtype.ext
        (congrArg (fun z : pthRootField K ↦ (z : AlgebraicClosure K)) hx0))
    QuotientGroup.mk
      (Units.mk0 (valuation M (frobeniusImageEquiv L hL x))
        ((valuation M).ne_zero_iff.mpr hφ))

end ValuativeRel
