/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

import FundamentalInequality.PurelyInseparable
import Examples.Bridge.Completeness
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Examples of uniqueness for purely inseparable extensions -/

example (K E : Type*) [Field K] [Field E] [Algebra K E] [ValuativeRel K] :
    ∃! w : ValuativeRel (perfectClosure K E),
      letI := w; ValuativeExtension K (perfectClosure K E) :=
  ValuativeExtension.existsUnique_of_isPurelyInseparable K _

example (K L : Type*) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    [ValuativeRel K] : Subsingleton (ArtinSchreierBridge.Extensions K L) :=
  ⟨fun u v ↦ Subtype.ext (ValuativeExtension.eq_of_isPurelyInseparable u.val v.val u.property
    v.property)⟩

example (K : Type*) [Field K] [v : ValuativeRel K] :
    ∃! w : ValuativeRel K, @ValuativeExtension K K _ _ v w _ :=
  ValuativeExtension.existsUnique_of_isPurelyInseparable K K
