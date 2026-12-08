/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Henselian.Decomposition
public import FundamentalInequality.Henselian.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Unique extension of valuations and henselian valued fields

In Kuhlmann's *Valuation Theory* (§7.8), a valued field `(K, v)` is called *henselian* if `v`
admits a unique extension to every algebraic field extension of `K`. This file defines that
condition as `ValuativeRel.HasUniqueExtensions K` and develops its characterizations:

* Reduction to `AlgebraicClosure K` and to finite Galois extensions, stability under algebraic
  extensions, and the separably closed case (Kuhlmann, Lemma 7.33).
* Characterization via valuation-preserving embeddings into an algebraically closed valued field
  (Kuhlmann, Lemma 7.34).

## Main definitions

* `ValuativeRel.HasUniqueExtensions` : every algebraic extension `L/K` (in the universe of `K`)
  admits at most one extension of the valuative relation on `K`.

## Main results

* `ValuationSubring.subsingleton_lyingOver_of_algHom`,
  `ValuationSubring.subsingleton_lyingOver_of_isAlgebraic`,
  `ValuationSubring.subsingleton_lyingOver_algebraicClosure_of_forall_finite_isGalois` :
  uniqueness of lying-over valuation subrings passes along `K`-algebra homomorphisms, down from
  `AlgebraicClosure K` to any algebraic extension, and up from finite Galois extensions to
  `AlgebraicClosure K`.
* `ValuativeRel.HasUniqueExtensions.subsingleton_extensions` : universe-polymorphic uniqueness of
  extensions to any algebraic extension `L/K`.
* `ValuativeRel.hasUniqueExtensions_iff_subsingleton_extensions_algebraicClosure`,
  `ValuativeRel.hasUniqueExtensions_iff_forall_finite_isGalois`,
  `ValuativeRel.HasUniqueExtensions.of_isSepClosed`,
  `ValuativeRel.HasUniqueExtensions.of_algebraic` :
  Kuhlmann, Lemma 7.33.
* `ValuativeRel.HasUniqueExtensions.comap_eq_of_ringHom`,
  `ValuativeRel.hasUniqueExtensions_iff_forall_comap_eq` :
  Kuhlmann, Lemma 7.34.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 4.11 (existence of extensions),
  Corollary 6.57 (purely inseparable uniqueness), §7.8, Lemmas 7.33 and 7.34.
-/

@[expose] public section

universe u v

namespace ValuationSubring

/-- If `A` has a unique valuation subring lying over it in `E`, then the same holds in any
`K`-extension `L` admitting a `K`-algebra homomorphism `φ : L →ₐ[K] E` (by surjectivity of
restriction, Kuhlmann, Corollary 4.11 and §7.8). -/
theorem subsingleton_lyingOver_of_algHom {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] {A : ValuationSubring K} (φ : L →ₐ[K] E)
    [Subsingleton (A.lyingOver E)] : Subsingleton (A.lyingOver L) := by
  refine ⟨fun B₁ B₂ ↦ Subtype.ext ?_⟩
  obtain ⟨C₁, hC₁⟩ := exists_comap_eq (φ : L →+* E) B₁.1
  obtain ⟨C₂, hC₂⟩ := exists_comap_eq (φ : L →+* E) B₂.1
  have hmem₁ : C₁ ∈ A.lyingOver E := by
    rw [mem_lyingOver, ← φ.comp_algebraMap, ← comap_comap, hC₁]
    exact B₁.2
  have hmem₂ : C₂ ∈ A.lyingOver E := by
    rw [mem_lyingOver, ← φ.comp_algebraMap, ← comap_comap, hC₂]
    exact B₂.2
  have hC : C₁ = C₂ := congrArg Subtype.val (Subsingleton.elim (⟨C₁, hmem₁⟩ : A.lyingOver E)
    ⟨C₂, hmem₂⟩)
  rw [← hC₁, ← hC₂, hC]

/-- Uniqueness of valuation subrings lying over `A` in `AlgebraicClosure K` passes down to every
algebraic extension `L/K` (in any universe)
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.33). -/
theorem subsingleton_lyingOver_of_isAlgebraic {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [Subsingleton (A.lyingOver (AlgebraicClosure K))] : Subsingleton (A.lyingOver L) :=
  subsingleton_lyingOver_of_algHom (IsAlgClosed.lift : L →ₐ[K] AlgebraicClosure K)

/-- If a valuation subring `A` of `K` has a unique valuation subring lying over it in every finite
Galois extension of `K`, then it has a unique valuation subring lying over it in
`AlgebraicClosure K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.33 and Corollary 6.57). -/
theorem subsingleton_lyingOver_algebraicClosure_of_forall_finite_isGalois {K : Type u} [Field K]
    (A : ValuationSubring K)
    (h : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      Subsingleton (A.lyingOver L)) :
    Subsingleton (A.lyingOver (AlgebraicClosure K)) := by
  let Kbar := AlgebraicClosure K
  let S := separableClosure K Kbar
  refine ⟨fun B₁ B₂ ↦ Subtype.ext ?_⟩
  suffices hS : B₁.1.comap (algebraMap S Kbar) = B₂.1.comap (algebraMap S Kbar) by
    have heq : (⟨B₁.1, rfl⟩ : (B₁.1.comap (algebraMap S Kbar)).lyingOver Kbar) =
        ⟨B₂.1, hS.symm⟩ := Subsingleton.elim _ _
    exact Subtype.mk.inj heq
  ext a
  let Ka : IntermediateField K S := IntermediateField.adjoin K ({a} : Set S)
  have hKa_fin : FiniteDimensional K Ka :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  let N : IntermediateField K S := IntermediateField.normalClosure K Ka S
  have hN_fin : FiniteDimensional K N := normalClosure.is_finiteDimensional K Ka S
  have hN_norm : Normal K N := normalClosure.normal K Ka S
  have hN_sep : Algebra.IsSeparable K N := Algebra.isSeparable_tower_bot_of_isSeparable K N S
  have hN_gal : IsGalois K N := ⟨⟩
  have : Subsingleton (A.lyingOver N) := h N
  let f : N →+* Kbar := (algebraMap S Kbar).comp (algebraMap N S)
  have hf_comp : f.comp (algebraMap K N) = algebraMap K Kbar := by
    ext x
    simp [f, ← IsScalarTower.algebraMap_apply K N S, ← IsScalarTower.algebraMap_apply K S Kbar]
  have hmem₁ : B₁.1.comap f ∈ A.lyingOver N := by
    rw [mem_lyingOver, comap_comap, hf_comp]
    exact B₁.2
  have hmem₂ : B₂.1.comap f ∈ A.lyingOver N := by
    rw [mem_lyingOver, comap_comap, hf_comp]
    exact B₂.2
  have hN_eq : B₁.1.comap f = B₂.1.comap f := by
    have heq : (⟨B₁.1.comap f, hmem₁⟩ : A.lyingOver N) = ⟨B₂.1.comap f, hmem₂⟩ :=
      Subsingleton.elim _ _
    exact Subtype.mk.inj heq
  have haN : a ∈ N :=
    IntermediateField.le_normalClosure Ka (IntermediateField.mem_adjoin_simple_self K a)
  simpa [f] using SetLike.ext_iff.mp hN_eq ⟨a, haN⟩

end ValuationSubring

namespace ValuativeRel

/-- A valued field `K` has unique extensions if its valuative relation admits at most one (hence a
unique, by `instNonemptyExtensions`) extension to every algebraic field extension `L/K` in the
same universe.

This is Kuhlmann's definition of a henselian valued field
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8). -/
def HasUniqueExtensions (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L], Subsingleton (extensions K L)

/-- Universe-polymorphic consequence of `HasUniqueExtensions`: the valuative relation on `K`
extends uniquely to any algebraic extension `L/K`, in any universe
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.33). -/
theorem HasUniqueExtensions.subsingleton_extensions {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [ValuativeRel K]
    (h : HasUniqueExtensions K) : Subsingleton (extensions K L) := by
  have : Subsingleton (extensions K (AlgebraicClosure K)) := h (AlgebraicClosure K)
  have : Subsingleton ((valuation K).valuationSubring.lyingOver (AlgebraicClosure K)) :=
    (extensionsEquivLyingOver K (AlgebraicClosure K)).subsingleton_congr.mp inferInstance
  have : Subsingleton ((valuation K).valuationSubring.lyingOver L) :=
    ValuationSubring.subsingleton_lyingOver_of_isAlgebraic
  exact (extensionsEquivLyingOver K L).subsingleton_congr.mpr inferInstance

/-- Universe-polymorphic valuation-subring form of `HasUniqueExtensions`. -/
theorem HasUniqueExtensions.subsingleton_lyingOver {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [ValuativeRel K]
    (h : HasUniqueExtensions K) :
    Subsingleton ((valuation K).valuationSubring.lyingOver L) :=
  (extensionsEquivLyingOver K L).subsingleton_congr.mp h.subsingleton_extensions

/-- A valued field has unique extensions to all algebraic extensions if and only if it has a
unique extension to `AlgebraicClosure K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.33). -/
theorem hasUniqueExtensions_iff_subsingleton_extensions_algebraicClosure (K : Type u)
    [Field K] [ValuativeRel K] :
    HasUniqueExtensions K ↔ Subsingleton (extensions K (AlgebraicClosure K)) := by
  constructor
  · intro h
    exact h (AlgebraicClosure K)
  · intro h L _ _ _
    have : Subsingleton ((valuation K).valuationSubring.lyingOver (AlgebraicClosure K)) :=
      (extensionsEquivLyingOver K (AlgebraicClosure K)).subsingleton_congr.mp h
    have : Subsingleton ((valuation K).valuationSubring.lyingOver L) :=
      ValuationSubring.subsingleton_lyingOver_of_isAlgebraic
    exact (extensionsEquivLyingOver K L).subsingleton_congr.mpr inferInstance

/-- A valued field has unique extensions to all algebraic extensions if and only if it has a
unique extension to every finite Galois extension
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.33). -/
theorem hasUniqueExtensions_iff_forall_finite_isGalois (K : Type u)
    [Field K] [ValuativeRel K] :
    HasUniqueExtensions K ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
        Subsingleton (extensions K L) := by
  rw [hasUniqueExtensions_iff_subsingleton_extensions_algebraicClosure,
    (extensionsEquivLyingOver K (AlgebraicClosure K)).subsingleton_congr]
  constructor
  · intro h L _ _ _ _
    have : Subsingleton ((valuation K).valuationSubring.lyingOver (AlgebraicClosure K)) := h
    have : Subsingleton ((valuation K).valuationSubring.lyingOver L) :=
      ValuationSubring.subsingleton_lyingOver_of_isAlgebraic
    exact (extensionsEquivLyingOver K L).subsingleton_congr.mpr inferInstance
  · intro h
    refine ValuationSubring.subsingleton_lyingOver_algebraicClosure_of_forall_finite_isGalois _
      fun L _ _ _ _ ↦ ?_
    exact (extensionsEquivLyingOver K L).subsingleton_congr.mp (h L)

/-- Every separably closed valued field has unique extensions
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.33). -/
theorem HasUniqueExtensions.of_isSepClosed (K : Type u) [Field K] [ValuativeRel K]
    [IsSepClosed K] : HasUniqueExtensions K :=
  fun _ _ _ _ ↦ inferInstance

/-- Every algebraic extension of a valued field with unique extensions again has unique extensions
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.33). -/
theorem HasUniqueExtensions.of_algebraic {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (h : HasUniqueExtensions K) : HasUniqueExtensions L := by
  intro E _ _ _
  let : Algebra K E := Algebra.compHom E (algebraMap K L)
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.trans K L E
  have : Subsingleton (extensions K E) := h.subsingleton_extensions
  refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
  have hw₁ : w₁.1 ∈ extensions K E := by
    let := w₁.1
    have : ValuativeExtension L E := w₁.2
    exact ⟨fun a b ↦ by
      rw [IsScalarTower.algebraMap_apply K L E, IsScalarTower.algebraMap_apply K L E,
        ValuativeExtension.vle_iff_vle (A := L), ValuativeExtension.vle_iff_vle (A := K)]⟩
  have hw₂ : w₂.1 ∈ extensions K E := by
    let := w₂.1
    have : ValuativeExtension L E := w₂.2
    exact ⟨fun a b ↦ by
      rw [IsScalarTower.algebraMap_apply K L E, IsScalarTower.algebraMap_apply K L E,
        ValuativeExtension.vle_iff_vle (A := L), ValuativeExtension.vle_iff_vle (A := K)]⟩
  have heq : (⟨w₁.1, hw₁⟩ : extensions K E) = ⟨w₂.1, hw₂⟩ := Subsingleton.elim _ _
  exact Subtype.mk.inj heq

/-- If `K` has unique extensions and `L/K` is an algebraic valuative extension, then any ring
homomorphism `ψ : L →+* F` into a valued field `F` whose restriction to `K` preserves the
valuative relation automatically preserves the valuative relation on `L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.34). -/
theorem HasUniqueExtensions.comap_eq_of_ringHom {K : Type u} {L : Type v} {F : Type*}
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra.IsAlgebraic K L]
    [wK : ValuativeRel K] [wL : ValuativeRel L] [ValuativeExtension K L] [ValuativeRel F]
    (h : HasUniqueExtensions K) (ψ : L →+* F)
    (hφ : ValuativeRel.comap (ψ.comp (algebraMap K L)) = wK) :
    ValuativeRel.comap ψ = wL := by
  have : Subsingleton (extensions K L) := h.subsingleton_extensions
  have hmem : ValuativeRel.comap ψ ∈ extensions K L := by
    rw [mem_extensions]
    let := ValuativeRel.comap ψ
    refine ⟨fun x y ↦ ?_⟩
    rw [comap_vle_iff, ← RingHom.comp_apply, ← RingHom.comp_apply,
      ← comap_vle_iff (ψ.comp (algebraMap K L)), hφ]
  have hmemL : wL ∈ extensions K L := mem_extensions.mpr inferInstance
  have heq : (⟨ValuativeRel.comap ψ, hmem⟩ : extensions K L) = ⟨wL, hmemL⟩ :=
    Subsingleton.elim _ _
  exact congrArg Subtype.val heq

/-- Characterization of `HasUniqueExtensions` via valuation-preserving embeddings into an
algebraically closed valued field
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.34). -/
theorem hasUniqueExtensions_iff_forall_comap_eq (K : Type u) [Field K] [wK : ValuativeRel K] :
    HasUniqueExtensions K ↔
      ∀ (F : Type u) [Field F] [IsAlgClosed F] [ValuativeRel F]
        (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
        [wL : ValuativeRel L] [ValuativeExtension K L]
        (ψ : L →+* F),
        ValuativeRel.comap (ψ.comp (algebraMap K L)) = wK →
        ValuativeRel.comap ψ = wL := by
  constructor
  · intro h F _ _ _ L _ _ _ wL _ ψ hφ
    exact h.comap_eq_of_ringHom ψ hφ
  · intro h
    rw [hasUniqueExtensions_iff_subsingleton_extensions_algebraicClosure]
    refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
    let : ValuativeRel (AlgebraicClosure K) := w₁.1
    have : ValuativeExtension K (AlgebraicClosure K) := w₁.2
    have hφ : @ValuativeRel.comap K (AlgebraicClosure K) _ _ w₂.1
        ((RingHom.id (AlgebraicClosure K)).comp (algebraMap K (AlgebraicClosure K))) = wK := by
      let := w₂.1
      have : ValuativeExtension K (AlgebraicClosure K) := w₂.2
      ext x y
      rw [RingHom.id_comp, comap_vle_iff, ValuativeExtension.vle_iff_vle]
    have heq := @h (AlgebraicClosure K) _ _ w₂.1 (AlgebraicClosure K) _ _ _ w₁.1 w₁.2
      (RingHom.id (AlgebraicClosure K)) hφ
    simpa [comap_id] using heq.symm

end ValuativeRel
