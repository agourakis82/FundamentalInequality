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

/-!
### Unique extension implies Hensel's Lemma (Kuhlmann, Theorem 9.1(3)/(4))
-/

section UniqueToHenselian

open Polynomial
open scoped Pointwise ValuativeRel

private theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [HenselianLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    HenselianLocalRing S where
  is_henselian f hf a₀ ha₀ hderiv := by
    let g : R[X] := f.map e.symm.toRingHom
    have hg : g.Monic := hf.map _
    have hga₀ : g.eval (e.symm a₀) ∈ IsLocalRing.maximalIdeal R := by
      have h1 : g.eval (e.symm a₀) = e.symm (f.eval a₀) :=
        eval_map_apply (f := e.symm.toRingHom) (p := f) (x := a₀)
      rw [h1, IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
      rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff] at ha₀
      intro hu
      exact ha₀ (e.apply_symm_apply (f.eval a₀) ▸ hu.map e.toRingHom)
    have hgderiv : IsUnit (g.derivative.eval (e.symm a₀)) := by
      have h1 : g.derivative.eval (e.symm a₀) = e.symm (f.derivative.eval a₀) := by
        rw [show g.derivative = f.derivative.map e.symm.toRingHom from derivative_map f _]
        exact eval_map_apply (f := e.symm.toRingHom) (p := f.derivative) (x := a₀)
      rw [h1]
      exact hderiv.map e.symm.toRingHom
    obtain ⟨b, hb_root, hb_sub⟩ := HenselianLocalRing.is_henselian g hg (e.symm a₀) hga₀ hgderiv
    refine ⟨e b, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def] at hb_root ⊢
      have h1 : e.symm (f.eval (e b)) = 0 := by
        have h2 : eval (e.symm (e b)) g = e.symm (eval (e b) f) :=
          eval_map_apply (f := e.symm.toRingHom) (p := f) (x := e b)
        rw [e.symm_apply_apply] at h2
        exact h2.symm.trans hb_root
      exact e.symm.injective (h1.trans (map_zero e.symm).symm)
    · rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff] at hb_sub ⊢
      intro hu
      have h1 : e.symm (e b - a₀) = b - e.symm a₀ := by
        rw [map_sub, e.symm_apply_apply]
      exact hb_sub (h1 ▸ hu.map e.symm.toRingHom)

private theorem isSeparable_of_aeval_derivative_ne_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : K[X]} {x : L} (hf : f ≠ 0) (hx : aeval x f = 0)
    (hderiv : aeval x f.derivative ≠ 0) : IsSeparable K x := by
  have hint : IsIntegral K x := isAlgebraic_iff_isIntegral.mp ⟨f, hf, hx⟩
  obtain ⟨q, hq⟩ := minpoly.dvd K x hx
  have hd : (minpoly K x).derivative ≠ 0 := by
    intro h0
    have := congrArg (aeval x ∘ derivative) hq
    simp only [Function.comp_apply, derivative_mul, h0, zero_mul, zero_add, map_mul,
      minpoly.aeval, zero_mul] at this
    exact hderiv this
  have hndvd : ¬ (minpoly K x) ∣ (minpoly K x).derivative := fun hdvd ↦
    not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hd)
      (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hint).ne')
  exact (minpoly.irreducible hint).coprime_iff_not_dvd.mpr hndvd

private theorem exists_mem_maximalIdeal_of_multiset_prod_mem {R : Type*} [CommRing R]
    [IsLocalRing R] {s : Multiset R} (hs : s.prod ∈ IsLocalRing.maximalIdeal R) :
    ∃ x ∈ s, x ∈ IsLocalRing.maximalIdeal R := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simp at hs))
  | cons a t ih =>
    rw [Multiset.prod_cons] at hs
    rcases (IsLocalRing.maximalIdeal.isMaximal R).isPrime.mem_or_mem hs with ha | ht
    · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
    · obtain ⟨x, hx, hxm⟩ := ih ht
      exact ⟨x, Multiset.mem_cons_of_mem hx, hxm⟩

/-- If a valuation subring `A` of `K` has a unique valuation subring lying over it in
`AlgebraicClosure K`, then `A` is a henselian local ring (the "henselian ⇒ Hensel's Lemma"
direction of [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 9.1(3)/(4)). -/
theorem ValuationSubring.henselianLocalRing_of_subsingleton_lyingOver_algebraicClosure
    {K : Type u} [Field K] (A : ValuationSubring K)
    [Subsingleton (A.lyingOver (AlgebraicClosure K))] :
    HenselianLocalRing A where
  is_henselian f hf a₀ ha₀ hderiv := by
    let Kbar := AlgebraicClosure K
    obtain ⟨⟨B, hB⟩⟩ := (inferInstance : Nonempty (A.lyingOver Kbar))
    have hdecomp : B.decompositionSubgroup K = ⊤ :=
      (ValuationSubring.subsingleton_lyingOver_iff_decompositionSubgroup_eq_top hB).mp inferInstance
    let iAB : A →+* B :=
      ((algebraMap K Kbar).comp A.subtype).codRestrict B.toSubring fun x ↦ by
        have hx : x.1 ∈ B.comap (algebraMap K Kbar) := by
          rw [ValuationSubring.mem_lyingOver.mp hB]
          exact x.2
        exact hx
    have hiAB_coe (x : A) : ((iAB x : B) : Kbar) = algebraMap K Kbar x.1 := rfl
    have hiAB_max (x : A) :
        iAB x ∈ IsLocalRing.maximalIdeal B ↔ x ∈ IsLocalRing.maximalIdeal A := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, ← ValuationSubring.coe_mem_nonunits_iff]
      exact ValuationSubring.algebraMap_mem_nonunits_iff hB
    let fK : K[X] := f.map A.subtype
    let fB : B[X] := f.map iAB
    let fKbar : Kbar[X] := fK.map (algebraMap K Kbar)
    have hfB_map : fB.map B.subtype = fKbar := by
      simp only [fB, fKbar, fK, map_map]
      rfl
    have hfA_map : f.map (algebraMap A Kbar) = fKbar := by
      simp only [fKbar, fK, map_map]
      congr 1
    have hfKbar_monic : fKbar.Monic := (hf.map _).map _
    have hfKbar_splits : fKbar.Splits := IsAlgClosed.splits fKbar
    have hroot_mem (r : Kbar) (hr : r ∈ fKbar.roots) : r ∈ B := by
      have hreval : fKbar.eval r = 0 := (mem_roots hfKbar_monic.ne_zero).mp hr
      have hint : IsIntegral A r := by
        refine ⟨f, hf, ?_⟩
        rw [Polynomial.eval₂_eq_eval_map, hfA_map]
        exact hreval
      exact ValuationSubring.mem_of_isIntegral (ValuationSubring.mem_lyingOver.mp hB).ge hint
    have heval_B (x : B) : ((fB.eval x : B) : Kbar) = fKbar.eval (x : Kbar) := by
      rw [← hfB_map]
      exact (eval_map_apply (f := B.subtype) (p := fB) (x := x)).symm
    have heval_prod :
        fB.eval (iAB a₀) =
          (fKbar.roots.attach.map fun r ↦ iAB a₀ - ⟨r.1, hroot_mem r.1 r.2⟩).prod := by
      apply Subtype.ext
      rw [heval_B (iAB a₀), hiAB_coe, hfKbar_splits.eval_eq_prod_roots_of_monic hfKbar_monic]
      change _ = B.subtype _
      rw [map_multiset_prod, Multiset.map_map]
      symm
      change (fKbar.roots.attach.map
        ((fun r ↦ algebraMap K Kbar a₀.1 - r) ∘ Subtype.val)).prod = _
      rw [← Multiset.map_map, Multiset.attach_map_val]
    have hfa₀B : fB.eval (iAB a₀) ∈ IsLocalRing.maximalIdeal B := by
      have : fB.eval (iAB a₀) = iAB (f.eval a₀) := eval_map_apply (f := iAB) (p := f) (x := a₀)
      rw [this, hiAB_max]
      exact ha₀
    rw [heval_prod] at hfa₀B
    obtain ⟨d, hd_mem, hd_max⟩ := exists_mem_maximalIdeal_of_multiset_prod_mem hfa₀B
    obtain ⟨⟨r, hr⟩, -, rfl⟩ := Multiset.mem_map.mp hd_mem
    let rB : B := ⟨r, hroot_mem r hr⟩
    have hr_root_Kbar : fKbar.eval r = 0 := (mem_roots hfKbar_monic.ne_zero).mp hr
    have hr_root_B : fB.eval rB = 0 := by
      apply Subtype.ext
      rw [heval_B rB, hr_root_Kbar, ZeroMemClass.coe_zero]
    have hsub_max : rB - iAB a₀ ∈ IsLocalRing.maximalIdeal B := by
      have : rB - iAB a₀ = -(iAB a₀ - rB) := by ring
      rw [this]
      exact (IsLocalRing.maximalIdeal B).neg_mem hd_max
    have hr_deriv_unit : IsUnit (fB.derivative.eval rB) := by
      have hres_eq : IsLocalRing.residue B rB = IsLocalRing.residue B (iAB a₀) := by
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        exact hsub_max
      have hderiv_a₀ : IsUnit (fB.derivative.eval (iAB a₀)) := by
        have : fB.derivative.eval (iAB a₀) = iAB (f.derivative.eval a₀) := by
          rw [show fB.derivative = f.derivative.map iAB from derivative_map f iAB]
          exact eval_map_apply (f := iAB) (p := f.derivative) (x := a₀)
        rw [this]
        exact hderiv.map iAB
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at hderiv_a₀ ⊢
      have heval_res (x : B) :
          IsLocalRing.residue B (fB.derivative.eval x) =
            (fB.derivative.map (IsLocalRing.residue B)).eval (IsLocalRing.residue B x) :=
        (eval_map_apply (f := IsLocalRing.residue B) (p := fB.derivative) (x := x)).symm
      rw [heval_res rB, hres_eq, ← heval_res (iAB a₀)]
      exact hderiv_a₀
    have hr_fixed : ∀ σ : Kbar ≃ₐ[K] Kbar, σ r = r := by
      intro σ
      have hσ_root : fKbar.eval (σ r) = 0 := by
        have h1 : fKbar.eval (σ r) = σ (fKbar.eval r) := by
          have := congrArg (fun φ : K[X] →ₐ[K] Kbar ↦ φ fK) (Polynomial.aeval_algEquiv σ r)
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at this
          rwa [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map] at this
        rw [h1, hr_root_Kbar, map_zero]
      have hσ_mem : σ r ∈ B :=
        hroot_mem (σ r) ((mem_roots hfKbar_monic.ne_zero).mpr hσ_root)
      let σrB : B := ⟨σ r, hσ_mem⟩
      have hσ_root_B : fB.eval σrB = 0 := by
        apply Subtype.ext
        rw [heval_B σrB, hσ_root, ZeroMemClass.coe_zero]
      have hσ_sub_max : σrB - iAB a₀ ∈ IsLocalRing.maximalIdeal B := by
        rw [← ValuationSubring.coe_mem_nonunits_iff]
        have hσB : σ • B = B := by
          have hmem : σ ∈ B.decompositionSubgroup K := hdecomp ▸ Subgroup.mem_top σ
          exact MulAction.mem_stabilizer_iff.mp hmem
        have hcoe : ((σrB - iAB a₀ : B) : Kbar) = σ (r - algebraMap K Kbar a₀.1) := by
          simp [σrB, hiAB_coe, map_sub]
        rw [hcoe, ← hσB, ValuationSubring.mem_nonunits_smul_iff, AlgEquiv.aut_inv,
          AlgEquiv.symm_apply_apply]
        exact ValuationSubring.coe_mem_nonunits_iff.mpr hsub_max
      have hnot_unit : ¬ IsUnit (rB - σrB) := by
        rw [← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
        have : rB - σrB = (rB - iAB a₀) - (σrB - iAB a₀) := by ring
        rw [this]
        exact (IsLocalRing.maximalIdeal B).sub_mem hsub_max hσ_sub_max
      have heqB : rB = σrB :=
        IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hr_root_B hσ_root_B hnot_unit hr_deriv_unit
      exact (congrArg Subtype.val heqB).symm
    have hr_sep : IsSeparable K r := by
      refine isSeparable_of_aeval_derivative_ne_zero (f := fK) (hf.map _).ne_zero ?_ ?_
      · rw [aeval_def, eval₂_eq_eval_map]
        exact hr_root_Kbar
      · intro h0
        have hcoe0 : ((fB.derivative.eval rB : B) : Kbar) = 0 := by
          have h1 : ((fB.derivative.eval rB : B) : Kbar) = aeval r fK.derivative := by
            rw [aeval_def, eval₂_eq_eval_map, ← derivative_map]
            change _ = eval r fKbar.derivative
            rw [← hfB_map, derivative_map fB B.subtype]
            exact (eval_map_apply (f := B.subtype) (p := fB.derivative) (x := rB)).symm
          rw [h1, h0]
        have hB0 : fB.derivative.eval rB = 0 := Subtype.ext hcoe0
        exact not_isUnit_zero (hB0 ▸ hr_deriv_unit)
    let S := separableClosure K Kbar
    let s : S := ⟨r, hr_sep⟩
    have hs_fixed : ∀ τ : Gal(S/K), τ s = s := by
      intro τ
      apply Subtype.ext
      have h1 : algebraMap S Kbar (τ s) = (τ.liftNormal Kbar) (algebraMap S Kbar s) :=
        (AlgEquiv.liftNormal_commutes τ Kbar s).symm
      exact h1.trans (hr_fixed (τ.liftNormal Kbar))
    obtain ⟨k, hk⟩ :=
      IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed s).mpr hs_fixed)
    have hkr : algebraMap K Kbar k = r := by
      have := congrArg (algebraMap S Kbar) hk
      simpa [← IsScalarTower.algebraMap_apply K S Kbar, s] using this
    have hkA : k ∈ A := by
      rw [← ValuationSubring.mem_lyingOver.mp hB, ValuationSubring.mem_comap, hkr]
      exact rB.2
    let kA : A := ⟨k, hkA⟩
    refine ⟨kA, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def]
      apply Subtype.ext
      apply (algebraMap K Kbar).injective
      have h1 : algebraMap K Kbar ((f.eval kA : A) : K) = fKbar.eval r := by
        have h2 : iAB (f.eval kA) = fB.eval (iAB kA) :=
          (eval_map_apply (f := iAB) (p := f) (x := kA)).symm
        have h3 : ((iAB (f.eval kA) : B) : Kbar) = ((fB.eval (iAB kA) : B) : Kbar) :=
          congrArg Subtype.val h2
        rw [heval_B (iAB kA), hiAB_coe, hiAB_coe, hkr] at h3
        exact h3
      rw [h1, hr_root_Kbar, ZeroMemClass.coe_zero, map_zero]
    · rw [← hiAB_max]
      have : iAB (kA - a₀) = rB - iAB a₀ := by
        apply Subtype.ext
        simp [map_sub, hiAB_coe, hkr, rB, kA]
      rw [this]
      exact hsub_max

/-- If `K` admits a unique extension of its valuative relation to `AlgebraicClosure K`, then `K`
is henselian (`HenselianLocalRing 𝒪[K]`)
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 9.1(3)/(4)). -/
theorem ValuativeRel.IsHenselian.of_subsingleton_extensions_algebraicClosure
    {K : Type u} [Field K] [ValuativeRel K]
    (h : Subsingleton (ValuativeRel.extensions K (AlgebraicClosure K))) :
    ValuativeRel.IsHenselian K := by
  have : Subsingleton
      ((ValuativeRel.valuation K).valuationSubring.lyingOver (AlgebraicClosure K)) :=
    (ValuativeRel.extensionsEquivLyingOver K (AlgebraicClosure K)).subsingleton_congr.mp h
  have : HenselianLocalRing (ValuativeRel.valuation K).valuationSubring :=
    ValuationSubring.henselianLocalRing_of_subsingleton_lyingOver_algebraicClosure _
  let e : (ValuativeRel.valuation K).valuationSubring ≃+* 𝒪[K] :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨henselianLocalRing_of_ringEquiv e⟩

/-- A valued field with unique extensions to every algebraic extension is henselian
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 9.1(3)/(4)). -/
theorem ValuativeRel.IsHenselian.of_hasUniqueExtensions {K : Type u} [Field K] [ValuativeRel K]
    (h : ValuativeRel.HasUniqueExtensions K) : ValuativeRel.IsHenselian K :=
  ValuativeRel.IsHenselian.of_subsingleton_extensions_algebraicClosure (h (AlgebraicClosure K))

end UniqueToHenselian
