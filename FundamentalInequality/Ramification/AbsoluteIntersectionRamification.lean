/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.AbsoluteIntersectionInertia

/-!
# Intersection with the absolute ramification field (Kuhlmann, Lemma 7.32(b))

Let `(K, v)` be a henselian valued field with residue characteristic exponent
`p = ringExpChar 𝓀[K]`, absolute inertia field `K^i`, and absolute ramification field `K^r` inside
`AlgebraicClosure K`. For any algebraic extension `L : IntermediateField K (AlgebraicClosure K)`
(not necessarily normal, separable, or finite), writing `T₀ = L ⊓ K^i` and `V₀ = L ⊓ K^r`, this
file proves **Kuhlmann, Lemma 7.32(b)**:

* `ValuativeExtension.residueField_inf_absoluteRamificationField_surjective` and
  `ValuativeExtension.residueFieldInfAbsoluteInertiaEquivRamification` :
  `𝓀[L ∩ K^r] = 𝓀[L ∩ K^i]` (arbitrary algebraic `L`).
* `isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional`
  (`vL / v(L ∩ K^r)` is a `p`-group for finite `L / K`).
* `ValuativeExtension.valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure` :
  `v(L ∩ K^r)` is the relative `p'`-divisible hull of `vK` in `vL` (arbitrary algebraic `L`).
* `ValuativeExtension.finrank_inf_absoluteRamificationField_over_inertia_eq` :
  for finite `L / K` with `e(L / K) = p ^ μ * e₀` and `Nat.Coprime e₀ p`,
  `[L ∩ K^r : L ∩ K^i] = e₀`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32(b).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

section PrivateHelpers

/-- If `algebraMap 𝓀[A] 𝓀[B]` is surjective, then `inertiaDeg A B = 1`. -/
private theorem inertiaDeg_eq_one_of_surjective {A B : Type*} [Field A] [Field B] [Algebra A B]
    [ValuativeRel A] [ValuativeRel B] [ValuativeExtension A B]
    (hsurj : Function.Surjective (algebraMap 𝓀[A] 𝓀[B])) :
    inertiaDeg A B = 1 := by
  rw [ValuativeExtension.inertiaDeg]
  exact (LinearEquiv.ofBijective (Algebra.linearMap 𝓀[A] 𝓀[B])
    ⟨(algebraMap 𝓀[A] 𝓀[B]).injective, hsurj⟩).symm.finrank_eq.trans (Module.finrank_self 𝓀[A])

/-- If `G` is a finite `p`-group for an exponential characteristic `p`, then `Nat.card G = p ^ k`
for some `k : ℕ`. -/
private theorem exists_natCard_eq_pow_of_isPGroup {R G : Type*} [CommRing R] [Group G] [Finite G]
    (p : ℕ) [ExpChar R p] (hp : IsPGroup p G) : ∃ k : ℕ, Nat.card G = p ^ k := by
  rcases expChar_is_prime_or_one R p with hprime | h1
  · have : Fact p.Prime := ⟨hprime⟩
    exact IsPGroup.iff_card.mp hp
  · subst h1
    refine ⟨0, ?_⟩
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    have : Subsingleton G := ⟨fun a b ↦ by
      obtain ⟨k, hk⟩ := hp (a * b⁻¹)
      rw [one_pow, pow_one, mul_inv_eq_one] at hk
      exact hk⟩
    exact ⟨inferInstance, inferInstance⟩

/-- If `Nat.card G = p ^ k` for an exponential characteristic `p`, then `IsPGroup p G`. -/
private theorem isPGroup_of_natCard_eq_pow {R G : Type*} [CommRing R] [Group G]
    (p : ℕ) [ExpChar R p] {k : ℕ} (hcard : Nat.card G = p ^ k) : IsPGroup p G := by
  rcases expChar_is_prime_or_one R p with hprime | h1
  · have : Fact p.Prime := ⟨hprime⟩
    exact IsPGroup.of_card hcard
  · subst h1
    rw [one_pow] at hcard
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact IsPGroup.of_subsingleton 1 G

/-- If `algebraMap A B` is both separable and purely inseparable, it is surjective. -/
private theorem surjective_of_isSeparable_of_isPurelyInseparable {A B : Type*}
    [Field A] [Field B] [Algebra A B] [Algebra.IsSeparable A B] [IsPurelyInseparable A B] :
    Function.Surjective (algebraMap A B) := by
  intro x
  have hx : x ∈ (⊥ : IntermediateField A B) := by
    rw [← separableClosure.eq_bot_iff.mpr inferInstance, mem_separableClosure_iff]
    exact Algebra.IsSeparable.isSeparable A x
  exact IntermediateField.mem_bot.mp hx

/-- Inertia degree comparison along commuting valuation-preserving ring equivalences. -/
private theorem inertiaDeg_eq_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel A'] [ValuativeRel B']
    [ValuativeExtension A B] [ValuativeExtension A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y) (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    inertiaDeg A B = inertiaDeg A' B' := by
  let eOA : 𝒪[A] ≃+* 𝒪[A'] :=
    { toFun := fun x ↦ ⟨eA x.1, by
        change ValuativeRel.valuation A' (eA x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A'), ← (ValuativeRel.valuation A').vle_iff_le,
          ← map_one eA, hvA, (ValuativeRel.valuation A).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨eA.symm x.1, by
        change ValuativeRel.valuation A (eA.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A), ← (ValuativeRel.valuation A).vle_iff_le,
          ← hvA, map_one, eA.apply_symm_apply, (ValuativeRel.valuation A').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (eA.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eA.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eA _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eA _ _) }
  let eOB : 𝒪[B] ≃+* 𝒪[B'] :=
    { toFun := fun x ↦ ⟨eB x.1, by
        change ValuativeRel.valuation B' (eB x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation B'), ← (ValuativeRel.valuation B').vle_iff_le,
          ← map_one eB, hvB, (ValuativeRel.valuation B).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨eB.symm x.1, by
        change ValuativeRel.valuation B (eB.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation B), ← (ValuativeRel.valuation B).vle_iff_le,
          ← hvB, map_one, eB.apply_symm_apply, (ValuativeRel.valuation B').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (eB.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eB.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eB _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eB _ _) }
  have : IsLocalHom eOA.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eOA.symm.toRingHom⟩
  have : IsLocalHom eOB.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eOB.symm.toRingHom⟩
  refine Algebra.finrank_eq_of_equiv_equiv
    (IsLocalRing.ResidueField.mapEquiv eOA) (IsLocalRing.ResidueField.mapEquiv eOB) ?_
  ext ζ
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
  change algebraMap 𝓀[A'] 𝓀[B']
      (IsLocalRing.ResidueField.map eOA.toRingHom (IsLocalRing.residue 𝒪[A] a)) =
    IsLocalRing.ResidueField.map eOB.toRingHom
      (algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] a))
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue,
    IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue]
  congr 1
  exact Subtype.ext (hcomm a.1).symm

/-- Value-group quotient comparison along commuting valuation-preserving ring equivalences. -/
private theorem ramificationIdx_eq_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel A'] [ValuativeRel B']
    [ValuativeExtension A B] [ValuativeExtension A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y) (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    ramificationIdx A B = ramificationIdx A' B' := by
  let : Algebra A A' := eA.toRingHom.toAlgebra
  let : Algebra B B' := eB.toRingHom.toAlgebra
  have hAA' : ValuativeExtension A A' := ⟨fun x y ↦ hvA x y⟩
  have hBB' : ValuativeExtension B B' := ⟨fun x y ↦ hvB x y⟩
  have hsurjA : Function.Surjective (mapValueGroupWithZero A A') := by
    intro γ
    obtain ⟨x', hx'⟩ := ValuativeRel.valuation_surjective (K := A') γ
    refine ⟨ValuativeRel.valuation A (eA.symm x'), ?_⟩
    rw [mapValueGroupWithZero_valuation]
    change ValuativeRel.valuation A' (eA (eA.symm x')) = γ
    rw [eA.apply_symm_apply, hx']
  have hsurjB : Function.Surjective (mapValueGroupWithZero B B') := by
    intro γ
    obtain ⟨x', hx'⟩ := ValuativeRel.valuation_surjective (K := B') γ
    refine ⟨ValuativeRel.valuation B (eB.symm x'), ?_⟩
    rw [mapValueGroupWithZero_valuation]
    change ValuativeRel.valuation B' (eB (eB.symm x')) = γ
    rw [eB.apply_symm_apply, hx']
  let fB : (ValuativeRel.ValueGroupWithZero B)ˣ ≃* (ValuativeRel.ValueGroupWithZero B')ˣ :=
    MulEquiv.ofBijective (Units.map (mapValueGroupWithZero B B').toMonoidHom)
      ⟨Units.map_injective (mapValueGroupWithZero_strictMono (A := B) (B := B')).injective,
       fun u' ↦ by
         obtain ⟨γ, hγ⟩ := hsurjB u'.1
         have hγ0 : γ ≠ 0 := by rintro rfl; rw [map_zero] at hγ; exact u'.ne_zero hγ.symm
         exact ⟨Units.mk0 γ hγ0, Units.ext hγ⟩⟩
  have hmap_sub : (valueGroupSubgroup A B).map fB.toMonoidHom = valueGroupSubgroup A' B' := by
    ext u'
    simp only [Subgroup.mem_map, valueGroupSubgroup, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨uA, rfl⟩, rfl⟩
      refine ⟨Units.map (mapValueGroupWithZero A A').toMonoidHom uA, Units.ext ?_⟩
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := A) uA.1
      change mapValueGroupWithZero A' B' (mapValueGroupWithZero A A' uA.1) =
        mapValueGroupWithZero B B' (mapValueGroupWithZero A B uA.1)
      rw [← ha, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
      exact congrArg (ValuativeRel.valuation B') (hcomm a).symm
    · rintro ⟨uA', rfl⟩
      obtain ⟨γA, hγA⟩ := hsurjA uA'.1
      have hγA0 : γA ≠ 0 := by rintro rfl; rw [map_zero] at hγA; exact uA'.ne_zero hγA.symm
      let uA : (ValuativeRel.ValueGroupWithZero A)ˣ := Units.mk0 γA hγA0
      refine ⟨Units.map (mapValueGroupWithZero A B).toMonoidHom uA, ⟨uA, rfl⟩, Units.ext ?_⟩
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := A) γA
      have huA : uA.1 = ValuativeRel.valuation A a := ha.symm
      change mapValueGroupWithZero B B' (mapValueGroupWithZero A B uA.1) =
        mapValueGroupWithZero A' B' uA'.1
      rw [huA, ← hγA, ← ha, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
      exact congrArg (ValuativeRel.valuation B') (hcomm a)
  exact Nat.card_congr
    (QuotientGroup.congr (valueGroupSubgroup A B) (valueGroupSubgroup A' B') fB hmap_sub).toEquiv

end PrivateHelpers

section RamificationIntersection

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Lemma 7.32(b)** (`𝓀[L ∩ K^r] = 𝓀[L ∩ K^i]`): for any algebraic extension `L / K`
of a henselian valued field, the canonical map `𝓀[L ∩ K^i] → 𝓀[L ∩ K^r]` is surjective. -/
theorem residueField_inf_absoluteRamificationField_surjective
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      RingHom.toAlgebra (IntermediateField.inclusion
        (inf_le_inf_left L
          (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Function.Surjective (algebraMap
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[(L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K))]) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  have hT₀V₀ : T₀ ≤ V₀ :=
    inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  let Kr := IntermediateField.extendScalars
    (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  let := ValuativeRel.comap (algebraMap Kr (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKV₀ : ValuativeExtension K V₀ := valuativeExtension_of_intermediateField V₀
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  have hKiKr : ValuativeExtension (ValuativeRel.absoluteInertiaField K) Kr :=
    valuativeExtension_extendScalars _
  have hKKr : ValuativeExtension K Kr :=
    ValuativeExtension.comp (K := K) (F := ValuativeRel.absoluteInertiaField K) (L := Kr)
  let : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
  let : Algebra T₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).toRingHom
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  let : Algebra V₀ Kr :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_right : V₀ ≤ _)).toRingHom
  have : IsScalarTower K T₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K V₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ V₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K V₀ Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀V₀_ext : ValuativeExtension T₀ V₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀L_ext : ValuativeExtension T₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀L_ext : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀Kr_ext : ValuativeExtension V₀ Kr :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  intro α
  have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] :=
    isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
  have hα_sep_Kr : IsSeparable 𝓀[K] (algebraMap 𝓀[V₀] 𝓀[Kr] α) := by
    obtain ⟨γ, hγ⟩ := residueField_absoluteRamificationField_surjective K (algebraMap 𝓀[V₀] 𝓀[Kr] α)
    rw [← hγ]
    have h1 := hsep_Ki.isSeparable 𝓀[K] γ
    rwa [IsSeparable, ← minpoly.algHom_eq
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] 𝓀[Kr])
      (algebraMap 𝓀[ValuativeRel.absoluteInertiaField K] 𝓀[Kr]).injective] at h1
  have hα_sep : IsSeparable 𝓀[K] α := by
    change IsSeparable 𝓀[K] ((IsScalarTower.toAlgHom 𝓀[K] 𝓀[V₀] 𝓀[Kr]) α) at hα_sep_Kr
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[V₀] 𝓀[Kr])
      (algebraMap 𝓀[V₀] 𝓀[Kr]).injective] at hα_sep_Kr
  have hαL_sep : algebraMap 𝓀[V₀] 𝓀[L] α ∈ separableClosure 𝓀[K] 𝓀[L] := by
    rw [mem_separableClosure_iff]
    rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[V₀] 𝓀[L])
      (algebraMap 𝓀[V₀] 𝓀[L]).injective] at hα_sep
  rw [← fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure L] at hαL_sep
  obtain ⟨β, hβ⟩ := hαL_sep
  refine ⟨β, (algebraMap 𝓀[V₀] 𝓀[L]).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply 𝓀[T₀] 𝓀[V₀] 𝓀[L]]
  exact hβ

/-- **Kuhlmann, Lemma 7.32(b)** (`𝓀[L ∩ K^i] ≃+* 𝓀[L ∩ K^r]`): canonical residue-field isomorphism
between `L ∩ K^i` and `L ∩ K^r` for any algebraic extension `L / K` of a henselian valued field. -/
noncomputable def residueFieldInfAbsoluteInertiaEquivRamification
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      RingHom.toAlgebra (IntermediateField.inclusion
        (inf_le_inf_left L
          (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))] ≃+*
      𝓀[(L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K))] :=
  letI := ValuativeRel.absoluteValuativeRel K
  letI := ValuativeRel.comap
    (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
  letI := ValuativeRel.comap
    (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
      IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
  letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K))
      (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) :=
    RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_inf_left L
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))).toRingHom
  haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K))
      (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  RingEquiv.ofBijective
    (algebraMap
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[(L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K))])
    ⟨RingHom.injective _, residueField_inf_absoluteRamificationField_surjective L⟩

/-- For a normal extension `N` of `K` inside `AlgebraicClosure K` and `V = N ⊓ K^r ≤ M ≤ N`,
`valueGroupQuotient V M` is a `p`-group for `p = ringExpChar 𝓀[K]` (by Lemma 7.31 + Thm 7.16). -/
private theorem isPGroup_valueGroupQuotient_of_inf_absoluteRamificationField_le
    {N M : IntermediateField K (AlgebraicClosure K)} [Normal K N]
    (hVM : N ⊓ ValuativeRel.absoluteRamificationField K ≤ M) (hMN : M ≤ N) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (N ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
    letI : Algebra (N ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) M :=
      RingHom.toAlgebra (IntermediateField.inclusion hVM).toRingHom
    haveI : ValuativeExtension (N ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) M :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero M)ˣ ⧸
        valueGroupSubgroup (N ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) M) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let V : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteRamificationField K
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
  have hKN : ValuativeExtension K N := valuativeExtension_of_intermediateField N
  let : Algebra V M := RingHom.toAlgebra (IntermediateField.inclusion hVM).toRingHom
  let : Algebra M N := RingHom.toAlgebra (IntermediateField.inclusion hMN).toRingHom
  let : Algebra V N :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V ≤ N)).toRingHom
  have : IsScalarTower V M N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hVM_ext : ValuativeExtension V M :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hMN_ext : ValuativeExtension M N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hVN_ext : ValuativeExtension V N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  let VN : IntermediateField K N := ValuativeRel.ramificationField K (L := N)
  let := ValuativeRel.comap (algebraMap VN N)
  have hVNN : ValuativeExtension VN N := ValuativeExtension.of_comap VN N
  have hlift : V = IntermediateField.lift VN := by
    change N ⊓ ValuativeRel.absoluteRamificationField K = IntermediateField.lift VN
    rw [inf_comm]
    exact ValuativeRel.absoluteRamificationField_inf_eq_lift N
  have hp_N : IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero N)ˣ ⧸ valueGroupSubgroup VN N) :=
    isPGroup_valueGroupQuotient_ramificationField (K := K) (L := N)
  have hsub_eq : valueGroupSubgroup V N = valueGroupSubgroup VN N := by
    ext γ
    simp only [valueGroupSubgroup, MonoidHom.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := V) u.1
      have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
      have hx_mem : x.1 ∈ IntermediateField.lift VN := hlift ▸ x.2
      obtain ⟨y, hy, hyx⟩ := hx_mem
      let yVN : VN := ⟨y, hy⟩
      have hy0 : yVN ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by
        have h1 : y = 0 := congrArg (Subtype.val : VN → N) h0
        rw [← hyx, h1]; rfl))
      refine ⟨Units.mk0 (ValuativeRel.valuation VN yVN) ((Valuation.ne_zero_iff _).mpr hy0),
        Units.ext ?_⟩
      change mapValueGroupWithZero VN N (ValuativeRel.valuation VN yVN) =
        mapValueGroupWithZero V N u.1
      rw [mapValueGroupWithZero_valuation, ← hx, mapValueGroupWithZero_valuation]
      exact congrArg (ValuativeRel.valuation N) (Subtype.ext hyx)
    · rintro ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := VN) u.1
      have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
      let xV : V := ⟨x.1.1, hlift ▸ ⟨x.1, x.2, rfl⟩⟩
      have hxV0 : xV ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : V → AlgebraicClosure K) h0)))
      refine ⟨Units.mk0 (ValuativeRel.valuation V xV) ((Valuation.ne_zero_iff _).mpr hxV0),
        Units.ext ?_⟩
      change mapValueGroupWithZero V N (ValuativeRel.valuation V xV) =
        mapValueGroupWithZero VN N u.1
      rw [mapValueGroupWithZero_valuation, ← hx, mapValueGroupWithZero_valuation]
      rfl
  let ι : (ValuativeRel.ValueGroupWithZero M)ˣ →* (ValuativeRel.ValueGroupWithZero N)ˣ :=
    Units.map (mapValueGroupWithZero M N).toMonoidHom
  have hι_inj : Function.Injective ι :=
    Units.map_injective (mapValueGroupWithZero_strictMono (A := M) (B := N)).injective
  let f : ((ValuativeRel.ValueGroupWithZero M)ˣ ⧸ valueGroupSubgroup V M) →*
      ((ValuativeRel.ValueGroupWithZero N)ˣ ⧸ valueGroupSubgroup VN N) :=
    QuotientGroup.map (valueGroupSubgroup V M) (valueGroupSubgroup VN N) ι (by
      rw [← hsub_eq]
      rintro _ ⟨u, rfl⟩
      refine ⟨u, Units.ext ?_⟩
      change mapValueGroupWithZero V N u.1 =
        mapValueGroupWithZero M N (mapValueGroupWithZero V M u.1)
      exact (congrArg (fun g : _ →*₀ _ ↦ g u.1)
        (mapValueGroupWithZero_comp (K := V) (F := M) (L := N))).symm)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    have hmem : ι u ∈ valueGroupSubgroup VN N := (QuotientGroup.eq_one_iff (ι u)).mp hq
    rw [← hsub_eq] at hmem
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, hι_inj ?_⟩
    rw [← hv]
    apply Units.ext
    change mapValueGroupWithZero M N (mapValueGroupWithZero V M v.1) =
      mapValueGroupWithZero V N v.1
    exact congrArg (fun g : _ →*₀ _ ↦ g v.1) (mapValueGroupWithZero_comp (K := V) (F := M) (L := N))
  exact hp_N.of_injective f hf_inj

/-- For a henselian base `F`, a normal extension `Ω / F`, and a finite normal intermediate field
`E ≤ ramificationField F Ω`, we have `[E : F] = ramificationIdx F E * inertiaDeg F E` and
`𝓀[E] / 𝓀[F]` is separable. -/
private theorem finrank_eq_ramificationIdx_mul_inertiaDeg_and_isSeparable_of_le_ramificationField
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
    [ValuativeRel F] [ValuativeRel Ω] [ValuativeExtension F Ω] [ValuativeRel.IsHenselian F]
    (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]
    (hE : E ≤ ValuativeRel.ramificationField F (L := Ω)) :
    letI := ValuativeRel.comap (algebraMap E Ω)
    haveI : ValuativeExtension F E := valuativeExtension_of_intermediateField E
    Module.finrank F E = ramificationIdx F E * inertiaDeg F E ∧ Algebra.IsSeparable 𝓀[F] 𝓀[E] := by
  let := ValuativeRel.comap (algebraMap E Ω)
  have hFE : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  constructor
  · let Ebot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField F Ω) ≤ E)
    let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField F Ω) Ω)
    let := ValuativeRel.comap (algebraMap Ebot Ω)
    have : ValuativeExtension (⊥ : IntermediateField F Ω) Ebot :=
      valuativeExtension_extendScalars bot_le
    let eAlg : E ≃ₐ[F] Ebot :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hfin_bot : FiniteDimensional (⊥ : IntermediateField F Ω) Ebot := by
      have : FiniteDimensional F Ebot := eAlg.toLinearEquiv.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite F _ _
    have hnorm_bot : Normal (⊥ : IntermediateField F Ω) Ebot := by
      have : Normal F Ebot := Normal.of_algEquiv eAlg
      exact Normal.tower_top_of_normal F _ Ebot
    have hdef_bot : ValuativeRel.IsDefectlessIn (⊥ : IntermediateField F Ω) Ebot :=
      isDefectlessIn_of_le_ramificationField (K := F) (L := Ω) bot_le hE
    let eBot : (⊥ : IntermediateField F Ω) ≃+* F := (IntermediateField.botEquiv F Ω).toRingEquiv
    let eTop : Ebot ≃+* E := eAlg.symm.toRingEquiv
    have hcomm : ∀ a : (⊥ : IntermediateField F Ω),
        eTop (algebraMap _ Ebot a) = algebraMap F E (eBot a) := by
      intro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      apply Subtype.ext
      change algebraMap F Ω c = algebraMap F Ω (eBot ⟨algebraMap F Ω c, _⟩)
      congr 1
      exact ((IntermediateField.botEquiv F Ω).commutes c).symm
    have hvBot : ∀ x y : (⊥ : IntermediateField F Ω), eBot x ≤ᵥ eBot y ↔ x ≤ᵥ y := by
      intro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
      obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hy
      have ha : eBot ⟨algebraMap F Ω a, hx⟩ = a := (IntermediateField.botEquiv F Ω).commutes a
      have hb : eBot ⟨algebraMap F Ω b, hy⟩ = b := (IntermediateField.botEquiv F Ω).commutes b
      rw [ha, hb, ValuativeRel.comap_vle_iff]
      exact (ValuativeExtension.vle_iff_vle (A := F) (B := Ω) a b).symm
    have hvTop : ∀ x y : Ebot, eTop x ≤ᵥ eTop y ↔ x ≤ᵥ y := fun _ _ ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
    have hbot_hens : ValuativeRel.IsHenselian (⊥ : IntermediateField F Ω) := by
      have : ValuativeExtension F (⊥ : IntermediateField F Ω) :=
        valuativeExtension_of_intermediateField _
      exact ValuativeRel.IsHenselian.of_algebraic (K := F) (L := _)
    have := ValuativeRel.IsHenselian.subsingleton_extensions
      (K := (⊥ : IntermediateField F Ω)) (L := Ebot)
    have hbot_eq : Module.finrank (⊥ : IntermediateField F Ω) Ebot =
        ramificationIdx (⊥ : IntermediateField F Ω) Ebot *
          inertiaDeg (⊥ : IntermediateField F Ω) Ebot :=
      ((ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton
        _ Ebot).mp hdef_bot).symm
    have hfin_eq := Algebra.finrank_eq_of_equiv_equiv eBot eTop
      (RingHom.ext fun a ↦ (hcomm a).symm)
    have he_eq := ramificationIdx_eq_of_ringEquiv eBot eTop hvBot hvTop hcomm
    have hf_eq := inertiaDeg_eq_of_ringEquiv eBot eTop hvBot hvTop hcomm
    rw [← hfin_eq, ← he_eq, ← hf_eq]
    exact hbot_eq
  · let Ti := ValuativeRel.inertiaField F (L := Ω)
    let Tr := IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := F) (L := Ω))
    let := ValuativeRel.comap (algebraMap Ti Ω)
    let := ValuativeRel.comap (algebraMap Tr Ω)
    have hFTi : ValuativeExtension F Ti := valuativeExtension_of_intermediateField Ti
    have hTiTr : ValuativeExtension Ti Tr := valuativeExtension_extendScalars _
    have hFTr : ValuativeExtension F Tr := ValuativeExtension.comp (K := F) (F := Ti) (L := Tr)
    let : Algebra E Tr := RingHom.toAlgebra (IntermediateField.inclusion hE).toRingHom
    have : IsScalarTower F E Tr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hETr : ValuativeExtension E Tr :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hsep_Ti : Algebra.IsSeparable 𝓀[F] 𝓀[Ti] :=
      isSeparable_residueField_inertiaField (K := F) (L := Ω)
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := residueField_ramificationField_surjective (K := F) (L := Ω)
      (algebraMap 𝓀[E] 𝓀[Tr] x)
    have hy_sep : IsSeparable 𝓀[F] (algebraMap 𝓀[Ti] 𝓀[Tr] y) := by
      have h1 := hsep_Ti.isSeparable 𝓀[F] y
      rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[Ti] 𝓀[Tr])
        (algebraMap 𝓀[Ti] 𝓀[Tr]).injective] at h1
    rw [hy] at hy_sep
    change IsSeparable 𝓀[F] ((IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Tr]) x) at hy_sep
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Tr])
      (algebraMap 𝓀[E] 𝓀[Tr]).injective] at hy_sep

/-- Helper for Lemma 7.32(b): for finite normal `LV / L` with `L ≤ LT ≤ LV ≤ L ⊔ K^r` and
`IsPurelyInseparable 𝓀[LT] 𝓀[LV]`, we have `[LV : L] = ramificationIdx L LV * inertiaDeg L LT`. -/
private theorem finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_ramification
    {L LT LV : IntermediateField K (AlgebraicClosure K)}
    (hLLT : L ≤ LT) (hLTLV : LT ≤ LV)
    (hLV_le : LV ≤ L ⊔ ValuativeRel.absoluteRamificationField K)
    [FiniteDimensional L (IntermediateField.extendScalars (hLLT.trans hLTLV))]
    [Normal L (IntermediateField.extendScalars (hLLT.trans hLTLV))]
    (hpi :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
      letI : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
      haveI : ValuativeExtension LT LV :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      IsPurelyInseparable 𝓀[LT] 𝓀[LV]) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
    letI : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
    letI : Algebra L LV :=
      RingHom.toAlgebra (IntermediateField.inclusion (hLLT.trans hLTLV)).toRingHom
    haveI : ValuativeExtension L LT :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    haveI : ValuativeExtension L LV :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank L (IntermediateField.extendScalars (hLLT.trans hLTLV)) =
      ramificationIdx L LV * inertiaDeg L LT := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let LV_L := IntermediateField.extendScalars (hLLT.trans hLTLV)
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV_L (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  have hL_hens : ValuativeRel.IsHenselian L :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := L)
  have : Normal L (AlgebraicClosure K) := Normal.tower_top_of_normal K L (AlgebraicClosure K)
  let : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
  let : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
  let : Algebra L LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (hLLT.trans hLTLV)).toRingHom
  have : IsScalarTower L LT LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hLLT_ext : ValuativeExtension L LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLTLV_ext : ValuativeExtension LT LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_ext : ValuativeExtension L LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_L : ValuativeExtension L LV_L := valuativeExtension_of_intermediateField LV_L
  have hLV_le_Lr : LV_L ≤ ValuativeRel.ramificationField L (L := AlgebraicClosure K) := by
    intro x hx
    have hx' : x ∈ L ⊔ ValuativeRel.absoluteRamificationField K := hLV_le hx
    rw [← ValuativeRel.ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField
      L] at hx'
    exact hx'
  obtain ⟨hdeg_L, hsep_LV_L⟩ :=
    finrank_eq_ramificationIdx_mul_inertiaDeg_and_isSeparable_of_le_ramificationField
      LV_L hLV_le_Lr
  let eLV : LV_L ≃+* LV :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvLV : ∀ x y : LV_L, eLV x ≤ᵥ eLV y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have he_LV := @ramificationIdx_eq_of_ringEquiv L LV_L L LV _ _ _ _ _ _ _ _ _ _ hLLV_L hLLV_ext
    (RingEquiv.refl L) eLV (fun _ _ ↦ Iff.rfl) hvLV (fun _ ↦ rfl)
  have hf_LV := @inertiaDeg_eq_of_ringEquiv L LV_L L LV _ _ _ _ _ _ _ _ _ _ hLLV_L hLLV_ext
    (RingEquiv.refl L) eLV (fun _ _ ↦ Iff.rfl) hvLV (fun _ ↦ rfl)
  have hsep_LV : Algebra.IsSeparable 𝓀[L] 𝓀[LV] := by
    let eO : 𝒪[LV_L] ≃+* 𝒪[LV] :=
      { toFun := fun x ↦ ⟨eLV x.1, x.2⟩, invFun := fun x ↦ ⟨eLV.symm x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have : IsLocalHom eO.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eO.symm.toRingHom⟩
    let eRes : 𝓀[LV_L] ≃ₐ[𝓀[L]] 𝓀[LV] :=
      { IsLocalRing.ResidueField.mapEquiv eO with
        commutes' := fun ζ ↦ by
          obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
          change IsLocalRing.ResidueField.map eO.toRingHom
              (algebraMap 𝓀[L] 𝓀[LV_L] (IsLocalRing.residue 𝒪[L] a)) =
            algebraMap 𝓀[L] 𝓀[LV] (IsLocalRing.residue 𝒪[L] a)
          rw [IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue,
            IsLocalRing.ResidueField.algebraMap_residue]
          rfl }
    exact Algebra.IsSeparable.of_algHom 𝓀[L] 𝓀[LV_L] eRes.symm.toAlgHom
  have hsep_LTLV : Algebra.IsSeparable 𝓀[LT] 𝓀[LV] :=
    ⟨fun x ↦ IsSeparable.tower_top 𝓀[LT] (hsep_LV.isSeparable 𝓀[L] x)⟩
  have hsurj : Function.Surjective (algebraMap 𝓀[LT] 𝓀[LV]) :=
    surjective_of_isSeparable_of_isPurelyInseparable
  have hf_one : inertiaDeg LT LV = 1 := inertiaDeg_eq_one_of_surjective hsurj
  have hfin_LV : FiniteDimensional L LV := by
    let eAlg : LV_L ≃ₐ[L] LV := { eLV with commutes' := fun _ ↦ rfl }
    exact eAlg.toLinearEquiv.finiteDimensional
  have hf_mul : inertiaDeg L LV = inertiaDeg L LT := by
    have hmul := inertiaDeg_mul_inertiaDeg (K := L) (F := LT) (L := LV)
    rw [hf_one, mul_one] at hmul
    exact hmul.symm
  exact hdeg_L.trans (by rw [he_LV, hf_LV, hf_mul])

/-- Abstract ramification diamond lemma on four intermediate fields `V₀ ≤ L, V ≤ LV`. -/
private theorem ramificationIdx_eq_of_diamond
    {V₀ L V LV : IntermediateField K (AlgebraicClosure K)}
    (hV₀L : V₀ ≤ L) (hV₀V : V₀ ≤ V) (hLLV : L ≤ LV) (hVLV : V ≤ LV)
    [FiniteDimensional K LV]
    (heq_e :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
      letI : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
      letI : Algebra L LV := RingHom.toAlgebra (IntermediateField.inclusion hLLV).toRingHom
      haveI : ValuativeExtension V₀ V :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      haveI : ValuativeExtension L LV :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      ramificationIdx V₀ V = ramificationIdx L LV) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
    letI : Algebra V₀ L := RingHom.toAlgebra (IntermediateField.inclusion hV₀L).toRingHom
    letI : Algebra V LV := RingHom.toAlgebra (IntermediateField.inclusion hVLV).toRingHom
    haveI : ValuativeExtension V₀ L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    haveI : ValuativeExtension V LV :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    ramificationIdx V₀ L = ramificationIdx V LV := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let : Algebra V₀ L := RingHom.toAlgebra (IntermediateField.inclusion hV₀L).toRingHom
  let : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
  let : Algebra L LV := RingHom.toAlgebra (IntermediateField.inclusion hLLV).toRingHom
  let : Algebra V LV := RingHom.toAlgebra (IntermediateField.inclusion hVLV).toRingHom
  let : Algebra V₀ LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (hV₀L.trans hLLV)).toRingHom
  have : IsScalarTower K V₀ LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower V₀ L LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower V₀ V LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hV₀L_ext : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext : ValuativeExtension V₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_ext : ValuativeExtension L LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hVLV_ext : ValuativeExtension V LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀LV_ext : ValuativeExtension V₀ LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : FiniteDimensional V₀ LV := Module.Finite.of_restrictScalars_finite K V₀ LV
  have : FiniteDimensional L LV := Module.Finite.of_restrictScalars_finite K L LV
  have hmul1 := ramificationIdx_mul_ramificationIdx (K := V₀) (F := L) (L := LV)
  have hmul2 := ramificationIdx_mul_ramificationIdx (K := V₀) (F := V) (L := LV)
  have hpos : 0 < ramificationIdx L LV :=
    Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := L) (L := LV))
  have hprod : ramificationIdx V₀ L * ramificationIdx L LV =
      ramificationIdx V LV * ramificationIdx L LV := by
    rw [hmul1, ← hmul2, ← heq_e, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos hprod

/-- Helper for equation (7.20): for `T₀ ≤ V₀ ≤ V ≤ K^r` and `T₀ ≤ T ≤ V` with `𝓀[T₀] = 𝓀[V₀]` and
`𝓀[T] = 𝓀[V]`, `[V : V₀] = ramificationIdx V₀ V * inertiaDeg T₀ T`. -/
private theorem finrank_eq_ramificationIdx_mul_inertiaDeg_of_tower_le_ramification
    {T₀ V₀ T V : IntermediateField K (AlgebraicClosure K)}
    (hT₀V₀ : T₀ ≤ V₀) (hT₀T : T₀ ≤ T) (hV₀V : V₀ ≤ V) (hTV : T ≤ V)
    (hV_le : V ≤ ValuativeRel.absoluteRamificationField K) [FiniteDimensional K V]
    (hsurj₀ :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
      letI : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
      haveI : ValuativeExtension T₀ V₀ :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      Function.Surjective (algebraMap 𝓀[T₀] 𝓀[V₀]))
    (hsurj₁ :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
      letI : Algebra T V := RingHom.toAlgebra (IntermediateField.inclusion hTV).toRingHom
      haveI : ValuativeExtension T V :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      Function.Surjective (algebraMap 𝓀[T] 𝓀[V])) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
    letI : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
    letI : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
    haveI : ValuativeExtension V₀ V :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    haveI : ValuativeExtension T₀ T :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank V₀ (IntermediateField.extendScalars hV₀V) =
      ramificationIdx V₀ V * inertiaDeg T₀ T := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let V_V₀ := IntermediateField.extendScalars hV₀V
  let := ValuativeRel.comap (algebraMap V_V₀ (AlgebraicClosure K))
  let : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  let : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
  let : Algebra T V := RingHom.toAlgebra (IntermediateField.inclusion hTV).toRingHom
  let : Algebra T₀ V :=
    RingHom.toAlgebra (IntermediateField.inclusion (hT₀V₀.trans hV₀V)).toRingHom
  have : IsScalarTower K T₀ V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ V₀ V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ T V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀V₀_ext : ValuativeExtension T₀ V₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext : ValuativeExtension V₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hTV_ext : ValuativeExtension T V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀V_ext : ValuativeExtension T₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext' : ValuativeExtension V₀ V_V₀ := valuativeExtension_extendScalars hV₀V
  have hfin_VV₀ : FiniteDimensional V₀ V_V₀ := by
    let e : V ≃ₐ[K] V_V₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K V_V₀ := e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K V₀ _
  have h729 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField hV₀V hV_le
  let eV : V_V₀ ≃+* V :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvV : ∀ x y : V_V₀, eV x ≤ᵥ eV y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have he_eq := @ramificationIdx_eq_of_ringEquiv V₀ V_V₀ V₀ V _ _ _ _ _ _ _ _ _ _ hV₀V_ext'
    hV₀V_ext (RingEquiv.refl V₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf_eq := @inertiaDeg_eq_of_ringEquiv V₀ V_V₀ V₀ V _ _ _ _ _ _ _ _ _ _ hV₀V_ext'
    hV₀V_ext (RingEquiv.refl V₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf_T₀V₀ : inertiaDeg T₀ V₀ = 1 := inertiaDeg_eq_one_of_surjective hsurj₀
  have hf_TV : inertiaDeg T V = 1 := inertiaDeg_eq_one_of_surjective hsurj₁
  have : FiniteDimensional T₀ V := Module.Finite.of_restrictScalars_finite K T₀ V
  have hf_V₀V : inertiaDeg V₀ V = inertiaDeg T₀ T := by
    have hm1 := inertiaDeg_mul_inertiaDeg (K := T₀) (F := V₀) (L := V)
    have hm2 := inertiaDeg_mul_inertiaDeg (K := T₀) (F := T) (L := V)
    rw [hf_T₀V₀, one_mul] at hm1
    rw [hf_TV, mul_one] at hm2
    exact hm1.trans hm2.symm
  exact h729.trans (by rw [he_eq, hf_eq, hf_V₀V])

/-- Helper for Lemma 7.32(b): for `L ≤ LT ≤ L ⊔ K^i`, `[LT : L] = inertiaDeg L LT`. -/
private theorem finrank_eq_inertiaDeg_of_le_sup_inertia
    {L LT : IntermediateField K (AlgebraicClosure K)}
    (hLLT : L ≤ LT) (hLT_le : LT ≤ L ⊔ ValuativeRel.absoluteInertiaField K)
    [FiniteDimensional L (IntermediateField.extendScalars hLLT)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
    letI : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
    haveI : ValuativeExtension L LT :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank L (IntermediateField.extendScalars hLLT) = inertiaDeg L LT := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let LT_L := IntermediateField.extendScalars hLLT
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT_L (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  have hL_hens : ValuativeRel.IsHenselian L :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := L)
  have : Normal L (AlgebraicClosure K) := Normal.tower_top_of_normal K L (AlgebraicClosure K)
  let : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
  have hLLT_ext : ValuativeExtension L LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLT_le_Li : LT_L ≤ ValuativeRel.inertiaField L (L := AlgebraicClosure K) := by
    intro x hx
    have hx' : x ∈ L ⊔ ValuativeRel.absoluteInertiaField K := hLT_le hx
    rw [← ValuativeRel.inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField L] at hx'
    exact hx'
  have hZ_L : ValuativeRel.decompositionField L (L := AlgebraicClosure K) ≤
      (⊥ : IntermediateField L (AlgebraicClosure K)) := by
    rw [ValuativeRel.decompositionField_eq_bot_of_isHenselian]
  let LT_bot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField L _) ≤ LT_L)
  let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField L (AlgebraicClosure K))
    (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT_bot (AlgebraicClosure K))
  have : ValuativeExtension (⊥ : IntermediateField L (AlgebraicClosure K)) LT_bot :=
    valuativeExtension_extendScalars bot_le
  have hfin_bot : FiniteDimensional (⊥ : IntermediateField L (AlgebraicClosure K)) LT_bot := by
    let eAlg : LT_L ≃ₐ[L] LT_bot :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional L LT_bot := eAlg.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite L _ _
  have hbot := finrank_eq_inertiaDeg_of_le_inertiaField (K := L) (L := AlgebraicClosure K)
    hZ_L bot_le hLT_le_Li
  let eBot : (⊥ : IntermediateField L (AlgebraicClosure K)) ≃+* L :=
    (IntermediateField.botEquiv L (AlgebraicClosure K)).toRingEquiv
  let eTop : LT_bot ≃+* LT :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hcomm : ∀ a : (⊥ : IntermediateField L (AlgebraicClosure K)),
      eTop (algebraMap _ LT_bot a) = algebraMap L LT (eBot a) := by
    intro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    apply Subtype.ext
    change algebraMap L (AlgebraicClosure K) c =
      algebraMap L (AlgebraicClosure K) (eBot ⟨algebraMap L (AlgebraicClosure K) c, _⟩)
    congr 1
    exact ((IntermediateField.botEquiv L (AlgebraicClosure K)).commutes c).symm
  have hvBot : ∀ x y : (⊥ : IntermediateField L (AlgebraicClosure K)),
      eBot x ≤ᵥ eBot y ↔ x ≤ᵥ y := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hy
    have ha : eBot ⟨algebraMap L _ a, hx⟩ = a :=
      (IntermediateField.botEquiv L (AlgebraicClosure K)).commutes a
    have hb : eBot ⟨algebraMap L _ b, hy⟩ = b :=
      (IntermediateField.botEquiv L (AlgebraicClosure K)).commutes b
    rw [ha, hb, ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  have hvTop : ∀ x y : LT_bot, eTop x ≤ᵥ eTop y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have hfin_eq : Module.finrank (⊥ : IntermediateField L (AlgebraicClosure K)) LT_bot =
      Module.finrank L LT_L := by
    let eTop' : LT_bot ≃+* LT_L :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact Algebra.finrank_eq_of_equiv_equiv eBot eTop' (RingHom.ext fun a ↦
      Subtype.ext (congrArg Subtype.val (hcomm a).symm))
  have hf_eq := inertiaDeg_eq_of_ringEquiv eBot eTop hvBot hvTop hcomm
  rw [← hfin_eq, ← hf_eq]
  exact hbot

/-- Helper for Lemma 7.32(b): for `T₀ ≤ T ≤ K^i`, `[T : T₀] = inertiaDeg T₀ T`. -/
private theorem finrank_eq_inertiaDeg_of_le_absoluteInertia
    {T₀ T : IntermediateField K (AlgebraicClosure K)}
    (hT₀T : T₀ ≤ T) (hT_le : T ≤ ValuativeRel.absoluteInertiaField K)
    [FiniteDimensional K T] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
    letI : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
    haveI : ValuativeExtension T₀ T :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank T₀ (IntermediateField.extendScalars hT₀T) = inertiaDeg T₀ T := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T_T₀ := IntermediateField.extendScalars hT₀T
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T_T₀ (AlgebraicClosure K))
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : ValuativeExtension T₀ T_T₀ := valuativeExtension_extendScalars hT₀T
  have hfin_TT₀ : FiniteDimensional T₀ T_T₀ := by
    let e : T ≃ₐ[K] T_T₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K T_T₀ := e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K T₀ _
  have hZ : ValuativeRel.decompositionField K (L := AlgebraicClosure K) ≤ T₀ := by
    rw [ValuativeRel.decompositionField_algebraicClosure_eq_bot K]; exact bot_le
  have hdeg := finrank_eq_inertiaDeg_of_le_inertiaField (K := K) (L := AlgebraicClosure K)
    hZ hT₀T hT_le
  let eT : T_T₀ ≃+* T :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvT : ∀ x y : T_T₀, eT x ≤ᵥ eT y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  exact hdeg.trans (inertiaDeg_eq_of_ringEquiv (RingEquiv.refl T₀) eT (fun _ _ ↦ Iff.rfl) hvT
    (fun _ ↦ rfl))

/-- Helper for Lemma 7.32(b): pure inseparability of `𝓀[LV] / 𝓀[LT]` when
`N ⊓ K^i ≤ LT ≤ LV ≤ N`. -/
private theorem isPurelyInseparable_residueField_between_inertia_normal
    {N LT LV : IntermediateField K (AlgebraicClosure K)}
    (hTLT : N ⊓ ValuativeRel.absoluteInertiaField K ≤ LT) (hLTLV : LT ≤ LV) (hLVN : LV ≤ N) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
    letI : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
    haveI : ValuativeExtension LT LV :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPurelyInseparable 𝓀[LT] 𝓀[LV] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  let : Algebra T LT := RingHom.toAlgebra (IntermediateField.inclusion hTLT).toRingHom
  let : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
  let : Algebra LV N := RingHom.toAlgebra (IntermediateField.inclusion hLVN).toRingHom
  let : Algebra LT N :=
    RingHom.toAlgebra (IntermediateField.inclusion (hLTLV.trans hLVN)).toRingHom
  let : Algebra T N :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T ≤ N)).toRingHom
  have : IsScalarTower T LT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower LT LV N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hTLT_ext : ValuativeExtension T LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLTLV_ext : ValuativeExtension LT LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLVN_ext : ValuativeExtension LV N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLTN_ext : ValuativeExtension LT N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hTN_ext : ValuativeExtension T N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hpi_N : IsPurelyInseparable 𝓀[T] 𝓀[N] :=
    isPurelyInseparable_residueField_over_inf_absoluteInertiaField N
  have hpi_LTN : IsPurelyInseparable 𝓀[LT] 𝓀[N] :=
    IsPurelyInseparable.tower_top 𝓀[T] 𝓀[LT] 𝓀[N]
  have hKLT : ValuativeExtension K LT := valuativeExtension_of_intermediateField LT
  have hExpLT : ExpChar 𝓀[LT] (ringExpChar 𝓀[K]) :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[LT]).injective (ringExpChar 𝓀[K])
  refine (isPurelyInseparable_iff_pow_mem 𝓀[LT] (ringExpChar 𝓀[K])).mpr fun x ↦ ?_
  obtain ⟨n, a, ha⟩ := (isPurelyInseparable_iff_pow_mem 𝓀[LT] (ringExpChar 𝓀[K])).mp hpi_LTN
    (algebraMap 𝓀[LV] 𝓀[N] x)
  refine ⟨n, a, (algebraMap 𝓀[LV] 𝓀[N]).injective ?_⟩
  rw [map_pow, ← IsScalarTower.algebraMap_apply 𝓀[LT] 𝓀[LV] 𝓀[N], ha]

/-- **Kuhlmann, Lemma 7.32(b)** (finite case, `p`-group quotient): for a finite extension `L / K`
of a henselian valued field, `vL / v(L ∩ K^r)` is a `p`-group for `p = ringExpChar 𝓀[K]`. -/
theorem isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
        valueGroupSubgroup (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) L) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K L (AlgebraicClosure K)
  have hLN : L ≤ N := IntermediateField.le_normalClosure L
  have hfinN : FiniteDimensional K N := normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
  have hnormN : Normal K N := normalClosure.normal K L (AlgebraicClosure K)
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  let V : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteRamificationField K
  let LT : IntermediateField K (AlgebraicClosure K) := L ⊔ T
  let LV : IntermediateField K (AlgebraicClosure K) := L ⊔ V
  have hT₀V₀ : T₀ ≤ V₀ :=
    inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  have hTV : T ≤ V :=
    inf_le_inf_left N (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  have hT₀T : T₀ ≤ T := inf_le_inf_right _ hLN
  have hV₀V : V₀ ≤ V := inf_le_inf_right _ hLN
  have hLTLV : LT ≤ LV := sup_le_sup_left hTV L
  have hLVN : LV ≤ N := sup_le hLN inf_le_left
  have hV₀_eq : L ⊓ V = V₀ := by
    change L ⊓ (N ⊓ ValuativeRel.absoluteRamificationField K) =
      L ⊓ ValuativeRel.absoluteRamificationField K
    rw [← inf_assoc, inf_eq_left.mpr hLN]
  have hT₀_eq : L ⊓ T = T₀ := by
    change L ⊓ (N ⊓ ValuativeRel.absoluteInertiaField K) = L ⊓ ValuativeRel.absoluteInertiaField K
    rw [← inf_assoc, inf_eq_left.mpr hLN]
  have hgalT : IsGalois K T := ValuativeRel.isGalois_inf_of_normal_of_isGalois
  have hgalV : IsGalois K V := ValuativeRel.isGalois_inf_of_normal_of_isGalois
  have hfinT : FiniteDimensional K T := by
    let : Algebra T N :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T ≤ N)).toRingHom
    have : IsScalarTower K T N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K T N
  have hfinV : FiniteDimensional K V := by
    let : Algebra V N :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V ≤ N)).toRingHom
    have : IsScalarTower K V N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K V N
  have hfinLV : FiniteDimensional K LV := by
    let : Algebra LV N := RingHom.toAlgebra (IntermediateField.inclusion hLVN).toRingHom
    have : IsScalarTower K LV N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K LV N
  have hfin_LT_L :
      FiniteDimensional L (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) := by
    have hLTN : LT ≤ N := hLTLV.trans hLVN
    let : Algebra LT N := RingHom.toAlgebra (IntermediateField.inclusion hLTN).toRingHom
    have : IsScalarTower K LT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional K LT := Module.Finite.left K LT N
    let e : LT ≃ₐ[K] IntermediateField.extendScalars (le_sup_left : L ≤ LT) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) :=
      e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  have hfin_LV_L :
      FiniteDimensional L (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) := by
    let e : LV ≃ₐ[K] IntermediateField.extendScalars (le_sup_left : L ≤ LV) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) :=
      e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  have hnorm_LV_L : Normal L (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) :=
    (ValuativeRel.isGalois_sup_over_left L V).to_normal
  -- Galois diamonds: [LV : L] = [V : V₀] and [LT : L] = [T : T₀]
  have hdiam_V :
      Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) =
        Module.finrank V₀ (IntermediateField.extendScalars hV₀V) := by
    have hd := ValuativeRel.finrank_sup_eq_finrank_inf_of_isGalois L V
    refine hd.trans ?_
    let eBase : (L ⊓ V : IntermediateField K (AlgebraicClosure K)) ≃+* V₀ :=
      { toFun := fun x ↦ ⟨x.1, hV₀_eq ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hV₀_eq.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let eTop : IntermediateField.extendScalars (inf_le_right : L ⊓ V ≤ V) ≃+*
        IntermediateField.extendScalars hV₀V :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact Algebra.finrank_eq_of_equiv_equiv eBase eTop rfl
  have hdiam_T :
      Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) =
        Module.finrank T₀ (IntermediateField.extendScalars hT₀T) := by
    have hd := ValuativeRel.finrank_sup_eq_finrank_inf_of_isGalois L T
    refine hd.trans ?_
    let eBase : (L ⊓ T : IntermediateField K (AlgebraicClosure K)) ≃+* T₀ :=
      { toFun := fun x ↦ ⟨x.1, hT₀_eq ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hT₀_eq.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let eTop : IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T) ≃+*
        IntermediateField.extendScalars hT₀T :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact Algebra.finrank_eq_of_equiv_equiv eBase eTop rfl
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  let : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  let : Algebra L LT :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_left : L ≤ LT)).toRingHom
  let : Algebra L LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_left : L ≤ LV)).toRingHom
  let : Algebra V LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_right : V ≤ LV)).toRingHom
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext : ValuativeExtension V₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀L_ext : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLT_ext : ValuativeExtension L LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_ext : ValuativeExtension L LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hVLV_ext : ValuativeExtension V LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  -- Equations (7.20) and (7.21)
  have h720 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_tower_le_ramification
    (T₀ := T₀) (V₀ := V₀) (T := T) (V := V) hT₀V₀ hT₀T hV₀V hTV inf_le_right
    (residueField_inf_absoluteRamificationField_surjective L)
    (residueField_inf_absoluteRamificationField_surjective N)
  have h721 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_ramification
    (L := L) (LT := LT) (LV := LV) le_sup_left hLTLV (sup_le_sup_left inf_le_right L)
    (isPurelyInseparable_residueField_between_inertia_normal le_sup_right hLTLV hLVN)
  have hf_LT : Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) =
      inertiaDeg L LT :=
    finrank_eq_inertiaDeg_of_le_sup_inertia le_sup_left (sup_le_sup_left inf_le_right L)
  have hf_T : Module.finrank T₀ (IntermediateField.extendScalars hT₀T) = inertiaDeg T₀ T :=
    finrank_eq_inertiaDeg_of_le_absoluteInertia hT₀T inf_le_right
  have heq_e : ramificationIdx V₀ V = ramificationIdx L LV := by
    have : IsScalarTower K T₀ T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional T₀ T := Module.Finite.of_restrictScalars_finite K T₀ T
    have hf_pos : 0 < inertiaDeg T₀ T := inertiaDeg_pos (K := T₀) (L := T)
    have hf_eq : inertiaDeg L LT = inertiaDeg T₀ T := by rw [← hf_LT, hdiam_T, hf_T]
    have hprod : ramificationIdx V₀ V * inertiaDeg T₀ T =
        ramificationIdx L LV * inertiaDeg T₀ T := by
      rw [← h720, ← hdiam_V, h721, hf_eq]
    exact Nat.eq_of_mul_eq_mul_right hf_pos hprod
  have he_V₀L : ramificationIdx V₀ L = ramificationIdx V LV :=
    ramificationIdx_eq_of_diamond (V₀ := V₀) (L := L) (V := V) (LV := LV)
      inf_le_left hV₀V le_sup_left le_sup_right heq_e
  have hp_VLV := isPGroup_valueGroupQuotient_of_inf_absoluteRamificationField_le
    (N := N) (M := LV) le_sup_right hLVN
  have : IsScalarTower K V LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional V LV := Module.Finite.of_restrictScalars_finite K V LV
  have : Finite ((ValuativeRel.ValueGroupWithZero LV)ˣ ⧸ valueGroupSubgroup V LV) :=
    Nat.finite_of_card_ne_zero (ramificationIdx_ne_zero (K := V) (L := LV))
  obtain ⟨k, hk⟩ := exists_natCard_eq_pow_of_isPGroup (R := 𝓀[K]) (ringExpChar 𝓀[K]) hp_VLV
  have hk' : Nat.card ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V₀ L) =
      (ringExpChar 𝓀[K]) ^ k := by
    change ramificationIdx V₀ L = (ringExpChar 𝓀[K]) ^ k
    rw [he_V₀L]
    exact hk
  exact isPGroup_of_natCard_eq_pow (R := 𝓀[K]) (ringExpChar 𝓀[K]) hk'

/-- **Kuhlmann, Lemma 7.32(b)** (`v(L ∩ K^r)` is the relative `p'`-divisible hull of `vK` in `vL`):
for any algebraic extension `L / K` of a henselian valued field, `valueGroupSubgroup (L ∩ K^r) L`
equals `pPrimeDivisibleClosure (ringExpChar 𝓀[K]) (valueGroupSubgroup K L)`. -/
theorem valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K L := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField L
    letI : Algebra (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    valueGroupSubgroup (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L =
      ValuativeRel.pPrimeDivisibleClosure (ringExpChar 𝓀[K]) (valueGroupSubgroup K L) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  have hV₀L : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    let := ValuativeRel.absoluteRamificationFieldValuativeRel K
    have : ValuativeExtension (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) :=
      ValuativeExtension.of_comap _ _
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := V₀) u.1
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
    let xKr : ValuativeRel.absoluteRamificationField K := ⟨x.1, x.2.2⟩
    have hxKr0 : xKr ≠ 0 := fun h0 ↦
      hx0 (Subtype.ext (congrArg (Subtype.val : ValuativeRel.absoluteRamificationField K → _) h0))
    let γKr : (ValuativeRel.ValueGroupWithZero (AlgebraicClosure K))ˣ :=
      Units.map (mapValueGroupWithZero L (AlgebraicClosure K)).toMonoidHom
        (Units.map (mapValueGroupWithZero V₀ L).toMonoidHom u)
    have hγ_mem : γKr ∈ valueGroupSubgroup (ValuativeRel.absoluteRamificationField K)
        (AlgebraicClosure K) := by
      refine ⟨Units.mk0 (ValuativeRel.valuation _ xKr) ((Valuation.ne_zero_iff _).mpr hxKr0),
        Units.ext ?_⟩
      change mapValueGroupWithZero (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K)
          (ValuativeRel.valuation _ xKr) =
        mapValueGroupWithZero L (AlgebraicClosure K) (mapValueGroupWithZero V₀ L u.1)
      rw [mapValueGroupWithZero_valuation, ← hx, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation]
      rfl
    rw [valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure K] at hγ_mem
    obtain ⟨m, hm_pos, hm_cop, ⟨uK, huK⟩⟩ := hγ_mem
    refine ⟨m, hm_pos, hm_cop, ⟨uK, ?_⟩⟩
    apply Units.map_injective (f := (mapValueGroupWithZero L (AlgebraicClosure K)).toMonoidHom)
      (mapValueGroupWithZero_strictMono (A := L) (B := AlgebraicClosure K)).injective
    rw [map_pow]
    refine (Units.ext ?_).trans huK
    change mapValueGroupWithZero L (AlgebraicClosure K) (mapValueGroupWithZero K L uK.1) =
      mapValueGroupWithZero K (AlgebraicClosure K) uK.1
    exact congrArg (fun g : _ →*₀ _ ↦ g uK.1)
      (mapValueGroupWithZero_comp (K := K) (F := L) (L := AlgebraicClosure K))
  · rintro γ ⟨m, hm_pos, hm_cop, ⟨uK, huK⟩⟩
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := L) γ.1
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact γ.ne_zero hx.symm
    let L₀ : IntermediateField K (AlgebraicClosure K) :=
      IntermediateField.adjoin K ({x.1} : Set (AlgebraicClosure K))
    have hL₀L : L₀ ≤ L := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.2)
    have hfinL₀ : FiniteDimensional K L₀ :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x.1).isIntegral
    let V₀' : IntermediateField K (AlgebraicClosure K) :=
      L₀ ⊓ ValuativeRel.absoluteRamificationField K
    let := ValuativeRel.comap (algebraMap L₀ (AlgebraicClosure K))
    let := ValuativeRel.comap (algebraMap V₀' (AlgebraicClosure K))
    have hKL₀ : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
    let : Algebra V₀' L₀ :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀' ≤ L₀)).toRingHom
    have hV₀'L₀ : ValuativeExtension V₀' L₀ :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let : Algebra L₀ L := RingHom.toAlgebra (IntermediateField.inclusion hL₀L).toRingHom
    have : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hL₀L_ext : ValuativeExtension L₀ L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let : Algebra V₀' V₀ := RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_inf_right _ hL₀L : V₀' ≤ V₀)).toRingHom
    have hV₀'V₀ : ValuativeExtension V₀' V₀ :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let x₀ : L₀ := ⟨x.1, IntermediateField.mem_adjoin_simple_self K x.1⟩
    have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (congrArg (Subtype.val : L₀ → _) h0))
    let γ₀ : (ValuativeRel.ValueGroupWithZero L₀)ˣ :=
      Units.mk0 (ValuativeRel.valuation L₀ x₀) ((Valuation.ne_zero_iff _).mpr hx₀0)
    have hγ₀_map : Units.map (mapValueGroupWithZero L₀ L).toMonoidHom γ₀ = γ := by
      apply Units.ext
      change mapValueGroupWithZero L₀ L (ValuativeRel.valuation L₀ x₀) = γ.1
      rw [mapValueGroupWithZero_valuation]
      exact hx
    have hp :=
      isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional L₀
    let q : (ValuativeRel.ValueGroupWithZero L₀)ˣ ⧸ valueGroupSubgroup V₀' L₀ :=
      QuotientGroup.mk γ₀
    obtain ⟨k, hk⟩ := hp q
    have hqm : q ^ m = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have hKL₀_mem : γ₀ ^ m = Units.map (mapValueGroupWithZero K L₀).toMonoidHom uK := by
        apply Units.map_injective (f := (mapValueGroupWithZero L₀ L).toMonoidHom)
          (mapValueGroupWithZero_strictMono (A := L₀) (B := L)).injective
        rw [map_pow, hγ₀_map, ← huK]
        apply Units.ext
        change mapValueGroupWithZero K L uK.1 =
          mapValueGroupWithZero L₀ L (mapValueGroupWithZero K L₀ uK.1)
        exact (congrArg (fun g : _ →*₀ _ ↦ g uK.1)
          (mapValueGroupWithZero_comp (K := K) (F := L₀) (L := L))).symm
      have hKV₀' : ValuativeExtension K V₀' := valuativeExtension_of_intermediateField V₀'
      have : IsScalarTower K V₀' L₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      refine ⟨Units.map (mapValueGroupWithZero K V₀').toMonoidHom uK, ?_⟩
      rw [hKL₀_mem]
      apply Units.ext
      change mapValueGroupWithZero V₀' L₀ (mapValueGroupWithZero K V₀' uK.1) =
        mapValueGroupWithZero K L₀ uK.1
      exact congrArg (fun g : _ →*₀ _ ↦ g uK.1)
        (mapValueGroupWithZero_comp (K := K) (F := V₀') (L := L₀))
    have hq1 : q = 1 := by
      have hcop_pow : Nat.Coprime m ((ringExpChar 𝓀[K]) ^ k) := hm_cop.pow_right k
      have hdvd1 : orderOf q ∣ m := orderOf_dvd_of_pow_eq_one hqm
      have hdvd2 : orderOf q ∣ (ringExpChar 𝓀[K]) ^ k := orderOf_dvd_of_pow_eq_one hk
      have hord1 : orderOf q = 1 := Nat.eq_one_of_dvd_coprimes hcop_pow hdvd1 hdvd2
      exact orderOf_eq_one_iff.mp hord1
    obtain ⟨v', hv'⟩ := (QuotientGroup.eq_one_iff γ₀).mp hq1
    refine ⟨Units.map (mapValueGroupWithZero V₀' V₀).toMonoidHom v', ?_⟩
    rw [← hγ₀_map, ← hv']
    apply Units.ext
    obtain ⟨b, hb⟩ := ValuativeRel.valuation_surjective (K := V₀') v'.1
    change mapValueGroupWithZero V₀ L (mapValueGroupWithZero V₀' V₀ v'.1) =
      mapValueGroupWithZero L₀ L (mapValueGroupWithZero V₀' L₀ v'.1)
    rw [← hb, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
    rfl

/-- **Kuhlmann, Lemma 7.32(b)** (`[L ∩ K^r : L ∩ K^i] = e₀`): for a finite extension `L / K` of a
henselian valued field with `e(L / K) = p ^ μ * e₀` and `Nat.Coprime e₀ p` (where
`p = ringExpChar 𝓀[K]`), we have `[L ∩ K^r : L ∩ K^i] = e₀`. -/
theorem finrank_inf_absoluteRamificationField_over_inertia_eq
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    {μ e₀ : ℕ}
    (he :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      haveI : ValuativeExtension K L := by
        have := ValuativeRel.absoluteValuativeExtension K
        exact valuativeExtension_of_intermediateField L
      ramificationIdx K L = (ringExpChar 𝓀[K]) ^ μ * e₀)
    (hcop : Nat.Coprime e₀ (ringExpChar 𝓀[K])) :
    Module.finrank
        (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))
        (IntermediateField.extendScalars
          (inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))) =
      e₀ := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  have hT₀V₀ : T₀ ≤ V₀ :=
    inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  let V₀_T₀ := IntermediateField.extendScalars hT₀V₀
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀_T₀ (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKV₀ : ValuativeExtension K V₀ := valuativeExtension_of_intermediateField V₀
  have hT₀V₀_ext : ValuativeExtension T₀ V₀_T₀ := valuativeExtension_extendScalars hT₀V₀
  let : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  have : IsScalarTower K T₀ V₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K V₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀V₀' : ValuativeExtension T₀ V₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀L : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hfinV₀ : FiniteDimensional K V₀ := Module.Finite.left K V₀ L
  have hfin_V₀T₀ : FiniteDimensional T₀ V₀_T₀ := by
    let e : V₀ ≃ₐ[K] V₀_T₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K V₀_T₀ := e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K T₀ V₀_T₀
  have h729 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField
    hT₀V₀ inf_le_right
  let eV : V₀_T₀ ≃+* V₀ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvV : ∀ x y : V₀_T₀, eV x ≤ᵥ eV y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have he_V := @ramificationIdx_eq_of_ringEquiv T₀ V₀_T₀ T₀ V₀ _ _ _ _ _ _ _ _ _ _ hT₀V₀_ext
    hT₀V₀' (RingEquiv.refl T₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf_V := @inertiaDeg_eq_of_ringEquiv T₀ V₀_T₀ T₀ V₀ _ _ _ _ _ _ _ _ _ _ hT₀V₀_ext
    hT₀V₀' (RingEquiv.refl T₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf1 : inertiaDeg T₀ V₀ = 1 :=
    inertiaDeg_eq_one_of_surjective (residueField_inf_absoluteRamificationField_surjective L)
  have heT₀1 : ramificationIdx K T₀ = 1 :=
    ramificationIdx_eq_one_iff.mpr (mapValueGroupWithZero_inf_absoluteInertiaField_surjective L)
  have he_T₀V₀ : ramificationIdx T₀ V₀ = ramificationIdx K V₀ := by
    have hmul := ramificationIdx_mul_ramificationIdx (K := K) (F := T₀) (L := V₀)
    rw [heT₀1, one_mul] at hmul
    exact hmul
  have hp_V₀L :=
    isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional L
  have : FiniteDimensional V₀ L := Module.Finite.of_restrictScalars_finite K V₀ L
  have : Finite ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V₀ L) :=
    Nat.finite_of_card_ne_zero (ramificationIdx_ne_zero (K := V₀) (L := L))
  obtain ⟨k, hk⟩ := exists_natCard_eq_pow_of_isPGroup (R := 𝓀[K]) (ringExpChar 𝓀[K]) hp_V₀L
  have hcop_V₀ : Nat.Coprime (ramificationIdx K V₀) (ringExpChar 𝓀[K]) := by
    have h1 := coprime_ramificationIdx_of_le_absoluteRamificationField
      (K₀ := T₀) (K₁ := V₀) hT₀V₀ inf_le_right
    exact (he_T₀V₀ ▸ he_V ▸ h1)
  have hmul_L : ramificationIdx K V₀ * (ringExpChar 𝓀[K]) ^ k =
      (ringExpChar 𝓀[K]) ^ μ * e₀ := by
    have hmul := ramificationIdx_mul_ramificationIdx (K := K) (F := V₀) (L := L)
    rw [he] at hmul
    change ramificationIdx V₀ L = (ringExpChar 𝓀[K]) ^ k at hk
    rw [hk] at hmul
    exact hmul
  have hdvd1 : ramificationIdx K V₀ ∣ e₀ :=
    (hcop_V₀.pow_right μ).dvd_of_dvd_mul_left ⟨(ringExpChar 𝓀[K]) ^ k, hmul_L.symm⟩
  have hdvd2 : e₀ ∣ ramificationIdx K V₀ :=
    (hcop.pow_right k).dvd_of_dvd_mul_right ⟨(ringExpChar 𝓀[K]) ^ μ, by rw [hmul_L, mul_comm]⟩
  have he_V₀ : ramificationIdx K V₀ = e₀ := Nat.dvd_antisymm hdvd1 hdvd2
  exact h729.trans (by rw [he_V, hf_V, hf1, mul_one, he_T₀V₀, he_V₀])

end RamificationIntersection

end ValuativeExtension
