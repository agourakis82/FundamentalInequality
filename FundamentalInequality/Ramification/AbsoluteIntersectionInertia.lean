/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.AbsoluteIntersectionHelpers
public import Mathlib.FieldTheory.SeparableDegree

/-!
# Intersection with the absolute inertia field (Kuhlmann, Lemma 7.32(a))

Let `(K, v)` be a henselian valued field with absolute inertia field `K^i` inside
`AlgebraicClosure K`, and let `L : IntermediateField K (AlgebraicClosure K)` be an algebraic
extension (not necessarily normal, separable, or finite). Writing `T₀ = L ⊓ K^i`, this file
proves **Kuhlmann, Lemma 7.32(a)**:

* `ValuativeExtension.mapValueGroupWithZero_inf_absoluteInertiaField_surjective` :
  `v(L ∩ K^i) = vK` (arbitrary algebraic `L`).
* `ValuativeExtension.isSeparable_residueField_inf_absoluteInertiaField` :
  `𝓀[L ∩ K^i] / 𝓀[K]` is separable (arbitrary algebraic `L`).
* `ValuativeExtension.fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure` :
  `𝓀[L ∩ K^i]` is the relative separable-algebraic closure of `𝓀[K]` in `𝓀[L]` (arbitrary
  algebraic `L`).
* `ValuativeExtension.isPurelyInseparable_residueField_over_inf_absoluteInertiaField` :
  `𝓀[L] / 𝓀[L ∩ K^i]` is purely inseparable (arbitrary algebraic `L`).
* `ValuativeExtension.finrank_inf_absoluteInertiaField_eq_finSepDegree` :
  for finite `L / K`, `[L ∩ K^i : K] = Field.finSepDegree 𝓀[K] 𝓀[L]`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32(a).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

section PrivateHelpers

/-- Subextension of a purely inseparable extension is purely inseparable. -/
private theorem isPurelyInseparable_left {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (h : IsPurelyInseparable A C) : IsPurelyInseparable A B := by
  rw [isPurelyInseparable_iff_pow_mem A (ringExpChar A)]
  intro x
  obtain ⟨n, a, ha⟩ := (isPurelyInseparable_iff_pow_mem A (ringExpChar A)).mp h (algebraMap B C x)
  refine ⟨n, a, (algebraMap B C).injective ?_⟩
  rw [map_pow, ← IsScalarTower.algebraMap_apply A B C, ha]

/-- Diamond criterion for pure inseparability via `Field.finSepDegree`. -/
private theorem isPurelyInseparable_of_finSepDegree_diamond
    {k₀ k₁ k₂ k₃ : Type*} [Field k₀] [Field k₁] [Field k₂] [Field k₃]
    [Algebra k₀ k₁] [Algebra k₀ k₂] [Algebra k₀ k₃] [Algebra k₁ k₃] [Algebra k₂ k₃]
    [IsScalarTower k₀ k₁ k₃] [IsScalarTower k₀ k₂ k₃]
    [FiniteDimensional k₀ k₁] [FiniteDimensional k₀ k₂] [FiniteDimensional k₀ k₃]
    [Algebra.IsSeparable k₀ k₁]
    (h13 : Field.finSepDegree k₁ k₃ = 1)
    (h23 : Field.finSepDegree k₂ k₃ = Module.finrank k₀ k₁) :
    IsPurelyInseparable k₀ k₂ := by
  have : FiniteDimensional k₁ k₃ := Module.Finite.of_restrictScalars_finite k₀ k₁ k₃
  have : FiniteDimensional k₂ k₃ := Module.Finite.of_restrictScalars_finite k₀ k₂ k₃
  have : Algebra.IsAlgebraic k₁ k₃ := Algebra.IsAlgebraic.of_finite k₁ k₃
  have : Algebra.IsAlgebraic k₂ k₃ := Algebra.IsAlgebraic.of_finite k₂ k₃
  have hmul1 := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k₀ k₁ k₃
  have hmul2 := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k₀ k₂ k₃
  rw [Field.finSepDegree_eq_finrank_of_isSeparable k₀ k₁, h13, mul_one] at hmul1
  rw [h23] at hmul2
  have hpos : 0 < Module.finrank k₀ k₁ := Module.finrank_pos
  have h1 : Field.finSepDegree k₀ k₂ = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (by rw [hmul2, ← hmul1, one_mul])
  exact (isPurelyInseparable_iff_finSepDegree_eq_one k₀ k₂).mpr h1

/-- Transporting `IsPurelyInseparable` along commuting ring equivalences. -/
private theorem isPurelyInseparable_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : (algebraMap A' B').comp eA.toRingHom = eB.toRingHom.comp (algebraMap A B))
    (hpi : IsPurelyInseparable A B) : IsPurelyInseparable A' B' := by
  have hp : ringExpChar A' = ringExpChar A := by
    have : ExpChar A' (ringExpChar A) :=
      expChar_of_injective_ringHom (f := eA.toRingHom) eA.injective (ringExpChar A)
    exact ringExpChar.eq A' (ringExpChar A)
  rw [isPurelyInseparable_iff_pow_mem A' (ringExpChar A')]
  intro x
  obtain ⟨n, a, ha⟩ := (isPurelyInseparable_iff_pow_mem A (ringExpChar A)).mp hpi (eB.symm x)
  refine ⟨n, eA a, ?_⟩
  have h1 : algebraMap A' B' (eA a) = eB (algebraMap A B a) := RingHom.congr_fun hcomm a
  rw [hp, h1, ha, map_pow, eB.apply_symm_apply]

/-- Transporting `Algebra.IsSeparable` along commuting ring equivalences. -/
private theorem isSeparable_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : (algebraMap A' B').comp eA.toRingHom = eB.toRingHom.comp (algebraMap A B))
    (hsep : Algebra.IsSeparable A B) : Algebra.IsSeparable A' B' := by
  refine ⟨fun x ↦ ?_⟩
  have hx := hsep.isSeparable A (eB.symm x)
  have hmap : ((minpoly A (eB.symm x)).map eA.toRingHom).Separable := Polynomial.Separable.map hx
  have hdvd : minpoly A' x ∣ (minpoly A (eB.symm x)).map eA.toRingHom := by
    apply minpoly.dvd
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm]
    have h0 : Polynomial.eval₂ (eB.toRingHom.comp (algebraMap A B)) (eB.toRingHom (eB.symm x))
        (minpoly A (eB.symm x)) = 0 := by
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    simpa [RingEquiv.apply_symm_apply] using h0
  exact hmap.of_dvd hdvd

/-- Residue-field equivalence induced by a valuation-preserving ring equivalence. -/
private noncomputable def residueFieldEquivOfRingEquiv {A A' : Type*}
    [Field A] [Field A'] [ValuativeRel A] [ValuativeRel A']
    (e : A ≃+* A') (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y) : 𝓀[A] ≃+* 𝓀[A'] := by
  let eO : 𝒪[A] ≃+* 𝒪[A'] :=
    { toFun := fun x ↦ ⟨e x.1, by
        change ValuativeRel.valuation A' (e x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A'), ← (ValuativeRel.valuation A').vle_iff_le,
          ← map_one e, hv, (ValuativeRel.valuation A).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨e.symm x.1, by
        change ValuativeRel.valuation A (e.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A), ← (ValuativeRel.valuation A).vle_iff_le,
          ← hv, map_one, e.apply_symm_apply, (ValuativeRel.valuation A').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  have : IsLocalHom eO.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eO.symm.toRingHom⟩
  exact IsLocalRing.ResidueField.mapEquiv eO

private theorem residueFieldEquivOfRingEquiv_comp {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel A'] [ValuativeRel B']
    [ValuativeExtension A B] [ValuativeExtension A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y) (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    (algebraMap 𝓀[A'] 𝓀[B']).comp (residueFieldEquivOfRingEquiv eA hvA).toRingHom =
      (residueFieldEquivOfRingEquiv eB hvB).toRingHom.comp (algebraMap 𝓀[A] 𝓀[B]) := by
  ext ζ
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
  change algebraMap 𝓀[A'] 𝓀[B']
      (IsLocalRing.ResidueField.map _ (IsLocalRing.residue 𝒪[A] a)) =
    IsLocalRing.ResidueField.map _ (algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] a))
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue,
    IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue]
  congr 1
  exact Subtype.ext (hcomm a.1).symm

/-- For a henselian base `F`, a normal extension `Ω / F`, and any finite intermediate field
`E ≤ inertiaField F Ω`, we have `[E : F] = inertiaDeg F E` and `𝓀[E] / 𝓀[F]` is separable. -/
private theorem finrank_eq_inertiaDeg_and_isSeparable_of_le_inertiaField_base
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
    [ValuativeRel F] [ValuativeRel Ω] [ValuativeExtension F Ω] [ValuativeRel.IsHenselian F]
    (E : IntermediateField F Ω) [FiniteDimensional F E]
    (hE : E ≤ ValuativeRel.inertiaField F (L := Ω)) :
    letI := ValuativeRel.comap (algebraMap E Ω)
    haveI : ValuativeExtension F E := valuativeExtension_of_intermediateField E
    Module.finrank F E = inertiaDeg F E ∧ Algebra.IsSeparable 𝓀[F] 𝓀[E] := by
  let := ValuativeRel.comap (algebraMap E Ω)
  have hFE : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  constructor
  · have hZ : ValuativeRel.decompositionField F (L := Ω) ≤ (⊥ : IntermediateField F Ω) := by
      rw [ValuativeRel.decompositionField_eq_bot_of_isHenselian]
    let Ebot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField F Ω) ≤ E)
    have hfin_bot : FiniteDimensional (⊥ : IntermediateField F Ω) Ebot := by
      let eAlg : E ≃ₐ[F] Ebot :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      have : FiniteDimensional F Ebot := eAlg.toLinearEquiv.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite F _ _
    have h1 := finrank_eq_inertiaDeg_of_le_inertiaField (K := F) (L := Ω) hZ bot_le hE
    let eBot : (⊥ : IntermediateField F Ω) ≃+* F := (IntermediateField.botEquiv F Ω).toRingEquiv
    let eTop : Ebot ≃+* E :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have hcomm : ∀ a : (⊥ : IntermediateField F Ω),
        eTop (algebraMap (⊥ : IntermediateField F Ω) Ebot a) = algebraMap F E (eBot a) := by
      intro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      apply Subtype.ext
      change algebraMap F Ω c = algebraMap F Ω (eBot ⟨algebraMap F Ω c, _⟩)
      congr 1
      exact ((IntermediateField.botEquiv F Ω).commutes c).symm
    have hfin_eq : Module.finrank (⊥ : IntermediateField F Ω) Ebot = Module.finrank F E :=
      Algebra.finrank_eq_of_equiv_equiv eBot eTop (RingHom.ext fun a ↦ (hcomm a).symm)
    let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField F Ω) Ω)
    let := ValuativeRel.comap (algebraMap Ebot Ω)
    have : ValuativeExtension (⊥ : IntermediateField F Ω) Ebot :=
      valuativeExtension_extendScalars bot_le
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
    have hf_eq : inertiaDeg (⊥ : IntermediateField F Ω) Ebot = inertiaDeg F E :=
      Algebra.finrank_eq_of_equiv_equiv
        (residueFieldEquivOfRingEquiv eBot hvBot) (residueFieldEquivOfRingEquiv eTop hvTop)
        (residueFieldEquivOfRingEquiv_comp eBot eTop hvBot hvTop hcomm)
    rw [← hfin_eq, ← hf_eq]
    exact h1
  · let Ti := ValuativeRel.inertiaField F (L := Ω)
    let := ValuativeRel.comap (algebraMap Ti Ω)
    have : ValuativeExtension F Ti := valuativeExtension_of_intermediateField Ti
    let : Algebra E Ti := RingHom.toAlgebra (IntermediateField.inclusion hE).toRingHom
    have : IsScalarTower F E Ti := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : ValuativeExtension E Ti :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hsep_Ti : Algebra.IsSeparable 𝓀[F] 𝓀[Ti] :=
      isSeparable_residueField_inertiaField (K := F) (L := Ω)
    refine ⟨fun x ↦ ?_⟩
    have hx : IsSeparable 𝓀[F] ((IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Ti]) x) :=
      hsep_Ti.isSeparable 𝓀[F] (algebraMap 𝓀[E] 𝓀[Ti] x)
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Ti])
      (algebraMap 𝓀[E] 𝓀[Ti]).injective] at hx

end PrivateHelpers

section InertiaIntersection

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Lemma 7.32(a)** (`v(L ∩ K^i) = vK`): for any algebraic extension `L / K` of a
henselian valued field, the value-group map `vK → v(L ∩ K^i)` is surjective. -/
theorem mapValueGroupWithZero_inf_absoluteInertiaField_surjective
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    Function.Surjective (mapValueGroupWithZero K
      (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  let : Algebra T₀ (ValuativeRel.absoluteInertiaField K) :=
    RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_right : T₀ ≤ ValuativeRel.absoluteInertiaField K)).toRingHom
  have : IsScalarTower K T₀ (ValuativeRel.absoluteInertiaField K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀Ki : ValuativeExtension T₀ (ValuativeRel.absoluteInertiaField K) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  intro γ
  obtain ⟨δ, hδ⟩ := mapValueGroupWithZero_absoluteInertiaField_surjective K
    (mapValueGroupWithZero T₀ (ValuativeRel.absoluteInertiaField K) γ)
  refine ⟨δ, (mapValueGroupWithZero_strictMono (A := T₀)
    (B := ValuativeRel.absoluteInertiaField K)).injective ?_⟩
  rw [← hδ]
  exact congrArg (fun f : _ →*₀ _ ↦ f δ)
    (mapValueGroupWithZero_comp (K := K) (F := T₀) (L := ValuativeRel.absoluteInertiaField K))

/-- Separability of the residue field extension for any subextension `K₀ ≤ K₁ ≤ K^i`. -/
private theorem isSeparable_residueField_of_le_absoluteInertiaField
    {K₀ K₁ : IntermediateField K (AlgebraicClosure K)}
    (h01 : K₀ ≤ K₁) (hK₁ : K₁ ≤ ValuativeRel.absoluteInertiaField K) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars h01) (AlgebraicClosure K))
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
      valuativeExtension_extendScalars h01
    Algebra.IsSeparable 𝓀[K₀] 𝓀[IntermediateField.extendScalars h01] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap E₁ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have hKK₀ : ValuativeExtension K K₀ := valuativeExtension_of_intermediateField K₀
  have hK₀E₁ : ValuativeExtension K₀ E₁ := valuativeExtension_extendScalars h01
  have hKE₁ : ValuativeExtension K E₁ := ValuativeExtension.comp (K := K) (F := K₀) (L := E₁)
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  let : Algebra E₁ (ValuativeRel.absoluteInertiaField K) :=
    RingHom.toAlgebra (IntermediateField.inclusion hK₁).toRingHom
  have : IsScalarTower K E₁ (ValuativeRel.absoluteInertiaField K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hE₁Ki : ValuativeExtension E₁ (ValuativeRel.absoluteInertiaField K) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] :=
    isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
  have hsep_K_E₁ : Algebra.IsSeparable 𝓀[K] 𝓀[E₁] := by
    refine ⟨fun x ↦ ?_⟩
    have hx : IsSeparable 𝓀[K]
        ((IsScalarTower.toAlgHom 𝓀[K] 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K]) x) :=
      hsep_Ki.isSeparable 𝓀[K] (algebraMap 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K] x)
    rwa [IsSeparable, minpoly.algHom_eq
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K])
      (algebraMap 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K]).injective] at hx
  exact ⟨fun x ↦ IsSeparable.tower_top 𝓀[K₀] (hsep_K_E₁.isSeparable 𝓀[K] x)⟩

/-- **Kuhlmann, Lemma 7.32(a)** (separability of `𝓀[L ∩ K^i] / 𝓀[K]`): for any algebraic
extension `L / K` of a henselian valued field, `𝓀[L ∩ K^i]` is separable over `𝓀[K]`. -/
theorem isSeparable_residueField_inf_absoluteInertiaField
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    Algebra.IsSeparable 𝓀[K]
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  let : Algebra T₀ (ValuativeRel.absoluteInertiaField K) :=
    RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_right : T₀ ≤ ValuativeRel.absoluteInertiaField K)).toRingHom
  have : IsScalarTower K T₀ (ValuativeRel.absoluteInertiaField K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀Ki : ValuativeExtension T₀ (ValuativeRel.absoluteInertiaField K) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] :=
    isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
  refine ⟨fun x ↦ ?_⟩
  have hx : IsSeparable 𝓀[K]
      ((IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K]) x) :=
    hsep_Ki.isSeparable 𝓀[K] (algebraMap 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K] x)
  rwa [IsSeparable, minpoly.algHom_eq
    (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K])
    (algebraMap 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K]).injective] at hx

/-- For a normal extension `N` of `K` inside `AlgebraicClosure K` and any intermediate field
`N ⊓ K^i ≤ M ≤ N`, the residue field extension `𝓀[M] / 𝓀[N ⊓ K^i]` is purely inseparable. -/
private theorem isPurelyInseparable_residueField_of_inf_absoluteInertiaField_le
    {N M : IntermediateField K (AlgebraicClosure K)} [Normal K N]
    (hTM : N ⊓ ValuativeRel.absoluteInertiaField K ≤ M) (hMN : M ≤ N) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (N ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars hTM) (AlgebraicClosure K))
    haveI : ValuativeExtension
        (N ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))
        (IntermediateField.extendScalars hTM) :=
      valuativeExtension_extendScalars hTM
    IsPurelyInseparable
      𝓀[(N ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[IntermediateField.extendScalars hTM] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  let MT := IntermediateField.extendScalars hTM
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap MT (AlgebraicClosure K))
  have hTM_ext : ValuativeExtension T MT := valuativeExtension_extendScalars hTM
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  have hKN : ValuativeExtension K N := valuativeExtension_of_intermediateField N
  let TN : IntermediateField K N := ValuativeRel.inertiaField K (L := N)
  let := ValuativeRel.comap (algebraMap TN N)
  have hTNN : ValuativeExtension TN N := ValuativeExtension.of_comap TN N
  have hlift : T = IntermediateField.lift TN := by
    change N ⊓ ValuativeRel.absoluteInertiaField K = IntermediateField.lift TN
    rw [inf_comm]
    exact ValuativeRel.absoluteInertiaField_inf_eq_lift N
  have hpi_N : IsPurelyInseparable 𝓀[TN] 𝓀[N] :=
    isPurelyInseparable_residueField_inertiaField (K := K) (L := N)
  let eT : TN ≃+* T :=
    { toFun := fun x ↦ ⟨x.1.1, hlift ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, by
        have hx : x.1 ∈ IntermediateField.lift TN := hlift ▸ x.2
        obtain ⟨y, hy, hyx⟩ := hx
        exact (Subtype.ext hyx : y = ⟨x.1, x.2.1⟩) ▸ hy⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hvT : ∀ x y : TN, eT x ≤ᵥ eT y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  let : Algebra T N := RingHom.toAlgebra (IntermediateField.inclusion
    (inf_le_left : T ≤ N)).toRingHom
  let : Algebra MT N := RingHom.toAlgebra (IntermediateField.inclusion hMN).toRingHom
  have : IsScalarTower T MT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hTN_ext : ValuativeExtension T N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hMTN : ValuativeExtension MT N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hpi_T_N : IsPurelyInseparable 𝓀[T] 𝓀[N] :=
    isPurelyInseparable_of_ringEquiv
      (residueFieldEquivOfRingEquiv eT hvT)
      (residueFieldEquivOfRingEquiv (RingEquiv.refl N) (fun _ _ ↦ Iff.rfl))
      (residueFieldEquivOfRingEquiv_comp eT (RingEquiv.refl N) hvT (fun _ _ ↦ Iff.rfl)
        (fun _ ↦ rfl))
      hpi_N
  exact isPurelyInseparable_left (C := 𝓀[N]) hpi_T_N

/-- Helper for Lemma 7.32(a): for finite `L ≤ M ≤ L ⊔ K^i`,
`Field.finSepDegree 𝓀[L] 𝓀[M] = [M : L]`. -/
private theorem finSepDegree_residueField_eq_finrank_of_le_sup_inertia
    {L M : IntermediateField K (AlgebraicClosure K)}
    (hLM : L ≤ M) (hMLi : M ≤ L ⊔ ValuativeRel.absoluteInertiaField K)
    [FiniteDimensional L (IntermediateField.extendScalars hLM)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
    letI : Algebra L M := RingHom.toAlgebra (IntermediateField.inclusion hLM).toRingHom
    haveI : ValuativeExtension L M :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Field.finSepDegree 𝓀[L] 𝓀[M] =
      Module.finrank L (IntermediateField.extendScalars hLM) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let M_L := IntermediateField.extendScalars hLM
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M_L (AlgebraicClosure K))
  let : Algebra L M := RingHom.toAlgebra (IntermediateField.inclusion hLM).toRingHom
  have hLM_ext : ValuativeExtension L M :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  have hL_hens : ValuativeRel.IsHenselian L :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := L)
  have : Normal L (AlgebraicClosure K) := Normal.tower_top_of_normal K L (AlgebraicClosure K)
  have hM_le_Li : M_L ≤ ValuativeRel.inertiaField L (L := AlgebraicClosure K) := by
    intro x hx
    have hx' : x ∈ L ⊔ ValuativeRel.absoluteInertiaField K := hMLi hx
    rw [← ValuativeRel.inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField L] at hx'
    exact hx'
  obtain ⟨hdeg, hsep⟩ := finrank_eq_inertiaDeg_and_isSeparable_of_le_inertiaField_base M_L hM_le_Li
  have hL_M : ValuativeExtension L M_L := valuativeExtension_of_intermediateField M_L
  let eM : M_L ≃+* M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvM : ∀ x y : M_L, eM x ≤ᵥ eM y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have hcomm := residueFieldEquivOfRingEquiv_comp (RingEquiv.refl L) eM (fun _ _ ↦ Iff.rfl) hvM
    (fun _ ↦ rfl)
  have hsep' : Algebra.IsSeparable 𝓀[L] 𝓀[M] :=
    isSeparable_of_ringEquiv
      (residueFieldEquivOfRingEquiv (RingEquiv.refl L) (fun _ _ ↦ Iff.rfl))
      (residueFieldEquivOfRingEquiv eM hvM) hcomm hsep
  rw [Field.finSepDegree_eq_finrank_of_isSeparable 𝓀[L] 𝓀[M], hdeg]
  exact (Algebra.finrank_eq_of_equiv_equiv
    (residueFieldEquivOfRingEquiv (RingEquiv.refl L) (fun _ _ ↦ Iff.rfl))
    (residueFieldEquivOfRingEquiv eM hvM) hcomm).symm

/-- Helper for Lemma 7.32(a): for normal `N` and `T = N ⊓ K^i ≤ M ≤ N`,
`Field.finSepDegree 𝓀[T] 𝓀[M] = 1`. -/
private theorem finSepDegree_residueField_eq_one_of_inf_le_normal
    {N M : IntermediateField K (AlgebraicClosure K)} [Normal K N]
    (hTM : N ⊓ ValuativeRel.absoluteInertiaField K ≤ M) (hMN : M ≤ N) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (N ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
    letI : Algebra (N ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) M :=
      RingHom.toAlgebra (IntermediateField.inclusion hTM).toRingHom
    haveI : ValuativeExtension (N ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) M :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Field.finSepDegree
        𝓀[(N ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
        𝓀[M] = 1 := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  let M_T := IntermediateField.extendScalars hTM
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M_T (AlgebraicClosure K))
  let : Algebra T M := RingHom.toAlgebra (IntermediateField.inclusion hTM).toRingHom
  have hTM_ext : ValuativeExtension T M :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT_MT : ValuativeExtension T M_T := valuativeExtension_extendScalars hTM
  have hpi : IsPurelyInseparable 𝓀[T] 𝓀[M_T] :=
    isPurelyInseparable_residueField_of_inf_absoluteInertiaField_le hTM hMN
  let eM : M_T ≃+* M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvM : ∀ x y : M_T, eM x ≤ᵥ eM y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have hpi' : IsPurelyInseparable 𝓀[T] 𝓀[M] :=
    isPurelyInseparable_of_ringEquiv
      (residueFieldEquivOfRingEquiv (RingEquiv.refl T) (fun _ _ ↦ Iff.rfl))
      (residueFieldEquivOfRingEquiv eM hvM)
      (residueFieldEquivOfRingEquiv_comp (RingEquiv.refl T) eM (fun _ _ ↦ Iff.rfl) hvM
        (fun _ ↦ rfl))
      hpi
  exact IsPurelyInseparable.finSepDegree_eq_one 𝓀[T] 𝓀[M]

/-- Helper for Lemma 7.32(a): for `T₀ ≤ T ≤ K^i` with `FiniteDimensional K T`,
`[T : T₀] = inertiaDeg T₀ T` and `𝓀[T] / 𝓀[T₀]` is separable. -/
private theorem finrank_eq_inertiaDeg_and_isSeparable_of_le_absoluteInertiaField
    {T₀ T : IntermediateField K (AlgebraicClosure K)}
    (hT₀T : T₀ ≤ T) (hT : T ≤ ValuativeRel.absoluteInertiaField K)
    [FiniteDimensional K T] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
    letI : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
    haveI : ValuativeExtension T₀ T :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank T₀ (IntermediateField.extendScalars hT₀T) = inertiaDeg T₀ T ∧
      Algebra.IsSeparable 𝓀[T₀] 𝓀[T] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T_T₀ := IntermediateField.extendScalars hT₀T
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T_T₀ (AlgebraicClosure K))
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀_T' : ValuativeExtension T₀ T_T₀ := valuativeExtension_extendScalars hT₀T
  have hfin : FiniteDimensional T₀ T_T₀ := by
    let e : T ≃ₐ[K] T_T₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K T_T₀ := e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K T₀ T_T₀
  have hZ : ValuativeRel.decompositionField K (L := AlgebraicClosure K) ≤ T₀ := by
    rw [ValuativeRel.decompositionField_algebraicClosure_eq_bot K]; exact bot_le
  have hdeg : Module.finrank T₀ T_T₀ = inertiaDeg T₀ T_T₀ :=
    finrank_eq_inertiaDeg_of_le_inertiaField (K := K) (L := AlgebraicClosure K) hZ hT₀T hT
  have hsep : Algebra.IsSeparable 𝓀[T₀] 𝓀[T_T₀] :=
    isSeparable_residueField_of_le_absoluteInertiaField hT₀T hT
  let eT : T_T₀ ≃+* T :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvT : ∀ x y : T_T₀, eT x ≤ᵥ eT y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have hcomm := residueFieldEquivOfRingEquiv_comp (RingEquiv.refl T₀) eT (fun _ _ ↦ Iff.rfl) hvT
    (fun _ ↦ rfl)
  refine ⟨hdeg.trans (Algebra.finrank_eq_of_equiv_equiv
    (residueFieldEquivOfRingEquiv (RingEquiv.refl T₀) (fun _ _ ↦ Iff.rfl))
    (residueFieldEquivOfRingEquiv eT hvT) hcomm), ?_⟩
  exact isSeparable_of_ringEquiv
    (residueFieldEquivOfRingEquiv (RingEquiv.refl T₀) (fun _ _ ↦ Iff.rfl))
    (residueFieldEquivOfRingEquiv eT hvT) hcomm hsep

/-- Helper for Lemma 7.32(a): Galois diamond degree equality for `L` and `N ⊓ K^i` where
`N = normalClosure K L K̃`. -/
private theorem finrank_sup_inf_normalClosure_eq
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    let N : IntermediateField K (AlgebraicClosure K) :=
      IntermediateField.normalClosure K L (AlgebraicClosure K)
    let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
    let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
    have hT₀T : T₀ ≤ T := by
      have hLN : L ≤ N := IntermediateField.le_normalClosure L
      exact inf_le_inf_right _ hLN
    Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ T)) =
      Module.finrank T₀ (IntermediateField.extendScalars hT₀T) := by
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K L (AlgebraicClosure K)
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  have hLN : L ≤ N := IntermediateField.le_normalClosure L
  have hfinN : FiniteDimensional K N := normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
  have hnormN : Normal K N := normalClosure.normal K L (AlgebraicClosure K)
  have hT₀_eq : L ⊓ T = T₀ := by
    change L ⊓ (N ⊓ ValuativeRel.absoluteInertiaField K) = L ⊓ ValuativeRel.absoluteInertiaField K
    rw [← inf_assoc, inf_eq_left.mpr hLN]
  have hT₀T : T₀ ≤ T := hT₀_eq ▸ inf_le_right
  have hLTN : L ⊔ T ≤ N := sup_le hLN inf_le_left
  have hgalT : IsGalois K T := ValuativeRel.isGalois_inf_of_normal_of_isGalois
  have hfinT : FiniteDimensional K T := by
    let : Algebra T N :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T ≤ N)).toRingHom
    have : IsScalarTower K T N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K T N
  have hfinLT : FiniteDimensional K (L ⊔ T : IntermediateField K (AlgebraicClosure K)) := by
    let : Algebra (L ⊔ T : IntermediateField K (AlgebraicClosure K)) N :=
      RingHom.toAlgebra (IntermediateField.inclusion hLTN).toRingHom
    have : IsScalarTower K (L ⊔ T : IntermediateField K (AlgebraicClosure K)) N :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K _ N
  have hfin_LT_L : FiniteDimensional L
      (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ T)) := by
    let e : (L ⊔ T : IntermediateField K (AlgebraicClosure K)) ≃ₐ[K]
        IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ T) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ T)) :=
      e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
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

/-- Abstract diamond helper on four intermediate fields `T₀ ≤ L, T ≤ LT` of `AlgebraicClosure K`,
keeping `T₀, L, T, LT` atomic during kernel reduction. -/
private theorem isPurelyInseparable_residueField_of_diamond
    {T₀ L T LT : IntermediateField K (AlgebraicClosure K)}
    (hT₀L : T₀ ≤ L) (hT₀T : T₀ ≤ T) (hLLT : L ≤ LT) (hTLT : T ≤ LT)
    [FiniteDimensional K L] [FiniteDimensional K T] [FiniteDimensional K LT]
    (hT_le : T ≤ ValuativeRel.absoluteInertiaField K)
    (hLT_le : LT ≤ L ⊔ ValuativeRel.absoluteInertiaField K)
    (hdiamond : Module.finrank L (IntermediateField.extendScalars hLLT) =
      Module.finrank T₀ (IntermediateField.extendScalars hT₀T))
    (hpi_T_LT :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
      letI : Algebra T LT := RingHom.toAlgebra (IntermediateField.inclusion hTLT).toRingHom
      haveI : ValuativeExtension T LT :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      Field.finSepDegree 𝓀[T] 𝓀[LT] = 1) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
    letI : Algebra T₀ L := RingHom.toAlgebra (IntermediateField.inclusion hT₀L).toRingHom
    haveI : ValuativeExtension T₀ L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPurelyInseparable 𝓀[T₀] 𝓀[L] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let : Algebra T₀ L := RingHom.toAlgebra (IntermediateField.inclusion hT₀L).toRingHom
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  let : Algebra T₀ LT :=
    RingHom.toAlgebra (IntermediateField.inclusion (hT₀L.trans hLLT)).toRingHom
  let : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
  let : Algebra T LT := RingHom.toAlgebra (IntermediateField.inclusion hTLT).toRingHom
  have : IsScalarTower K T₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K T₀ T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K T₀ LT := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ L LT := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ T LT := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀L_ext : ValuativeExtension T₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀LT_ext : ValuativeExtension T₀ LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLT_ext : ValuativeExtension L LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hTLT_ext : ValuativeExtension T LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : FiniteDimensional T₀ L := Module.Finite.of_restrictScalars_finite K T₀ L
  have : FiniteDimensional T₀ T := Module.Finite.of_restrictScalars_finite K T₀ T
  have : FiniteDimensional T₀ LT := Module.Finite.of_restrictScalars_finite K T₀ LT
  have hfin_LT_L : FiniteDimensional L (IntermediateField.extendScalars hLLT) := by
    let e : LT ≃ₐ[K] IntermediateField.extendScalars hLLT :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K (IntermediateField.extendScalars hLLT) :=
      e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  obtain ⟨hdeg_T, hsep_T⟩ :=
    finrank_eq_inertiaDeg_and_isSeparable_of_le_absoluteInertiaField hT₀T hT_le
  have hsep_L_LT : Field.finSepDegree 𝓀[L] 𝓀[LT] =
      Module.finrank L (IntermediateField.extendScalars hLLT) :=
    finSepDegree_residueField_eq_finrank_of_le_sup_inertia hLLT hLT_le
  have hfin_res_LT : FiniteDimensional 𝓀[T₀] 𝓀[LT] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := T₀) (L := LT))
  have hfin_res_T : FiniteDimensional 𝓀[T₀] 𝓀[T] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := T₀) (L := T))
  have hfin_res_L : FiniteDimensional 𝓀[T₀] 𝓀[L] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := T₀) (L := L))
  have h23 : Field.finSepDegree 𝓀[L] 𝓀[LT] = Module.finrank 𝓀[T₀] 𝓀[T] := by
    rw [hsep_L_LT, hdiamond, hdeg_T]; rfl
  exact isPurelyInseparable_of_finSepDegree_diamond (k₁ := 𝓀[T]) (k₃ := 𝓀[LT]) hpi_T_LT h23

/-- **Kuhlmann, Lemma 7.32(a)** (finite case): for a finite extension `L / K` of a henselian
valued field, `𝓀[L] / 𝓀[L ∩ K^i]` is purely inseparable. -/
theorem isPurelyInseparable_residueField_over_inf_absoluteInertiaField_of_finiteDimensional
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPurelyInseparable
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[L] := by
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K L (AlgebraicClosure K)
  have hLN : L ≤ N := IntermediateField.le_normalClosure L
  have hfinN : FiniteDimensional K N := normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
  have hnormN : Normal K N := normalClosure.normal K L (AlgebraicClosure K)
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  have hT₀T : L ⊓ ValuativeRel.absoluteInertiaField K ≤ T := inf_le_inf_right _ hLN
  let LT : IntermediateField K (AlgebraicClosure K) := L ⊔ T
  have hLTN : LT ≤ N := sup_le hLN inf_le_left
  have hfinT : FiniteDimensional K T := by
    let : Algebra T N :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T ≤ N)).toRingHom
    have : IsScalarTower K T N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K T N
  have hfinLT : FiniteDimensional K LT := by
    let : Algebra LT N := RingHom.toAlgebra (IntermediateField.inclusion hLTN).toRingHom
    have : IsScalarTower K LT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K LT N
  exact isPurelyInseparable_residueField_of_diamond (T := T) (LT := LT)
    inf_le_left hT₀T le_sup_left le_sup_right inf_le_right
    (sup_le_sup_left inf_le_right L)
    (finrank_sup_inf_normalClosure_eq L)
    (finSepDegree_residueField_eq_one_of_inf_le_normal le_sup_right hLTN)

/-- **Kuhlmann, Lemma 7.32(a)** (pure inseparability, arbitrary algebraic `L`): for any algebraic
extension `L / K` of a henselian valued field, `𝓀[L] / 𝓀[L ∩ K^i]` is purely inseparable. -/
theorem isPurelyInseparable_residueField_over_inf_absoluteInertiaField
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPurelyInseparable
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[L] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let : Algebra T₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).toRingHom
  have hT₀_L : ValuativeExtension T₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hExpT₀ : ExpChar 𝓀[T₀] (ringExpChar 𝓀[K]) :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T₀]).injective (ringExpChar 𝓀[K])
  refine (isPurelyInseparable_iff_pow_mem 𝓀[T₀] (ringExpChar 𝓀[K])).mpr fun α ↦ ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective α
  let L₀ : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.adjoin K ({a.1.1} : Set (AlgebraicClosure K))
  have hL₀L : L₀ ≤ L := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr a.1.2)
  have hfinL₀ : FiniteDimensional K L₀ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K) a.1.1).isIntegral
  let T₀' : IntermediateField K (AlgebraicClosure K) := L₀ ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap L₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀' (AlgebraicClosure K))
  have hKT₀' : ValuativeExtension K T₀' := valuativeExtension_of_intermediateField T₀'
  let : Algebra T₀' L₀ :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀' ≤ L₀)).toRingHom
  have hT₀'L₀ : ValuativeExtension T₀' L₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  let : Algebra T₀' T₀ := RingHom.toAlgebra (IntermediateField.inclusion
    (inf_le_inf_right _ hL₀L : T₀' ≤ T₀)).toRingHom
  let : Algebra L₀ L := RingHom.toAlgebra (IntermediateField.inclusion hL₀L).toRingHom
  have hT₀'T₀ : ValuativeExtension T₀' T₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hL₀L_ext : ValuativeExtension L₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hpi := isPurelyInseparable_residueField_over_inf_absoluteInertiaField_of_finiteDimensional L₀
  have hExpT₀' : ExpChar 𝓀[T₀'] (ringExpChar 𝓀[K]) :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T₀']).injective (ringExpChar 𝓀[K])
  let a₀ : 𝒪[L₀] := ⟨⟨a.1.1, IntermediateField.mem_adjoin_simple_self K a.1.1⟩, by
    change ValuativeRel.valuation L₀ _ ≤ 1
    have ha : ValuativeRel.valuation L a.1 ≤ 1 := a.2
    rw [← map_one (ValuativeRel.valuation L₀), ← (ValuativeRel.valuation L₀).vle_iff_le]
    rw [← map_one (ValuativeRel.valuation L), ← (ValuativeRel.valuation L).vle_iff_le] at ha
    rw [ValuativeRel.comap_vle_iff] at ha ⊢
    exact ha⟩
  let α₀ : 𝓀[L₀] := IsLocalRing.residue 𝒪[L₀] a₀
  obtain ⟨n, β₀, hβ₀⟩ := (isPurelyInseparable_iff_pow_mem 𝓀[T₀'] (ringExpChar 𝓀[K])).mp hpi α₀
  refine ⟨n, algebraMap 𝓀[T₀'] 𝓀[T₀] β₀, ?_⟩
  have hα₀_map : algebraMap 𝓀[L₀] 𝓀[L] α₀ = IsLocalRing.residue 𝒪[L] a := rfl
  have hcomm : algebraMap 𝓀[T₀] 𝓀[L] (algebraMap 𝓀[T₀'] 𝓀[T₀] β₀) =
      algebraMap 𝓀[L₀] 𝓀[L] (algebraMap 𝓀[T₀'] 𝓀[L₀] β₀) := by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective β₀
    rfl
  rw [hcomm, hβ₀, map_pow, hα₀_map]

/-- **Kuhlmann, Lemma 7.32(a)** (`𝓀[L ∩ K^i] = (𝓀[L] / 𝓀[K])^sep`): for any algebraic extension
`L / K` of a henselian valued field, the image of `𝓀[L ∩ K^i]` in `𝓀[L]` equals the relative
separable closure of `𝓀[K]` in `𝓀[L]`. -/
theorem fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K L := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField L
    haveI : ValuativeExtension K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    haveI : IsScalarTower K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    (IsScalarTower.toAlgHom 𝓀[K]
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[L]).fieldRange = separableClosure 𝓀[K] 𝓀[L] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  let : Algebra T₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).toRingHom
  have : IsScalarTower K T₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀L : ValuativeExtension T₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  apply le_antisymm
  · rintro _ ⟨α, rfl⟩
    rw [mem_separableClosure_iff]
    have hsep := (isSeparable_residueField_inf_absoluteInertiaField L).isSeparable 𝓀[K] α
    rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[L])
      (algebraMap 𝓀[T₀] 𝓀[L]).injective] at hsep
  · intro α hα
    rw [mem_separableClosure_iff] at hα
    have hpi : IsPurelyInseparable 𝓀[T₀] 𝓀[L] :=
      isPurelyInseparable_residueField_over_inf_absoluteInertiaField L
    have : Algebra.IsAlgebraic 𝓀[T₀] 𝓀[L] := hpi.isAlgebraic
    have hα_sep : IsSeparable 𝓀[T₀] α := IsSeparable.tower_top 𝓀[T₀] hα
    have hα_mem : α ∈ (⊥ : IntermediateField 𝓀[T₀] 𝓀[L]) := by
      rw [← separableClosure.eq_bot_iff.mpr hpi, mem_separableClosure_iff]
      exact hα_sep
    obtain ⟨β, hβ⟩ := IntermediateField.mem_bot.mp hα_mem
    exact ⟨β, hβ⟩

/-- **Kuhlmann, Lemma 7.32(a)** (`[L ∩ K^i : K] = [𝓀[L] : 𝓀[K]]_sep`): for a finite extension
`L / K` of a henselian valued field, `[L ∩ K^i : K]` equals the separable degree of
`𝓀[L] / 𝓀[K]`. -/
theorem finrank_inf_absoluteInertiaField_eq_finSepDegree
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    haveI : ValuativeExtension K L := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField L
    Module.finrank K
        (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K)) =
      Field.finSepDegree 𝓀[K] 𝓀[L] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  let : Algebra T₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).toRingHom
  have : IsScalarTower K T₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀L : ValuativeExtension T₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hfinT₀ : FiniteDimensional K T₀ := Module.Finite.left K T₀ L
  have hfin_res_L : FiniteDimensional 𝓀[K] 𝓀[L] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K) (L := L))
  have hfin_res_T₀ : FiniteDimensional 𝓀[K] 𝓀[T₀] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K) (L := T₀))
  have : FiniteDimensional 𝓀[T₀] 𝓀[L] :=
    Module.Finite.of_restrictScalars_finite 𝓀[K] 𝓀[T₀] 𝓀[L]
  have : Algebra.IsAlgebraic 𝓀[T₀] 𝓀[L] :=
    Algebra.IsAlgebraic.of_finite 𝓀[T₀] 𝓀[L]
  obtain ⟨hdeg_T₀, hsep⟩ :=
    finrank_eq_inertiaDeg_and_isSeparable_of_le_inertiaField_base T₀ inf_le_right
  have hpi : IsPurelyInseparable 𝓀[T₀] 𝓀[L] :=
    isPurelyInseparable_residueField_over_inf_absoluteInertiaField_of_finiteDimensional L
  have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic 𝓀[K] 𝓀[T₀] 𝓀[L]
  rw [Field.finSepDegree_eq_finrank_of_isSeparable 𝓀[K] 𝓀[T₀],
    IsPurelyInseparable.finSepDegree_eq_one 𝓀[T₀] 𝓀[L], mul_one] at hmul
  rw [hdeg_T₀, ← hmul]
  rfl

end InertiaIntersection

end ValuativeExtension
