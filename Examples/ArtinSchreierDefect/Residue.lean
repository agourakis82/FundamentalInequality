/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import Examples.ArtinSchreierDefect.ResidueGeneral

/-!
# Backwards-compatible quadratic residue API

The residue-degree and strict-sum arguments for every prime are in
`Examples.ArtinSchreierDefect.ResidueGeneral`. This file keeps the original
quadratic names at `p = 2`, each one a specialisation of the corresponding
general lemma. Statements whose shape is special to degree two (linear
coordinates, the numerical defect quotient) are derived from that API in a
few lines, rather than reproved.
-/

@[expose] public section

noncomputable section

open Polynomial ValuativeRel ValuativeExtension
open scoped LaurentSeries WithZero ValuativeRel BigOperators NNReal

namespace ArtinSchreierDefect.Quadratic

open ArtinSchreierBridge

/-- Elements of the first purely inseparable layer: their square already lies in `Base`. -/
def IsLevelOne (x : Hull) : Prop := ∃ y : Base, x ^ 2 = algebraMap Base Hull y

/-- Zero lies in the first purely inseparable layer. -/
theorem isLevelOne_zero : IsLevelOne 0 := General.isLevelOne_zero 2

/-- One lies in the first purely inseparable layer. -/
theorem isLevelOne_one : IsLevelOne 1 := General.isLevelOne_one 2

/-- The image of a base element lies in the first purely inseparable layer. -/
theorem isLevelOne_algebraMap (y : Base) : IsLevelOne (algebraMap Base Hull y) :=
  General.isLevelOne_algebraMap 2 y

/-- The first purely inseparable layer is closed under addition. -/
theorem isLevelOne_add {x y : Hull} (hx : IsLevelOne x) (hy : IsLevelOne y) :
    IsLevelOne (x + y) :=
  General.isLevelOne_add 2 hx hy

/-- The first purely inseparable layer is closed under multiplication. -/
theorem isLevelOne_mul {x y : Hull} (hx : IsLevelOne x) (hy : IsLevelOne y) :
    IsLevelOne (x * y) :=
  General.isLevelOne_mul 2 hx hy

/-- The first purely inseparable layer is closed under inversion. -/
theorem isLevelOne_inv {x : Hull} (hx : IsLevelOne x) : IsLevelOne x⁻¹ :=
  General.isLevelOne_inv 2 hx

/-- Some `2`-power of every hull element already lies in `Base`. -/
theorem exists_sqPow_in_base (x : Hull) :
    ∃ n : ℕ, ∃ y : Base, x ^ (2 ^ n) = algebraMap Base Hull y :=
  General.exists_pow_in_base 2 x

/-- The uniformiser inverse `t⁻¹` is strictly larger than `1` on the Laurent base. -/
theorem one_vlt_inverseT_base : (1 : Base) <ᵥ inverseT :=
  General.one_vlt_inverseT_base 2

/-- No square in the base is valuatively equivalent to `t⁻¹`. -/
theorem not_sq_veq_inverseT (x : Base) : ¬ x ^ 2 =ᵥ inverseT :=
  General.not_pth_veq_inverseT 2 x

/-- The hull contains a square root of the image of `t⁻¹`. -/
theorem exists_invTRoot : ∃ σ : Hull, σ ^ 2 = algebraMap Base Hull inverseT :=
  General.exists_invTRoot 2

/-- A chosen square root of the image of `t⁻¹` in the hull. -/
noncomputable def invTRoot : Hull := General.invTRoot 2

/-- `invTRoot` squares to the image of `t⁻¹`. -/
theorem invTRoot_sq : invTRoot ^ 2 = algebraMap Base Hull inverseT :=
  General.invTRoot_pow 2

/-- `invTRoot` lies in the first purely inseparable layer. -/
theorem isLevelOne_invTRoot : IsLevelOne invTRoot :=
  General.isLevelOne_invTRoot 2

/-- `invTRoot` is nonzero. -/
theorem invTRoot_ne_zero : invTRoot ≠ 0 :=
  General.invTRoot_ne_zero 2

/-- The image of `t⁻¹` in the hull is strictly larger than `1`. -/
theorem one_vlt_inverseT_hull : (1 : Hull) <ᵥ algebraMap Base Hull inverseT :=
  General.one_vlt_inverseT_hull 2

/-- `invTRoot` is strictly larger than `1`. -/
theorem one_vlt_invTRoot : (1 : Hull) <ᵥ invTRoot :=
  General.one_vlt_invTRoot 2

/-- The Artin--Schreier root `α` of `X² - X - t⁻¹` in the quadratic extension. -/
noncomputable def asRoot : Extension := General.asRoot 2

/-- The image of `invTRoot` in the quadratic extension. -/
noncomputable def invTRootE : Extension := General.invTRootE 2

/-- The image of `invTRoot` is nonzero. -/
theorem invTRootE_ne_zero : invTRootE ≠ 0 :=
  General.invTRootE_ne_zero 2

/-- The image of `invTRoot` squares to the image of `t⁻¹`. -/
theorem invTRootE_sq :
    invTRootE ^ 2 = algebraMap Hull Extension (algebraMap Base Hull inverseT) :=
  General.invTRootE_pow 2

/-- The image of `invTRoot` is strictly larger than `1`. -/
theorem one_vlt_invTRootE : (1 : Extension) <ᵥ invTRootE :=
  General.one_vlt_invTRootE 2

/-- The Artin--Schreier equation, rewritten as `α² - α = σ²`. -/
theorem root_sub_eq_invTRootE_sq : asRoot ^ 2 - asRoot = invTRootE ^ 2 :=
  General.root_sub_eq_invTRootE_pow 2

/-- The Artin--Schreier root and `invTRootE` have the same valuation. -/
theorem asRoot_veq_invTRootE : asRoot =ᵥ invTRootE :=
  General.asRoot_veq_invTRootE 2

/-- An integral generator of the quadratic extension, of valuation one. -/
noncomputable def unitGen : Extension := General.unitGen 2

/-- Clearing the denominator recovers the Artin--Schreier root. -/
theorem unitGen_mul_invTRootE : unitGen * invTRootE = asRoot :=
  General.unitGen_mul_invTRootE 2

/-- `unitGen` is valuatively equivalent to `1`. -/
theorem unitGen_veq_one : unitGen =ᵥ (1 : Extension) :=
  General.unitGen_veq_one 2

/-- The degree-two case of `unitGen ^ p - 1 = unitGen / invTRootE ^ (p - 1)`. -/
theorem unitGen_sq_sub_one : unitGen ^ 2 - 1 = unitGen / invTRootE := by
  unfold unitGen invTRootE
  simpa [pow_one] using General.unitGen_pow_sub_one 2

/-- In characteristic two, `1 = -1`. -/
theorem one_eq_neg_one_extension : (1 : Extension) = -1 := by
  have h2 : (2 : Extension) = 0 := CharP.cast_eq_zero Extension 2
  have : (1 : Extension) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  exact eq_neg_of_add_eq_zero_left this

/-- The degree-two case of `(unitGen - 1) ^ p = unitGen / invTRootE ^ (p - 1)`. -/
theorem unitGen_sub_one_sq : (unitGen - 1) ^ 2 = unitGen / invTRootE := by
  unfold unitGen invTRootE
  simpa [pow_one] using General.unitGen_sub_one_pow 2

/-- `unitGen - 1` is strictly smaller than `1`. -/
theorem unitGen_sub_one_vlt_one : unitGen - 1 <ᵥ (1 : Extension) :=
  General.unitGen_sub_one_vlt_one 2

/-- Valuative equivalence descends along `Base → Hull`. -/
theorem veq_of_algebraMap_base {x y : Base}
    (h : algebraMap Base Hull x =ᵥ algebraMap Base Hull y) : x =ᵥ y :=
  General.veq_of_algebraMap_base 2 h

/-- Valuative equivalence descends along `Hull → Extension`. -/
theorem veq_of_algebraMap_hull {x y : Hull}
    (h : algebraMap Hull Extension x =ᵥ algebraMap Hull Extension y) : x =ᵥ y :=
  General.veq_of_algebraMap_hull 2 h

/-- A nonzero level-one element cannot satisfy `v(h)⁴ = v(t⁻¹)`. -/
theorem not_pow4_veq_inverseT_of_levelOne {h : Hull} (hh : IsLevelOne h) (hnz : h ≠ 0) :
    ¬ algebraMap Hull Extension (h ^ 4) =ᵥ
        algebraMap Hull Extension (algebraMap Base Hull inverseT) := by
  intro heq
  obtain ⟨b, hb⟩ := hh
  by_cases hb0 : b = 0
  · rw [hb0, map_zero] at hb
    exact hnz ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hb)
  · have h4 : h ^ 4 = algebraMap Base Hull (b ^ 2) := by
      rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hb, ← map_pow]
    have heqH : algebraMap Hull Extension (algebraMap Base Hull (b ^ 2)) =ᵥ
        algebraMap Hull Extension (algebraMap Base Hull inverseT) := by
      simpa [h4] using heq
    have _hb0 : b ≠ 0 := hb0
    exact not_sq_veq_inverseT b
      (veq_of_algebraMap_base (veq_of_algebraMap_hull heqH) : b ^ 2 =ᵥ inverseT)

/-- A nonzero level-one element cannot have the same valuation as `unitGen - 1`. -/
theorem not_veq_unitGen_sub_one_of_levelOne {h : Hull} (hh : IsLevelOne h) (hnz : h ≠ 0) :
    ¬ algebraMap Hull Extension h =ᵥ unitGen - 1 := by
  unfold unitGen
  simpa [pow_one] using
    General.not_veq_unitGen_sub_one_pow_of_levelOne 2 hh hnz
      (k := 1) Nat.one_pos (by decide : 1 < 2)

/-- A nonzero level-one element cannot satisfy `v(h · (unitGen - 1)) = 1`. -/
theorem not_mul_unitGen_sub_one_veq_one {h : Hull} (hh : IsLevelOne h) (hnz : h ≠ 0) :
    ¬ algebraMap Hull Extension h * (unitGen - 1) =ᵥ (1 : Extension) := by
  unfold unitGen
  simpa [pow_one] using
    General.not_term_veq_one 2 hh hnz (i := 1) Nat.one_pos (by decide : 1 < 2)

/-- Every element of the quadratic extension is `a + b α` with coordinates in the hull. -/
theorem exists_root_coords (x : Extension) :
    ∃ a b : Hull, x = algebraMap Hull Extension a + algebraMap Hull Extension b * asRoot := by
  obtain ⟨q, hqdeg, hx⟩ := General.exists_root_polynomial_coords 2 x
  have hform : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hn : q.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hn]
  refine ⟨q.coeff 0, q.coeff 1, ?_⟩
  rw [hx, hform]
  unfold asRoot
  simp [eval₂_add, eval₂_mul, eval₂_C, eval₂_X]

/-- The same coordinates, written on the integral generator `unitGen`. -/
theorem exists_unitGen_coords (x : Extension) :
    ∃ c d : Hull, x = algebraMap Hull Extension c + algebraMap Hull Extension d * unitGen := by
  obtain ⟨a, b, hx⟩ := exists_root_coords x
  refine ⟨a, b * invTRoot, ?_⟩
  have hα : asRoot = unitGen * invTRootE := unitGen_mul_invTRootE.symm
  rw [hx, hα]
  unfold invTRootE General.invTRootE invTRoot
  rw [mul_comm unitGen, ← mul_assoc, ← map_mul]

/-- Powers `unitGen ^ (2 ^ n)` stay in the `Base`-span of `{1, unitGen}` with level-one
coordinates. -/
theorem unitGen_pow_levelOne (n : ℕ) :
    ∃ P Q : Hull, IsLevelOne P ∧ IsLevelOne Q ∧
      unitGen ^ (2 ^ n) = algebraMap Hull Extension P +
        algebraMap Hull Extension Q * unitGen := by
  induction n with
  | zero =>
      refine ⟨0, 1, isLevelOne_zero, isLevelOne_one, ?_⟩
      simp
  | succ n ih =>
      obtain ⟨P, Q, hP, hQ, hform⟩ := ih
      have hP2 : IsLevelOne (P ^ 2) := by simpa [pow_two] using isLevelOne_mul hP hP
      have hQ2 : IsLevelOne (Q ^ 2) := by simpa [pow_two] using isLevelOne_mul hQ hQ
      refine ⟨P ^ 2 + Q ^ 2, Q ^ 2 * invTRoot⁻¹,
        isLevelOne_add hP2 hQ2,
        isLevelOne_mul hQ2 (isLevelOne_inv isLevelOne_invTRoot), ?_⟩
      have hsq : unitGen ^ 2 = 1 + unitGen / invTRootE :=
        sub_eq_iff_eq_add'.mp unitGen_sq_sub_one
      have hpow : unitGen ^ (2 ^ (n + 1)) = (unitGen ^ (2 ^ n)) ^ 2 := by
        rw [Nat.pow_succ, pow_mul]
      have hdiv : unitGen / invTRootE =
          algebraMap Hull Extension invTRoot⁻¹ * unitGen := by
        unfold invTRootE General.invTRootE invTRoot
        rw [div_eq_mul_inv, ← map_inv₀, mul_comm]
      calc
        unitGen ^ (2 ^ (n + 1))
            = (algebraMap Hull Extension P + algebraMap Hull Extension Q * unitGen) ^ 2 := by
              rw [hpow, hform]
        _ = algebraMap Hull Extension (P ^ 2) +
              algebraMap Hull Extension (Q ^ 2) * unitGen ^ 2 := by
            rw [add_pow_char (p := 2)]; simp [mul_pow]
        _ = algebraMap Hull Extension (P ^ 2) +
              algebraMap Hull Extension (Q ^ 2) * (1 + unitGen / invTRootE) := by
            rw [hsq]
        _ = algebraMap Hull Extension (P ^ 2) + algebraMap Hull Extension (Q ^ 2) +
              algebraMap Hull Extension (Q ^ 2) * (unitGen / invTRootE) := by
            rw [mul_add, mul_one, ← add_assoc, ← map_add]
        _ = algebraMap Hull Extension (P ^ 2 + Q ^ 2) +
              algebraMap Hull Extension (Q ^ 2 * invTRoot⁻¹) * unitGen := by
            rw [hdiv, ← mul_assoc, ← map_mul, ← map_add]

/-- Some `2`-power of every element has level-one coordinates on `{1, unitGen}`. -/
theorem exists_levelOne_pow_coords (x : Extension) :
    ∃ n : ℕ, ∃ A B : Hull, IsLevelOne A ∧ IsLevelOne B ∧
      x ^ (2 ^ n) = algebraMap Hull Extension A +
        algebraMap Hull Extension B * unitGen := by
  unfold unitGen
  obtain ⟨n, s, hsdeg, hslevel, hx⟩ := General.exists_levelOne_pow_polynomial 2 x
  let B : Hull := s.coeff 1
  let A : Hull := s.coeff 0 + B
  have hform : s = C (s.coeff 0) + C B * X := by
    ext k
    rcases k with _ | _ | k
    · simp [B]
    · simp [B]
    · have hk : s.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hk, B]
  have hneg : (General.unitGen 2 - 1) = General.unitGen 2 + 1 := by
    rw [sub_eq_add_neg, one_eq_neg_one_extension.symm]
  have hx' : x ^ (2 ^ n) =
      algebraMap Hull Extension (s.coeff 0) +
        algebraMap Hull Extension B * (General.unitGen 2 + 1) := by
    rw [hx, hform, hneg]
    simp [B, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
  refine ⟨n, A, B, isLevelOne_add (hslevel 0) (hslevel 1), hslevel 1, ?_⟩
  rw [hx']
  calc
    algebraMap Hull Extension (s.coeff 0) +
        algebraMap Hull Extension B * (General.unitGen 2 + 1)
      = algebraMap Hull Extension (s.coeff 0) +
          (algebraMap Hull Extension B * General.unitGen 2 +
            algebraMap Hull Extension B) := by rw [mul_add, mul_one]
    _ = algebraMap Hull Extension (s.coeff 0) +
          algebraMap Hull Extension B * General.unitGen 2 +
          algebraMap Hull Extension B := by rw [← add_assoc]
    _ = algebraMap Hull Extension A +
          algebraMap Hull Extension B * General.unitGen 2 := by
      rw [add_assoc,
        add_comm (algebraMap Hull Extension B * General.unitGen 2),
        ← add_assoc, ← map_add]

/-- An element of the hull which is at most `1` in the extension is already at most `1`. -/
theorem vle_one_of_algebraMap {y : Hull}
    (h : algebraMap Hull Extension y ≤ᵥ (1 : Extension)) : y ≤ᵥ 1 :=
  General.vle_one_of_algebraMap 2 h

/-- An integral element `A + B · unitGen` with level-one coordinates is congruent, modulo the
maximal ideal, to an integer of the hull. -/
theorem integral_levelOne_cong {z : Extension} {A B : Hull}
    (hA : IsLevelOne A) (hB : IsLevelOne B)
    (hz : z = algebraMap Hull Extension A + algebraMap Hull Extension B * unitGen)
    (hint : z ≤ᵥ 1) :
    ∃ y : Hull, y ≤ᵥ 1 ∧ z - algebraMap Hull Extension y <ᵥ 1 := by
  unfold unitGen at hz
  let s : Hull[X] := C (A + B) + C B * X
  have hsdeg : s.natDegree < 2 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [natDegree_C]; decide
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_C, natDegree_X]
      decide
  have hslevel : General.IsLevelOneCoeffs 2 s := by
    intro n
    rcases n with _ | _ | n
    · have h0 : s.coeff 0 = A + B := by simp [s]
      rw [h0]
      exact isLevelOne_add hA hB
    · have h1 : s.coeff 1 = B := by simp [s]
      rw [h1]
      exact hB
    · have hn : s.coeff (n + 2) = 0 := by simp [s]
      rw [hn]
      exact isLevelOne_zero
  have hneg : (General.unitGen 2 - 1) = General.unitGen 2 + 1 := by
    rw [sub_eq_add_neg, one_eq_neg_one_extension.symm]
  have hz' : z = eval₂ (algebraMap Hull Extension) (General.unitGen 2 - 1) s := by
    rw [hz, hneg]
    simp only [s, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_add, mul_add, mul_one]
    have hb2 : algebraMap Hull Extension B + algebraMap Hull Extension B = 0 := by
      have hnegB : algebraMap Hull Extension B = -algebraMap Hull Extension B := by
        calc
          algebraMap Hull Extension B
            = (1 : Extension) * algebraMap Hull Extension B := by rw [one_mul]
          _ = (-1) * algebraMap Hull Extension B := by
              conv_lhs => rw [one_eq_neg_one_extension]
          _ = -algebraMap Hull Extension B := by rw [neg_one_mul]
      nth_rw 2 [hnegB]
      rw [← sub_eq_add_neg, sub_self]
    symm
    calc
      (algebraMap Hull Extension A + algebraMap Hull Extension B) +
          (algebraMap Hull Extension B * General.unitGen 2 +
            algebraMap Hull Extension B)
        = algebraMap Hull Extension A +
            (algebraMap Hull Extension B +
              (algebraMap Hull Extension B * General.unitGen 2 +
                algebraMap Hull Extension B)) := by rw [add_assoc]
      _ = algebraMap Hull Extension A +
            ((algebraMap Hull Extension B +
                algebraMap Hull Extension B * General.unitGen 2) +
              algebraMap Hull Extension B) := by rw [add_assoc]
      _ = algebraMap Hull Extension A +
            ((algebraMap Hull Extension B * General.unitGen 2 +
                algebraMap Hull Extension B) +
              algebraMap Hull Extension B) := by
          rw [add_comm (algebraMap Hull Extension B)]
      _ = algebraMap Hull Extension A +
            (algebraMap Hull Extension B * General.unitGen 2 +
              (algebraMap Hull Extension B + algebraMap Hull Extension B)) := by
          rw [add_assoc]
      _ = algebraMap Hull Extension A +
            (algebraMap Hull Extension B * General.unitGen 2 + 0) := by rw [hb2]
      _ = algebraMap Hull Extension A +
            algebraMap Hull Extension B * General.unitGen 2 := by rw [add_zero]
  exact General.integral_levelOne_polynomial_cong 2 hsdeg hslevel hz' hint

/-- A perfect field of characteristic two has `2 ^ n`-th roots. -/
theorem exists_pow_root_of_perfect {F : Type*} [Field F] [CharP F 2] [PerfectField F]
    (n : ℕ) (a : F) : ∃ b : F, b ^ (2 ^ n) = a :=
  General.exists_pow_root_of_perfect 2 n a

/-- The valuation ring of the hull has characteristic two. -/
instance hullIntegerCharP : CharP ↥𝒪[Hull] 2 :=
  General.hullIntegerCharP 2

/-- The valuation ring of the quadratic extension has characteristic two. -/
instance extensionIntegerCharP : CharP ↥𝒪[Extension] 2 :=
  General.extensionIntegerCharP 2

/-- The residue field of a characteristic-two valued field has characteristic two. -/
lemma residueCharP_of_charP (K : Type*) [Field K] [CharP K 2] [ValuativeRel K] :
    CharP 𝓀[K] 2 :=
  General.residueCharP_of_charP 2 K

/-- The residue field of the hull has characteristic two. -/
instance hullResidueCharP : CharP 𝓀[Hull] 2 :=
  General.hullResidueCharP 2

/-- The residue field of the quadratic extension has characteristic two. -/
instance extensionResidueCharP : CharP 𝓀[Extension] 2 :=
  General.extensionResidueCharP 2

/-- The residue field of the hull is perfect. -/
instance hullResiduePerfect : PerfectField 𝓀[Hull] :=
  General.hullResiduePerfect 2

/-- The residue degree of the constructed valuation is one. -/
theorem concrete_inertiaDeg : inertiaDeg Hull Extension = 1 :=
  General.concrete_inertiaDeg 2

/-- The Ostrowski sum for the unique compatible valuation on the quadratic
Artin--Schreier extension.

Uniqueness of the valuative relation, ramification index one, and residue
degree one are all proved. Consequently `Σ eᵢfᵢ = ef = 1 < 2 = [L:K]`. -/
theorem quadratic_sum_strict :
    let := extensionFintype_of_unique Hull Extension extension_eq_spectral
    (∑ w : Extensions Hull Extension, extensionWeight w) =
      ramificationIdx Hull Extension * inertiaDeg Hull Extension ∧
    ramificationIdx Hull Extension * inertiaDeg Hull Extension = 1 ∧
    (∑ w : Extensions Hull Extension, extensionWeight w) < 2 ∧
    2 = Module.finrank Hull Extension := by
  simpa using General.sum_strict 2

@[deprecated (since := "2026-11-16")] alias concrete_residueDegree := concrete_inertiaDeg

end ArtinSchreierDefect.Quadratic

namespace ArtinSchreierDefect

open Quadratic
open scoped ValuativeRel

/-- A numerical quotient, not a general theorem about defect integrality. -/
def finrankQuotient (n e f : ℕ) : ℕ := n / (e * f)

/-- If `n = q`, `e = 1`, and `f = 1`, the numerical quotient is `q` and multiplies back to `n`. -/
theorem defect_of_immediate (n e f q : ℕ) (hn : n = q) (he : e = 1) (hf : f = 1) :
    finrankQuotient n e f = q ∧ n = finrankQuotient n e f * e * f := by
  simp [finrankQuotient, hn, he, hf]

namespace General

/-- The numerical defect quotient is the prime extension degree. -/
theorem defect_quotient (p : ℕ) [Fact p.Prime] :
    finrankQuotient (Module.finrank (Hull p) (Extension p))
      (ramificationIdx (Hull p) (Extension p))
      (inertiaDeg (Hull p) (Extension p)) = p := by
  simp [finrankQuotient, ArtinSchreierDefect.extension_degree,
    concrete_ramificationIdx, concrete_inertiaDeg]

end General

/-- Arithmetic consequence of the proved identities `e = 1`, `f = 1`, and `[L:K] = 2`. -/
theorem quadratic_defect_quotient :
    finrankQuotient (Module.finrank Quadratic.Hull Quadratic.Extension)
      (ramificationIdx Quadratic.Hull Quadratic.Extension)
      (inertiaDeg Quadratic.Hull Quadratic.Extension) = 2 := by
  simpa using General.defect_quotient 2

end ArtinSchreierDefect
