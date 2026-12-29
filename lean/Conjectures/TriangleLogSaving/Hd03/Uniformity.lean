import Conjectures.TriangleLogSaving.Hd03.Characters
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Conjectures.TriangleLogSaving.Hd03.Sieving

-- UnitSolve
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def off (G : ι → ι → ℂ) (i j : ι) := if i = j then 0 else G i j

private def gram (G : ι → ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun z i := ∑ j, G i j * z j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem gram_estimate (G : ι → ι → ℂ) (hd : ∀ i, G i i = 1)
    (hc : ∀ j, (∑ i ∈ univ.erase j, ‖G i j‖) ≤ 99/200) (z : ι → ℂ) :
    (101/200) * (∑ i, ‖z i‖) ≤ ∑ i, ‖gram G z i‖ := by
  have hcol (j : ι) : (∑ i, ‖off G i j‖) ≤ 99/200 := by
    rw [← add_sum_erase _ _ (mem_univ j)]
    have eq : (∑ i ∈ univ.erase j, ‖off G i j‖) =
        ∑ i ∈ univ.erase j, ‖G i j‖ := by
      exact sum_congr rfl fun i hi => by rw [off, ite_eq_right (mem_erase.mp hi).1]
    rw [eq, off, ite_eq_left rfl, norm_zero, zero_add]
    exact hc j
  have hrow (i : ι) : ‖z i‖ ≤ ‖gram G z i‖ + ∑ j, ‖off G i j‖ * ‖z j‖ := by
    have eq : gram G z i - (∑ j, off G i j * z j) = z i := by
      change (∑ j, G i j * z j) - _ = _
      rw [← sum_sub_distrib, sum_eq_single i]
      · simp [off, hd]
      · intro j _ hj
        rw [off, ite_eq_right (Ne.symm hj), sub_self]
      · simp
    calc
      ‖z i‖ = ‖gram G z i - (∑ j, off G i j * z j)‖ := congrArg norm eq.symm
      _ ≤ _ := by
        apply (norm_sub_le _ _).trans
        apply add_le_add le_rfl
        simpa only [norm_mul] using norm_sum_le (univ : Finset ι) (fun j => off G i j * z j)
  have hsum := sum_le_sum (s := univ) (fun i _ => hrow i)
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ) (f := fun i j => ‖off G i j‖ * ‖z j‖)]
    at hsum
  have hh : (∑ j, ∑ i, ‖off G i j‖ * ‖z j‖) ≤ (99/200) * ∑ j, ‖z j‖ := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (norm_nonneg _)
  linarith

theorem solve (G : ι → ι → ℂ) (hd : ∀ i, G i i = 1)
    (hc : ∀ j, (∑ i ∈ univ.erase j, ‖G i j‖) ≤ 99/200)
    (b : ι → ℂ) (hb : (∑ i, ‖b i‖) ≤ 99/200) :
    ∃ z : ι → ℂ, (∑ i, ‖z i‖) ≤ 99/101 ∧ ∀ i, (∑ j, G i j * z j) = b i := by
  have hi : Function.Injective (gram G) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h := gram_estimate G hd hc z
    rw [hz] at h
    simp only [Pi.zero_apply, norm_zero, sum_const_zero] at h
    funext i
    have hi : ‖z i‖ ≤ ∑ j, ‖z j‖ :=
      single_le_sum (f := fun j => ‖z j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    exact norm_le_zero_iff.mp (by linarith)
  obtain ⟨z, hz⟩ := (LinearMap.surjective_of_injective hi) b
  refine ⟨z, ?_, fun i => congrFun hz i⟩
  have h := gram_estimate G hd hc z
  rw [hz] at h
  linarith

end HD03.Unit
end
end

-- UnitGram
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

variable {P : ℕ} [NeZero P] {B : ℕ}

/-- Each off-diagonal column uses distinct nonprincipal characters of conductor at most B². -/
private theorem column (F : DirichletCharacter ℂ P → ℂ)
    (hF : (∑ χ ∈ (small P (B^2)).erase 1, ‖F χ‖) ≤ 99/200)
    (j : ↥(small P B)) :
    (∑ i ∈ univ.erase j, ‖F (i.1 * j.1⁻¹)‖) ≤ 99/200 := by
  let f (i : ↥(small P B)) := i.1 * j.1⁻¹
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (mul_right_cancel h)
  have hsub : (univ.erase j).image f ⊆ (small P (B^2)).erase 1 := by
    intro χ hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hi).1 (Subtype.ext (mul_inv_eq_one.mp h)),
      div_small i.2 j.2⟩
  apply le_trans _ hF
  calc
    _ = ∑ χ ∈ (univ.erase j).image f, ‖F χ‖ := (sum_image inj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)

/-- Include the principal character, so the same system fixes total mass as well. -/
theorem correct (F : DirichletCharacter ℂ P → ℂ) (hb : 1 ≤ B) (h1 : F 1 = 1)
    (hF : (∑ χ ∈ (small P (B^2)).erase 1, ‖F χ‖) ≤ 99/200) :
    ∃ z : ↥(small P B) → ℂ, (∑ i, ‖z i‖) ≤ 99/101 ∧
      ∀ χ ∈ small P B, F χ + (∑ j : ↥(small P B), F (χ * j.1⁻¹) * z j) = if χ = 1 then 1 else 0 := by
  let e : ↥(small P B) := ⟨1, one_small hb⟩
  let G (i j : ↥(small P B)) := F (i.1 * j.1⁻¹)
  have hd (i : ↥(small P B)) : G i i = 1 := by simp [G, h1]
  let b (i : ↥(small P B)) := (if i = e then 1 else 0) - G i e
  have hsum : (∑ i, ‖b i‖) ≤ 99/200 := by
    rw [← add_sum_erase _ _ (mem_univ e)]
    have he : b e = 0 := by simp [b, hd]
    rw [he, norm_zero, zero_add]
    apply le_trans _ (column F hF e)
    exact le_of_eq (sum_congr rfl fun i hi => by simp [b, (mem_erase.mp hi).1, G])
  obtain ⟨z, hz, he⟩ := solve G hd (column F hF) b hsum
  refine ⟨z, hz, ?_⟩
  intro χ hχ
  have hi := he ⟨χ, hχ⟩
  simp only [G, b, e, Subtype.mk.injEq, inv_one, mul_one] at hi
  rw [hi, add_sub_cancel]

end HD03.Unit
end
end

-- UnitUniform
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

variable {α : Type} {P : ℕ} [NeZero P] {B : ℕ}

def Balanced (P B : ℕ) [NeZero P] (s : Finset α) (x : α → ℕ) (v : α → ℂ) : Prop :=
  ∀ χ ∈ small P B, (∑ p ∈ s, v p * χ (x p : ZMod P)) = if χ = 1 then 1 else 0

variable {s : Finset α} {x : α → ℕ} {v : α → ℂ}

theorem Balanced.real (h : Balanced P B s x v) :
    Balanced P B s x (fun p => ((v p).re : ℂ)) := by
  intro χ hχ
  have hi : χ⁻¹ ∈ small P B := by rw [mem_small, conductor_inv]; exact mem_small.mp hχ
  have hh := congrArg (conj : ℂ → ℂ) (h χ⁻¹ hi)
  have hinv (a : ZMod P) : conj (χ⁻¹ a) = χ a := by
    change star (χ⁻¹ a) = χ a
    rw [MulChar.star_apply', inv_inv]
  simp only [map_sum, map_mul, hinv, inv_eq_one, apply_ite (conj : ℂ → ℂ), map_one, map_zero]
    at hh
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [Finset.mul_sum]
  have hre (w : ℂ) : 2 * (w.re : ℂ) = w + conj w := by
    apply Complex.ext <;> simp [two_mul]
  simp_rw [← mul_assoc, hre, add_mul]
  rw [sum_add_distrib, h χ hχ, hh, two_mul]

theorem Balanced.mass (h : Balanced P B s x v) (hb : 1 ≤ B)
    (hx : ∀ p ∈ s, (x p).Coprime P) : (∑ p ∈ s, (v p).re) = 1 := by
  have h1 := h.real 1 (one_small hb)
  rw [ite_eq_left rfl] at h1
  have hsum : (∑ p ∈ s, ((v p).re : ℂ)) = 1 := by
    apply Eq.trans _ h1
    exact sum_congr rfl fun p hp => by
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hx p hp)), mul_one]
  exact_mod_cast hsum

private theorem Balanced.level (h : Balanced P B s x v) (hx : ∀ p ∈ s, (x p).Coprime P)
    {k : ℕ} [NeZero k] (hk : k ≤ B) (hd : k ∣ P) (χ : DirichletCharacter ℂ k) :
    (∑ p ∈ s, v p * χ (x p : ZMod k)) = if χ = 1 then 1 else 0 := by
  have hc : changeLevel hd χ ∈ small P B := by
    rw [mem_small, conductor_changeLevel]
    exact (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level).trans hk
  have a := h (changeLevel hd χ) hc
  rw [changeLevel_eq_one_iff hd] at a
  apply Eq.trans _ a
  apply sum_congr rfl
  intro p hp
  have he := changeLevel_eq_cast_of_dvd' χ hd (hx p hp).isCoprime
  simp only [Int.cast_natCast] at he
  rw [he]

private theorem Balanced.point (h : Balanced P B s x v) (hx : ∀ p ∈ s, (x p).Coprime P)
    {k : ℕ} [NeZero k] (hk : k ≤ B) (hd : k ∣ P) (a : (ZMod k)ˣ) :
    (∑ p ∈ s, if (a : ZMod k) = x p then v p else 0) = 1 / (k.totient : ℂ) := by
  have ht : 0 < k.totient := Nat.totient_pos.mpr (NeZero.pos k)
  rw [eq_div_iff (by exact_mod_cast ht.ne'), Finset.sum_mul]
  calc
    _ = ∑ p ∈ s, v p * ∑ χ : DirichletCharacter ℂ k, χ ((a : ZMod k)⁻¹) * χ (x p) := by
      apply sum_congr rfl
      intro p _
      rw [sum_char_inv_mul_char_eq ℂ a.isUnit]
      split <;> simp
    _ = ∑ χ : DirichletCharacter ℂ k, χ ((a : ZMod k)⁻¹) *
        (∑ p ∈ s, v p * χ (x p)) := by
      simp_rw [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 1 := by
      rw [sum_eq_single 1]
      · rw [h.level hx hk hd, ite_eq_left rfl, mul_one]
        rw [ZMod.inv_coe_unit, MulChar.one_apply_coe]
      · intro χ _ hχ
        rw [h.level hx hk hd, ite_eq_right hχ, mul_zero]
      · simp

theorem Balanced.uniform (h : Balanced P B s x v) (hx : ∀ p ∈ s, (x p).Coprime P)
    {k : ℕ} [NeZero k] (hk : k ≤ B) (hd : k ∣ P) (f : ZMod k → ℂ) :
    (∑ p ∈ s, v p * f (x p : ZMod k)) =
      (∑ a : (ZMod k)ˣ, f a) / (k.totient : ℂ) := by
  calc
    _ = ∑ p ∈ s, ∑ a : (ZMod k)ˣ,
        (if (a : ZMod k) = x p then v p else 0) * f a := by
      apply sum_congr rfl
      intro p hp
      let b := ZMod.unitOfCoprime (x p) ((hx p hp).of_dvd_right hd)
      have hb : (b : ZMod k) = x p := rfl
      rw [sum_eq_single b]
      · rw [ite_eq_left hb, hb]
      · intro a _ ha
        rw [ite_eq_right (fun h' => ha (Units.ext (h'.trans hb.symm))), zero_mul]
      · simp
    _ = _ := by
      rw [sum_comm, Finset.sum_div]
      apply sum_congr rfl
      intro a _
      rw [← Finset.sum_mul, h.point hx hk hd]
      ring

end HD03.Unit
end
end

-- UnitLaw
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

variable {P B : ℕ} [NeZero P]

def prodIndex (p : ℕ × ℕ) := p.1 * p.2

omit [NeZero P] in
private theorem prod_freq (T U : Finset ℕ) (χ : DirichletCharacter ℂ P) :
    (∑ p ∈ T ×ˢ U, χ (prodIndex p : ZMod P) / ((T.card : ℂ) * U.card)) =
      pair T U χ := by
  rw [← Finset.sum_div, pair, freq, freq, div_mul_div_comm, Finset.sum_product]
  simp only [prodIndex, Nat.cast_mul, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]

def phase (z : ↥(small P B) → ℂ) (n : ℕ) : ℂ :=
  ∑ j : ↥(small P B), j.1⁻¹ (n : ZMod P) * z j

private theorem phase_norm (z : ↥(small P B) → ℂ) (hz : (∑ j, ‖z j‖) ≤ 99/101) (n : ℕ) :
    ‖phase z n‖ ≤ 99/101 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ hz
  exact sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (j.1⁻¹.norm_le_one _)

def law (T U : Finset ℕ) (z : ↥(small P B) → ℂ) (p : ℕ × ℕ) : ℂ :=
  (1 + phase z (prodIndex p)) / ((T.card : ℂ) * U.card)

theorem law_bounds {T U : Finset ℕ} {ht hu : ℝ} (ht0 : 0 < ht) (hu0 : 0 < hu)
    (htc : 0.99 * ht ≤ (T.card : ℝ)) (huc : 0.81 * hu ≤ (U.card : ℝ))
    (z : ↥(small P B) → ℂ) (hz : (∑ j, ‖z j‖) ≤ 99/101) (p : ℕ × ℕ) :
    0 ≤ (law T U z p).re ∧ (law T U z p).re ≤ 1000 / (ht * hu) := by
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans (phase_norm z hz (prodIndex p)))
  have ht1 : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) htc
  have hu1 : 0 < (U.card : ℝ) := lt_of_lt_of_le (by positivity) huc
  have he : ((T.card : ℂ) * U.card) = (((T.card : ℝ) * U.card : ℝ) : ℂ) := by simp
  rw [law, he, Complex.div_ofReal_re, Complex.add_re, Complex.one_re]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul htc huc (by positivity) ht1.le
  have hn : 1 + (phase z (prodIndex p)).re ≤ 2 := by linarith
  nlinarith only [hh, mul_le_mul_of_nonneg_right hn (mul_pos ht0 hu0).le, mul_pos ht0 hu0]

private theorem law_eval (T U : Finset ℕ) (z : ↥(small P B) → ℂ)
    (χ : DirichletCharacter ℂ P) :
    (∑ p ∈ T ×ˢ U, law T U z p * χ (prodIndex p : ZMod P)) =
      pair T U χ + ∑ j : ↥(small P B), pair T U (χ * j.1⁻¹) * z j := by
  let d := (T.card : ℂ) * U.card
  have step (p : ℕ × ℕ) : law T U z p * χ (prodIndex p : ZMod P) =
      χ (prodIndex p : ZMod P) / d + ∑ j : ↥(small P B),
        ((χ * j.1⁻¹) (prodIndex p : ZMod P) / d) * z j := by
    dsimp only [law, phase, d]
    rw [div_mul_eq_mul_div, add_mul, one_mul, add_div, Finset.sum_mul, Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [MulChar.mul_apply]
    ring
  simp_rw [step]
  rw [sum_add_distrib, prod_freq, sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, prod_freq]

theorem exist_law {T U : Finset ℕ} (hB : 1 ≤ B)
    (h1 : pair T U (1 : DirichletCharacter ℂ P) = 1)
    (hF : (∑ χ ∈ (small P (B^2)).erase 1, ‖pair T U χ‖) ≤ 99/200) :
    ∃ z : ↥(small P B) → ℂ, (∑ j, ‖z j‖) ≤ 99/101 ∧
      Balanced P B (T ×ˢ U) prodIndex (law T U z) := by
  obtain ⟨z, hz, he⟩ := correct (pair T U) hB h1 hF
  refine ⟨z, hz, ?_⟩
  intro χ hχ
  rw [law_eval, he χ hχ]

end HD03.Unit
end
end

-- UnitWeights
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

theorem weights (B : ℕ) (T U : Finset ℕ) (ht hu : ℝ) (hB : 1 ≤ B)
    (ht0 : 0 < ht) (hu0 : 0 < hu)
    (htc : 0.99 * ht ≤ (T.card : ℝ)) (huc : 0.81 * hu ≤ (U.card : ℝ))
    (htcop : ∀ t ∈ T, ∀ k : ℕ, 1 ≤ k → k ≤ B^2 → k.Coprime t)
    (hucop : ∀ u ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ B^2 → k.Coprime u)
    (hbt : ∀ {ι : Type} [Fintype ι] {χ : ι → ℕ → ℂ}, Box.CharacterFamily B χ →
      (∑ j, ‖∑ t ∈ T, χ j t‖^2) ≤ (T.card:ℝ) * (2.02*ht))
    (hbu : ∀ {ι : Type} [Fintype ι] {χ : ι → ℕ → ℂ}, Box.CharacterFamily B χ →
      (∑ j, ‖∑ u ∈ U, χ j u‖^2) ≤ (U.card:ℝ) * hu) :
    ∃ W : ℕ → ℕ → ℝ, GoodWeights B T U ht hu W := by
  let P := Nat.factorial (B^2)
  let : NeZero P := ⟨(Nat.factorial_pos _).ne'⟩
  have ht' (t) (ht : t ∈ T) : t.Coprime P := coprime_level (htcop t ht)
  have hu' (u) (hu : u ∈ U) : u.Coprime P := coprime_level (hucop u hu)
  have hx : ∀ p ∈ T ×ˢ U, (prodIndex p).Coprime P := by
    intro p hp
    obtain ⟨ht, hu⟩ := mem_product.mp hp
    exact (ht' _ ht).mul_left (hu' _ hu)
  have hb2 : 1 ≤ B^2 := Nat.one_le_pow _ _ hB
  have het := energy hb2 ht' ht0 (by norm_num : (0:ℝ) < 0.99) (by norm_num : (0:ℝ) ≤ 2.02)
    htc (hbt (system P B))
  have heu := energy hb2 hu' hu0 (by norm_num : (0:ℝ) < 0.81) (by norm_num : (0:ℝ) ≤ 1) huc
    (by rw [one_mul]; exact hbu (system P B))
  have ht1 : 0 < T.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) htc : 0 < (T.card:ℝ))
  have hu1 : 0 < U.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) huc : 0 < (U.card:ℝ))
  have hf : pair T U (1 : DirichletCharacter ℂ P) = 1 := by
    rw [pair, freq_one ht1 ht', freq_one hu1 hu', mul_one]
  obtain ⟨z, hz, hbal⟩ := exist_law hB hf (pair_bound het heu)
  refine ⟨fun t u => (law T U z (t,u)).re,
    fun t _ u _ => law_bounds ht0 hu0 htc huc z hz (t,u), ?_, ?_⟩
  · simpa only [Finset.sum_product] using hbal.mass hB hx
  · intro k hk hkb f
    have hd : k ∣ P := Nat.dvd_factorial (NeZero.pos k)
      (hkb.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) B))
    simpa only [Finset.sum_product, prodIndex] using hbal.real.uniform hx hkb hd f

end HD03.Unit
end
end

-- UnitBoxes
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

private theorem cast_ge_one {Y n : ℕ} (hy : 1 < (Y:ℝ)) (hn : n ≠ 0) :
    1 < ((Y^n : ℕ) : ℝ) := by
  rw [Nat.cast_pow]
  exact one_lt_pow₀ hy hn

private theorem cast_lt_power {Y B n k : ℕ} {J : ℝ} (hy : 1 < (Y:ℝ)) (hb : B = Y^n)
    (hJ : (Y:ℝ)^k ≤ J) (h : n*2 < k) : ((B^2 : ℕ) : ℝ) < J := by
  rw [hb, ← pow_mul, Nat.cast_pow]
  exact lt_of_lt_of_le (pow_lt_pow_right₀ hy h) hJ

theorem boxes {Y Z B M : ℕ} (hy : 2 ≤ Y) (hz : Z = Y^187500001)
    (hb : B = Y^10000) (hm : M = Y^100000) (h : Box.Bounds Y Z B M)
    {J A : ℝ} (hJ : (Y:ℝ)^186750000 ≤ J) (hJ' : J ≤ (Y:ℝ)^188250000)
    (hA : 0 < A) (hZa : (Z:ℝ)^432 ≤ A^100) (haZ : A^100 ≤ (Z:ℝ)^434)
    {i j : ℕ} (hi : i ∈ Box.primeBins J M) (hj : j ∈ Box.roughBins Z A M) :
    ∃ W : ℕ → ℕ → ℝ, GoodWeights B (Box.primes (Box.bin J M i))
      (Box.rough Z (Box.bin A M j)) ((J/M) / Real.log J) ((A/M) / (1.65 * Real.log Z)) W := by
  have hy1 : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < Y from hy)
  have hy0 : 0 < Y := lt_of_lt_of_le (by decide) hy
  have hm0 : 0 < M := hm.symm ▸ pow_pos hy0 _
  have hb0 : 1 ≤ B := hb.symm ▸ pow_pos hy0 10000
  have hz0 : 1 < (Z:ℝ) := by
    rw [hz]
    exact cast_ge_one hy1 (n := 187500001) (by decide)
  have hJ0 : 1 < J := lt_of_lt_of_le (one_lt_pow₀ hy1 (by decide)) hJ
  have hm1 : 0 < (M:ℝ) := by exact_mod_cast hm0
  have hJ1 : 0 < J := lt_trans zero_lt_one hJ0
  have ht : 0 < (J/M) / Real.log J := div_pos (div_pos hJ1 hm1) (Real.log_pos hJ0)
  have hu : 0 < (A/M) / (1.65 * Real.log Z) :=
    div_pos (div_pos hA hm1) (mul_pos (by norm_num) (Real.log_pos hz0))
  have hbt : ((B^2 : ℕ) : ℝ) < J :=
    cast_lt_power (n := 10000) (k := 186750000) hy1 hb hJ (by decide)
  have hbu : B^2 ≤ Z := by
    have aux {i j : ℕ} (hi : B = Y^i) (hj : Z = Y^j) (hij : i*2 ≤ j) : B^2 ≤ Z := by
      rw [hi, hj, ← pow_mul]
      exact Nat.pow_le_pow_right hy0 hij
    exact aux (i := 10000) (j := 187500001) hb hz (by decide)
  obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
  obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
  refine weights _ _ _ _ _ hb0 ht hu ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← mul_div_assoc]
    exact hi2
  · rw [← mul_div_assoc]
    exact hj2
  · intro t htm k hk hkb
    obtain ⟨htb, htp⟩ := Box.mem_primes.mp htm
    have hkt : (k:ℝ) < t := by
      apply lt_of_le_of_lt (Nat.cast_le.mpr hkb)
      exact lt_of_lt_of_le hbt ((le_add_of_nonneg_right (by positivity)).trans
        (Box.mem_bin.mp htb).1)
    exact (htp.coprime_iff_not_dvd.mpr
      (fun hd => (show k < t by exact_mod_cast hkt).not_ge (Nat.le_of_dvd hk hd))).symm
  · intro u hum k hk hkb
    have hr := (Box.mem_rough.mp hum).2
    exact Nat.coprime_of_dvd fun p hp hpk hpu =>
      (hr p hp hpu).not_ge ((Nat.le_of_dvd hk hpk).trans (hkb.trans hbu))
  · intro ι hι χ hχ
    rw [← mul_div_assoc]
    exact h.prime_bound hχ J hJ hJ' i (mem_range.mp hi1)
  · intro ι hι χ hχ
    exact h.rough_bound hχ A hA hZa haZ j (mem_range.mp hj1)

end HD03.Unit
end
end
