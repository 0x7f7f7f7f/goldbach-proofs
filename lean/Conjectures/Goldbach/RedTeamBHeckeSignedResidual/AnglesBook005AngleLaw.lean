import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook004PrimeMass
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book005AngleLaw, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- AngleLaw.Statements
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {X : ℝ} {N p u : ℕ} {h : ℤ}
def valid (N : ℕ) (X : ℝ) (h : ℤ) := (good N X).filter fun p : ℕ => 0 < (p:ℤ)+h
def translated (h : ℤ) (A : ℕ → ℕ) (p : ℕ) := A (hop h p)
def cap (X : ℝ) := exp (log X ^ (1/4:ℝ))
def truncated (X : ℝ) (n : ℕ) :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ cap X), n.factorization p
def output (N : ℕ) (θ : ℕ → ℝ) (X : ℝ) (h : ℤ) (A : ℕ → ℕ) (J : Set ℝ) (j : ℤ) :=
  (∑ p ∈ (Icc 2 ⌊X⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ N ∧ θ p ∈ J ∧
    0 < (p : ℤ)+h ∧ (A ((p : ℤ)+h).toNat : ℤ) = j), Real.log p)/X
lemma valid_sub (N : ℕ) (X : ℝ) (h : ℤ) : valid N X h ⊆ good N X := filter_subset _ _
lemma mem_valid (hx : 0 ≤ X) :
    p ∈ valid N X h ↔ p.Prime ∧ ¬p ∣ N ∧ (p:ℝ) ≤ X ∧ 0 < (p:ℤ)+h := by
  rw [valid,mem_filter,mem_good hx]
  tauto
lemma output_eq (N : ℕ) (θ : ℕ → ℝ) (X : ℝ) (h : ℤ) (A : ℕ → ℕ) (J : Set ℝ) (j : ℤ) :
    output N θ X h A J j = joint (valid N X h) (translated h A) θ X J j := by
  rw [output,joint,valid,good,filter_filter,filter_filter]
  apply congrArg (fun x : ℝ => x / X)
  exact sum_congr (filter_congr fun p _ => by unfold translated hop; tauto) fun _ _ => rfl
def Joint (N : ℕ) (θ : ℕ → ℝ) (X : ℝ) (h : ℤ) (A : ℕ → ℕ) (v E : ℝ) : Prop :=
  ∀ (J : Set ℝ) (j : ℤ), J.OrdConnected → J ⊆ Set.Icc 0 π →
    |output N θ X h A J j - ST J * exp (-((j:ℝ)-v)^2/(2*v)) / √(2*π*v)| ≤ E
def FixedMain (N : ℕ) (h : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    Main (valid N X h) (translated h (truncated X)) X (center X/4) (C/center X)
def FixedMoments (N : ℕ) (θ : ℕ → ℝ) (h : ℤ) : Prop :=
  ∀ᶠ X : ℝ in atTop,
    Moments (valid N X h) (translated h (truncated X)) θ X (center X)
def Fixed (N : ℕ) (θ : ℕ → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      Joint N θ X h (truncated X) (center X/4) (C/center X)
end GLPrime.Law
end
end

-- AngleLaw.Prime
section
noncomputable section
open Finset Filter OGP.Gain.Pairs GoldbachSubexp
open ArithmeticFunction (vonMangoldt_apply_prime vonMangoldt_nonneg)
open HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.AP
variable {q b p N H : ℕ} {S : Finset ℕ} {X Y : ℝ} {h : ℤ}
def line (S : Finset ℕ) (q b : ℕ) := S.filter (fun n => n % q=b)
def allLine (H q b : ℕ) := line (range (H+1)) q b
def density (q b : ℕ) : ℝ := if b.Coprime q then (q.totient:ℝ)⁻¹ else 0
def primary (q b : ℕ) (Y : ℝ) := Y*density q b
lemma density_nn (q b : ℕ) : 0 ≤ density q b := by unfold density; positivity
lemma density_le (hq : 0 < q) (b : ℕ) : density q b ≤ 1 := by
  unfold density
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq)
  exact zero_le_one
lemma total_tail (hH : 16 ≤ H) :
    ∑ n ∈ range (H+1), (Λ n-mark n) ≤ 2*√H*log H^2 := by
  have ht := prime_tail (1 : DirichletCharacter ℂ 1) 0 hH
  simp only [twistedArchCoeff,GoldbachSmoothing.twistedCoefficient,Pi.mul_apply,
    tw,phase,DirichletCharacter.modOne_eq_one',Complex.ofReal_zero,zero_mul,one_mul,
    Complex.cpow_zero,mul_one,← real_pl] at ht
  rw [← Complex.ofReal_sum,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,← Real.sqrt_eq_rpow] at ht
  rw [sum_sub_distrib]
  exact (le_abs_self _).trans ht
lemma prime_tail_on (hH : 16 ≤ H) (hs : S ⊆ range (H+1)) :
    |(∑ n ∈ S, mark n) - (∑ n ∈ S, Λ n)| ≤ 2*√H*log H^2 := by
  have hn (n : ℕ) : 0 ≤ Λ n-mark n := by
    unfold mark
    split
    next hp => rw [vonMangoldt_apply_prime hp,sub_self]
    rw [sub_zero]
    exact vonMangoldt_nonneg
  rw [abs_sub_comm,← sum_sub_distrib,abs_of_nonneg (sum_nonneg fun n _ => hn n)]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hn n)).trans (total_tail hH)
lemma raw :
    ∃ C : ℝ, 0 < C ∧ ∀ H q b : ℕ, 16 ≤ H → 0 < q → b < q → b.Coprime q →
    |(∑ p ∈ allLine H q b, mark p) - primary q b H| ≤
      C*√H*(log (2*q*H))^2 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError grh_goldbach
  refine ⟨2+C,by positivity,?_⟩
  intro H q b hH hq hb hc
  have h₁ := h q b H hq hc (by omega)
  rw [Nat.mod_eq_of_lt hb] at h₁
  have h₂ := prime_tail_on hH (show allLine H q b ⊆ range (H+1) from filter_subset _ _)
  have hv : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hw : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl : log H^2 ≤ log (2*q*H)^2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg hw) _ 2
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [primary,density,ite_eq_left hc,← div_eq_mul_inv,add_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h₂.trans
    (mul_le_mul_of_nonneg_left hl (by positivity))) h₁)
lemma included (hx : 0 ≤ Y) :
    line (valid N Y h) q b ⊆ allLine ⌊Y⌋₊ q b := by
  intro p hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  have ht := ((mem_valid hx).mp hp).2.2.1
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ht)),hb⟩
lemma missing (hN : 0 < N) (hn : N ≤ √X) (hh : ↑h.natAbs ≤ √X) (hy : 0 ≤ Y)
    (hp : p ∈ allLine ⌊Y⌋₊ q b) (ha : p ∉ line (valid N Y h) q b) (hr : p.Prime) :
    (p:ℝ) ≤ √X := by
  by_contra! hs
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  have hv : (p:ℝ) ≤ Y := (Nat.le_floor_iff hy).mp (Nat.lt_succ_iff.mp (mem_range.mp hp))
  have ht : h.natAbs < p := Nat.cast_lt.mp (hh.trans_lt hs)
  have hw : ¬ p ∣ N := fun hd => hs.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hN hd)).trans hn)
  exact ha (mem_filter.mpr ⟨(mem_valid hy).mpr ⟨hr,hw,hv,by omega⟩,hb⟩)
lemma thin_count (hx : 1 ≤ X)
    (hs : ∀ n ∈ S, n.Prime → (n:ℝ) ≤ √X) :
    (∑ n ∈ S, mark n) ≤ √X * log X := by
  let T := S.filter Nat.Prime
  have he : (∑ n ∈ S, mark n) = ∑ n ∈ T, log n := by rw [sum_filter]; rfl
  have ht : T ⊆ Icc 1 ⌊√X⌋₊ := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor (hs n hn hp)⟩
  have hl : √X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  rw [he]
  refine (sum_le_card_nsmul _ _ (log X) ?_).trans ?_
  · intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) ((hs n hn hp).trans hl)
  rw [nsmul_eq_mul]
  have hc := card_le_card ht
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (Real.sqrt_nonneg X))) (Real.log_nonneg hx)
lemma drop_cost (hx : 1 ≤ X) (hN : 0 < N) (hn : N ≤ √X)
    (hh : ↑h.natAbs ≤ √X) (hy : 0 ≤ Y) (q b : ℕ) :
    |(∑ p ∈ line (valid N Y h) q b, log p) - ∑ n ∈ allLine ⌊Y⌋₊ q b, mark n| ≤
      √X*log X := by
  have he : (∑ p ∈ line (valid N Y h) q b, log p) =
      ∑ p ∈ line (valid N Y h) q b, mark p :=
    sum_congr rfl fun p hp => (ite_eq_left ((mem_valid hy).mp (mem_filter.mp hp).1).1).symm
  rw [he,abs_sub_comm,← sum_sdiff_eq_sub (included hy),abs_of_nonneg
    (sum_nonneg fun n _ => mark_nn n)]
  exact thin_count hx fun _ hp =>
    missing hN hn hh hy (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
end GLPrime.Law.AP
end
end

-- AngleLaw.Progressions
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.AP
variable {N q H b : ℕ} {X Y C : ℝ} {h : ℤ}
lemma absorb : ∀ᶠ X : ℝ in atTop, √X * (log X)^4 ≤ X^(3/4:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),log_power_small (by norm_num : (0:ℝ)<1/4) 4]
    with X hx hl
  rw [Real.sqrt_eq_rpow,show (3:ℝ)/4 = 1/2+1/4 by norm_num,Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_left hl (by positivity)
lemma not_unit (hx : 1 ≤ X) (hq : 0 < q) (hr : (q:ℝ) ≤ √X) (hc : ¬b.Coprime q) :
    |(∑ n ∈ allLine H q b, mark n) - primary q b H| ≤ √X * log X := by
  rw [primary,density,ite_eq_right hc,mul_zero,sub_zero,abs_of_nonneg
    (sum_nonneg fun n _ => mark_nn n)]
  apply thin_count hx
  intro n hn hp
  have hv : n ≡ b [MOD q] := by
    have he := (mem_filter.mp hn).2
    exact he.trans (Nat.mod_eq_of_lt (he ▸ Nat.mod_lt n hq)).symm
  have hd : n ∣ q := by
    by_contra h
    exact hc (hv.gcd_eq.symm.trans (hp.coprime_iff_not_dvd.mpr h))
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hq hd)).trans hr
lemma short (hx : 1 ≤ X) (hs : 16 ≤ √X) (hH : H < 16) (hq : 0 < q) (b : ℕ) :
    |(∑ n ∈ allLine H q b, mark n) - primary q b H| ≤ √X * log X + √X := by
  have hh : (H:ℝ) ≤ √X := (by exact_mod_cast hH.le : (H:ℝ) ≤ 16).trans hs
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (sum_nonneg fun n _ => mark_nn n)]
    exact thin_count hx fun n hn _ => (Nat.cast_le.mpr (Nat.lt_succ_iff.mp
      (mem_range.mp (mem_filter.mp hn).1))).trans hh
  rw [primary,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (density_nn _ _))]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (density_le hq b)).trans hh
lemma big_log (hx : 2 ≤ X) (hH : 16 ≤ H) (hh : (H:ℝ) ≤ X)
    (hq : 0 < q) (hr : (q:ℝ) ≤ √X) :
    (log (2*q*H))^2 ≤ (3*log X)^2 := by
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  have h₂ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb : 1 ≤ 2*(q:ℝ)*H := one_le_mul_of_one_le_of_one_le (by linarith) h₁
  have hu : (q:ℝ) ≤ X := hr.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  refine pow_le_pow_left₀ (Real.log_nonneg hb) ?_ 2
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hx,
    Real.log_le_log (by positivity) hu,Real.log_le_log (by positivity) hh]
lemma adjust (hq : 0 < q) (hy : 0 ≤ Y) (b : ℕ) :
    |primary q b ⌊Y⌋₊ - primary q b Y| ≤ 1 := by
  rw [primary,primary,← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hy)),
    abs_of_nonneg (density_nn _ _)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le hy)) (density_le hq b)).trans
    (by linarith only [Nat.lt_floor_add_one Y])
lemma attend (hc : 0 < C) (hl : 9*C+10 ≤ log X) (hs : 16 ≤ √X) :
    √X*log X + (√X*log X + √X + C*√X*(3*log X)^2 + 1) ≤ √X*log X^4 := by
  have h₁ : 1 ≤ log X := by linarith
  have h₂ : log X ≤ log X ^ 2 := le_self_pow₀ h₁ (by decide)
  have hv : 2*log X + 2 + 9*C*log X^2 ≤ log X^4 := by
    have hm : 9*C+10 ≤ log X^2 := hl.trans h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hm (sq_nonneg (log X))]
  linarith only [hs,mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg X)]
theorem progressions :
    ∀ᶠ X : ℝ in atTop, ∀ (N : ℕ) (h : ℤ), 0 < N → (N:ℝ) ≤ √X → (h.natAbs:ℝ) ≤ √X →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ √X → ∀ b < q, ∀ Y : ℝ, 0 ≤ Y → Y ≤ X →
    |(∑ p ∈ line (valid N Y h) q b, log p) - primary q b Y| ≤ X^(3/4:ℝ) := by
  obtain ⟨C,hC,hu⟩ := raw
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_sqrt_atTop.eventually_ge_atTop 16,
    Real.tendsto_log_atTop.eventually_ge_atTop (9*C+10),absorb]
    with X hx hs hl ha N h hn hn' hh q hq hr b hb Y hy hy'
  have hx₁ : 1 ≤ X := by linarith
  have hx₂ := Real.log_nonneg hx₁
  have ht : |(∑ n ∈ allLine ⌊Y⌋₊ q b, mark n) - primary q b ⌊Y⌋₊| ≤
      √X*log X + √X + C*√X*(3*log X)^2 := by
    rcases lt_or_ge ⌊Y⌋₊ 16 with he|he
    · exact (short hx₁ hs he hq b).trans (le_add_of_nonneg_right (by positivity))
    by_cases hbc : b.Coprime q
    · have hv := (Nat.floor_le hy).trans hy'
      refine (hu _ q b he hq hb hbc).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hC.le)
        (big_log hx he hv hq hr) (sq_nonneg _) (by positivity)
    exact (not_unit hx₁ hq hr hbc).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg X)).trans (le_add_of_nonneg_right (by positivity)))
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add (drop_cost hx₁ hn hn' hh hy q b)
    ((abs_sub_le _ _ _).trans (add_le_add ht (adjust hq hy b)))) ?_)
  exact (attend hC hl hs).trans ha
end GLPrime.Law.AP
end
end

-- PrimeMass.Quadratic
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
structure Quad (f : ℕ) where
  pos : 0 < f
  six : 6 ∣ f
  ψ : DirichletCharacter ℂ f
  nontrivial : ψ ≠ 1
  order : ψ^2 = 1
namespace Quad
variable (Q : Quad f)
def label (n : ℕ) : ℕ := if n.Coprime f then (if Q.ψ n = 1 then 1 else 3) else 0
end Quad
end GLPrime.Mass
end
end

end Ogp01AnglesFixedProof
end SignedDelta
