import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Rosser
import Conjectures.Goldbach.Ogp01PrimeMass.Book002Engine
import Conjectures.Goldbach.Ogp01PrimeMass.Book003Local
import Conjectures.Goldbach.Ogp01PrimeMass.Book004PrimeMass
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01PrimeMassProof

-- AngleLaw.Statements
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {X : ℝ} {N p u : ℕ} {h : ℤ}
def valid (N : ℕ) (X : ℝ) (h : ℤ) := (good N X).filter fun p : ℕ => 0 < (p:ℤ)+h
def cap (X : ℝ) := exp (log X ^ (1/4:ℝ))
lemma mem_valid (hx : 0 ≤ X) :
    p ∈ valid N X h ↔ p.Prime ∧ ¬p ∣ N ∧ (p:ℝ) ≤ X ∧ 0 < (p:ℤ)+h := by
  rw [valid,mem_filter,mem_good hx]
  tauto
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

-- PrimeMass.AP
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Plain
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open GLPrime.Law GLPrime.Law.AP
lemma residue (h2 : 2 ∣ f) (hf : 0 < f) (hn : 0 < n) (h : f.Coprime n) :
    ∃ b < f*n, b.Coprime (f*n) ∧ ∀ p : ℕ, p % (f*n) = b ↔ f ∣ p+1 ∧ n ∣ p+2 := by
  let _ : NeZero (f*n) := ⟨(Nat.mul_pos hf hn).ne'⟩
  let e := ZMod.chineseRemainder h
  let a := e.symm (-1,-2)
  have he (p : ℕ) : p % (f*n) = a.val ↔ f ∣ p+1 ∧ n ∣ p+2 := by
    rw [← ZMod.val_natCast,(ZMod.val_injective _).eq_iff,
      ← e.injective.eq_iff,map_natCast,show e a = (-1,-2) from e.apply_symm_apply _,
      Prod.ext_iff,← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
    simp [eq_neg_iff_add_eq_zero]
  refine ⟨a.val,ZMod.val_lt a,?_,he⟩
  obtain ⟨h₁,h₂⟩ := (he a.val).mp (Nat.mod_eq_of_lt (ZMod.val_lt a))
  refine Nat.coprime_of_dvd fun q hq ha hd => ?_
  have hh : ¬ q ∣ f := fun hs => hq.not_dvd_one
    (by simpa using Nat.dvd_sub (dvd_trans hs h₁) ha)
  have hd' := (hq.dvd_mul.mp hd).resolve_left hh
  exact hh (dvd_trans (by simpa using Nat.dvd_sub (dvd_trans hd' h₂) ha : q ∣ 2) h2)
lemma valid_one (hy : 0 ≤ y) : p ∈ valid 1 y 0 ↔ p.Prime ∧ (p:ℝ) ≤ y := by
  rw [mem_valid hy]
  exact ⟨fun H => ⟨H.1,H.2.2.1⟩,fun H =>
    ⟨H.1,H.1.not_dvd_one,H.2,by simpa using H.1.pos⟩⟩
lemma dyadic (hx : 0 ≤ X) (q b : ℕ) :
    amount (line (window X) q b) = amount (line (valid 1 X 0) q b) -
      amount (line (valid 1 (X/2) 0) q b) := by
  have hh : 0 ≤ X/2 := by positivity
  have hs : line (valid 1 (X/2) 0) q b ⊆ line (valid 1 X 0) q b := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hc,he⟩ := (valid_one hh).mp ha
    exact mem_filter.mpr ⟨(valid_one hx).mpr ⟨hc,by linarith⟩,hb⟩
  have he : line (window X) q b =
      line (valid 1 X 0) q b \ line (valid 1 (X/2) 0) q b := by
    ext p
    simp only [line,window,mem_filter,mem_Ioc,Nat.floor_lt hh,Nat.le_floor_iff hx,
      Finset.mem_sdiff,valid_one hx,valid_one hh]
    grind
  rw [he,amount,amount,amount,eq_sub_iff_add_eq,sum_sdiff hs]
theorem dyadic_ap :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ √X →
      ∀ b < q, b.Coprime q →
        |amount (line (window X) q b) - X / (2*q.totient)| ≤ 2*X^(3/4:ℝ) := by
  filter_upwards [progressions,eventually_ge_atTop 1,Real.tendsto_sqrt_atTop.eventually_ge_atTop 1]
    with X hp hx hm q hq hq' b hb hc
  have hx' : 0 ≤ X := by linarith
  have he := hp 1 0 one_pos (by simpa using hm) (by simp) q hq hq' b hb
  have ha := he X hx' le_rfl
  have ht := he (X/2) (by positivity) (by linarith)
  simp only [primary,density,ite_eq_left hc] at ha ht
  rw [dyadic hx',amount,amount,show X/(2*q.totient) =
    X*(q.totient:ℝ)⁻¹ - X/2*(q.totient:ℝ)⁻¹ by ring]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp ht).1,(abs_le.mp ht).2]
lemma sample_eq (hr : 0 < r) (he : ∀ p : ℕ, p % (f*(r*d)) = b ↔ f ∣ p+1 ∧ r*d ∣ p+2) :
    sample f (fun _ => 1) X r d = amount (line (window X) (f*(r*d)) b) := by
  simp only [sample,Brun.count,base,amount,line,filter_filter,mul_one]
  refine sum_congr (filter_congr ?_) fun _ _ => rfl
  intro p _
  rw [he]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,by rw [← co_spec h₂]; exact Nat.mul_dvd_mul_left _ h₃⟩
  · rintro ⟨h₁,h₂⟩
    have hs := dvd_trans (dvd_mul_right r d) h₂
    refine ⟨⟨h₁,hs⟩,?_⟩
    rw [← co_spec hs] at h₂
    exact Nat.dvd_of_mul_dvd_mul_left hr h₂
end GLPrime.Mass.Plain
end
end

-- PrimeMass.Plain
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Plain
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
lemma prime_room (hx : 1 < X) (hf : (f:ℝ) ≤ X^(1/4:ℝ))
    (hr : (r:ℝ) ≤ X^(1/20:ℝ)) (hd : (d:ℝ) ≤ X^(1/20:ℝ)) :
    (↑(f*(r*d)):ℝ) ≤ √X := by
  have hx' := zero_lt_one.trans hx
  push_cast
  refine (mul_le_mul hf (mul_le_mul hr hd (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hx',← Real.rpow_add hx',Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
lemma id_main (hr : 0 < r) (hd : Squarefree d) (hc : f.Coprime (r*d)) :
    X / (2*(f*(r*d)).totient) = (1/(2*f.totient:ℝ))*X/r.totient *
      ∏ p ∈ d.primeFactors, localD r p := by
  rw [Nat.totient_mul hc,Nat.cast_mul,show X / (2*((f.totient:ℝ)*(r*d).totient)) =
    X / (2*f.totient) * (1/((r*d).totient:ℝ)) by ring,ratio hr hd]
  ring
theorem uniform (hf : 0 < f) (h2 : 2 ∣ f) :
    Uniform f σ (fun _ => 1) localD := by
  have ht := Nat.totient_pos.mpr hf
  refine ⟨1/20,1/(2*f.totient),by norm_num,by norm_num,by positivity,?_⟩
  filter_upwards [dyadic_ap,eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop f,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop 2]
    with X h hx hF hL r hr hu
  refine ⟨_,le_rfl,?_⟩
  intro d hd hc hd'
  have hn := Nat.mul_pos hr.1 (Nat.pos_of_ne_zero hd.ne_zero)
  have hv : f.Coprime (r*d) := Nat.coprime_mul_iff_right.mpr ⟨hr.2.1.symm,hc.symm⟩
  obtain ⟨b,hb,hb',he⟩ := residue h2 hf hn hv
  rw [sample_eq hr.1 he,← id_main hr.1 hd hv]
  refine (h _ (Nat.mul_pos hf hn) (prime_room hx hF hu hd') _ hb hb').trans ?_
  have hx₀ := zero_lt_one.trans hx
  refine (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ X^(3/4:ℝ))).trans ?_
  rw [← Real.rpow_add hx₀]
  norm_num
lemma twist : Twist (fun _ => True) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one,?_,fun n _ h => (h fun _ _ _ => trivial).elim⟩
  intro n hn
  exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩)
theorem lower : Lower 6 (fun _ => True) (fun _ => 1) :=
  Uniform.lower (dvd_refl 6) twist (dimension 6) (uniform (by decide) (by decide))
theorem shifted {F : ℕ → ℝ} {α : ℝ} (h : Arithmetic (fun _ => True) F)
    (hm : Harmonic F α) (hs : Scarce (fun _ => True) F) : Positive F α :=
  positive h (by norm_num : 0 < 6) twist lower hm hs
end GLPrime.Mass.Plain
end
end

-- PrimeMass.Compensate
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Abel
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model OGP.Gain.Pairs
open HolShift
variable {H : ℕ} {F G : ℕ → ℝ} {α : ℝ}
def Error (G : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
    Prime.total G H ≤ C / (center H)^2 * Prime.theta H
def scale (n : ℕ) := 1 + unionMass plain (primes n)
def toll (n : ℕ) := 1 / (scale n)^2
lemma scale_ge (n : ℕ) : 1 ≤ scale n :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
lemma scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_ge n)
lemma scale_mono : Monotone scale := by
  intro i j h
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (primes_mono (Nat.cast_le.mpr h))
    (fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
lemma toll_desc : Antitone toll := by
  intro i j h
  exact one_div_le_one_div_of_le (pow_pos (scale_pos i) 2)
    (pow_le_pow_left₀ (scale_pos i).le (scale_mono h) 2)
lemma scale_step (n : ℕ) :
    scale (n+1) = scale n + Prime.price (n+1) * Prime.mark (n+1) := by
  simp only [scale,Prime.mass_eq,plain,mul_one]
  rw [sum_range_succ _ (n+1),add_assoc]
lemma toll_bound (H : ℕ) :
    unionMass toll (primes H) ≤ 1 - 1/scale H := by
  induction H with
  | zero => simp [scale,primes,unionMass]
  | succ n ih =>
    have ht : 1/scale (n+1) + Prime.price (n+1) * (Prime.mark (n+1) * toll (n+1)) ≤
        1/scale n := by
      have hv : Prime.price (n+1) * Prime.mark (n+1) = scale (n+1) - scale n := by
        linarith only [scale_step n]
      rw [← mul_assoc,hv,toll]
      have h₁ := scale_pos n
      have h₂ := scale_pos (n+1)
      field_simp
      nlinarith [sq_nonneg (scale n-scale (n+1))]
    rw [Prime.mass_eq] at ih ⊢
    rw [sum_range_succ _ (n+1)]
    linarith only [ih,ht]
lemma toll_mass :
    ∀ᶠ H : ℕ in atTop, 1 / (center H)^2 * Prime.theta H ≤ 4 * Prime.total toll H := by
  obtain ⟨C,_,hc⟩ := plain_mertens
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hc,centers.eventually_ge_atTop (C+1),
    centers.eventually_gt_atTop 0] with H hh hy hy'
  have ht : scale H ≤ 2 * center H := by
    rw [scale]
    linarith only [(abs_le.mp hh).2,hy]
  have hu : 1/(center H)^2 ≤ 4*toll H := by
    have hp := scale_pos H
    rw [toll,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le ht 2]
  rw [Prime.theta,Prime.total,Prime.total,mul_sum,mul_sum]
  refine sum_le_sum fun p H' => ?_
  rw [plain,mul_one,mul_comm _ (Prime.mark p),mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
    (toll_desc (Nat.lt_succ_iff.mp (mem_range.mp H'))) (by norm_num))) (Prime.mark_nn p)
lemma Error.bounded (h : Error G) :
    ∃ K : ℝ, ∀ᶠ y : ℝ in atTop, unionMass G (primes y) ≤ K := by
  obtain ⟨C,hC,hc⟩ := h
  have hh : ∀ᶠ H : ℕ in atTop, Prime.total (fun p => G p - (C*4)*toll p) H ≤ 0 := by
    filter_upwards [hc,toll_mass] with H hg ht
    rw [Prime.total]
    simp_rw [mul_sub,mul_left_comm (Prime.mark _) (C*4),sum_sub_distrib,← mul_sum]
    apply sub_nonpos.mpr
    change Prime.total G H ≤ C*4*Prime.total toll H
    refine hg.trans ?_
    rw [mul_assoc,← mul_assoc,show C/(center H)^2 = C*(1/(center H)^2) by ring,
      mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hC.le
  obtain ⟨K,hk⟩ := Prime.abel hh
  refine ⟨K+C*4,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hk] with y hy
  have hv := toll_bound ⌊y⌋₊
  have ht : unionMass toll (primes ⌊y⌋₊) ≤ 1 :=
    hv.trans (sub_le_self _ (one_div_pos.mpr (scale_pos _)).le)
  have he : primes (⌊y⌋₊:ℝ) = primes y := by simp [primes]
  simp only [unionMass,sub_div,mul_div_assoc,sum_sub_distrib,← mul_sum] at hy
  rw [← he,unionMass]
  unfold unionMass at ht
  linarith only [hy,mul_le_mul_of_nonneg_left ht hC.le]
lemma rate_harmonic (hα : 0 ≤ α) (he : Error (fun p => α * plain p - F p)) : Harmonic F α := by
  obtain ⟨C,_,hc⟩ := plain_mertens
  obtain ⟨K,hk⟩ := he.bounded
  refine ⟨α*C+K,?_⟩
  filter_upwards [hc,hk] with y hy ht
  simp only [unionMass,sub_div,mul_div_assoc,sum_sub_distrib,← mul_sum] at ht
  rw [unionMass]
  unfold unionMass at hy
  linarith only [ht,mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hα]
end GLPrime.Mass.Abel
end
end

-- PrimeMass.Few
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Abel
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model OGP.Gain OGP.Gain.Pairs
open HolShift
variable {H : ℕ} {F G : ℕ → ℝ} {α c ε : ℝ}
lemma band_control (ha : ∀ p, 0 ≤ G p) (hα : 0 < α)
    (h : ∀ᶠ H : ℕ in atTop, Prime.total G H ≤ α * Prime.theta H) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y →
      unionMass G (primes y) - unionMass G (primes x) ≤
        α * (unionMass plain (primes y) - unionMass plain (primes x) + 2) := by
  let J := fun p => G p - α * plain p
  have he (n : ℕ) : Prime.total J n = Prime.total G n - α * Prime.theta n := by
    simp only [Prime.total,Prime.theta,J,mul_sub,mul_left_comm (Prime.mark _) α,
      sum_sub_distrib,mul_sum]
  obtain ⟨M,hm⟩ := eventually_atTop.mp
    (h.and ((eventually_ge_atTop 2).and ((logs.eventually_ge_atTop 1).and
      (Prime.pnt (by norm_num : (0:ℝ)<1)))))
  have hg (n) (hn : M ≤ n) : Prime.total J n ≤ 0 := by
    rw [he]
    exact sub_nonpos.mpr (hm n hn).1
  let D (n : ℕ) := unionMass J (primes n) - Prime.price n * Prime.total J n
  have hs (n) (hn : M ≤ n) : D (n+1) ≤ D n := by
    have ht := mul_le_mul_of_nonpos_right (Prime.price_desc (hm n hn).2.1) (hg n hn)
    unfold D
    rw [Prime.mass_eq,Prime.mass_eq,Prime.total,Prime.total,sum_range_succ _ (n+1),
      sum_range_succ (fun i => Prime.mark i * J i) (n+1)]
    unfold Prime.total at ht
    linarith only [ht]
  have hlo (n) (hn : M ≤ n) : -(2*α) ≤ Prime.price n * Prime.total J n := by
    obtain ⟨_,h2,hl,hp⟩ := hm n hn
    have hu : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hb : Prime.price n * Prime.theta n ≤ 2 := by
      rw [Prime.price,inv_mul_le_iff₀ (by positivity)]
      linarith only [(abs_le.mp hp).2,mul_le_mul_of_nonneg_right hl hu.le]
    have h0 : 0 ≤ Prime.total G n :=
      sum_nonneg fun p _ => mul_nonneg (Prime.mark_nn p) (ha p)
    rw [he]
    linarith only [mul_nonneg (Prime.price_pos h2).le h0,mul_le_mul_of_nonneg_left hb hα.le]
  filter_upwards [tendsto_nat_floor_atTop.eventually_ge_atTop M] with x hx y hy
  have hxy := Nat.floor_mono hy
  have hj (n) (hn : ⌊x⌋₊ ≤ n) : D n ≤ D ⌊x⌋₊ := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hs n (hx.trans hn)).trans ih
  have hv := hj _ hxy
  have ht := mul_nonpos_of_nonneg_of_nonpos (Prime.price_pos (hm _ (hx.trans hxy)).2.1).le
    (hg _ (hx.trans hxy))
  have hz : unionMass J (primes y) - unionMass J (primes x) ≤ 2*α := by
    have hfl (y : ℝ) : primes (⌊y⌋₊:ℝ) = primes y := by simp [primes]
    unfold D at hv
    rw [hfl,hfl] at hv
    linarith only [hv,ht,hlo _ hx]
  simp only [J,unionMass,sub_div,mul_div_assoc,sum_sub_distrib,← mul_sum] at hz
  unfold unionMass
  linarith only [hz]
def bad (σ : ℕ → Prop) (F : ℕ → ℝ) (c : ℝ) (p : ℕ) : ℝ :=
  if σ p ∧ F p < c then 1 else 0
def Few (σ : ℕ → Prop) (F : ℕ → ℝ) :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ H : ℕ in atTop,
    Prime.total (bad σ F c) H ≤ α * Prime.theta H
lemma low_mass (hw : 0 ≤ w) (hx : w ≤ X^2) (σ : ℕ → Prop) (F : ℕ → ℝ) (c : ℝ) :
    (∑ q ∈ low σ F X w c, 1/(q:ℝ)) =
    unionMass (bad σ F c) (primes (X^2)) - unionMass (bad σ F c) (primes w) := by
  have hs : primes (X^2) \ primes w = (primes (X^2)).filter fun p => p ∉ primes w := by
    ext p; simp only [Finset.mem_sdiff,mem_filter]
  rw [unionMass,unionMass,← sum_sdiff_eq_sub (primes_mono hx),hs,low,sum_filter,sum_filter]
  refine sum_congr rfl ?_
  intro p hp
  have he : p ∈ primes w ↔ (p:ℝ) ≤ w :=
    (mem_primes hw).trans (and_iff_right (primeSet_primes _ _ hp))
  simp only [he,not_le,bad]
  by_cases h : w < (p:ℝ) <;> simp [h,ite_div]
lemma Few.scarce (h : Few σ F) : Scarce σ F := by
  intro δ ε hd he
  by_cases hv : δ ≤ 2
  · obtain ⟨C,hC,hc⟩ := plain_mertens
    let L := |log 2|+|log δ|+2*C+2
    have hL : 0 < L := by unfold L; positivity
    obtain ⟨c,h₁,h₂,hh⟩ := h (ε/L) (by positivity)
    have ht := band_control (G := bad σ F c) (fun _ => by unfold bad;split <;> norm_num)
      (by positivity : 0 < ε/L) hh
    have hm := tendsto_rpow_atTop hd
    refine ⟨c,h₁,h₂,?_⟩
    filter_upwards [hm.eventually ht,hm.eventually hc,(tendsto_pow_atTop
      (by decide : 2 ≠ (0:ℕ))).eventually hc,eventually_gt_atTop 1] with X h₃ ha hb hx
    have hx₀ := zero_lt_one.trans hx
    have hq : X^δ ≤ X^2 := by
      rw [← Real.rpow_natCast X 2]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by simpa using hv)
    rw [low_mass (by positivity) hq]
    refine (h₃ _ hq).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    refine mul_le_mul_of_nonneg_left ?_ he.le
    have hl := Real.log_pos hx
    rw [center,Real.log_pow,Real.log_mul (by norm_num) hl.ne'] at hb
    rw [center,Real.log_rpow hx₀,Real.log_mul hd.ne' hl.ne'] at ha
    push_cast at hb
    unfold L
    linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,le_abs_self (log 2),neg_le_abs (log δ)]
  refine ⟨1,one_pos,le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 1] with X hx
  have ht : X^2 ≤ X^δ := by
    rw [← Real.rpow_natCast X 2]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by push_cast;linarith)
  have hp : low σ F X (X^δ) 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun p H =>
    (mem_filter.mp H).2.1.not_ge (((mem_primes (sq_nonneg X)).mp (mem_filter.mp H).1).2.trans ht)
  rw [hp,sum_empty]
  exact he.le
end GLPrime.Mass.Abel
end
end

-- PrimeMass.Layers
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Layer
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open MeasureTheory
variable {L j : ℕ} {S : Finset ℕ} {θ u : ℕ → ℝ}
def thin (c : ℝ) := {x ∈ Set.Icc 0 π | |trace x| < c}
lemma thin_sub (c : ℝ) : thin c ⊆ Set.Icc 0 π := fun _ h => h.1
lemma thin_interval (c : ℝ) : (thin c).OrdConnected := by
  constructor
  intro x hx y hy z hz
  have h : z ∈ Set.Icc 0 π := ⟨hx.1.1.trans hz.1,hz.2.trans hy.1.2⟩
  refine ⟨h,abs_lt.mpr ⟨?_,?_⟩⟩
  · exact (abs_lt.mp hy.2).1.trans_le
      (mul_le_mul_of_nonneg_left (Real.strictAntiOn_cos.antitoneOn h hy.1 hz.2) (by norm_num))
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.strictAntiOn_cos.antitoneOn hx.1 h hz.1) (by norm_num))
      (abs_lt.mp hx.2).2
def mass (L : ℕ) (x t : ℝ) := ∑ j ∈ Ioc 0 (2*L),
  if x ∈ thin (j/L) then t else 0
lemma mass_eq (hL : 0 < L) (hx : x ∈ Set.Icc 0 π) (t : ℝ) :
    mass L x t = (2*L - (⌊L * |trace x|⌋₊:ℝ))*t := by
  have ht : |trace x| ≤ 2 := abs_le.mpr (trace_range x)
  have hn : 0 ≤ (L:ℝ) * |trace x| := by positivity
  have hk : ⌊L * |trace x|⌋₊ ≤ 2*L := by
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le hn).trans ?_)
    push_cast
    nlinarith
  have he : (Ioc 0 (2*L)).filter (fun j : ℕ => x ∈ thin (j/L)) =
      Ioc ⌊L * |trace x|⌋₊ (2*L) := by
    ext j
    simp only [mem_filter,mem_Ioc,thin,Set.mem_ofPred_eq,hx,true_and,
      lt_div_iff₀' (by positivity : (0:ℝ)<L),← Nat.floor_lt hn]
    omega
  rw [mass,← sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hk]
  push_cast
  rfl
lemma discrete (hL : 0 < L) (hu : ∀ p ∈ S, 0 ≤ u p)
    (ht : ∀ p ∈ S, θ p ∈ Set.Icc 0 π) :
    (2*L:ℝ) * (∑ p ∈ S, u p) - L * (∑ p ∈ S, u p * |trace (θ p)|) ≤
      ∑ j ∈ Ioc 0 (2*L), bin S u θ (thin (j/L)) := by
  simp only [bin]
  rw [sum_comm,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  change _ ≤ mass L (θ p) (u p)
  rw [mass_eq hL (ht p hp)]
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le
    (show 0 ≤ (L:ℝ) * |trace (θ p)| by positivity)) (hu p hp)
  linarith only [h]
lemma integral (hL : 0 < L) :
    (∑ j ∈ Ioc 0 (2*L), ST (thin (j/L))) ≤ (2*L+1:ℝ) - L * (8/(3*π)) := by
  let J := fun j : ℕ => thin (j/L)
  have hi : IntegrableOn (fun x => |trace x| * dens x) (Set.Icc (0:ℝ) π) :=
    (show Continuous (fun x => |trace x| * dens x) from
      (show Continuous (fun x : ℝ => |trace x|) by unfold trace;fun_prop).mul dens_cont).integrableOn_Icc
  have hd : IntegrableOn dens (Set.Icc (0:ℝ) π) := dens_cont.integrableOn_Icc
  have hs (j : ℕ) (_hj : j ∈ Ioc 0 (2*L)) :
      IntegrableOn ((J j).indicator dens) (Set.Icc (0:ℝ) π) :=
    hd.indicator (thin_interval _).measurableSet
  have he (j : ℕ) : ST (thin (j/L)) =
      ∫ x in Set.Icc (0:ℝ) π, (J j).indicator dens x := by
    have hm : MeasurableSet (J j) := (thin_interval _).measurableSet
    rw [integral_indicator hm,Measure.restrict_restrict hm,Set.inter_eq_self_of_subset_left (thin_sub _)]
    rfl
  have ht : (∫ x in Set.Icc (0:ℝ) π, (2*L+1:ℝ)*dens x - L*(|trace x| * dens x)) =
      (2*L+1:ℝ) - L * (8/(3*π)) := by
    rw [integral_sub (hd.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
      show (∫ x in Set.Icc (0:ℝ) π, dens x) = 1 from st_all,mul_one,
      show (∫ x in Set.Icc (0:ℝ) π, |trace x| * dens x) = 8/(3*π) from st_abs]
  simp_rw [he]
  rw [← integral_finsetSum _ hs,← ht]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun x => sum_nonneg fun j _ =>
      Set.indicator_nonneg (fun y _ => dens_nn y) _
  · exact (hd.const_mul _).sub (hi.const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Set.indicator,J]
    change mass L x (dens x) ≤ _
    rw [mass_eq hL hx]
    have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((L:ℝ)*|trace x|)).le (dens_nn x)
    linarith only [h]
lemma bound (hL : 0 < L) (hu : ∀ p ∈ S, 0 ≤ u p)
    (ht : ∀ p ∈ S, θ p ∈ Set.Icc 0 π)
    (h : ∀ J : Set ℝ, J.OrdConnected → J ⊆ Set.Icc 0 π →
      |bin S u θ J - ST J * (∑ p ∈ S, u p)| ≤ E) :
    8/(3*π) * (∑ p ∈ S, u p) - (∑ p ∈ S, u p * |trace (θ p)|) ≤
    (∑ p ∈ S, u p)/L + 2*E := by
  have ha := (discrete hL hu ht).trans (sum_le_sum (g := fun j : ℕ =>
      ST (thin (j/L)) * (∑ p ∈ S, u p) + E) (fun j _ =>
    sub_le_iff_le_add'.mp (abs_le.mp (h _ (thin_interval _) (thin_sub _))).2))
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at ha
  push_cast at ha
  have hb := mul_le_mul_of_nonneg_right (integral hL) (sum_nonneg hu)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<L by positivity)
  rw [mul_add,mul_div_cancel₀ _ (show (L:ℝ) ≠ 0 by positivity)]
  linarith only [ha,hb]
end GLPrime.Mass.Layer
end
end

-- PrimeMass.Costs
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Layer
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Gain OGP.Gain.Pairs HolShift
variable {H m : ℕ} {θ : ℕ → ℝ} {t : ℝ}
def cutoff (H : ℕ) := ⌊center H ^ 2⌋₊
lemma cutoff_size : ∀ᶠ H : ℕ in atTop,
    0 < center H ∧ 2 ≤ cutoff H ∧ center H ^ 2 ≤ 2 * cutoff H := by
  filter_upwards [centers.eventually_ge_atTop 2] with H h
  have hh : (2:ℝ) ≤ center H ^ 2 := by nlinarith
  have hm : 2 ≤ cutoff H := Nat.le_floor (by push_cast;exact hh)
  exact ⟨by linarith,hm,by
    unfold cutoff
    linarith [Nat.lt_floor_add_one (center H ^ 2)]⟩
lemma term_small (hc : 0 < C) (hm : 2 ≤ M) (hl : (M:ℝ) ≤ t^2) (hu : m ≤ M)
    (hs : 16*C*t^12 ≤ X) (hx : 0 < X) :
    C*((m:ℝ)+1)^2 / X ≤ (1/(M:ℝ)^2 / 2)^2 := by
  have h1 : (2:ℝ) ≤ M := by exact_mod_cast hm
  have ht : (m:ℝ)+1 ≤ 2*M := by linarith [show (m:ℝ)≤M by exact_mod_cast hu]
  have hM : (0:ℝ) < M := by linarith
  have hv := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 6
  rw [← pow_mul, show (2:ℕ)*6 = 12 by decide] at hv
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (show 0 ≤ C*(M:ℝ)^4 by positivity)
  field_simp
  linarith only [h,hs,mul_le_mul_of_nonneg_left hv hc.le]
lemma moments (h : RMS N θ) :
    ∀ᶠ H : ℕ in atTop, ∀ m ∈ Icc 1 (cutoff H),
      |mom (good N H) logwt θ m| ≤ 1/(cutoff H:ℝ)^2 * Prime.theta H := by
  obtain ⟨C,X₀,hC,h⟩ := h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop X₀,cutoff_size,
    Prime.pnt (by norm_num : (0:ℝ) < 1/2),logs.eventually (saving one_pos (16*C) 12),
    logs.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with H hx hy hp hs hl hH m hm
  rw [Real.rpow_one] at hs
  have hg : (cutoff H:ℝ) ≤ center H ^ 2 := Nat.floor_le (sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  have hc := term_small hC hy.2.1 hg h₂ hs hl
  have he := h _ hx _ m bounded_one h₁ ((Nat.cast_le.mpr h₂).trans hg)
  rw [energy_one] at he
  have hw := he.trans ((show C*((m:ℝ)+1)^2 * H^3 / log H =
    C*((m:ℝ)+1)^2 / log H * H^3 by ring).le.trans
    (mul_le_mul_of_nonneg_right hc (by positivity)))
  rw [show (1/(cutoff H:ℝ)^2/2)^2 * (H:ℝ)^3 =
    H * (1/(cutoff H:ℝ)^2*(H/2:ℝ))^2 by ring] at hw
  have hv := le_of_mul_le_mul_left hw (Nat.cast_pos.mpr hH)
  exact (moment_le _ _ _ _).trans ((le_of_sq_le_sq hv (by positivity)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hp).1]) (by positivity)))
lemma cost_bound (h : RMS N θ) :
    ∀ᶠ H : ℕ in atTop, cost (good N H) logwt θ (cutoff H) ≤
      2 / cutoff H * Prime.theta H := by
  filter_upwards [moments h,cutoff_size] with H hh hs
  have ht : (0:ℝ)<cutoff H := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hs.2.1)
  refine (add_le_add (div_le_div_of_nonneg_right (good_le N H) ht.le)
    (sum_le_card_nsmul _ _ _ hh)).trans_eq ?_
  rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  field_simp
  ring
lemma absorb_const (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ H : ℕ in atTop, (cutoff H:ℝ)*A ≤ Prime.theta H := by
  filter_upwards [logs.eventually (saving one_pos 1 2),
    tendsto_natCast_atTop_atTop.eventually (saving one_pos (2*A) 1),
    Prime.pnt (by norm_num : (0:ℝ) < 1/2)] with H ht h hp
  rw [Real.rpow_one,one_mul] at ht
  rw [Real.rpow_one,pow_one] at h
  have hg : (cutoff H:ℝ) ≤ center H ^ 2 := Nat.floor_le (sq_nonneg _)
  have hh : center H ^ 2 ≤ log H := ht
  linarith only [mul_le_mul_of_nonneg_right (hg.trans hh) ha,h,(abs_le.mp hp).1]
end GLPrime.Mass.Layer
end
end

-- PrimeMass.Rate
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Layer
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model OGP.Gain.Pairs HolShift
variable {k H : ℕ} {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {a : ℕ → ℂ}
  {χ : DirichletCharacter ℂ N} {F : ℕ → ℝ}
def mu := 8/(3*π)
lemma mu_pos : 0 < mu := by unfold mu; positivity
lemma good_trace (h : RMS N θ) (ht : Angles k χ a ζ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      mu * (∑ p ∈ good N H, logwt p) - (∑ p ∈ good N H, logwt p * |trace (θ p)|) ≤
        C / cutoff H * Prime.theta H := by
  obtain ⟨C,hC,hb⟩ := GLPrime.transfer
  refine ⟨1+4*C,by positivity,?_⟩
  filter_upwards [cutoff_size,cost_bound h] with H hs hc
  have hp : 0 < cutoff H := lt_of_lt_of_le (by decide) hs.2.1
  have hw : ∀ p ∈ good N H, 0 ≤ logwt p := fun _ h => logwt_nn h
  have hr : ∀ p ∈ good N H, θ p ∈ Set.Icc 0 π := fun _ h => ht.range h
  refine (bound hp hw hr (hb _ hs.2.1 _ _ _ hw hr)).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right (good_le N H) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hC.le)
      (by norm_num : (0:ℝ)≤2))).trans_eq ?_
  ring
def Related (N : ℕ) (θ F : ℕ → ℝ) :=
  ∀ p, p.Prime → ¬ p ∣ N → F p = |trace (θ p)|
lemma lower_trace (hn : 0 < N) (h : RMS N θ) (ht : Angles k χ a ζ θ)
    (hf : ∀ p, 0 ≤ F p) (hr : Related N θ F) :
    Abel.Error (fun p => mu * plain p - F p) := by
  obtain ⟨C,hC,hc⟩ := good_trace h ht
  refine ⟨2*(C+1),by positivity,?_⟩
  filter_upwards [hc,cutoff_size,absorb_const (mu * Prime.theta N)
    (mul_nonneg mu_pos.le (tot_nn _))] with H hh hs ha
  have hl : (0:ℝ) < cutoff H := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hs.2.1)
  have ht₁ := omit_level hn H plain (fun _ => zero_le_one)
  have ht₂ : (∑ p ∈ good N H, logwt p * |trace (θ p)|) ≤ Prime.total F H := by
    rw [Prime.total_eq]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (good_sub N H) (fun p _ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf _)))
    refine sum_le_sum fun p H' => ?_
    obtain ⟨_,hp,hd⟩ := mem_filter.mp H'
    rw [hr _ hp hd]
    exact le_rfl
  have ht₃ : Prime.theta H ≤ (∑ p ∈ good N H, logwt p) + Prime.theta N := by
    simpa only [Prime.theta,plain,mul_one] using ht₁
  have he : Prime.total (fun p => mu * plain p - F p) H = mu * Prime.theta H - Prime.total F H := by
    simp only [Prime.total,Prime.theta,mul_sub,mul_left_comm (Prime.mark _) mu,
      sum_sub_distrib,mul_sum]
  rw [he]
  have ht₄ : mu * Prime.theta N ≤ Prime.theta H / cutoff H := (le_div_iff₀' hl).mpr ha
  have hy := hs.1
  refine le_trans (b := (C+1)/cutoff H * Prime.theta H) ?_ ?_
  · rw [add_div,add_mul,one_div,inv_mul_eq_div]
    linarith only [hh,ht₂,ht₄,mul_le_mul_of_nonneg_left ht₃ mu_pos.le]
  refine mul_le_mul_of_nonneg_right ?_ (tot_nn H)
  rw [div_le_div_iff₀ hl (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs.2.2 (show 0 ≤ C+1 by positivity)]
end GLPrime.Mass.Layer
end
end

-- PrimeMass.Thin
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Layer
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open MeasureTheory HolShift
variable {k H : ℕ} {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {a : ℕ → ℂ}
  {χ : DirichletCharacter ℂ N} {F : ℕ → ℝ} {ε : ℝ}
lemma length_bound (h : x ≤ y) : ST (Set.Icc x y) ≤ y-x := by
  have h₁ : (2:ℝ)/π ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hh : ∀ z, dens z ≤ 1 := by
    intro z
    refine le_trans (mul_le_of_le_one_left (sq_nonneg _) h₁) ?_
    nlinarith [Real.sin_sq_add_cos_sq z,sq_nonneg (Real.cos z)]
  refine le_trans (b := ∫ _ in Set.Icc x y, (1:ℝ))
    (setIntegral_mono_on dens_cont.integrableOn_Icc continuous_const.integrableOn_Icc
      measurableSet_Icc (fun z _ => hh z)) ?_
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const,smul_eq_mul,mul_one]
lemma thin_small (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ST (thin c) ≤ ε := by
  let t := min 1 (ε/2)
  have ht : 0 < t := lt_min one_pos (half_pos hε)
  have ht' : t ≤ 1 := min_le_left _ _
  have hπ := Real.pi_gt_three
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have h₁ : π/2-t ∈ Set.Icc 0 π := ⟨by linarith,by linarith⟩
  have h₂ : π/2+t ∈ Set.Icc 0 π := ⟨by linarith,by linarith⟩
  have hsub : thin (Real.sin t) ⊆ Set.Icc (π/2-t) (π/2+t) := by
    intro x hx
    obtain ⟨ha,hb⟩ := abs_lt.mp hx.2
    unfold trace at ha hb
    constructor
    · by_contra! hh
      have ht := Real.strictAntiOn_cos hx.1 h₁ hh
      rw [Real.cos_pi_div_two_sub] at ht
      linarith
    · by_contra! hh
      have ht := Real.strictAntiOn_cos h₂ hx.1 hh
      rw [Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two] at ht
      linarith
  refine ⟨Real.sin t,hs,Real.sin_le_one _,le_trans (b := ST (Set.Icc (π/2-t) (π/2+t)))
    (setIntegral_mono_set dens_cont.integrableOn_Icc
      (Eventually.of_forall dens_nn) (Eventually.of_forall fun _ => @hsub _)) ?_⟩
  exact (length_bound (by linarith)).trans (by linarith [show t ≤ ε/2 from min_le_right _ _])
lemma equi_few (hn : 0 < N) (h : Equi N θ) (ht : Angles k χ a ζ θ)
    (hr : Related N θ F) : Abel.Few (fun _ => True) F := by
  intro α ha
  obtain ⟨c,hc,hc',hd⟩ := thin_small (show 0 < α/3 by positivity)
  let b := Abel.bad (fun _ => True) F c
  have hb : ∀ p, 0 ≤ b p := by intro p;unfold b Abel.bad;split <;> norm_num
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [h.intervals ht (show 0 < α/3 by positivity),
    (tot_grow.const_mul_atTop (by positivity : 0 < α/3)).eventually_ge_atTop (Prime.total b N)]
    with H hu hv
  have he : (∑ p ∈ good N H, logwt p*b p) = bin (good N H) logwt θ (thin c) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨_,hp',hv⟩ := mem_filter.mp hp
    simp [thin,(ht.range hp).1,(ht.range hp).2,b,Abel.bad,hr p hp' hv]
  have hx := omit_level hn H b hb
  rw [he] at hx
  change Prime.total b H ≤ _
  have hh : Prime.total b N ≤ α/3 * Prime.theta H := hv
  linarith only [hx,hh,hu _ (thin_interval c) (thin_sub c),
    mul_le_mul_of_nonneg_right hd (tot_nn H)]
end GLPrime.Mass.Layer
end
end

-- PrimeMass.NonCM
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP OGP.Model OGP.Gain.Pairs HolShift
variable {k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {F : ℕ → ℝ} {α : ℝ}
lemma arithmetic (h : Form N k χ a)
    (he : ∃ M : ℕ, ∀ p : ℕ, M < p → p.Prime → ¬σ p → absolute k a p = 0) :
    Arithmetic σ (absolute k a) := by
  refine ⟨absolute_nn _ _,⟨abs_one h,?_⟩,?_,he⟩
  · intro m n _ _ hc
    refine (sq_eq_sq₀ (absolute_nn _ _ _) (mul_nonneg (absolute_nn _ _ _) (absolute_nn _ _ _))).mp ?_
    rw [mul_pow]
    exact h.weights.mul _ _ hc
  · obtain ⟨C,hC,hc⟩ := prime_max h
    refine ⟨C+1,by positivity,?_⟩
    intro p hp
    have ht : absolute k a p^2 ≤ C := hc p hp
    nlinarith [sq_nonneg (absolute k a p-1)]
theorem nonCM (hr : RMSInput) (h : Form N k χ a) (hn : ¬ HasCM a) :
    Positive (absolute k a) (8/(3*π)) := by
  obtain ⟨N',χ',a',ζ,θ,h',hn',ht,he⟩ := depleted h hn
  have hs := hr _ _ _ _ h' hn' _ _ ht
  have hv : Layer.Related N' θ (absolute k a) := by
    intro p hp hd
    have hh := ht.value hp hd
    simpa only [trace,absolute,OGP.normalized,he p hp hd] using hh
  have ha : Arithmetic (fun _ => True) (absolute k a) :=
    arithmetic h ⟨0,fun _ _ _ H => (H trivial).elim⟩
  exact Plain.shifted ha
    (Abel.rate_harmonic Layer.mu_pos.le (Layer.lower_trace h'.level hs ht ha.nn hv))
    (Layer.equi_few h'.level hs.equi ht hv).scarce
def Claimed (F : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ c X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X →
    c*X*(log X)^(α-1)/(log (log X))^2 ≤ total F X
lemma Positive.claimed (h : Positive F α) : Claimed F α := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨X₀,h₀⟩ := eventually_atTop.mp
    (h.and ((eventually_gt_atTop (1:ℝ)).and (OGP.Gain.Pairs.center_top.eventually_ge_atTop 1)))
  refine ⟨c,X₀,hc,?_⟩
  intro X hX
  obtain ⟨h₁,h₂,h₃⟩ := h₀ _ hX
  have hx := zero_lt_one.trans h₂
  have hl := Real.log_pos h₂
  exact (div_le_self (by positivity) (one_le_pow₀ h₃)).trans h₁
end GLPrime.Mass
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
open IwaniecShift.Mixed
variable (Q : Quad f)
def label (n : ℕ) : ℕ := if n.Coprime f then (if Q.ψ n = 1 then 1 else 3) else 0
def classes (a : ℕ) := (range f).filter fun b => Q.label b = a
lemma dichotomy {n : ℕ} (hn : n.Coprime f) : Q.ψ n = 1 ∨ Q.ψ n = -1 := by
  have hu := (ZMod.isUnit_iff_coprime n f).mpr hn
  refine sq_eq_one_iff.mp ?_
  rw [← Q.ψ.pow_apply' (by decide : (2:ℕ) ≠ 0),Q.order,MulChar.one_apply hu]
include Q in
lemma even : 2 ∣ f := dvd_trans (by decide) Q.six
include Q in
lemma free {p : ℕ} (hp : p.Prime) (hd : p.Coprime f) : 5 ≤ p := by
  by_contra! hh
  have hv : p ∣ 6 := by interval_cases p <;> first | decide | exact absurd hp (by decide)
  exact hp.coprime_iff_not_dvd.mp hd (dvd_trans hv Q.six)
lemma min_eq {p : ℕ} (hp : p.Prime) : min p (Q.label p) = Q.label p := by
  apply min_eq_right
  unfold label
  by_cases hd : p.Coprime f
  · have := Q.free hp hd
    rw [ite_eq_left hd]
    split <;> omega
  · rw [ite_eq_right hd];omega
lemma label_mod (n : ℕ) : Q.label (n % f) = Q.label n := by
  have he : (n % f : ℕ).Coprime f ↔ n.Coprime f := by
    unfold Nat.Coprime
    rw [show (n % f : ℕ).gcd f = n.gcd f from (Nat.gcd_rec f n).symm.trans (Nat.gcd_comm f n)]
  have hv : ((n % f:ℕ):ZMod f) = n := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)
  simp only [label,he,hv]
lemma class_mem {a b : ℕ} (ha : a = 1 ∨ a = 3) (hb : b ∈ Q.classes a) :
    b < f ∧ b.Coprime f := by
  obtain ⟨ht,hh⟩ := mem_filter.mp hb
  refine ⟨mem_range.mp ht,?_⟩
  by_contra hn
  simp [label,hn] at hh
  omega
lemma sum_zero : (∑ b ∈ range f, (Q.ψ b).re) = 0 := by
  let _ : NeZero f := ⟨Q.pos.ne'⟩
  have he : (∑ b ∈ range f, Q.ψ b) = ∑ x : ZMod f, Q.ψ x := by
    refine Finset.sum_nbij' (fun b => (b : ZMod f)) (fun x => x.val)
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro x _; simp [ZMod.val_lt]
    · intro b hb; exact ZMod.val_natCast_of_lt (mem_range.mp hb)
    · intro x _; simp
    · intro _ _; rfl
  rw [← Complex.re_sum,he,MulChar.sum_eq_zero_of_ne_one Q.nontrivial,Complex.zero_re]
lemma class_card {a : ℕ} (ha : a = 1 ∨ a = 3) : (Q.classes a).card * (2:ℝ) = f.totient := by
  let s : ℝ := if a = 1 then 1 else -1
  have he (b : ℕ) : (if Q.label b = a then (2:ℝ) else 0) =
      (if f.Coprime b then 1 else 0) + s*(Q.ψ b).re := by
    by_cases hd : b.Coprime f
    · rw [ite_eq_left hd.symm,label,ite_eq_left hd]
      rcases Q.dichotomy hd with h|h <;> rcases ha with rfl|rfl <;> norm_num [s,h]
    have hv : Q.ψ b = 0 := Q.ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime b f).mp hd)
    have ht : ¬ f.Coprime b := mt Nat.Coprime.symm hd
    rcases ha with rfl|rfl <;> norm_num [label,hd,hv,ht]
  have hg := sum_congr (s₁ := range f) rfl fun b _ => he b
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,Q.sum_zero,mul_zero, add_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hg
  exact hg
end Quad
end GLPrime.Mass
end
end

-- PrimeMass.ClassAP
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open GLPrime.Law GLPrime.Law.AP
variable (Q : Quad f)
lemma decompose (N a : ℕ) :
    (∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ min p (Q.label p) = a), log p) =
    ∑ b ∈ Q.classes a, amount (line (valid 1 N 0) f b) := by
  have hv : valid 1 N 0 = (Icc 2 N).filter Nat.Prime := by
    ext p
    rw [Plain.valid_one (Nat.cast_nonneg _),mem_filter,mem_Icc,Nat.cast_le]
    exact ⟨fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [hv]
  simp only [amount,line,filter_filter,sum_filter]
  rw [sum_comm (s := Q.classes a)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases he : Q.label p = a
    · have hm : p % f ∈ Q.classes a :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ Q.pos),(Q.label_mod p).trans he⟩
      rw [sum_eq_single_of_mem (p % f) hm]
      · rw [Q.min_eq hp];simp [hp,he]
      · intro b _ hb
        simp [hb.symm]
    · rw [ite_eq_right (by simp [hp,Q.min_eq hp,he])]
      symm
      refine sum_eq_zero fun b hb => ite_eq_right ?_
      rintro ⟨_,rfl⟩
      exact he ((Q.label_mod p).symm.trans (mem_filter.mp hb).2)
  · simp [hp]
lemma theta_error {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      |(∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ min p (Q.label p) = a), log p) -
        n/2| ≤ B * (n:ℝ)^(3/4:ℝ) := by
  have ht : (0:ℝ) < f.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr Q.pos)
  have hc := Q.class_card ha
  have hp : (0:ℝ) < (Q.classes a).card := by linarith
  refine ⟨(Q.classes a).card,hp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually progressions,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (f:ℝ)]
    with n hh hf
  have hf' : (f:ℝ) ≤ √(n:ℝ) := hf
  have h1 : (1:ℝ) ≤ f := by exact_mod_cast Q.pos
  have hs : (n:ℝ)/2 = ∑ _b ∈ Q.classes a, (n:ℝ)/f.totient := by
    rw [sum_const,nsmul_eq_mul,← hc]
    field_simp
  rw [Q.decompose,hs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨hb',hc'⟩ := Q.class_mem ha hb
  simpa only [amount,primary,density,ite_eq_left hc',div_eq_mul_inv] using
    hh 1 0 one_pos (by simpa only [Nat.cast_one] using h1.trans hf') (by simp)
      f Q.pos hf' b hb' n (Nat.cast_nonneg _) le_rfl
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Logarithmic
section
open Finset Filter Real ArithmeticFunction
open scoped Topology
namespace GLPrime.Mass.Quad
variable {f : ℕ} (Q : Quad f)
private noncomputable def thetaCoeff (a n : ℕ) : ℝ :=
  if n.Prime ∧ min n (Q.label n) = a then Real.log n else 0
private noncomputable def centered (a n : ℕ) : ℝ :=
  thetaCoeff Q a (n+1) - 1/2
private lemma centered_sum (a n : ℕ) :
    ∑ i ∈ range n, centered Q a i =
      (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ min p (Q.label p) = a), Real.log p) - n/2 := by
  rw [sum_filter]
  simp only [centered, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [show (n:ℝ) * (1/2) = n/2 by ring]
  congr 1
  have eq := sum_Ico_add' (thetaCoeff Q a) 0 n 1
  rw [zero_add, Ico_add_one_right_eq_Icc] at eq
  rw [range_eq_Ico, eq]
  cases n with
  | zero => simp
  | succ n =>
    rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ n+1 by omega), sum_insert (by simp)]
    simp [thetaCoeff]
theorem logarithmic {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ min p (Q.label p) = a),
          Real.log p / p) - Real.log n / 2| ≤ K := by
  let A (n : ℕ) := ∑ i ∈ range n, centered Q a i
  obtain ⟨C,_,hC⟩ := Q.theta_error ha
  have ho : A =O[atTop] (fun n : ℕ => (n:ℝ)^(3/4:ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), A, centered_sum] using hn
  obtain ⟨B,hB,h⟩ := Asymptotics.bound_of_isBigO_nat_atTop ho
  have hb (n : ℕ) (hn : 0 < n) : |A n| ≤ B*(n:ℝ)^(3/4:ℝ) := by
    have hp := Real.rpow_pos_of_pos (by exact_mod_cast hn : (0:ℝ)<n) (3/4:ℝ)
    simpa only [Real.norm_eq_abs, abs_of_pos hp] using h hp.ne'
  let tail (i : ℕ) : ℝ := ((i:ℝ)+1)^(-(5/4):ℝ)
  have ht : Summable tail := by
    simpa [tail, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-(5/4):ℝ) < -1))
  have htpos (i : ℕ) : 0 ≤ tail i := Real.rpow_nonneg (by positivity) _
  have ht0 : 0 ≤ ∑' i, tail i := tsum_nonneg htpos
  refine ⟨B + B * (∑' i, tail i) + 1, by positivity, ?_⟩
  rintro (_|n) hn
  · omega
  let f (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
  have hs := sum_range_by_parts (M := ℝ) f (centered Q a) (n+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hs
  change (∑ i ∈ range (n+1), f i * centered Q a i) =
    f n * A (n+1) - ∑ i ∈ range n, (f (i+1) - f i) * A (i+1) at hs
  have hbound (i : ℕ) : |(f (i+1) - f i) * A (i+1)| ≤ B * tail i := by
    let t : ℝ := i+1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have ht2 : 0 < t := by linarith
    have hdiff : f (i+1) - f i = -(1/(t*(t+1))) := by
      dsimp [f,t]; push_cast; field_simp; ring
    have hfrac : 1/(t*(t+1)) ≤ 1/(t*t) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hi : |A (i+1)| ≤ B*t^(3/4:ℝ) := by simpa [t] using hb (i+1) (by omega)
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1/(t*(t+1)))]
    refine (mul_le_mul hfrac hi (abs_nonneg _) (by positivity)).trans_eq ?_
    change 1/(t*t) * (B*t^(3/4:ℝ)) = B*t^(-(5/4):ℝ)
    rw [show 1/(t*t) = t^(-2:ℝ) by rw [Real.rpow_neg ht2.le]; norm_num [sq,one_div]]
    rw [mul_left_comm, ← Real.rpow_add ht2]; norm_num
  have hsum := (Finset.abs_sum_le_sum_abs (fun i => (f (i+1) - f i) * A (i+1)) (range n)).trans (Finset.sum_le_sum fun i _ => hbound i)
  rw [← Finset.mul_sum] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun i _ => htpos i)) hB.le)
  have hfirst : |f n * A (n+1)| ≤ B := by
    have hh := hb (n+1) (by omega)
    have hp : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hh' : ((n:ℝ)+1)^(3/4:ℝ) ≤ n+1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3/4:ℝ) ≤ 1)
    simp only [Nat.cast_add, Nat.cast_one] at hh
    rw [abs_mul, abs_of_pos (by dsimp [f]; positivity : 0 < f n)]
    change ((n:ℝ)+1)⁻¹ * _ ≤ B
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (hh.trans (mul_le_mul_of_nonneg_left hh' hB.le)).trans_eq (mul_comm ..)
  have hcenter := (abs_sub _ _).trans (add_le_add hfirst hsum')
  rw [← hs] at hcenter
  have hsplit : (∑ i ∈ range (n+1), f i * centered Q a i) =
      (∑ p ∈ (Icc 2 (n+1)).filter (fun p => p.Prime ∧ min p (Q.label p) = a), Real.log p / p) -
        (harmonic (n+1):ℝ)/2 := by
    simp only [centered, mul_sub, sum_sub_distrib, harmonic, Rat.cast_sum, Rat.cast_inv,
      ← sum_mul, Nat.cast_add_one]
    congr 1
    · rw [range_eq_Ico]
      have he := sum_Ico_add' (fun i : ℕ => (i:ℝ)⁻¹ * thetaCoeff Q a i) 0 (n+1) 1
      simp only [Nat.cast_add_one,zero_add,Ico_add_one_right_eq_Icc] at he
      rw [show (∑ x ∈ Ico 0 (n+1), f x * thetaCoeff Q a (x+1)) =
          ∑ i ∈ Icc 1 (n+1), (i:ℝ)⁻¹ * thetaCoeff Q a i by exact he]
      rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ n+1 by omega), sum_insert (by simp), sum_filter]
      simp [thetaCoeff, mul_ite, div_eq_inv_mul]
    · dsimp [f]; push_cast; ring
  rw [hsplit] at hcenter
  have hlow := log_le_harmonic_floor (n+1:ℕ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast] at hlow
  have hu := harmonic_le_one_add_log (n+1)
  rw [abs_le] at hcenter ⊢
  constructor <;> linarith
noncomputable abbrev halves : IwaniecShift.Mixed.Halves f where
  label := Q.label
  nonunit n hn := by simp [label,hn]
  mertens := Q.logarithmic
end GLPrime.Mass.Quad
end

-- PrimeMass.Semi.Semilinear
section
open Finset Filter
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
def inertPrimes (z : ℕ) := (range z).filter fun q => q.Prime ∧ min q (Halves.label q) = 3
def modulus (z : ℕ) : ℕ := ∏ q ∈ inertPrimes z, q
theorem modulus_ne_zero (z : ℕ) : modulus z ≠ 0 :=
  prod_ne_zero_iff.mpr fun _q hq => (mem_filter.mp hq).2.1.ne_zero
theorem prime_dvd_modulus {z q : ℕ} (hq : q.Prime) :
    q ∣ modulus z ↔ q < z ∧ min q (Halves.label q) = 3 := by
  unfold modulus
  rw [hq.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r,hr,hqr⟩
    obtain ⟨hrz,hrp,hr3⟩ := mem_filter.mp hr
    have he := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    exact he ▸ And.intro (mem_range.mp hrz) hr3
  · rintro ⟨hz,h3⟩
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr hz,hq,h3⟩,dvd_rfl⟩
def moduli (D z : ℕ) := (modulus z).divisors.filter (· ≤ D)
noncomputable def lowerMain (D z : ℕ) : ℝ :=
  ∑ d ∈ moduli D z, IwaniecShift.Rosser.betaSieveLower 1 D d / (d.totient : ℝ)
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Buchstab
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def upperMain (y : ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ (modulus z).divisors, IwaniecShift.Rosser.betaSieveUpper 1 y d / (d.totient:ℝ)
private theorem lower_unfiltered {D z : ℕ} (hD : 1 < D) (hz : z ≤ D) :
    lowerMain D z = ∑ d ∈ (modulus z).divisors, IwaniecShift.Rosser.betaSieveLower 1 D d / (d.totient:ℝ) := by
  apply sum_subset (filter_subset ..)
  intro d hd hnot
  have hgt : D < d := by simpa [hd] using hnot
  rw [IwaniecShift.Rosser.betaSieveLower_eq_zero_of_le (le_refl 1) (by exact_mod_cast hD) _ (by exact_mod_cast hgt.le),zero_div]
  intro q hq
  have hdq := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.mem_divisors.mp hd).1
  exact_mod_cast ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp hdq).1.trans_le hz
private theorem lower_prime_mul {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (y : ℝ)
    (hlt : ∀ q ∈ d.primeFactors, q < p) :
    IwaniecShift.Rosser.betaSieveLower 1 y (p*d) = -IwaniecShift.Rosser.betaSieveUpper 1 (y/p) d := by
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hlt p (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩)).false)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hcond (L : List ℕ) :
      IwaniecShift.Rosser.rosserCondMinus (fun t => IwaniecShift.Rosser.rosserTruncationFactor 1 t < y) (p :: L) ↔
      IwaniecShift.Rosser.rosserCondPlus (fun t => IwaniecShift.Rosser.rosserTruncationFactor 1 t < y/p) L := by
    rw [IwaniecShift.Rosser.rosserCondMinus,(IwaniecShift.Rosser.rosserCond_iff_prefixes L _).1,(IwaniecShift.Rosser.rosserCond_iff_prefixes L _).1]
    have hiff (j : ℕ) (hj : Odd j) (hjL : j ≤ L.length) :
        IwaniecShift.Rosser.rosserTruncationFactor 1 (p :: L.take j) < y ↔
        IwaniecShift.Rosser.rosserTruncationFactor 1 (L.take j) < y/p := by
      have hn : L.take j ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_take]; have := hj.pos; omega)
      generalize L.take j = t at hn ⊢
      cases t with
      | nil => exact (hn rfl).elim
      | cons a t =>
        rw [lt_div_iff₀ hp0]
        simp only [IwaniecShift.Rosser.rosserTruncationFactor,List.prod_cons,Nat.cast_mul,Real.rpow_one]
        have hlast : (p :: a :: t).getLastD 1 = (a :: t).getLastD 1 := rfl
        rw [hlast]; ring_nf
    exact ⟨fun h j hj hL => (hiff j hj hL).mp (h j hj hL),
      fun h j hj hL => (hiff j hj hL).mpr (h j hj hL)⟩
  let c := IwaniecShift.Rosser.rosserCondPlus (fun L => IwaniecShift.Rosser.rosserTruncationFactor 1 L < y/p) (IwaniecShift.Rosser.descPrimeList d)
  have iff' : (Squarefree (p*d) ∧ p*d ≠ 0 ∧
      IwaniecShift.Rosser.rosserCondMinus (fun L => IwaniecShift.Rosser.rosserTruncationFactor 1 L < y) (IwaniecShift.Rosser.descPrimeList (p*d))) ↔
      Squarefree d ∧ d ≠ 0 ∧ c := by
    rw [IwaniecShift.Rosser.descPrimeList_mul_of_gt hp hd hlt,hcond,Nat.squarefree_mul_iff]
    exact ⟨fun h => ⟨h.1.2.2,hd,h.2.2⟩,
      fun h => ⟨⟨hc,hp.squarefree,h.1⟩,Nat.mul_ne_zero hp.ne_zero hd,h.2.2⟩⟩
  unfold IwaniecShift.Rosser.betaSieveLower IwaniecShift.Rosser.betaSieveUpper IwaniecShift.Rosser.rosserWeightsMinus IwaniecShift.Rosser.rosserWeightsPlus
  by_cases h : Squarefree d ∧ d ≠ 0 ∧ c
  · rw [ite_eq_left (iff'.mpr h),ite_eq_left h,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
  · rw [ite_eq_right (fun hh => h (iff'.mp hh)),ite_eq_right h,neg_zero]
theorem modulus_step {p : ℕ} (hp : p.Prime) (hp3 : min p (Halves.label p) = 3) :
    modulus (p+1) = p * modulus p := by
  simp [modulus,inertPrimes,range_add_one,filter_insert,hp,hp3]
theorem modulus_step_skip {p : ℕ} (h : ¬(p.Prime ∧ min p (Halves.label p) = 3)) :
    modulus (p+1) = modulus p := by
  simp [modulus,inertPrimes,range_add_one,filter_insert,h]
theorem sum_divisors_prime_mul {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m) (f : ℕ → ℝ) :
    (∑ d ∈ (p*m).divisors, f d) =
      (∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f (p*d) := by
  have hs : (∑ d ∈ (p*m).divisors, f d) = ∑ e ∈ p.divisors, ∑ d ∈ m.divisors, f (e*d) := by
    rw [hc.divisors_mul]
    simp only [sum_map]
    exact (sum_attach (p.divisors ×ˢ m.divisors)
      (fun v : ℕ × ℕ => f (v.1*v.2))).trans (sum_product ..)
  rw [hs,hp.divisors]
  simp only [sum_insert (show 1 ∉ ({p}:Finset ℕ) by simpa using hp.ne_one.symm),sum_singleton,one_mul]
theorem coprime_cutoff_modulus {p : ℕ} (hp : p.Prime) : p.Coprime (modulus p) :=
  hp.coprime_iff_not_dvd.mpr (fun h => ((prime_dvd_modulus hp).mp h).1.false)
theorem lower_buchstab_step {D p : ℕ} (hp : p.Prime) (hp3 : min p (Halves.label p) = 3) (hpD : p < D) :
    lowerMain D (p+1) = lowerMain D p - upperMain ((D:ℝ)/p) p / ((p:ℝ)-1) := by
  have hD : 1 < D := hp.one_lt.trans hpD
  have hc := coprime_cutoff_modulus hp
  rw [lower_unfiltered hD hpD, lower_unfiltered hD hpD.le,modulus_step hp hp3,
    sum_divisors_prime_mul hp hc]
  rw [sub_eq_add_neg]; congr 1
  unfold upperMain; rw [sum_div,← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd0 := ne_zero_of_dvd_ne_zero (modulus_ne_zero p) hd'
  have hsmall (q : ℕ) (hq : q ∈ d.primeFactors) := ((prime_dvd_modulus
      (Nat.prime_of_mem_primeFactors hq)).mp ((Nat.dvd_of_mem_primeFactors hq).trans hd')).1
  change IwaniecShift.Rosser.betaSieveLower 1 D (p*d) / _ = _
  rw [lower_prime_mul hp hd0 _ hsmall,Nat.totient_mul (hc.coprime_dvd_right hd'),Nat.cast_mul,
    Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  simp only [Nat.cast_one, div_eq_mul_inv, mul_inv_rev,neg_mul]; ring
theorem lower_buchstab_skip {D p : ℕ} (h : ¬(p.Prime ∧ min p (Halves.label p) = 3)) :
    lowerMain D (p+1) = lowerMain D p := by
  change (∑ d ∈ (modulus (p+1)).divisors.filter (· ≤ D), _) = _
  rw [modulus_step_skip h]; rfl
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Reciprocals
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
private lemma log_div_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne']
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos hy hx))
    rw [inv_div]; field_simp; linarith
  · apply (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans
    field_simp; linarith
theorem mertens_reciprocal {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      |(∑ p ∈ (Ioc m n).filter (fun p => p.Prime ∧ min p (Halves.label p) = a), (1:ℝ)/p)
        - (Real.log (Real.log n) - Real.log (Real.log m))/2| ≤ C / Real.log m := by
  obtain ⟨K,hK,h⟩ := Halves.mertens ha
  let P (p : ℕ) := p.Prime ∧ min p (Halves.label p) = a
  let E (n : ℕ) := (∑ p ∈ (Icc 2 n).filter P, Real.log p / p) - Real.log n / 2
  let w (n : ℕ) := (Real.log n)⁻¹
  have herr (n : ℕ) (hn : 2 ≤ n) : |E n| ≤ K := h n (by omega)
  have hw (n : ℕ) (hn : 2 ≤ n) : 0 < w n :=
    inv_pos.mpr (Real.log_pos (by exact_mod_cast (show 1<n by omega)))
  have hstep (n : ℕ) (hn : 2 ≤ n) :
      let v := if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0
      |v - (Real.log (Real.log (n+1:ℕ)) - Real.log (Real.log n))/2 -
        (w (n+1)*E (n+1)-w n*E n)| ≤ (K+1)*(w n-w (n+1)) := by
    dsimp only
    let x := Real.log n
    let y := Real.log (n+1:ℕ)
    have hx : 0 < x := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hnr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hxy : x ≤ y := Real.log_le_log hnr (by exact_mod_cast Nat.le_succ n)
    have hy := hx.trans_le hxy
    have hdiff : y-x ≤ 1 := by
      apply (log_div_bounds hnr (by positivity : (0:ℝ)<(n+1:ℕ))).2.trans
      rw [Nat.cast_add_one]; apply (div_le_iff₀ hnr).mpr
      linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
    have hww : 0 ≤ w n - w (n+1) := sub_nonneg.mpr (inv_anti₀ hx hxy)
    have he : E (n+1)-E n =
        (if P (n+1) then Real.log (n+1:ℕ)/(n+1:ℕ) else 0) - (y-x)/2 := by
      dsimp only [E]; simp only [sum_filter]
      rw [← insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ n+1), sum_insert (by simp)]
      dsimp [x,y]; ring
    have hv : (if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0) =
        w (n+1)*((E (n+1)-E n)+(y-x)/2) := by
      rw [he,sub_add_cancel]; change _ = y⁻¹ * (if P (n+1) then y / _ else 0)
      split_ifs <;> simp [hy.ne', ← mul_div_assoc]
    have hb := log_div_bounds hx hy
    have hrem : |(y-x)/y - (Real.log y-Real.log x)| ≤ w n-w (n+1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hb.1)]
      calc _ ≤ (y-x)*(w n-w (n+1)) := by
             change _ ≤ (y-x)*(x⁻¹-y⁻¹)
             have hb2 := hb.2
             rw [div_eq_mul_inv] at hb2
             rw [div_eq_mul_inv, mul_sub]
             linarith only [hb2]
           _ ≤ _ := (mul_le_mul_of_nonneg_right hdiff hww).trans_eq (one_mul _)
    rw [hv]
    have hid : w (n+1)*((E (n+1)-E n)+(y-x)/2) -
        (Real.log y-Real.log x)/2 - (w (n+1)*E (n+1)-w n*E n) =
        (w n-w (n+1))*E n + ((y-x)/y - (Real.log y-Real.log x))/2 := by
      change y⁻¹*_ - _ - (y⁻¹*_-_) = _; ring
    rw [hid]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hww, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hrem,hww,mul_le_mul_of_nonneg_left (herr n hn) hww]
  refine ⟨3*K+1, by positivity, ?_⟩
  intro m n hm hmn
  let S (j : ℕ) := ∑ p ∈ (Ioc m j).filter P, (1:ℝ)/p
  let F (j : ℕ) := S j - (Real.log (Real.log j)-Real.log (Real.log m))/2 -
    (w j*E j-w m*E m)
  have hf : |F n| ≤ (K+1)*(w m-w n) := by
    induction n, hmn using Nat.le_induction with
    | base => simp [F,S,Finset.Ioc_self]
    | succ n hmn ih =>
      have hs : S (n+1) = S n + (if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0) := by
        simp only [S,sum_filter,sum_Ioc_succ_top hmn]
      have heq : F (n+1) = F n + ((if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0) -
          (Real.log (Real.log (n+1:ℕ)) - Real.log (Real.log n))/2 -
          (w (n+1)*E (n+1)-w n*E n)) := by dsimp only [F]; rw [hs]; ring
      rw [heq]
      exact (abs_add_le ..).trans ((add_le_add ih (hstep n (hm.trans hmn))).trans_eq (by ring))
  have hd (j : ℕ) (hj : 2 ≤ j) : |w j*E j| ≤ w j*K := by
    rw [abs_mul, abs_of_pos (hw j hj)]; exact mul_le_mul_of_nonneg_left (herr _ hj) (hw _ hj).le
  have hmain := (abs_sub (w n*E n) (w m*E m)).trans (add_le_add (hd n (hm.trans hmn)) (hd m hm))
  change |S n - _| ≤ _
  rw [show S n - (Real.log (Real.log n) - Real.log (Real.log m))/2 =
        F n + (w n*E n-w m*E m) by dsimp [F]; ring]
  apply (abs_add_le ..).trans ((add_le_add hf hmain).trans ?_)
  change _ ≤ (3*K+1)*w m
  nlinarith only [hw _ (hm.trans hmn),mul_pos hK (hw _ hm)]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.EulerFactor
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def inverseSieveProduct (m n : ℕ) : ℝ :=
  ∏ p ∈ (Ioc m n).filter (fun p => p.Prime ∧ min p (Halves.label p) = 3), (1 + 1/((p:ℝ)-2))
private lemma interval_square_tail (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∑ p ∈ Ioc m n, 1/(p:ℝ)^2) ≤ 1/(m:ℝ) - 1/(n:ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ n hmn ih =>
    rw [sum_Ioc_succ_top hmn]
    have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hn' : 0 < (n:ℝ)+1 := by positivity
    have hs : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      field_simp; nlinarith only [hn.le]
    push_cast; linarith only [ih,hs]
theorem mertens_inert_product :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      |Real.log (inverseSieveProduct m n) -
        (Real.log (Real.log n) - Real.log (Real.log m))/2| ≤ C/Real.log m := by
  obtain ⟨K,hK,hM⟩ := mertens_reciprocal (a := 3) (Or.inr rfl)
  refine ⟨K+6,by positivity,?_⟩
  intro m n hm hmn
  let S := (Ioc m n).filter (fun p => p.Prime ∧ min p (Halves.label p) = 3)
  let b (p : ℕ) := 1+1/((p:ℝ)-2)
  have hp3 {p : ℕ} (hp : p ∈ S) : (3:ℝ) ≤ p := by
    have := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact_mod_cast (show 3 ≤ p by omega)
  have hpos {p : ℕ} (hp : p ∈ S) : 0 < b p := by
    have h : 0 < (p:ℝ)-2 := by linarith only [hp3 hp]
    dsimp [b]; positivity
  have hlocal {p : ℕ} (hp : p ∈ S) :
      (1:ℝ)/p ≤ Real.log (b p) ∧ Real.log (b p) ≤ 1/p + 6/(p:ℝ)^2 := by
    have h := hp3 hp
    have h1 : (0:ℝ) < p := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    have hinv : (b p)⁻¹ = ((p:ℝ)-2)/((p:ℝ)-1) := by
      have he : b p = ((p:ℝ)-1)/((p:ℝ)-2) := by
        apply (eq_div_iff h2.ne').mpr
        dsimp [b]; field_simp; ring
      rw [he,inv_div]
    constructor
    · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (hpos hp))
      rw [hinv]
      have hh : 0 < (p:ℝ)-1 := by linarith
      rw [show 1 - ((p:ℝ)-2)/((p:ℝ)-1) = 1/((p:ℝ)-1) by
        rw [sub_div' hh.ne']; congr 1; ring]
      exact one_div_le_one_div_of_le hh (by linarith)
    · refine (Real.log_le_sub_one_of_pos (hpos hp)).trans ?_
      dsimp [b]; field_simp; nlinarith only [h]
  have hlo := sum_le_sum (s := S) (fun p hp => (hlocal hp).1)
  have hhi := sum_le_sum (s := S) (fun p hp => (hlocal hp).2)
  simp only [sum_add_distrib,div_eq_mul_inv, ← mul_sum] at hhi
  have htail := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => p.Prime ∧ min p (Halves.label p) = 3) (Ioc m n))
    (fun i _ _ => by positivity : ∀ i ∈ Ioc m n, i ∉ S → 0 ≤ 1/(i:ℝ)^2)).trans (interval_square_tail m n hm hmn)
  have hlog : Real.log (inverseSieveProduct m n) = ∑ p ∈ S, Real.log (b p) :=
    Real.log_prod (fun p hp => (hpos hp).ne')
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmL : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hml : 1/(m:ℝ) ≤ 1/Real.log m := one_div_le_one_div_of_le hmL (by linarith [Real.log_le_sub_one_of_pos hm0])
  have hrest : 0 ≤ 1/(n:ℝ) := by positivity
  have hM' := abs_le.mp (hM m n hm hmn)
  rw [hlog,abs_le]
  change - (K / Real.log m) ≤ (∑ p ∈ S, 1/(p:ℝ)) - _ ∧ _ at hM'
  simp only [div_eq_mul_inv,one_mul] at hhi hlo hM' htail hml hrest ⊢
  have hpos' : 0 ≤ (Real.log m)⁻¹ := inv_nonneg.mpr hmL.le
  constructor <;> linarith only [hM'.1,hM'.2,hlo,hhi,htail,hml,hrest,hpos']
theorem inert_product_size :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ n : ℕ, 2 ≤ n →
      L * Real.sqrt (Real.log n) ≤ inverseSieveProduct 2 n ∧
      inverseSieveProduct 2 n ≤ U * Real.sqrt (Real.log n) := by
  obtain ⟨C,_,hC⟩ := mertens_inert_product
  let B := Real.log (Real.log 2)/2
  refine ⟨Real.exp (-(C / Real.log 2) - B),Real.exp (C / Real.log 2 - B),
    Real.exp_pos _,Real.exp_pos _,?_⟩
  intro n hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hpos : 0 < inverseSieveProduct 2 n := by
    apply prod_pos; intro p hp
    have hp2 : (2:ℝ) < p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
    positivity
  have h := abs_le.mp (hC 2 n (by decide) hn)
  push_cast at h
  have h1 : -(C / Real.log 2) - B + Real.log (Real.log n)/2 ≤ Real.log (inverseSieveProduct 2 n) := by
    dsimp [B]; linarith only [h.1]
  have h2 : Real.log (inverseSieveProduct 2 n) ≤ C / Real.log 2 - B + Real.log (Real.log n)/2 := by
    dsimp [B]; linarith only [h.2]
  have hlo := Real.exp_le_exp.mpr h1
  have hhi := Real.exp_le_exp.mpr h2
  simpa only [Real.exp_add,Real.exp_half,Real.exp_log hpos,Real.exp_log hlog] using And.intro hlo hhi
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.UpperMean
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def sieveEuler (z : ℕ) : ℝ := ∏ p ∈ inertPrimes z, (1 - 1/((p:ℝ)-1))
private noncomputable def densityMean (z : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (modulus z).divisors, f d / (d.totient:ℝ)
private theorem euler_pos (z : ℕ) : 0 < sieveEuler z := by
  apply prod_pos
  intro p hp
  have hp3 := (mem_filter.mp hp).2.2
  have hpr : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  apply sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
private theorem euler_antitone : Antitone sieveEuler := by
  apply antitone_nat_of_succ_le
  intro p
  by_cases h : p.Prime ∧ min p (Halves.label p) = 3
  · have hh : sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
      simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
    rw [hh]; apply mul_le_of_le_one_left (euler_pos p).le
    have hp3 := h.2
    have hp1 : (1:ℝ)<p := by exact_mod_cast h.1.one_lt
    linarith [show 0 ≤ 1/((p:ℝ)-1) by positivity]
  · simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
private theorem density_lower (z : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ m : ℕ, m ∣ modulus z → (if m=1 then c else 0) ≤ ∑ d ∈ m.divisors, f d) :
    c * sieveEuler z ≤ densityMean z f := by
  induction z generalizing f c with
  | zero => simpa [sieveEuler,inertPrimes,densityMean,modulus] using hf 1 (one_dvd _)
  | succ p ih =>
    by_cases h : p.Prime ∧ min p (Halves.label p) = 3
    · have hp0 : (1:ℝ)<p := by exact_mod_cast h.1.one_lt
      have h3 := h.2
      have hmod := modulus_step h.1 h.2
      have hc := coprime_cutoff_modulus h.1
      have hE : sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
        simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
      rw [hmod] at hf
      have hfirst := ih f c (fun m hm => hf m (hm.trans (dvd_mul_left ..)))
      let g (d : ℕ) := f d + f (p*d)
      have hg (m : ℕ) (hm : m ∣ modulus p) : (if m=1 then (0:ℝ) else 0) ≤ ∑ d ∈ m.divisors, g d := by
        have hm0 := ne_zero_of_dvd_ne_zero (modulus_ne_zero p) hm
        have hpm : p*m ≠ 1 := by
          intro hh; exact h.1.not_dvd_one (hh ▸ (dvd_mul_right p m))
        have H := hf (p*m) (mul_dvd_mul_left p hm)
        simpa only [ite_self,hpm,ite_false,sum_divisors_prime_mul h.1 (hc.coprime_dvd_right hm),
          g,sum_add_distrib] using H
      have hsecond : 0 ≤ densityMean p g := by simpa using ih g 0 hg
      let w := 1/((p:ℝ)-1)
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hw' : 0 ≤ 1-w := by
        have h3' : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        dsimp [w]; apply sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      have hfold : densityMean (p+1) f = (1-w)*densityMean p f + w*densityMean p g := by
        unfold densityMean
        rw [hmod,sum_divisors_prime_mul h.1 hc,mul_sum,mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro d hd
        have hc' := hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1
        rw [Nat.totient_mul hc',Nat.totient_prime h.1,Nat.cast_mul,Nat.cast_sub h.1.one_le,Nat.cast_one]
        dsimp only [g,w]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
      rw [hfold,hE]
      change c * ((1-w)*_) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hfirst hw',mul_nonneg hw hsecond]
    · rw [show sieveEuler (p+1) = sieveEuler p by simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]]
      rw [modulus_step_skip h] at hf
      simpa only [densityMean,modulus_step_skip h] using ih f c hf
theorem euler_le_upperMain (y : ℝ) (z : ℕ) : sieveEuler z ≤ upperMain y z := by
  simpa only [one_mul,densityMean,upperMain] using density_lower z (IwaniecShift.Rosser.betaSieveUpper 1 y) 1
    (fun m _ => IwaniecShift.Rosser.betaSieveUpper_isUpperSieveWeights 1 y m)
private theorem upper_cutoff {y : ℝ} {T p : ℕ} (hy : 1 < y) (hyT : y ≤ T) (hTp : T ≤ p) :
    upperMain y p = upperMain y T := by
  induction p, hTp using Nat.le_induction with
  | base => rfl
  | succ p hp ih =>
    by_cases h : p.Prime ∧ min p (Halves.label p) = 3
    · rw [← ih]; unfold upperMain
      rw [modulus_step h.1 h.2,sum_divisors_prime_mul h.1 (coprime_cutoff_modulus h.1),add_eq_left]
      apply sum_eq_zero
      intro d hd
      have hd1 := Nat.pos_of_mem_divisors hd
      have hy' := hyT.trans (by exact_mod_cast hp : (T:ℝ) ≤ p)
      have hd' : y ≤ (p*d:ℕ) := hy'.trans (by exact_mod_cast Nat.le_mul_of_pos_right p hd1)
      rw [IwaniecShift.Rosser.betaSieveUpper_eq_zero_of_le (le_refl 1) hy hd',zero_div]
    · simpa only [upperMain,modulus_step_skip h] using ih
private theorem product_cancel {T : ℕ} :
    inverseSieveProduct 2 T * sieveEuler (T+1) = 1 := by
  have hs : (Ioc 2 T).filter (fun p => p.Prime ∧ min p (Halves.label p) = 3) = inertPrimes (T+1) := by
    ext p
    simp only [inertPrimes,mem_filter,mem_Ioc,mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨by omega,h⟩
    · rintro ⟨hp,hp',h3⟩
      exact ⟨⟨by omega,by omega⟩,hp',h3⟩
  unfold inverseSieveProduct sieveEuler
  rw [hs,← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hp3 := (mem_filter.mp hp).2.2
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  field_simp [show (p:ℝ)-2 ≠ 0 by linarith,show (p:ℝ)-1 ≠ 0 by linarith]
  ring
theorem upper_residual_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T p : ℕ) (y : ℝ), 2 ≤ T → 1 < y → y ≤ T →
      C / Real.sqrt (Real.log T) ≤ upperMain y p := by
  obtain ⟨_,U,_,hU,hs⟩ := inert_product_size
  refine ⟨1/U,by positivity,?_⟩
  intro T p y hT hy hyT
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hE : (1/U) / Real.sqrt (Real.log T) ≤ sieveEuler (T+1) := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hlog)).mpr
    apply (div_le_iff₀ hU).mpr
    have h := mul_le_mul_of_nonneg_right (hs T hT).2 (euler_pos (T+1)).le
    rw [product_cancel] at h; linarith only [h]
  by_cases hTp : T ≤ p
  · rw [upper_cutoff hy hyT hTp]
    exact (hE.trans (euler_antitone (Nat.le_succ T))).trans (euler_le_upperMain y T)
  · exact (hE.trans (euler_antitone (by omega : p ≤ T+1))).trans (euler_le_upperMain y p)
end IwaniecShift.Mixed
end

end Ogp01PrimeMassProof
