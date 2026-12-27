import Conjectures.SampleCompression.QuadraticBound.TeachingCost
import Conjectures.SampleCompression.QuadraticBound.FinishBudget

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Parameters

open Real SampleCompression.Teaching.Encoding

def Calibration (K C : ℝ) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 1 ≤ d →
    ∀ R : ℝ, 1 ≤ R → R ≤ K * log (exp 1 * d) →
    ∀ n : ℕ, (n:ℝ) ≤ K * (d:ℝ)^2 * R →
    let m := ⌈(d:ℝ)^2 / R^((1:ℝ)/10)⌉₊
    let t := (d:ℝ)^((1:ℝ)/1000)
    let M := ⌈t^1003⌉₊
    m < n →
      Finish.Scale C d (Reduction.logD d) t R m (1100*(M:ℝ)) ∧
      0 < m ∧ 0 < M ∧ 2*M ≤ n ∧ n ≤ M*m ∧
      (3*(8*(d:ℝ))/M)^1100*n ≤ 1 ∧
      teachingLoss d n m R ≤ 1000*C*d*log (exp 1*R)

variable {C K R t : ℝ} {d n m M : ℕ}

lemma logD_eq (hd : 1 ≤ d) : Reduction.logD d = 2 + log d := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  rw [Reduction.logD, log_mul (exp_pos _).ne' hd'.ne', log_exp]

set_option maxRecDepth 16000 in
theorem threshold (C : ℝ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 1 ≤ d →
      (4*C)^6 ≤ Reduction.logD d ∧
      1000*C^4*(Reduction.logD d)^12 ≤ (d:ℝ)^((1:ℝ)/1000) := by
  let A := 1000*C^4*(24002:ℝ)^12
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨⌈max (exp ((4*C)^6)) (A^2000)⌉₊, ?_⟩
  intro d hd₀ hd
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := zero_lt_one.trans_le hd'
  have hmax := max_le_iff.mp (Nat.ceil_le.mp hd₀)
  constructor
  · have hx := log_le_log (exp_pos _) hmax.1
    rw [log_exp] at hx
    rw [logD_eq hd]
    linarith only [hx]
  let a := (d:ℝ)^((1:ℝ)/24000)
  have ha : 1 ≤ a := one_le_rpow hd' (by norm_num)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hL : Reduction.logD d ≤ 24002 * a := by
    have hv : log d ≤ a / ((1:ℝ)/24000) := log_le_rpow_div hp.le (by norm_num)
    rw [logD_eq hd]
    linarith only [hv, ha]
  have hu : A ≤ a^12 := by
    apply (pow_le_pow_iff_left₀ hA (pow_pos ha' 12).le (by decide : 2000 ≠ 0)).mp
    rw [← pow_mul, show (12:ℕ)*2000 = 24000 by decide]
    have he : a^24000 = d := by
      unfold a
      rw [← rpow_mul_natCast hp.le]
      norm_num
    rw [he]
    exact hmax.2
  calc
    _ ≤ 1000*C^4*(24002*a)^12 := by
      have hl := (Reduction.logD_pos hd).le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hL 12) (by positivity)
    _ = A*a^12 := by rw [mul_pow, ← mul_assoc]
    _ ≤ a^12*a^12 := mul_le_mul_of_nonneg_right hu (pow_pos ha' _).le
    _ = _ := by
      rw [← pow_add, show (12:ℕ)+12 = 24 by decide]
      unfold a
      rw [← rpow_mul_natCast hp.le]
      norm_num

lemma root_facts (hd : 1 ≤ d) :
    1 ≤ (d:ℝ)^((1:ℝ)/1000) ∧ (d:ℝ) = ((d:ℝ)^((1:ℝ)/1000))^1000 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  refine ⟨one_le_rpow hd' (by norm_num), ?_⟩
  rw [← rpow_mul_natCast (zero_le_one.trans hd')]
  norm_num

lemma bucket_bounds (ht : 1 ≤ t) :
    t^1003 ≤ (⌈t^1003⌉₊:ℝ) ∧ (⌈t^1003⌉₊:ℝ) ≤ 2*t^1003 := by
  have hv := one_le_pow₀ (n := 1003) ht
  refine ⟨Nat.le_ceil _, ?_⟩
  linarith only [hv, Nat.ceil_lt_add_one (zero_le_one.trans hv)]

theorem setup (hd : 1 ≤ d) (hK : 1 ≤ K) (hC : 4096 ≤ C) (hKC : K ≤ C)
    (hl : (4*C)^6 ≤ Reduction.logD d) (hr : 1000*C^4*(Reduction.logD d)^12 ≤ t)
    (ht : 1 ≤ t) (he : (d:ℝ) = t^1000) (hR : 1 ≤ R)
    (hR' : R ≤ K * log (exp 1 * d)) :
    Finish.Scale C d (Reduction.logD d) t R ⌈(d:ℝ)^2/R^((1:ℝ)/10)⌉₊
      (1100*(⌈t^1003⌉₊:ℝ)) := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hv := one_le_pow₀ (n := 1003) ht
  obtain ⟨hM,hM'⟩ := bucket_bounds ht
  refine ⟨hC, hl, hr, he, ht, ?_, hR, ?_, Nat.le_ceil _, ?_, ?_⟩
  · rw [logD_eq hd]
    linarith
  · have hL : log (exp 1 * d) ≤ Reduction.logD d := by
      rw [log_mul (exp_pos _).ne' hp.ne', log_exp, logD_eq hd]
      linarith
    exact hR'.trans ((mul_le_mul_of_nonneg_left hL (zero_le_one.trans hK)).trans
      (mul_le_mul_of_nonneg_right hKC (Reduction.logD_pos hd).le))
  · linarith only [hM,hv]
  · linarith only [hM',mul_le_mul_of_nonneg_right hC (zero_le_one.trans hv)]

section Estimates

variable (h : Finish.Scale C d (Reduction.logD d) t R m (1100*(M:ℝ)))
include h

set_option maxRecDepth 16000 in
lemma wide : t^1999 ≤ (m:ℝ) := by
  have hm : R^((1:ℝ)/10) ≤ t := by
    have hc : C * Reduction.logD d ≤ t := by
      have h₁ := h.room_for (i := 1) (j := 1) (by decide) (by decide)
      rw [pow_one,pow_one] at h₁
      linarith only [h₁, h.tp]
    exact (rpow_le_self_of_one_le h.low (by norm_num)).trans (h.high.trans hc)
  apply le_trans _ h.width
  rw [le_div_iff₀ (rpow_pos_of_pos h.rp _), h.root, ← pow_mul]
  have hh : 0 ≤ t^1999 := pow_nonneg h.tp.le _
  exact (mul_le_mul_of_nonneg_left hm hh).trans_eq (pow_succ t _).symm

lemma short (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R) : (n:ℝ) ≤ t^2001 := by
  have hb : C*R ≤ t := by
    have hg := mul_le_mul_of_nonneg_left h.high h.cp.le
    linarith only [hg,h.cm2,h.tp]
  have hu := mul_le_mul_of_nonneg_right hb (sq_nonneg (d:ℝ))
  apply hn.trans
  rw [mul_right_comm]
  apply hu.trans
  rw [h.root, ← pow_mul, ← pow_succ']

set_option maxRecDepth 16000 in
lemma feasible (lower : t^1003 ≤ (M:ℝ)) (upper : (M:ℝ) ≤ 2*t^1003)
    (hmn : m < n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R) :
    0 < m ∧ 0 < M ∧ 2*M ≤ n ∧ n ≤ M*m := by
  refine ⟨Nat.cast_pos.mp h.mp,Nat.cast_pos.mp ((pow_pos h.tp 1003).trans_le lower),?_,?_⟩
  · have h₁ : (2:ℝ)*M ≤ (m:ℝ) := by
      calc
        _ ≤ 4*t^1003 := by linarith only [upper]
        _ ≤ t*t^1003 := mul_le_mul_of_nonneg_right
          (by linarith only [h.t6]) (pow_pos h.tp 1003).le
        _ ≤ t^1999 := by rw [← pow_succ']; exact pow_le_pow_right₀ h.tpos (by decide)
        _ ≤ _ := wide h
    exact le_trans (by exact_mod_cast h₁) hmn.le
  · have h₂ : (n:ℝ) ≤ (M:ℝ)*m := by
      apply (short h hn).trans
      have hh : 0 ≤ t^1999 := pow_nonneg h.tp.le _
      apply le_trans _ (mul_le_mul lower (wide h) hh (Nat.cast_nonneg _))
      rw [← pow_add]
      exact pow_le_pow_right₀ h.tpos (by decide)
    exact_mod_cast h₂

theorem collision (lower : t^1003 ≤ (M:ℝ)) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R) :
    (3*(8*(d:ℝ))/M)^1100*n ≤ 1 := by
  have hM : 0 < (M:ℝ) := (pow_pos h.tp _).trans_le lower
  have hu : 3*(8*(d:ℝ))/M ≤ 1/t^2 := by
    rw [div_le_div_iff₀ hM (pow_pos h.tp 2), one_mul, h.root]
    apply le_trans _ lower
    calc
      _ = 24*(t^1000*t^2) := by ring
      _ ≤ t*(t^1000*t^2) := mul_le_mul_of_nonneg_right
        (by linarith only [h.c1,h.cm]) (mul_nonneg (pow_pos h.tp _).le (sq_nonneg _))
      _ = _ := by rw [← pow_add, ← pow_succ']
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 1100)
    (Nat.cast_nonneg n)).trans
  rw [one_div,inv_pow,← pow_mul,inv_mul_le_iff₀ (pow_pos h.tp _),mul_one]
  exact (short h hn).trans (pow_le_pow_right₀ h.tpos (by decide))

theorem information (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R) (hn' : 0 < n) :
    teachingLoss d n m R ≤ 1000*C*d*log (exp 1*R) := by
  have hx : log ((n:ℝ)/m) ≤ C + 2*log R := by
    have hr := log_le_log (div_pos (Nat.cast_pos.mpr hn') h.mp)
      ((div_le_iff₀ h.mp).mpr (h.ratio hn))
    rw [log_mul h.cp.ne' (pow_pos h.rp _).ne', log_pow] at hr
    push_cast at hr
    linarith only [hr, log_le_sub_one_of_pos h.cp]
  have hn₃ : (n:ℝ) ≤ (d:ℝ)^3 := by
    apply (short h hn).trans
    rw [h.root, ← pow_mul]
    exact pow_le_pow_right₀ h.tpos (by decide)
  have hy : log ((n:ℝ)+1) ≤ 3 * d := by
    have h₁ : (n:ℝ)+1 ≤ 2 * (d:ℝ)^3 := by
      linarith only [hn₃, one_le_pow₀ (n := 3) h.d1]
    have he := log_le_log (by positivity) h₁
    rw [log_mul (by norm_num) (pow_pos h.dp _).ne',log_pow] at he
    push_cast at he
    linarith only [he, log_le_sub_one_of_pos h.dp, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hv := mul_le_mul_of_nonneg_right h.c1 h.dp.le
  have hw := mul_le_mul_of_nonneg_right hv (log_nonneg h.low)
  rw [teachingLoss,log_mul (exp_pos _).ne' h.rp.ne',log_exp]
  linarith only [mul_le_mul_of_nonneg_left hx h.dp.le,hy,hv,hw,h.dp,
    mul_nonneg h.dp.le (log_nonneg h.low)]

end Estimates

theorem calibration (K C : ℝ) (hK : 1 ≤ K) (hC : 4096 ≤ C) (hKC : K ≤ C) :
    Calibration K C := by
  obtain ⟨d₀,hd₀⟩ := threshold C
  refine ⟨d₀,?_⟩
  intro d hs hd R hR hR' n hn m t M hmn
  obtain ⟨hl,hr⟩ := hd₀ d hs hd
  obtain ⟨ht,he⟩ := root_facts hd
  have h : Finish.Scale C d (Reduction.logD d) t R m (1100*(M:ℝ)) :=
    setup hd hK hC hKC hl hr ht he hR hR'
  have hn' := hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKC (sq_nonneg _)) h.rp.le)
  obtain ⟨lower,upper⟩ := bucket_bounds ht
  obtain ⟨hm,hM,hlen,hcover⟩ := feasible h lower upper hmn hn'
  exact ⟨h,hm,hM,hlen,hcover,collision h lower hn',information h hn' (hm.trans hmn)⟩

end SampleCompression.Parameters
end
