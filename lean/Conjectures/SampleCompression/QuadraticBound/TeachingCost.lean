import Conjectures.SampleCompression.QuadraticBound.TeachingBridge

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.Encoding

open SampleCompression.Potential SampleCompression.RootEdges SampleCompression.Prefix
  TraceEntropy Positive Sparse Real Finset
open scoped Classical

variable {d n m M k : ℕ} {H Z : Type*} {R H₀ : ℝ}

def scale (A : Design) :=
  1 + log (1 / A.p) + log (2 + (A.κ : ℝ) / A.d)

theorem scale_ge (A : Design) : 1 ≤ scale A := by
  have h₀ := log_nonneg ((le_div_iff₀ A.hp).mpr (by simpa using A.hp'))
  have h₁ := log_nonneg (show 1 ≤ 2 + (A.κ : ℝ) / A.d by
    have h : 0 ≤ (A.κ : ℝ) / A.d := by positivity
    linarith)
  unfold scale
  linarith

theorem density_log (A : Design) : -log A.density ≤ 5 * (A.d:ℝ) * scale A := by
  have h₀ : 0 ≤ (A.κ : ℝ) / A.d := by positivity
  have h₁ := log_le_log (by positivity : 0 < 1 + (A.κ : ℝ) / A.d)
    (by linarith : 1 + (A.κ : ℝ) / A.d ≤ 2 + (A.κ : ℝ) / A.d)
  have h₂ := log_nonpos A.hp.le A.hp'
  have hb : log (base A.d A.κ) = 1 + log (1 + (A.κ : ℝ)/A.d) := by
    rw [base, log_mul (exp_pos _).ne' (by positivity), log_exp]
  rw [Design.density, log_div (pow_pos A.rare_pos _).ne'
    (pow_pos A.base_pos _).ne', log_pow, log_pow, Design.rare, log_pow,
    log_div A.hp.ne' A.base_pos.ne', hb, scale, one_div, log_inv]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) A.d),
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) A.d) h₂]

theorem hit_log (A : Design) : -log A.hitRate ≤ 8 * (A.d:ℝ) * scale A := by
  let t := (A.κ:ℝ) / A.d
  have ht : 0 ≤ t := by unfold t; positivity
  have hd : (0 : ℝ) < A.d := Nat.cast_pos.mpr A.hd
  have hs := sub_pos.mpr A.rate_lt_one
  have he : (1 - A.selectorRate)⁻¹ - 1 = 1 / (1 + t) := by
    change (1 - 1/(2+t))⁻¹ - 1 = _
    have hq : 0 < 2+t := by positivity
    have hv : 0 < 1+t := by positivity
    rw [show (1 - 1/(2+t)) = (1+t)/(2+t) by field_simp; ring, inv_div]
    field_simp
    ring
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv, he] at hl
  have hd' : (A.κ : ℝ) * (1 / (1+t)) ≤ A.d := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    have hκ : A.κ = (A.d:ℝ) * t := (mul_div_cancel₀ _ hd.ne').symm
    linarith
  have hv : log A.selectorRate = -log (2+t) := by
    rw [Design.selectorRate, one_div,log_inv]
  have hp := log_nonneg ((le_div_iff₀ A.hp).mpr (by simpa using A.hp'))
  rw [Design.hitRate, log_mul (pow_pos A.rate_pos _).ne' (pow_pos hs _).ne',
      log_pow, log_pow,hv,scale]
  push_cast
  unfold t at *
  linarith only [hd, hd', mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A.κ),
    mul_nonneg hd.le hp]

theorem depth_log (A : Design) (n : ℕ) :
    log (A.depth n) ≤ log 4 + log ((n:ℝ)+1) - log A.density := by
  have hd : 0 < (A.depth n : ℝ) := Nat.cast_pos.mpr (by simp [Design.depth])
  have hc : 0 ≤ (n : ℝ) * log 2 / (A.density/2) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) (half_pos A.density_pos).le
  have he := Nat.ceil_lt_add_one hc
  have h : (A.depth n : ℝ) ≤ 4 * ((n:ℝ)+1) / A.density := by
    rw [Design.depth, Nat.cast_add, Nat.cast_one]
    apply (add_le_add_left he.le _).trans
    have hd := A.density_pos
    field_simp
    have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [A.density_le, Nat.cast_nonneg (α := ℝ) n,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  apply (log_le_log hd h).trans_eq
  rw [log_div (by positivity) A.density_pos.ne', log_mul (by norm_num) (by positivity)]

theorem index_log (A : Design) :
    log ((⌊A.limit⌋₊:ℝ) + 1) ≤ log 3 - 2 * log A.density := by
  have hh : (⌊A.limit⌋₊:ℝ) + 1 ≤ 3 / A.density^2 := by
    apply (add_le_add_left (Nat.floor_le A.limit_pos.le) _).trans
    unfold Design.limit
    have hp := A.density_pos
    have hd : A.density ^ 2 ≤ 1 := pow_le_one₀ hp.le A.density_le
    field_simp
    linarith
  apply (log_le_log (by positivity) hh).trans_eq
  rw [log_div (by norm_num) (pow_pos A.density_pos _).ne', log_pow, Nat.cast_ofNat]

theorem selector_log (A : Design) (n : ℕ) :
    log ((A.selectorLength n:ℝ)+1) ≤ log 4 + log ((n:ℝ)+1) - log A.hitRate := by
  have hc : 0 ≤ (1 + (n:ℝ)*log 3) / A.hitRate :=
    div_nonneg (add_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))) A.hit_pos.le
  have he := Nat.ceil_lt_add_one hc
  have h : (A.selectorLength n : ℝ) + 1 ≤ 4 * ((n:ℝ)+1) / A.hitRate := by
    rw [Design.selectorLength]
    apply (add_le_add_left he.le _).trans
    have hd := A.hit_pos
    field_simp
    have hl : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    linarith [A.hit_le_one, Nat.cast_nonneg (α := ℝ) n,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  apply (log_le_log (by positivity) h).trans_eq
  rw [log_div (by positivity) A.hit_pos.ne', log_mul (by norm_num) (by positivity)]

theorem overhead_bound (A : Design) (n : ℕ) :
    Code.overhead (Keys A n) n ≤
      9 + 23 * (A.d:ℝ) * scale A + 3 * log ((n:ℝ)+1) := by
  have hd : 0 < (A.depth n : ℝ) := Nat.cast_pos.mpr (by simp [Design.depth])
  rw [Code.overhead, show Fintype.card (Keys A n) =
      A.depth n * ((⌊A.limit⌋₊ + 1) * (A.selectorLength n + 1)) by
      simp [Keys, Fintype.card_prod]]
  push_cast
  rw [log_mul hd.ne' (by positivity), log_mul (by positivity) (by positivity)]
  linarith only [depth_log A n,index_log A, selector_log A n, density_log A, hit_log A,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem sparse_cost (A : Design) (hR : 1 ≤ R) (hm : 0 < m) (hn : m ≤ n)
    (hk : R * A.d * n ≤ (m:ℝ)*A.κ) (hH : H₀ ≤ A.d*R) :
    allowance n m A.d A.κ H₀ ≤ 2*A.d := by
  have hpn : (m:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hpd : (1:ℝ) ≤ A.d := Nat.one_le_cast.mpr A.hd
  have h₁ : (1:ℝ) ≤ A.d*R := one_le_mul_of_one_le_of_one_le hpd hR
  have h₂ : 1+H₀ ≤ 2*(A.d:ℝ)*R := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hpn)
  have h₄ : (R*A.d*n) ≤ ((m:ℝ)+1)*(A.κ+1) :=
    hk.trans (mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by positivity))
  unfold allowance
  apply (div_le_iff₀ (by positivity)).mpr
  have hd := (Nat.cast_nonneg (α := ℝ) A.d)
  have hr := zero_le_one.trans hR
  have h₅ : ((n:ℝ)-m)*(1+H₀) ≤ 2*(((m:ℝ)+1)*(A.κ+1)) := by
    linarith only [h₃, h₄, mul_nonneg (mul_nonneg hpm.le hd) hr]
  linarith only [mul_le_mul_of_nonneg_left h₅ hd]

theorem secondary_cost (A : Design) (hR : 1 ≤ R) (hk : R*A.d ≤ (A.κ:ℝ))
    (hH : H₀ ≤ A.d * R) :
    2 * A.density * H₀ ≤ 2 * A.d := by
  have hd : (0:ℝ) < A.d := Nat.cast_pos.mpr A.hd
  have hb : R ≤ base A.d A.κ := by
    have h : R ≤ (A.κ:ℝ) / A.d := (le_div_iff₀ hd).mpr hk
    unfold base
    have he : 1 ≤ exp 1 := one_le_exp_iff.mpr (by norm_num)
    exact (show R ≤ 1+(A.κ:ℝ)/A.d by linarith).trans
      (le_mul_of_one_le_left (by linarith) he)
  have h₁ : A.density * R ≤ 1 := by
    rw [Design.density, div_mul_eq_mul_div, div_le_one (pow_pos A.base_pos _)]
    have hl : A.rare^(2*A.d) ≤ 1 := pow_le_one₀ A.rare_pos.le (A.rare_lt.le.trans A.hp')
    exact (mul_le_of_le_one_left (zero_le_one.trans hR) hl).trans
      (hb.trans (le_self_pow₀ (hR.trans hb) A.hd.ne'))
  linarith only [mul_le_mul_of_nonneg_left hH A.density_pos.le,
    mul_le_mul_of_nonneg_left h₁ hd.le]

theorem budget_bound (A : Design) (hR : 1 ≤ R) (hm : 0 < m) (hn : m ≤ n)
    (hk : R * A.d * n ≤ (m:ℝ)*A.κ) (hH : H₀ ≤ A.d*R)
    (hhash : (3 * (8*(A.d:ℝ)) / M)^k * n ≤ 1) :
    budget A n m M k H₀ ≤ 45 * (A.d:ℝ) * scale A + 3 * log ((n:ℝ)+1) := by
  have hpn : (m:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hpd : (1:ℝ) ≤ A.d := Nat.one_le_cast.mpr A.hd
  have hk' : R*A.d ≤ (A.κ:ℝ) := by
    apply le_of_mul_le_mul_left _ hpm
    have h := mul_le_mul_of_nonneg_left hpn (mul_nonneg (zero_le_one.trans hR) (zero_le_one.trans hpd))
    linarith only [h,hk]
  have ht : meanLength A n M k * log 2 ≤ 9 * A.d := by
    have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_of_le_one_right (by unfold meanLength; positivity) hl).trans
    unfold meanLength
    linarith only [hpd,hhash]
  unfold budget
  linarith only [overhead_bound A n, sparse_cost A hR hm hn hk hH,
    secondary_cost A hR hk' hH, ht, hpd,
    mul_le_mul_of_nonneg_left (scale_ge A) (zero_le_one.trans hpd)]

def design (R : ℝ) (hd : 0 < d) (hm : 0 < m) (hn : m ≤ n) : Design where
  d := d
  κ := ⌈R*d*n/m⌉₊
  p := (m:ℝ) / (4*n)
  hd := hd
  hp := by
    have h := lt_of_lt_of_le hm hn
    positivity
  hp' := by
    have h := lt_of_lt_of_le hm hn
    apply (div_le_one (by positivity)).mpr
    have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem design_scale (hR : 1 ≤ R) (hd : 0 < d) (hm : 0 < m) (hn : m ≤ n) :
    scale (design R hd hm hn) ≤ 7 + log R + 2 * log ((n:ℝ)/m) := by
  have hpd : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hpn : (m:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hp := hpm.trans_le hpn
  have hpr : 0 < R := zero_lt_one.trans_le hR
  have h₁ : 1 ≤ (n:ℝ)/m := (one_le_div hpm).mpr hpn
  have h₂ := one_le_mul_of_one_le_of_one_le hR h₁
  have h₃ : (⌈R*d*n/m⌉₊:ℝ) / d ≤ R*((n:ℝ)/m) + 1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
    have he := (Nat.ceil_lt_add_one (by positivity : 0 ≤ R*d*n/m)).le
    apply he.trans
    rw [add_mul, one_mul]
    exact add_le_add (le_of_eq (by ring)) hpd
  have h₄ : 2 + (⌈R*d*n/m⌉₊:ℝ) / d ≤ 4 * (R*((n:ℝ)/m)) := by
    linarith only [h₂,h₃]
  have h₅ := log_le_log (by positivity) h₄
  rw [log_mul (by norm_num) (by positivity), log_mul hpr.ne' (by positivity)] at h₅
  have he : 1 / ((m:ℝ) / (4*n)) = 4*((n:ℝ)/m) := by field_simp
  unfold scale design
  dsimp only
  rw [he, log_mul (by norm_num) (by positivity)]
  linarith only [h₅, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

def teachingLoss (d n m : ℕ) (R : ℝ) :=
  45 * (d:ℝ) * (7 + log R + 2 * log ((n:ℝ)/m)) + 3 * log ((n:ℝ)+1)

theorem design_budget (hR : 1 ≤ R) (hd : 0 < d) (hm : 0 < m) (hn : m ≤ n)
    (hH : H₀ ≤ d * R) (hhash : (3 * (8*(d:ℝ)) / M)^k * n ≤ 1) :
    budget (design R hd hm hn) n m M k H₀ ≤ teachingLoss d n m R := by
  have hk : R * d * n ≤ (m:ℝ) * (design R hd hm hn).κ := by
    rw [mul_comm (m:ℝ)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp (Nat.le_ceil _)
  apply (budget_bound (design R hd hm hn) hR hm hn hk hH hhash).trans
  unfold teachingLoss
  exact add_le_add (mul_le_mul_of_nonneg_left (design_scale hR hd hm hn)
    (by positivity : 0 ≤ 45 * (d:ℝ))) le_rfl

variable [Fintype H] [Fintype Z] [DecidableEq Z]

theorem finite_teaching (q : Law H) (z : H → Z) (Y : H → Mask n)
    (hd : 0 < d) (hv : VC Y d) (hR : 1 ≤ R) (hH : cond q z Y ≤ d * R)
    (hm : 0 < m) (hn : m ≤ n) (hM : 0 < M) (hcap : 2*M ≤ n)
    (hhash : (3 * (8*(d:ℝ)) / M)^k * n ≤ 1) :
    ∃ s : Scheme (design R hd hm hn) Y z m M k,
      cond q s.common s.metadata ≤ teachingLoss d n m R ∧
      cond q z Y - teachingLoss d n m R ≤
        cond q z (observe Y s.G) + cond q s.augmented s.virtual ∧
      ∀ Q : Law H, push Q.prob s.augmented = push q.prob s.augmented →
        push Q.prob z = push q.prob z ∧
        ∀ (U : TestSet k M) (E : Type) [Fintype E] [DecidableEq E] (extra : H → E) (Δ : ℝ),
          cond q s.augmented s.virtual - Δ ≤
            cond Q s.augmented (fun i => (s.virtual i ∩ U, extra i)) →
          cond q z Y - teachingLoss d n m R - Δ ≤
            cond Q z (fun i => (observe Y (s.G ∪ s.V U) i, extra i)) := by
  have hp : (n:ℝ)*(design R hd hm hn).p ≤ m/4 := by
    have h := lt_of_lt_of_le hm hn
    change (n:ℝ) * ((m:ℝ)/(4*n)) ≤ m/4
    exact le_of_eq (by field_simp)
  obtain ⟨s, hc, hi, hr⟩ := teaching_bridge (design R hd hm hn) q z Y hv m hm hn hp M k hM hcap
  have hb := design_budget hR hd hm hn hH hhash
  have hfirst := (sub_le_sub_left hb (cond q z Y)).trans hi
  refine ⟨s, hc.trans hb, hfirst, ?_⟩
  intro Q hQ
  obtain ⟨hz, hret⟩ := hr Q hQ
  refine ⟨hz, ?_⟩
  intro U E _ _ extra Δ hl
  linarith only [hfirst,hl,hret U E extra]

end SampleCompression.Teaching.Encoding
end
