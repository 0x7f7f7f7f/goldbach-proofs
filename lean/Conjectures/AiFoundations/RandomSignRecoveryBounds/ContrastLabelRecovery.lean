import Conjectures.AiFoundations.RandomSignRecoveryBounds.ContrastMoment

/-!
从有限核偏差推出逐个标签下对全部幅度的恢复、任意删项、有限改写和噪声稳定性。
-/
noncomputable section
namespace ContrastLabelRecovery

open Finset Real ContrastSigns ContrastMoment
open scoped Classical

variable {X : Type} [Fintype X]

def fits : Label → ℝ → Prop
  | none => fun x => x = 0
  | some true => fun x => 0 ≤ x
  | some false => fun x => x ≤ 0

def tilt (η x : ℝ) := |x|-η*x

def risk (η : ℝ) (v : X → ℝ) := ∑ i, tilt η (v i)

theorem point_fit (η a h : ℝ) (z : Label) (ok : fits z a) :
    η*h-term z h ≤ tilt η (a-h) - tilt η a := by
  unfold tilt
  rcases z with _ | (_ | _)
  · change a = 0 at ok
    simp [ok, term, add_comm]
  · change a ≤ 0 at ok
    rw [abs_of_nonpos ok]
    simp only [term]
    linarith only [neg_le_abs (a-h)]
  change 0 ≤ a at ok
  rw [abs_of_nonneg ok]
  simp only [term]
  linarith only [le_abs_self (a-h)]

theorem point_edit (η a h : ℝ) (z : Label) :
    η*h-term z h-2*|h| ≤ tilt η (a-h) - tilt η a := by
  have abs : |a| ≤ |a-h|+|h| := by simpa using abs_add_le (a-h) h
  unfold tilt
  rcases z with _ | (_ | _) <;> simp only [term] <;>
    linarith only [abs, le_abs_self h, neg_le_abs h]

theorem mass_nonneg (d : X → ℝ) : 0 ≤ mass d := sum_nonneg fun _ _ => abs_nonneg _

theorem mass_zero {d : X → ℝ} (h : mass d = 0) : d = 0 := by
  funext i
  exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (univ : Finset X)) => abs_nonneg (d j))).mp h i (mem_univ _))

theorem scale_offset (p b c : ℝ) (hc : 0 ≤ c) (z : X → Label) (d : X → ℝ) :
    offset p b z (fun i => c*d i) = c*offset p b z d := by
  unfold offset
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold centered
  rcases z i with _ | (_ | _) <;> simp only [term, abs_mul, abs_of_nonneg hc] <;> ring

theorem scale_reproduces {K : X → X → ℝ} {d : X → ℝ} (hd : reproduces K d) (c : ℝ) :
    reproduces K (fun i => c*d i) := by
  intro x
  rw [mul_left_comm, hd x, mul_sum]
  exact sum_congr rfl fun i _ => by ring

variable [Nonempty X]

theorem uniform_offset {K : X → X → ℝ} {d : X → ℝ} {p b t : ℝ} {z : X → Label}
    (good : ¬ Bad K p b t z) (hd : reproduces K d) (hne : d ≠ 0) :
    offset p b z d < t*mass d := by
  have pos := (mass_nonneg d).lt_of_ne (fun e => hne (mass_zero e.symm))
  let c := (Fintype.card X : ℝ) / mass d
  have hc : 0 < c := by
    have hcard : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    unfold c
    positivity
  have eq : c*mass d = (Fintype.card X : ℝ) := div_mul_cancel₀ _ pos.ne'
  by_contra! h
  apply good
  refine ⟨_, scale_reproduces hd c, ?_, ?_⟩
  · simpa only [mass, abs_mul, abs_of_pos hc, ← mul_sum] using eq
  rw [scale_offset p b c hc.le, ← eq, mul_assoc, mul_comm (mass d)]
  exact mul_le_mul_of_nonneg_left h hc.le

/-- 改动整个例外集合时，每个位置只扣一次二倍的局部权重。 -/
theorem uniform_gap {K : X → X → ℝ} {p b κ t : ℝ} {z : X → Label}
    (hm : ∀ i j, |K i j| ≤ κ)
    (good : ¬ Bad K p b t z)
    (E : Finset X) (u d : X → ℝ) (hu : ∀ i, i ∉ E → fits (z i) (u i))
    (hd : reproduces K d) (hne : d ≠ 0) :
    (1-p-b-t-2*κ*E.card/(Fintype.card X : ℝ))*mass d <
      risk (p-b) (u-d) - risk (p-b) u := by
  have pos : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have high (i : X) : |d i| ≤ κ/(Fintype.card X : ℝ)*mass d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm]
    exact pointwise hm hd i
  have point (i : X) :
      (1-p-b)*|d i| - centered p b (z i) (d i) -
      (if i ∈ E then 2*κ/(Fintype.card X : ℝ)*mass d else 0) ≤
      tilt (p-b) ((u-d) i) - tilt (p-b) (u i) := by
    rw [Pi.sub_apply, centered]
    by_cases hi : i ∈ E
    · rw [ite_eq_left hi]
      have le := high i
      rw [div_mul_eq_mul_div] at le
      rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc]
      linarith only [le, point_edit (p-b) (u i) (d i) (z i)]
    rw [ite_eq_right hi]
    linarith only [point_fit (p-b) (u i) (d i) (z i) (hu i hi)]
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul, sum_sub_distrib] at h
  unfold risk
  have short := uniform_offset good hd hne
  unfold mass offset at *
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h, short]

/-- 整张表的幅度、例外位置和背景方向都可在看完所有标签后选择。 -/
def Fails (K : X → X → ℝ) (p b κ t : ℝ) (z : X → Label) : Prop :=
  ∃ (E : Finset X) (u d : X → ℝ), (∀ i, i ∉ E → fits (z i) (u i)) ∧
    reproduces K d ∧ d ≠ 0 ∧
    risk (p-b) (u-d) - risk (p-b) u ≤
      (1-p-b-t-2*κ*E.card/(Fintype.card X : ℝ))*mass d

/-- 以显式的有限概率给出整类输入同时恢复的保证。 -/
theorem failure_probability [DecidableEq X] {p b κ t : ℝ} {K : X → X → ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ht : 0 < t) (hg : t ≤ 1-p-b) (hk : 0 < κ)
    (hm : ∀ i j, |K i j| ≤ κ)
    (he : ∀ j, ∑ i, K i j ^ 2 ≤ (Fintype.card X : ℝ)*κ) :
    (∑ z ∈ univ.filter (Fails K p b κ t), weight p b z) ≤
      2*κ*exp (-((Fintype.card X : ℝ)*t^2/(17*κ*(1-p-b+min p b)))) := by
  refine le_trans ?_ (random_upper hp hb ht hg hk hm he)
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun z _ _ => weight_pos hp hb (ht.le.trans hg) z)
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  obtain ⟨E, u, d, hu, hd, ne, h⟩ := (mem_filter.mp hz).2
  by_contra hfalse
  exact (uniform_gap hm hfalse E u d hu hd ne).not_ge h

omit [Nonempty X] in
theorem risk_shift (η : ℝ) (u e : X → ℝ) :
    risk η (u+e) ≤ risk η u + (1+|η|)*mass e := by
  unfold risk mass
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have low := neg_le_abs (η * e i)
  rw [abs_mul] at low
  unfold tilt
  rw [Pi.add_apply]
  linarith only [abs_add_le (u i) (e i), low]

omit [Nonempty X] in
theorem mass_sub (v w : X → ℝ) : mass (v-w) ≤ mass v + mass w := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub _ _

omit [Nonempty X] in
theorem exact_recovery {p b κ t : ℝ} {K : X → X → ℝ} {z : X → Label}
    (good : ¬ Fails K p b κ t z)
    (E : Finset X) (u d : X → ℝ) (hu : ∀ i, i ∉ E → fits (z i) (u i))
    (hd : reproduces K d)
    (hc : 0 ≤ 1-p-b-t-2*κ*E.card/(Fintype.card X : ℝ))
    (h : risk (p-b) (u-d) ≤ risk (p-b) u) : u-d = u := by
  by_cases ne : d = 0
  · simp [ne]
  exact (good ⟨E, u, d, hu, hd, ne, (sub_nonpos.mpr h).trans
    (mul_nonneg hc (mass_nonneg d))⟩).elim

omit [Nonempty X] in
/-- 同一个标签事件可承受任意噪声，给出总绝对误差的显式放大倍数。 -/
theorem noise_bound {p b κ t c : ℝ} {K : X → X → ℝ} {z : X → Label}
    (good : ¬ Fails K p b κ t z)
    (E : Finset X) (u d e : X → ℝ) (hu : ∀ i, i ∉ E → fits (z i) (u i))
    (hd : reproduces K d)
    (hc : 0 < c) (he : c = 1-p-b-t-2*κ*E.card/(Fintype.card X : ℝ))
    (h : risk (p-b) (u+e-d) ≤ risk (p-b) (u+e)) :
    mass (u+e-d-u) ≤ (1+2*(1+|p-b|)/c)*mass e := by
  have gap : c*mass d ≤ risk (p-b) (u-d) - risk (p-b) u := by
    by_cases ne : d = 0
    · simp [ne, mass]
    rw [he]
    exact le_of_not_ge (fun hge => good ⟨E, u, d, hu, hd, ne, hge⟩)
  have left := risk_shift (p-b) (u+e-d) (-e)
  have me : mass (-e) = mass e := by simp [mass]
  rw [me, show u+e-d+ -e = u-d by abel] at left
  have upper : mass d ≤ 2*(1+|p-b|)/c*mass e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    linarith only [gap, left, h, risk_shift (p-b) u e]
  rw [show u+e-d-u = e-d by abel, add_mul, one_mul]
  exact (mass_sub e d).trans (add_le_add le_rfl upper)


def scaled (P : X → X → ℝ) (i j : X) : ℝ := (Fintype.card X : ℝ) * P i j

theorem projected {P : X → X → ℝ} {d : X → ℝ} :
    reproduces (scaled P) d ↔ ∀ i, d i = ∑ j, P i j*d j := by
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold reproduces scaled
  simp only [mul_assoc, ← mul_sum, mul_right_inj' hn.ne']

/-- 只用正交投影的对称性、幂等性和最大对角元验证核假设。 -/
theorem projection_tail [DecidableEq X] {p b κ t : ℝ} {P : X → X → ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ht : 0 < t) (hg : t ≤ 1-p-b) (hk : 0 < κ)
    (hsym : ∀ i j, P i j = P j i)
    (hid : ∀ i j, ∑ k, P i k * P k j = P i j)
    (hdiag : ∀ i, (Fintype.card X : ℝ) * P i i ≤ κ) :
    (∑ z ∈ univ.filter (Fails (scaled P) p b κ t), weight p b z) ≤
      2*κ*exp (-((Fintype.card X : ℝ)*t^2/(17*κ*(1-p-b+min p b)))) := by
  let n := (Fintype.card X : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have gram (i j : X) : (∑ k, scaled P k i * scaled P k j) = n * scaled P i j := by
    change _ = n * (n * P i j)
    rw [← hid i j, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    change (n * P k i) * (n * P k j) = _
    rw [hsym k i]
    ring
  have square (i : X) : (∑ k, scaled P k i ^ 2) ≤ n*κ := by
    simp only [sq, gram]
    exact mul_le_mul_of_nonneg_left (hdiag i) hn.le
  refine failure_probability hp hb ht hg hk ?_ square
  intro i j
  have cross (x : X) : 2 * |scaled P x i * scaled P x j| ≤
      scaled P x i ^ 2 + scaled P x j ^ 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|scaled P x i| - |scaled P x j|),
      sq_abs (scaled P x i), sq_abs (scaled P x j)]
  have a := sum_le_sum (s := univ) fun k _ => cross k
  rw [← mul_sum, sum_add_distrib] at a
  have key := abs_sum_le_sum_abs (fun k => scaled P k i * scaled P k j) univ
  rw [gram, abs_mul, abs_of_pos hn] at key
  apply le_of_mul_le_mul_left _ hn
  linarith only [key, a, square i, square j]

end ContrastLabelRecovery
