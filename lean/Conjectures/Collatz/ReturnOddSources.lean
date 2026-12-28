import Mathlib
import Conjectures.Collatz.InverseSublinearBias
import Conjectures.Collatz.GapFibre


namespace ReturnOddSourcesAux

def Tc (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def Kc (n x : ℕ) : ℕ := ((Finset.range n).filter (fun i => Tc^[i] x % 2 = 1)).card

lemma Kc_succ (n x : ℕ) : Kc (n+1) x = (if x % 2 = 1 then 1 else 0) + Kc n (Tc x) := by
  unfold Kc
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  exact add_comm _ _

lemma Tc_even_shift (m s : ℕ) (hs : s % 2 = 0) : Tc (2 * m + s) = m + Tc s := by
  unfold Tc; rw [if_pos (by omega), if_pos hs]; omega

lemma Tc_odd_shift (m s : ℕ) (hs : s % 2 = 1) : Tc (2 * m + s) = 3 * m + Tc s := by
  unfold Tc; rw [if_neg (by omega), if_neg (by omega)]; omega

/-- high part passes through: parity agrees with the low part for n steps. -/
lemma band_shift (n : ℕ) : ∀ b s : ℕ,
    Tc^[n] (2^n * b + s) = 3^(Kc n s) * b + Tc^[n] s ∧ Kc n (2^n * b + s) = Kc n s := by
  induction n with
  | zero => intro b s; simp [Kc]
  | succ n ih =>
    intro b s
    have e : 2^(n+1) * b + s = 2 * (2^n * b) + s := by ring
    rw [e]
    have hpar : (2 * (2^n * b) + s) % 2 = s % 2 := by omega
    by_cases hs : s % 2 = 0
    · have h1 := Tc_even_shift (2^n * b) s hs
      obtain ⟨ih1, ih2⟩ := ih b (Tc s)
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1, ih1, Function.iterate_succ_apply, Kc_succ,
          if_neg (by omega)]
        simp
      · rw [Kc_succ, Kc_succ, h1, ih2, hpar]
    · have hs1 : s % 2 = 1 := by omega
      have h1 := Tc_odd_shift (2^n * b) s hs1
      have h1' : Tc (2 * (2^n * b) + s) = 2^n * (3 * b) + Tc s := by rw [h1]; ring
      obtain ⟨ih1, ih2⟩ := ih (3 * b) (Tc s)
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1', ih1, Function.iterate_succ_apply, Kc_succ,
          if_pos hs1]
        ring
      · rw [Kc_succ, Kc_succ, h1', ih2, hpar]

lemma low_bound (n : ℕ) : ∀ s m : ℕ, s < 2^n * m → Tc^[n] s < 3^(Kc n s) * m := by
  induction n with
  | zero => intro s m h; simpa [Kc] using h
  | succ n ih =>
    intro s m h
    rw [Function.iterate_succ_apply, Kc_succ]
    have h' : s < 2 * (2^n * m) := by rw [pow_succ] at h; linarith
    by_cases hs : s % 2 = 0
    · have h1 : Tc s < 2^n * m := by
        unfold Tc; rw [if_pos hs]; omega
      rw [if_neg (by omega), zero_add]
      exact ih _ _ h1
    · have h1 : Tc s < 2^n * (3 * m) := by
        unfold Tc; rw [if_neg hs]
        have : 3 * s + 1 < 2 * (2^n * (3*m)) := by nlinarith
        omega
      rw [if_pos (by omega)]
      have := ih _ _ h1
      calc Tc^[n] (Tc s) < 3^(Kc n (Tc s)) * (3*m) := this
        _ = 3^(1 + Kc n (Tc s)) * m := by ring

/-- band identity: for 2^L ≤ x < 2^(L+1), 3^k ≤ T^L x < 2 * 3^k. -/
lemma band_identity (L x : ℕ) (h1 : 2^L ≤ x) (h2 : x < 2^(L+1)) :
    3^(Kc L x) ≤ Tc^[L] x ∧ Tc^[L] x < 2 * 3^(Kc L x) := by
  obtain ⟨s, rfl⟩ : ∃ s, x = 2^L * 1 + s := ⟨x - 2^L, by omega⟩
  obtain ⟨e1, e2⟩ := band_shift L 1 s
  have hs : s < 2^L * 1 := by rw [pow_succ] at h2; omega
  have hl := low_bound L s 1 hs
  rw [e1, e2]
  constructor <;> nlinarith



/-- inverse-gap recursion (same shape as GapFibre's G). -/
def Gr : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | h+1, m, w => ∑ b ∈ Finset.Icc 1 m,
      if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
        Gr h (m - b) ((2 ^ b * w - 1) / 3) else 0

lemma Gr_zero (m w : ℕ) : Gr 0 m w = 1 := rfl

lemma Gr_succ (h m w : ℕ) : Gr (h+1) m w = ∑ b ∈ Finset.Icc 1 m,
      if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
        Gr h (m - b) ((2 ^ b * w - 1) / 3) else 0 := rfl

lemma Gr_mono_succ (k : ℕ) : ∀ n w, Gr k n w ≤ Gr k (n+1) w := by
  induction k with
  | zero => intro n w; simp [Gr_zero]
  | succ h ih =>
    intro n w
    rw [Gr_succ, Gr_succ]
    calc (∑ b ∈ Finset.Icc 1 n, if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1))
            then Gr h (n - b) ((2 ^ b * w - 1) / 3) else 0)
        ≤ ∑ b ∈ Finset.Icc 1 n, if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1))
            then Gr h (n + 1 - b) ((2 ^ b * w - 1) / 3) else 0 := by
          apply Finset.sum_le_sum
          intro b hb
          simp only [Finset.mem_Icc] at hb
          split_ifs
          · have : n + 1 - b = (n - b) + 1 := by omega
            rw [this]; exact ih _ _
          · exact le_refl _
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega

lemma Gr_mono (k w : ℕ) {n n' : ℕ} (h : n ≤ n') : Gr k n w ≤ Gr k n' w := by
  induction n', h using Nat.le_induction with
  | base => exact le_refl _
  | succ n' _ ih => exact ih.trans (Gr_mono_succ k n' w)

/-- sources with at most one leading even step. -/
def Vr (k n w : ℕ) : ℕ := if 2 ≤ n then Gr k n w - Gr k (n-2) w else Gr k n w

lemma Gr_split (k j w : ℕ) : Gr k j w = Vr k j w + (if 2 ≤ j then Gr k (j-2) w else 0) := by
  unfold Vr
  split_ifs with h
  · have := Gr_mono k w (show j - 2 ≤ j by omega); omega
  · simp

lemma sum_trunc (m : ℕ) (f : ℕ → ℕ) :
    (∑ b ∈ Finset.Icc 1 m, if b ≤ m - 2 then f b else 0) = ∑ b ∈ Finset.Icc 1 (m-2), f b := by
  rw [← Finset.sum_filter]
  congr 1
  ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

lemma Vr_succ (h m w : ℕ) : Vr (h+1) m w = ∑ b ∈ Finset.Icc 1 m,
      if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
        Vr h (m - b) ((2 ^ b * w - 1) / 3) else 0 := by
  have key : Gr (h+1) m w = (∑ b ∈ Finset.Icc 1 m,
      if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
        Vr h (m - b) ((2 ^ b * w - 1) / 3) else 0) +
      (if 2 ≤ m then Gr (h+1) (m-2) w else 0) := by
    rw [Gr_succ]
    have e1 : ∀ b ∈ Finset.Icc 1 m,
        (if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
          Gr h (m - b) ((2 ^ b * w - 1) / 3) else 0) =
        (if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
          Vr h (m - b) ((2 ^ b * w - 1) / 3) else 0) +
        (if b ≤ m - 2 then (if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
          Gr h (m - 2 - b) ((2 ^ b * w - 1) / 3) else 0) else 0) := by
      intro b hb
      simp only [Finset.mem_Icc] at hb
      rw [Gr_split h (m - b)]
      by_cases hc : (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1))
      · rw [if_pos hc, if_pos hc]
        by_cases hm : b ≤ m - 2
        · rw [if_pos (by omega : 2 ≤ m - b), if_pos hm, if_pos hc]
          have : m - b - 2 = m - 2 - b := by omega
          rw [this]
        · rw [if_neg (by omega : ¬ 2 ≤ m - b), if_neg hm]
      · simp only [if_neg hc, ite_self, add_zero]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, sum_trunc]
    congr 1
    split_ifs with hm
    · rw [Gr_succ]
    · have : m - 2 = 0 := by omega
      rw [this]; simp
  have hv : Vr (h+1) m w =
      if 2 ≤ m then Gr (h+1) m w - Gr (h+1) (m-2) w else Gr (h+1) m w := rfl
  rw [hv]
  split_ifs with hm
  · rw [key, if_pos hm]; omega
  · rw [key, if_neg hm]; simp

lemma Vr_zero (j w : ℕ) : Vr 0 j w = if 2 ≤ j then 0 else 1 := by
  unfold Vr; split_ifs <;> simp [Gr_zero]

lemma sum_shift_two (m : ℕ) (f : ℕ → ℕ) :
    (∑ b ∈ Finset.Icc 1 m, f (b+2)) ≤ ∑ b ∈ Finset.Icc 1 (m+2), f b := by
  have hinj : Set.InjOn (fun b => b + 2) (Finset.Icc 1 m : Set ℕ) := by
    intro a _ b _ h; simpa using h
  rw [← Finset.sum_image (f := f) (g := fun b => b + 2) hinj]
  apply Finset.sum_le_sum_of_subset
  intro b hb
  simp only [Finset.mem_image, Finset.mem_Icc] at hb ⊢
  obtain ⟨a, ha, rfl⟩ := hb; omega

lemma Vr_plus_two (k : ℕ) (hk : 1 ≤ k) : ∀ r w, Vr k r w ≤ Vr k (r+2) w := by
  induction k with
  | zero => omega
  | succ h ih =>
    intro r w
    rw [Vr_succ, Vr_succ]
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      refine le_trans ?_ (sum_shift_two r _)
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro b hb
      simp only [Finset.mem_Icc] at hb
      have hmod : 2 ^ (b+2) * w % 3 = 2 ^ b * w % 3 := by
        have e4 : 2 ^ (b+2) * w = 4 * (2 ^ b * w) := by ring
        rw [e4]; omega
      have e : r + 2 - (b + 2) = r - b := by omega
      simp only [true_or, and_true, hmod, e, Vr_zero]
      by_cases hc : 2 ^ b * w % 3 = 1 <;> simp [hc] <;> omega
    · have ih' := ih (by omega)
      calc (∑ b ∈ Finset.Icc 1 r, if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1))
              then Vr h (r - b) ((2 ^ b * w - 1) / 3) else 0)
          ≤ ∑ b ∈ Finset.Icc 1 r, if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1))
              then Vr h (r + 2 - b) ((2 ^ b * w - 1) / 3) else 0 := by
            apply Finset.sum_le_sum
            intro b hb
            simp only [Finset.mem_Icc] at hb
            split_ifs
            · have : r + 2 - b = (r - b) + 2 := by omega
              rw [this]; exact ih' _ _
            · exact le_refl _
        _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset
            intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega

lemma Gr_le_half_Vr (k : ℕ) (hk : 1 ≤ k) (w : ℕ) : ∀ n, Gr k n w ≤ (n/2 + 1) * Vr k n w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 2 ≤ n
    · have h1 := Gr_split k n w
      rw [if_pos hn] at h1
      have h2 := ih (n-2) (by omega)
      have h3 := Vr_plus_two k hk (n-2) w
      have e : n - 2 + 2 = n := by omega
      rw [e] at h3
      have e2 : (n-2)/2 + 1 = n/2 := by omega
      rw [e2] at h2
      calc Gr k n w = Vr k n w + Gr k (n-2) w := h1
        _ ≤ Vr k n w + n/2 * Vr k n w := by
            have := Nat.mul_le_mul_left (n/2) h3; omega
        _ = (n/2 + 1) * Vr k n w := by ring
    · have h1 := Gr_split k n w
      rw [if_neg hn] at h1
      have : n / 2 = 0 := by omega
      rw [this]; omega

lemma unit_pred (h b w : ℕ) (hh : 1 ≤ h)
    (hc : 0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) :
    (2 ^ b * w - 1) / 3 % 3 ≠ 0 := by
  obtain ⟨_, h1, h2⟩ := hc
  rcases h2 with h2 | h2
  · omega
  · generalize 2 ^ b * w = t at h1 h2; omega

lemma lift_one (h N Q : ℕ) (hh : 1 ≤ h)
    (hyp : ∀ m ≤ N, ∀ w, w % 3 ≠ 0 → Gr h m w ≤ Q * Vr h m w) :
    ∀ m ≤ N, ∀ w, w % 3 ≠ 0 → Gr (h+1) m w ≤ Q * Vr (h+1) m w := by
  intro m hm w _
  rw [Gr_succ, Vr_succ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  simp only [Finset.mem_Icc] at hb
  split_ifs with hc
  · exact hyp (m - b) (by omega) _ (unit_pred h b w hh hc)
  · simp

lemma lift_many (d N Q : ℕ) (hd : 1 ≤ d)
    (hyp : ∀ m ≤ N, ∀ w, w % 3 ≠ 0 → Gr d m w ≤ Q * Vr d m w) :
    ∀ j, ∀ m ≤ N, ∀ w, w % 3 ≠ 0 → Gr (d+j) m w ≤ Q * Vr (d+j) m w := by
  intro j
  induction j with
  | zero => simpa using hyp
  | succ j ih => exact lift_one (d+j) N Q (by omega) ih

/-- short-budget share bound (guide eq. 20), given the long-regime bound. -/
theorem short_share (B C' : ℕ) (hB : 1 ≤ B)
    (hAsym : ∀ d n w, 2 ≤ d → B * d ≤ n → w % 3 ≠ 0 →
      d * Gr d n w ≤ (n + C' * d) * (Gr d n w - Gr d (n-1) w)) :
    ∀ k, 2 ≤ k → ∀ n w, n < B * k → w % 3 ≠ 0 → Gr k n w ≤ (2*B + C' + 1) * Vr k n w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk n w hn hw
    by_cases hsmall : k ≤ 3
    · have h1 := Gr_le_half_Vr k (by omega) w n
      have h2 : n / 2 + 1 ≤ 2*B + C' + 1 := by
        have : n < 3 * B := by nlinarith
        omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    · set d := (k+1)/2 with hd
      have hd2 : 2 ≤ d := by omega
      have hdk : d < k := by omega
      have hk2d : k ≤ 2 * d := by omega
      have base : ∀ m ≤ n, ∀ w, w % 3 ≠ 0 → Gr d m w ≤ (2*B + C' + 1) * Vr d m w := by
        intro m hm w' hw'
        by_cases hmd : m < B * d
        · exact ih d hdk hd2 m w' hmd hw'
        · have hmd : B * d ≤ m := Nat.le_of_not_lt hmd
          have ha := hAsym d m w' hd2 hmd hw'
          have hm2 : 2 ≤ m := by nlinarith
          have hE : Gr d m w' - Gr d (m-1) w' ≤ Vr d m w' := by
            unfold Vr; rw [if_pos hm2]
            have := Gr_mono d w' (show m - 2 ≤ m - 1 by omega); omega
          have hm' : m < 2 * B * d := by nlinarith
          have h3 : d * Gr d m w' ≤ (2 * B * d + C' * d) * Vr d m w' := by
            calc d * Gr d m w' ≤ (m + C' * d) * (Gr d m w' - Gr d (m-1) w') := ha
              _ ≤ (2 * B * d + C' * d) * Vr d m w' := by
                  apply Nat.mul_le_mul (by omega) hE
          have h4 : d * Gr d m w' ≤ d * ((2 * B + C' + 1) * Vr d m w') := by
            calc d * Gr d m w' ≤ (2 * B * d + C' * d) * Vr d m w' := h3
              _ ≤ d * ((2 * B + C' + 1) * Vr d m w') := by
                  have : (2 * B * d + C' * d) * Vr d m w' = d * ((2 * B + C') * Vr d m w') := by
                    ring
                  rw [this]
                  apply Nat.mul_le_mul_left
                  apply Nat.mul_le_mul_right; omega
          exact Nat.le_of_mul_le_mul_left h4 (by omega)
      have := lift_many d n (2*B + C' + 1) (by omega) base (k - d) n le_rfl w hw
      have e : d + (k - d) = k := by omega
      rwa [e] at this


/-! ## parity words -/

def wt (l : List Bool) : ℕ := l.count true

def Bw : List Bool → ℕ
  | [] => 0
  | c :: r => (if c then 3 ^ wt r else 0) + 2 * Bw r

def pw : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => decide (x % 2 = 1) :: pw n (Tc x)

lemma wt_cons (c : Bool) (r : List Bool) : wt (c :: r) = (if c then 1 else 0) + wt r := by
  unfold wt; cases c <;> simp [List.count_cons]; omega

lemma wt_append (u v : List Bool) : wt (u ++ v) = wt u + wt v := by
  unfold wt; simp [List.count_append]

lemma pw_length (n x : ℕ) : (pw n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [pw, ih]

lemma wt_pw (n x : ℕ) : wt (pw n x) = Kc n x := by
  induction n generalizing x with
  | zero => simp [pw, wt, Kc]
  | succ n ih =>
    rw [pw, wt_cons, ih, Kc_succ]
    by_cases h : x % 2 = 1 <;> simp [h]

lemma Tc_even (x : ℕ) (h : x % 2 = 0) : Tc x = x / 2 := by unfold Tc; rw [if_pos h]

lemma Tc_odd (x : ℕ) (h : x % 2 = 1) : Tc x = (3 * x + 1) / 2 := by
  unfold Tc; rw [if_neg (by omega)]

lemma pw_affine (n : ℕ) : ∀ x, 2 ^ n * Tc^[n] x = 3 ^ (Kc n x) * x + Bw (pw n x) := by
  induction n with
  | zero => intro x; simp [pw, Bw, Kc]
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply, pow_succ, Kc_succ, pw, Bw, ← wt_pw n (Tc x)]
    have := ih (Tc x)
    rw [wt_pw]
    by_cases h : x % 2 = 1
    · rw [Tc_odd x h] at this ⊢
      simp only [h, decide_true, if_true]
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      calc 2 ^ n * 2 * Tc^[n] ((3 * x + 1) / 2) = 2 * (2 ^ n * Tc^[n] ((3 * x + 1) / 2)) := by ring
        _ = 2 * (3 ^ Kc n ((3 * x + 1) / 2) * ((3 * x + 1) / 2) + Bw (pw n ((3 * x + 1) / 2))) := by
            rw [this]
        _ = 3 ^ Kc n ((3 * x + 1) / 2) * (2 * ((3 * x + 1) / 2)) + 2 * Bw (pw n ((3 * x + 1) / 2)) := by ring
        _ = _ := by rw [e]; ring
    · have h0 : x % 2 = 0 := by omega
      rw [Tc_even x h0] at this ⊢
      simp only [h, decide_false]
      have e : 2 * (x / 2) = x := by omega
      calc 2 ^ n * 2 * Tc^[n] (x / 2) = 2 * (2 ^ n * Tc^[n] (x / 2)) := by ring
        _ = 2 * (3 ^ Kc n (x / 2) * (x / 2) + Bw (pw n (x / 2))) := by rw [this]
        _ = 3 ^ Kc n (x / 2) * (2 * (x / 2)) + 2 * Bw (pw n (x / 2)) := by ring
        _ = _ := by rw [e]; simp

/-- a word is read off from the affine congruence. -/
lemma pw_of_dvd (n : ℕ) : ∀ (x : ℕ) (u : List Bool), u.length = n →
    2 ^ n ∣ 3 ^ (wt u) * x + Bw u → pw n x = u := by
  induction n with
  | zero => intro x u hu _; simp at hu; simp [pw, hu]
  | succ n ih =>
    intro x u hu hd
    obtain ⟨c, r, rfl⟩ : ∃ c r, u = c :: r := by
      cases u with
      | nil => simp at hu
      | cons c r => exact ⟨c, r, rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
    rw [wt_cons, Bw] at hd
    rw [pow_succ] at hd
    have hd2 : 2 ∣ (3 ^ ((if c then 1 else 0) + wt r) * x + ((if c then 3 ^ wt r else 0) + 2 * Bw r)) :=
      (Dvd.intro_left _ rfl).trans hd
    cases c with
    | true =>
      simp only [if_true] at hd hd2
      have hx : x % 2 = 1 := by
        have e : 3 ^ (1 + wt r) * x + (3 ^ wt r + 2 * Bw r) = 3 ^ wt r * (3 * x + 1) + 2 * Bw r := by
          ring
        rw [e] at hd2
        have h3 : 3 ^ wt r % 2 = 1 := by rw [Nat.pow_mod]; simp
        by_contra hne
        have : (3 ^ wt r * (3 * x + 1) + 2 * Bw r) % 2 = 1 := by
          rw [Nat.add_mod, Nat.mul_mod, h3]; omega
        omega
      rw [pw, ih (Tc x) r hu]
      · simp [hx]
      · rw [Tc_odd x hx]
        have e : 3 ^ (1 + wt r) * x + (3 ^ wt r + 2 * Bw r) =
            2 * (3 ^ wt r * ((3 * x + 1) / 2) + Bw r) := by
          have : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
          calc 3 ^ (1 + wt r) * x + (3 ^ wt r + 2 * Bw r) = 3 ^ wt r * (3 * x + 1) + 2 * Bw r := by
                ring
            _ = 3 ^ wt r * (2 * ((3 * x + 1) / 2)) + 2 * Bw r := by rw [← this]
            _ = _ := by ring
        rw [e, mul_comm (2 ^ n) 2] at hd
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
    | false =>
      simp only [if_false, Bool.false_eq_true, zero_add] at hd hd2
      have hx : x % 2 = 0 := by
        have h3 : 3 ^ wt r % 2 = 1 := by rw [Nat.pow_mod]; simp
        by_contra hne
        have : (3 ^ wt r * x + 2 * Bw r) % 2 = 1 := by
          rw [Nat.add_mod, Nat.mul_mod, h3]; omega
        omega
      rw [pw, ih (Tc x) r hu]
      · simp; omega
      · rw [Tc_even x hx]
        have e : 3 ^ wt r * x + 2 * Bw r = 2 * (3 ^ wt r * (x / 2) + Bw r) := by
          have : x = 2 * (x / 2) := by omega
          calc 3 ^ wt r * x + 2 * Bw r = 3 ^ wt r * (2 * (x / 2)) + 2 * Bw r := by rw [← this]
            _ = _ := by ring
        rw [e, mul_comm (2 ^ n) 2] at hd
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd

lemma band_word_inj (L x x' : ℕ) (hx : 2 ^ L ≤ x ∧ x < 2 ^ (L+1)) (hx' : 2 ^ L ≤ x' ∧ x' < 2 ^ (L+1))
    (h : pw L x = pw L x') : x = x' := by
  have h1 := pw_affine L x
  have h2 := pw_affine L x'
  have hk : Kc L x = Kc L x' := by rw [← wt_pw, ← wt_pw, h]
  rw [hk, h] at h1
  have hmod : 3 ^ Kc L x' * x ≡ 3 ^ Kc L x' * x' [MOD 2 ^ L] := by
    have a1 : 3 ^ Kc L x' * x + Bw (pw L x') ≡ 0 [MOD 2 ^ L] := by
      rw [← h1]; exact (Nat.modEq_zero_iff_dvd).2 (Dvd.intro _ rfl)
    have a2 : 3 ^ Kc L x' * x' + Bw (pw L x') ≡ 0 [MOD 2 ^ L] := by
      rw [← h2]; exact (Nat.modEq_zero_iff_dvd).2 (Dvd.intro _ rfl)
    exact Nat.ModEq.add_right_cancel' _ (a1.trans a2.symm)
  have hcop : Nat.gcd (2 ^ L) (3 ^ Kc L x') = 1 := by
    apply Nat.Coprime.pow; norm_num
  have := Nat.ModEq.cancel_left_of_coprime hcop hmod
  unfold Nat.ModEq at this
  have e1 : x % 2 ^ L = x - 2 ^ L := by
    rw [Nat.mod_eq_sub_mod hx.1, Nat.mod_eq_of_lt]; rw [pow_succ] at hx; omega
  have e2 : x' % 2 ^ L = x' - 2 ^ L := by
    rw [Nat.mod_eq_sub_mod hx'.1, Nat.mod_eq_of_lt]; rw [pow_succ] at hx'; omega
  omega

/-- replace the whole word of a band element by a congruent word. -/
lemma band_word_replace (L x : ℕ) (hx : 2 ^ L ≤ x ∧ x < 2 ^ (L+1)) (u : List Bool)
    (hlen : u.length = L) (hwt : wt u = Kc L x) (hB : Bw u ≡ Bw (pw L x) [MOD 3 ^ Kc L x]) :
    ∃ x', (2 ^ L ≤ x' ∧ x' < 2 ^ (L+1)) ∧ pw L x' = u ∧ Tc^[L] x' = Tc^[L] x := by
  set k := Kc L x with hk
  obtain ⟨D, hD⟩ : (3 ^ k : ℤ) ∣ (Bw (pw L x) : ℤ) - Bw u := (Nat.modEq_iff_dvd).1 hB
  set s : ℤ := ((x : ℤ) + D) % (2 ^ L : ℤ) with hs
  have hpos : (0 : ℤ) < 2 ^ L := by positivity
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hpos)
  have hs1 : s < 2 ^ L := Int.emod_lt_of_pos _ hpos
  set x' : ℕ := 2 ^ L + s.toNat with hx'
  have hx'Z : (x' : ℤ) = 2 ^ L + s := by
    rw [hx']; push_cast; rw [Int.toNat_of_nonneg hs0]
  have hband : 2 ^ L ≤ x' ∧ x' < 2 ^ (L+1) := by
    constructor
    · omega
    · have : (x' : ℤ) < 2 ^ (L+1) := by rw [hx'Z, pow_succ]; linarith
      exact_mod_cast this
  have hdvd : 2 ^ L ∣ 3 ^ (wt u) * x' + Bw u := by
    have h1 := pw_affine L x
    rw [← hk] at h1
    have hZ : ((3 ^ (wt u) * x' + Bw u : ℕ) : ℤ) =
        (2 ^ L : ℤ) * (Tc^[L] x : ℤ) + 3 ^ k * ((x' : ℤ) - x - D) := by
      have h1Z : ((2 ^ L * Tc^[L] x : ℕ) : ℤ) = ((3 ^ k * x + Bw (pw L x) : ℕ) : ℤ) := by rw [h1]
      push_cast at h1Z ⊢
      rw [hwt]
      linear_combination (-1 : ℤ) * h1Z - hD
    have hdiv : (2 ^ L : ℤ) ∣ (x' : ℤ) - x - D := by
      rw [hx'Z, hs]
      have h3 : (2 ^ L : ℤ) ∣ ((x : ℤ) + D) - ((x : ℤ) + D) % 2 ^ L :=
        (Int.modEq_iff_dvd).1 (Int.mod_modEq ((x : ℤ) + D) (2 ^ L))
      obtain ⟨c, hc⟩ := h3
      exact ⟨1 - c, by linarith⟩
    have : (2 ^ L : ℤ) ∣ ((3 ^ (wt u) * x' + Bw u : ℕ) : ℤ) := by
      rw [hZ]; exact dvd_add (Dvd.intro _ rfl) (dvd_mul_of_dvd_right hdiv _)
    exact_mod_cast this
  have hw : pw L x' = u := pw_of_dvd L x' u hlen hdvd
  refine ⟨x', hband, hw, ?_⟩
  -- endpoints agree mod 3^k and lie in the same band
  have hk' : Kc L x' = k := by rw [← wt_pw, hw, hwt]
  have b1 := band_identity L x hx.1 hx.2
  have b2 := band_identity L x' hband.1 hband.2
  rw [← hk] at b1
  rw [hk'] at b2
  have a1 := pw_affine L x
  have a2 := pw_affine L x'
  rw [← hk] at a1
  rw [hk', hw] at a2
  have hm : 2 ^ L * Tc^[L] x' ≡ 2 ^ L * Tc^[L] x [MOD 3 ^ k] := by
    rw [a1, a2]
    have e1 : 3 ^ k * x' + Bw u ≡ Bw u [MOD 3 ^ k] := by
      unfold Nat.ModEq; simp [Nat.add_mod]
    have e2 : 3 ^ k * x + Bw (pw L x) ≡ Bw (pw L x) [MOD 3 ^ k] := by
      unfold Nat.ModEq; simp [Nat.add_mod]
    exact e1.trans (hB.trans e2.symm)
  have hcop : Nat.gcd (3 ^ k) (2 ^ L) = 1 := by apply Nat.Coprime.pow; norm_num
  have := Nat.ModEq.cancel_left_of_coprime hcop hm
  unfold Nat.ModEq at this
  have q1 : Tc^[L] x % 3 ^ k = Tc^[L] x - 3 ^ k := by
    rw [Nat.mod_eq_sub_mod b1.1, Nat.mod_eq_of_lt]; omega
  have q2 : Tc^[L] x' % 3 ^ k = Tc^[L] x' - 3 ^ k := by
    rw [Nat.mod_eq_sub_mod b2.1, Nat.mod_eq_of_lt]; omega
  omega

/-! ## initial rewrites on parity words -/

open List in
lemma Bw_append (u v : List Bool) : Bw (u ++ v) = 3 ^ (wt v) * Bw u + 2 ^ u.length * Bw v := by
  induction u with
  | nil => simp [Bw]
  | cons c r ih =>
    rw [List.cons_append, Bw, Bw, ih, wt_append, List.length_cons, pow_succ]
    cases c <;> simp <;> ring

lemma Bw_cons_true (r : List Bool) : Bw (true :: r) = 3 ^ wt r + 2 * Bw r := by simp [Bw]

lemma Bw_cons_false (r : List Bool) : Bw (false :: r) = 2 * Bw r := by simp [Bw]

lemma wt_repT (p : ℕ) : wt (List.replicate p true) = p := by
  unfold wt; simp

lemma wt_repF (p : ℕ) : wt (List.replicate p false) = 0 := by
  unfold wt; simp [List.count_replicate]

lemma helperTT (q : ℕ) (X : List Bool) :
    true :: true :: (List.replicate q true ++ X) = List.replicate (q+2) true ++ X := by
  simp [List.replicate_succ]

lemma Bw_repF (p : ℕ) : Bw (List.replicate p false) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [List.replicate_succ, Bw_cons_false, ih]

lemma Bw_repT (p : ℕ) : (Bw (List.replicate p true) : ℤ) = 3 ^ p - 2 ^ p := by
  induction p with
  | zero => simp [Bw]
  | succ p ih =>
    rw [List.replicate_succ, Bw_cons_true, wt_repT]; push_cast; rw [ih]; ring

lemma append_modEq (P P' s : List Bool) (hl : P.length = P'.length) (hw : wt P' = wt P)
    (h : Bw P' ≡ Bw P [MOD 3 ^ wt P]) : Bw (P' ++ s) ≡ Bw (P ++ s) [MOD 3 ^ wt (P ++ s)] := by
  rw [Bw_append, Bw_append, wt_append, hl, pow_add, mul_comm (3 ^ wt P)]
  exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left' _ h)

lemma repF_cons_inj (i j : ℕ) (b : Bool) (X Y : List Bool) (hb : b = true)
    (h : List.replicate i false ++ b :: X = List.replicate j false ++ b :: Y) : i = j ∧ X = Y := by
  subst hb
  induction i generalizing j with
  | zero => cases j <;> simp_all [List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih j h; exact ⟨by omega, this.2⟩

lemma repT_cons_inj (i j : ℕ) (X Y : List Bool)
    (h : List.replicate i true ++ false :: X = List.replicate j true ++ false :: Y) : i = j ∧ X = Y := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih j h; exact ⟨by omega, this.2⟩

lemma first_true (r : List Bool) (h : true ∈ r) : ∃ a s, r = List.replicate a false ++ true :: s := by
  induction r with
  | nil => simp at h
  | cons c r ih =>
    cases c with
    | true => exact ⟨0, r, by simp⟩
    | false =>
      have : true ∈ r := by simpa using h
      obtain ⟨a, s, hs⟩ := ih this
      exact ⟨a+1, s, by simp [hs, List.replicate_succ]⟩

lemma run_decomp (l : List Bool) : ∃ p rest, l = List.replicate p true ++ rest ∧
    (rest = [] ∨ ∃ r', rest = false :: r') := by
  induction l with
  | nil => exact ⟨0, [], by simp⟩
  | cons c r ih =>
    cases c with
    | false => exact ⟨0, false :: r, by simp⟩
    | true =>
      obtain ⟨p, rest, h1, h2⟩ := ih
      exact ⟨p+1, rest, by simp [h1, List.replicate_succ], h2⟩

/-- class one: first two ones separated by a ≠ 2 zeros. -/
def Cls1 (w u : List Bool) : Prop := ∃ (j : ℕ) (s : List Bool),
  (w = false :: true :: (List.replicate (2*j+1) false ++ true :: s) ∧
    u = true :: (List.replicate (2*j) false ++ true :: false :: false :: s)) ∨
  (w = false :: true :: (List.replicate (2*j+4) false ++ true :: s) ∧
    u = true :: (List.replicate (2*j+1) false ++ true :: false :: false :: false :: false :: s))

/-- class two: the run table. -/
def Cls2 (w u : List Bool) : Prop := ∃ (q : ℕ) (s : List Bool),
  (w = false :: (List.replicate (q+2) true ++ false :: true :: s) ∧
    u = List.replicate (q+3) true ++ false :: false :: s) ∨
  (w = false :: (List.replicate (q+2) true ++ false :: false :: s) ∧
    u = true :: false :: false :: (List.replicate q true ++ false :: true :: s)) ∨
  (w = false :: true :: false :: false :: (List.replicate (q+1) true ++ false :: true :: s) ∧
    u = true :: false :: false :: (List.replicate (q+2) true ++ false :: false :: s)) ∨
  (w = false :: true :: false :: false :: (List.replicate (q+1) true ++ false :: false :: s) ∧
    u = true :: false :: false :: false :: false :: (List.replicate q true ++ false :: true :: s))

def Exc (w : List Bool) : Prop := ∃ q : ℕ,
  w = false :: List.replicate (q+2) true ∨
  w = false :: (List.replicate (q+2) true ++ [false]) ∨
  w = false :: true :: false :: false :: List.replicate (q+1) true ∨
  w = false :: true :: false :: false :: (List.replicate (q+1) true ++ [false])

lemma cls1_inj (w w' u : List Bool) (h : Cls1 w u) (h' : Cls1 w' u) : w = w' := by
  obtain ⟨j, s, ⟨hw, hu⟩ | ⟨hw, hu⟩⟩ := h <;> obtain ⟨j', s', ⟨hw', hu'⟩ | ⟨hw', hu'⟩⟩ := h' <;>
    rw [hu] at hu' <;> simp only [List.cons.injEq, true_and] at hu' <;>
    obtain ⟨e1, e2⟩ := repF_cons_inj _ _ true _ _ rfl hu' <;>
    simp only [List.cons.injEq, true_and] at e2 <;> first | omega | (subst hw hw'; rw [e2]; congr 4; omega)

lemma cls2_inj (w w' u : List Bool) (h : Cls2 w u) (h' : Cls2 w' u) : w = w' := by
  obtain ⟨q, s, ⟨hw, hu⟩ | ⟨hw, hu⟩ | ⟨hw, hu⟩ | ⟨hw, hu⟩⟩ := h <;>
  obtain ⟨q', s', ⟨hw', hu'⟩ | ⟨hw', hu'⟩ | ⟨hw', hu'⟩ | ⟨hw', hu'⟩⟩ := h' <;>
  subst hw hw' <;> rw [hu] at hu' <;>
  simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and,
    Bool.true_eq_false, Bool.false_eq_true, false_and, and_false, reduceCtorEq] at hu' <;>
  first
  | (obtain ⟨e1, e2⟩ := repT_cons_inj _ _ _ _ hu'
     simp only [List.cons.injEq, true_and, Bool.true_eq_false, Bool.false_eq_true,
       false_and, and_false, reduceCtorEq] at e2 <;> first | (subst e1; subst e2; rfl) | omega)
  | (obtain ⟨e1, e2⟩ := repT_cons_inj _ _ _ _ (hu'.trans (helperTT _ _)); simp at e2)
  | (obtain ⟨e1, e2⟩ := repT_cons_inj _ _ _ _ ((helperTT _ _).symm.trans hu'); simp at e2)
  | (obtain ⟨e1, e2⟩ := repT_cons_inj _ 0 _ _ hu'; simp at e2)
  | (obtain ⟨e1, e2⟩ := repT_cons_inj 0 _ _ _ hu'; simp at e2)

lemma wt_nil : wt [] = 0 := rfl

lemma fam_props (P P' s : List Bool) (hl : P.length = P'.length) (hw : wt P' = wt P)
    (hd : (3 ^ wt P : ℤ) ∣ (Bw P : ℤ) - Bw P') :
    (P' ++ s).length = (P ++ s).length ∧ wt (P' ++ s) = wt (P ++ s) ∧
      Bw (P' ++ s) ≡ Bw (P ++ s) [MOD 3 ^ wt (P ++ s)] := by
  refine ⟨by simp [hl], by rw [wt_append, wt_append, hw], ?_⟩
  apply append_modEq P P' s hl hw
  rw [Nat.modEq_iff_dvd]; exact_mod_cast hd

lemma pow4_mod3 (j : ℕ) : ∃ m : ℕ, (2 : ℤ) ^ (2 * j) = 3 * m + 1 := by
  have h : 2 ^ (2 * j) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  refine ⟨2 ^ (2 * j) / 3, ?_⟩
  have := Nat.div_add_mod (2 ^ (2 * j)) 3
  rw [h] at this
  exact_mod_cast this.symm

lemma cls_props (w u : List Bool) (h : Cls1 w u ∨ Cls2 w u) :
    u.length = w.length ∧ wt u = wt w ∧ Bw u ≡ Bw w [MOD 3 ^ wt w] ∧ ∃ r, u = true :: r := by
  rcases h with ⟨j, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨q, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨m, hm⟩ := pow4_mod3 j
    have := fam_props (false :: true :: (List.replicate (2*j+1) false ++ [true]))
      (true :: (List.replicate (2*j) false ++ [true, false, false])) s
      (by simp <;> omega) (by simp [wt_cons, wt_append, wt_repF])
      (by
        simp only [wt_cons, wt_append, wt_repF, Bw_cons_false, Bw_cons_true, Bw_append,
          Bw_repF, List.length_replicate, Bw, wt_nil]
        refine ⟨1 + 2 * m, ?_⟩
        push_cast; simp
        linear_combination (6 : ℤ) * hm)
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] at this
    exact ⟨this.1, this.2.1, this.2.2, _, rfl⟩
  · obtain ⟨m, hm⟩ := pow4_mod3 j
    have := fam_props (false :: true :: (List.replicate (2*j+4) false ++ [true]))
      (true :: (List.replicate (2*j+1) false ++ [true, false, false, false, false])) s
      (by simp <;> omega) (by simp [wt_cons, wt_append, wt_repF])
      (by
        simp only [wt_cons, wt_append, wt_repF, Bw_cons_false, Bw_cons_true, Bw_append,
          Bw_repF, List.length_replicate, Bw, wt_nil]
        refine ⟨7 + 20 * m, ?_⟩
        push_cast; simp
        linear_combination (60 : ℤ) * hm)
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] at this
    exact ⟨this.1, this.2.1, this.2.2, _, rfl⟩
  · have := fam_props (false :: (List.replicate (q+2) true ++ [false, true]))
      (List.replicate (q+3) true ++ [false, false]) s
      (by simp) (by simp [wt_cons, wt_append, wt_repT, wt_repF]; omega)
      (by
        simp only [wt_cons, wt_append, wt_repT, Bw_cons_false, Bw_cons_true, Bw_append,
          List.length_replicate, Bw]
        refine ⟨1, ?_⟩
        push_cast; rw [Bw_repT, Bw_repT]; simp [wt]; ring)
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] at this
    exact ⟨this.1, this.2.1, this.2.2, List.replicate (q+2) true ++ false :: false :: s,
      by simp [List.replicate_succ]⟩
  · have := fam_props (false :: (List.replicate (q+2) true ++ [false, false]))
      (true :: false :: false :: (List.replicate q true ++ [false, true])) s
      (by simp) (by simp [wt_cons, wt_append, wt_repT, wt_repF]; omega)
      (by
        simp only [wt_cons, wt_append, wt_repT, Bw_cons_false, Bw_cons_true, Bw_append,
          List.length_replicate, Bw]
        refine ⟨-1, ?_⟩
        push_cast; rw [Bw_repT, Bw_repT]; simp [wt]; ring)
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] at this
    exact ⟨this.1, this.2.1, this.2.2, _, rfl⟩
  · have := fam_props (false :: true :: false :: false :: (List.replicate (q+1) true ++ [false, true]))
      (true :: false :: false :: (List.replicate (q+2) true ++ [false, false])) s
      (by simp) (by simp [wt_cons, wt_append, wt_repT, wt_repF]; omega)
      (by
        simp only [wt_cons, wt_append, wt_repT, Bw_cons_false, Bw_cons_true, Bw_append,
          List.length_replicate, Bw]
        refine ⟨3, ?_⟩
        push_cast; rw [Bw_repT, Bw_repT]; simp [wt]; ring)
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] at this
    exact ⟨this.1, this.2.1, this.2.2, _, rfl⟩
  · have := fam_props (false :: true :: false :: false :: (List.replicate (q+1) true ++ [false, false]))
      (true :: false :: false :: false :: false :: (List.replicate q true ++ [false, true])) s
      (by simp) (by simp [wt_cons, wt_append, wt_repT, wt_repF]; omega)
      (by
        simp only [wt_cons, wt_append, wt_repT, Bw_cons_false, Bw_cons_true, Bw_append,
          List.length_replicate, Bw]
        refine ⟨-5, ?_⟩
        push_cast; rw [Bw_repT, Bw_repT]; simp [wt]; ring)
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] at this
    exact ⟨this.1, this.2.1, this.2.2, _, rfl⟩

lemma cover (r : List Bool) (h : true ∈ r) :
    (∃ u, Cls1 (false :: true :: r) u) ∨ (∃ u, Cls2 (false :: true :: r) u) ∨
      Exc (false :: true :: r) := by
  obtain ⟨a, s, rfl⟩ := first_true r h
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' a
  · rcases j with _ | _ | j
    · -- adjacent ones: a run of length p+2
      obtain ⟨p, rest, rfl, hrest⟩ := run_decomp s
      rcases hrest with rfl | ⟨r', rfl⟩
      · right; right; exact ⟨p, Or.inl (by simp [List.replicate_succ])⟩
      · rcases r' with _ | ⟨c, s''⟩
        · right; right; exact ⟨p, Or.inr (Or.inl (by simp [List.replicate_succ]))⟩
        · right; left
          cases c
          · exact ⟨_, p, s'', Or.inr (Or.inl ⟨by simp [List.replicate_succ], rfl⟩)⟩
          · exact ⟨_, p, s'', Or.inl ⟨by simp [List.replicate_succ], rfl⟩⟩
    · -- a = 2
      obtain ⟨p, rest, rfl, hrest⟩ := run_decomp s
      rcases hrest with rfl | ⟨r', rfl⟩
      · right; right; exact ⟨p, Or.inr (Or.inr (Or.inl (by simp [List.replicate_succ])))⟩
      · rcases r' with _ | ⟨c, s''⟩
        · right; right; exact ⟨p, Or.inr (Or.inr (Or.inr (by simp [List.replicate_succ])))⟩
        · right; left
          cases c
          · exact ⟨_, p, s'', Or.inr (Or.inr (Or.inr ⟨by simp [List.replicate_succ], rfl⟩))⟩
          · exact ⟨_, p, s'', Or.inr (Or.inr (Or.inl ⟨by simp [List.replicate_succ], rfl⟩))⟩
    · left
      exact ⟨_, j, s, Or.inr ⟨by congr 2, rfl⟩⟩
  · left
    exact ⟨_, j, s, Or.inl ⟨rfl, rfl⟩⟩

def excSet (L : ℕ) : Finset (List Bool) :=
  {false :: List.replicate (L-1) true, false :: (List.replicate (L-2) true ++ [false]),
   false :: true :: false :: false :: List.replicate (L-4) true,
   false :: true :: false :: false :: (List.replicate (L-5) true ++ [false])}

lemma exc_props (w : List Bool) (h : Exc w) : w.length < wt w + 5 ∧ w ∈ excSet w.length := by
  obtain ⟨q, rfl | rfl | rfl | rfl⟩ := h <;>
    refine ⟨by simp [wt_cons, wt_append, wt_repT, wt_nil], ?_⟩ <;>
    simp [excSet]

/-! ## the initial comparison (guide eq. 4) on a selection closed under (k, T^L x) -/

lemma pw_head (n x : ℕ) (r : List Bool) (h : pw n x = true :: r) : x % 2 = 1 := by
  cases n with
  | zero => simp [pw] at h
  | succ n =>
    simp only [pw, List.cons.injEq] at h
    simpa using h.1

open Classical in
lemma class_card (L : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 2 ^ L ≤ x ∧ x < 2 ^ (L+1))
    (hclosed : ∀ x ∈ S, ∀ x', (2 ^ L ≤ x' ∧ x' < 2 ^ (L+1)) → Kc L x' = Kc L x →
      Tc^[L] x' = Tc^[L] x → x' ∈ S)
    (C : List Bool → List Bool → Prop)
    (hinj : ∀ w w' u, C w u → C w' u → w = w')
    (hprops : ∀ w u, C w u → u.length = w.length ∧ wt u = wt w ∧
      Bw u ≡ Bw w [MOD 3 ^ wt w] ∧ ∃ r, u = true :: r) :
    (S.filter (fun x => ∃ u, C (pw L x) u)).card ≤ (S.filter (fun x => x % 2 = 1)).card := by
  classical
  let Q : ℕ → ℕ → Prop := fun x x' =>
    (2 ^ L ≤ x' ∧ x' < 2 ^ (L+1)) ∧ C (pw L x) (pw L x') ∧ Tc^[L] x' = Tc^[L] x
  have hex : ∀ x ∈ S.filter (fun x => ∃ u, C (pw L x) u), ∃ x', Q x x' := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, u, hu⟩ := hx
    obtain ⟨hl, hw, hB, _⟩ := hprops _ _ hu
    rw [pw_length] at hl
    rw [wt_pw] at hw hB
    obtain ⟨x', hb, hpw, hT⟩ := band_word_replace L x (hS x hxS) u hl hw hB
    exact ⟨x', hb, by rw [hpw]; exact hu, hT⟩
  let f : ℕ → ℕ := fun x => if h : ∃ x', Q x x' then h.choose else 0
  have hfQ : ∀ x ∈ S.filter (fun x => ∃ u, C (pw L x) u), Q x (f x) := by
    intro x hx
    have h := hex x hx
    simp only [f, dif_pos h]
    exact h.choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    have hq := hfQ x hx
    have hxS := (Finset.mem_filter.1 hx).1
    obtain ⟨hb, hc, hT⟩ := hq
    obtain ⟨_, hw, _, r, hr⟩ := hprops _ _ hc
    rw [Finset.mem_filter]
    refine ⟨hclosed x hxS (f x) hb ?_ hT, pw_head L (f x) r hr⟩
    rw [← wt_pw, ← wt_pw, hw]
  · intro x1 hx1 x2 hx2 heq
    rw [Finset.mem_coe] at hx1 hx2
    have q1 := hfQ x1 hx1
    have q2 := hfQ x2 hx2
    rw [heq] at q1
    have := hinj _ _ _ q1.2.1 q2.2.1
    exact band_word_inj L x1 x2 (hS x1 (Finset.mem_filter.1 hx1).1)
      (hS x2 (Finset.mem_filter.1 hx2).1) this

lemma pw_V (n x : ℕ) (h0 : x % 2 = 0) (h1 : (x / 2) % 2 = 1) :
    pw (n+2) x = false :: true :: pw n (Tc (Tc x)) := by
  simp only [pw]
  rw [Tc_even x h0]
  simp [h1]; omega

lemma excSet_card (L : ℕ) : (excSet L).card ≤ 4 := by
  unfold excSet
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

open Classical in
theorem word_compare (L : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 2 ^ L ≤ x ∧ x < 2 ^ (L+1))
    (hk : ∀ x ∈ S, 2 ≤ Kc L x)
    (hclosed : ∀ x ∈ S, ∀ x', (2 ^ L ≤ x' ∧ x' < 2 ^ (L+1)) → Kc L x' = Kc L x →
      Tc^[L] x' = Tc^[L] x → x' ∈ S) :
    (S.filter (fun x => x % 2 = 0 ∧ (x / 2) % 2 = 1)).card ≤
      2 * (S.filter (fun x => x % 2 = 1)).card + 4 ∧
    ((∀ x ∈ S, Kc L x + 5 ≤ L) →
      (S.filter (fun x => x % 2 = 0 ∧ (x / 2) % 2 = 1)).card ≤
        2 * (S.filter (fun x => x % 2 = 1)).card) := by
  classical
  have h1 := class_card L S hS hclosed Cls1 cls1_inj (fun w u h => cls_props w u (Or.inl h))
  have h2 := class_card L S hS hclosed Cls2 cls2_inj (fun w u h => cls_props w u (Or.inr h))
  have hsub : S.filter (fun x => x % 2 = 0 ∧ (x / 2) % 2 = 1) ⊆
      (S.filter (fun x => ∃ u, Cls1 (pw L x) u) ∪ S.filter (fun x => ∃ u, Cls2 (pw L x) u)) ∪
        S.filter (fun x => Exc (pw L x)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, h0, h1'⟩ := hx
    have hkx := hk x hxS
    have hL : 2 ≤ L := by
      have : Kc L x ≤ L := by
        unfold Kc; exact (Finset.card_filter_le _ _).trans (by simp)
      omega
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
    have hw := pw_V n x h0 h1'
    have htrue : true ∈ pw n (Tc (Tc x)) := by
      have := wt_pw (n+2) x
      rw [hw, wt_cons, wt_cons] at this
      simp at this
      have hpos : 0 < wt (pw n (Tc (Tc x))) := by omega
      unfold wt at hpos
      exact List.count_pos_iff.1 hpos
    rcases cover _ htrue with hc | hc | hc
    · simp only [Finset.mem_union, Finset.mem_filter]; left; left; exact ⟨hxS, by rw [hw]; exact hc⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; right; exact ⟨hxS, by rw [hw]; exact hc⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; right; exact ⟨hxS, by rw [hw]; exact hc⟩
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hexc : (S.filter (fun x => Exc (pw L x))).card ≤ 4 := by
    refine le_trans ?_ (excSet_card L)
    apply Finset.card_le_card_of_injOn (pw L)
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      have := (exc_props _ (Finset.mem_filter.1 hx).2).2
      rwa [pw_length] at this
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe] at hx1 hx2
      exact band_word_inj L x1 x2 (hS x1 (Finset.mem_filter.1 hx1).1)
        (hS x2 (Finset.mem_filter.1 hx2).1) heq
  refine ⟨by omega, ?_⟩
  intro hsmall
  have hempty : S.filter (fun x => Exc (pw L x)) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx hE
    have := (exc_props _ hE).1
    rw [pw_length, wt_pw] at this
    have := hsmall x hx
    omega
  rw [hempty] at hcard
  simp at hcard
  omega

/-! ## RB6: fibre counts in the band equal the inverse-gap recursion -/

def Gn (k n z : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
  (fun h g m w => (Finset.Icc 1 m).sum (fun b =>
    if (0 < b ∧ 2 ^ b * w % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * w % 9 ≠ 1)) then
      g (m - b) ((2 ^ b * w - 1) / 3) else 0)) k n z

lemma Gn_eq_Gr (k : ℕ) : ∀ n z, Gn k n z = Gr k n z := by
  induction k with
  | zero => intro n z; rfl
  | succ h ih =>
    intro n z
    show (Finset.Icc 1 n).sum (fun b =>
      if (0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) then
        Gn h (n - b) ((2 ^ b * z - 1) / 3) else 0) = Gr (h+1) n z
    simp only [Gr, ih]

def Vn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => Tc y) k

lemma Vn_eq (i x : ℕ) : Vn i x = Tc^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show Tc (Vn i x) = _
    rw [ih, Function.iterate_succ_apply']

def Src (k n z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ n * z)).filter (fun x => Kc n x = k ∧ Tc^[n] x = z)

lemma Src_card (k n z : ℕ) (hz : 0 < z) : (Src k n z).card = Gr k n z := by
  have h := Conjectures.Collatz.GapFibre
  have h1 : ((Finset.Icc 1 (2 ^ n * z)).filter (fun x =>
      ((Finset.range n).filter (fun j => Vn j x % 2 = 1)).card = k ∧ Vn n x = z)).card
      = Gn k n z := h.1 k n z hz
  rw [← Gn_eq_Gr, ← h1]
  unfold Src Kc
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [Vn_eq]

lemma Kc_add (j : ℕ) : ∀ n x, Kc (j + n) x = Kc j x + Kc n (Tc^[j] x) := by
  induction j with
  | zero => intro n x; simp only [Nat.zero_add, Function.iterate_zero, id]; simp [Kc]
  | succ j ih =>
    intro n x
    rw [show j + 1 + n = (j + n) + 1 by ring, Kc_succ, ih, Kc_succ,
      Function.iterate_succ_apply]
    ring

lemma halve_iter (j : ℕ) : ∀ m, Tc^[j] (2 ^ j * m) = m ∧ Kc j (2 ^ j * m) = 0 := by
  induction j with
  | zero => intro m; simp [Kc]
  | succ j ih =>
    intro m
    have e : Tc (2 ^ (j+1) * m) = 2 ^ j * m := by
      rw [show 2 ^ (j+1) * m = 2 * (2 ^ j * m) by ring]
      unfold Tc
      rw [if_pos (by omega)]; omega
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, e, (ih m).1]
    · rw [Kc_succ, e, (ih m).2,
        if_neg (by rw [show 2 ^ (j+1) * m = 2 * (2 ^ j * m) by ring]; omega)]

lemma Src_dvd (k n j z : ℕ) :
    (Src k (j + n) z).filter (fun x => 2 ^ j ∣ x) = (Src k n z).image (fun m => 2 ^ j * m) := by
  have hit : ∀ m, Tc^[j + n] (2 ^ j * m) = Tc^[n] m := by
    intro m; rw [add_comm, Function.iterate_add_apply, (halve_iter j m).1]
  have hkc : ∀ m, Kc (j + n) (2 ^ j * m) = Kc n m := by
    intro m; rw [Kc_add, (halve_iter j m).1, (halve_iter j m).2, zero_add]
  have hpos : (0:ℕ) < 2 ^ j := by positivity
  ext x
  simp only [Src, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hk, hy⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    · rw [pow_add, mul_assoc] at h2
      exact Nat.le_of_mul_le_mul_left h2 hpos
    · rw [hkc] at hk; exact hk
    · rw [hit] at hy; exact hy
  · rintro ⟨m, ⟨⟨h1, h2⟩, hk, hy⟩, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨m, rfl⟩⟩
    · exact Nat.mul_pos hpos h1
    · rw [pow_add, mul_assoc]; exact Nat.mul_le_mul_left _ h2
    · rw [hkc]; exact hk
    · rw [hit]; exact hy

lemma Src_dvd_card (k n j z : ℕ) :
    ((Src k (j + n) z).filter (fun x => 2 ^ j ∣ x)).card = (Src k n z).card := by
  rw [Src_dvd, Finset.card_image_of_injective]
  intro a b h
  simp only at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

lemma Src_odd_card (k n z : ℕ) (hz : 0 < z) :
    ((Src k (n+1) z).filter (fun x => x % 2 = 1)).card = Gr k (n+1) z - Gr k n z := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Src k (n+1) z)
    (fun x => 2 ^ 1 ∣ x)
  have h2 := Src_dvd_card k n 1 z
  rw [add_comm 1 n] at h2
  have e : (Src k (n+1) z).filter (fun x => ¬ 2 ^ 1 ∣ x)
      = (Src k (n+1) z).filter (fun x => x % 2 = 1) := by
    apply Finset.filter_congr; intro x _; simp only [pow_one]; omega
  rw [e, h2, Src_card k n z hz, Src_card k (n+1) z hz] at h1
  omega

lemma Src_v2_card (k n z : ℕ) (hz : 0 < z) :
    ((Src k (n+2) z).filter (fun x => x % 4 ≠ 0)).card = Gr k (n+2) z - Gr k n z := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Src k (n+2) z)
    (fun x => 2 ^ 2 ∣ x)
  have h2 := Src_dvd_card k n 2 z
  rw [add_comm 2 n] at h2
  have e : (Src k (n+2) z).filter (fun x => ¬ 2 ^ 2 ∣ x)
      = (Src k (n+2) z).filter (fun x => x % 4 ≠ 0) := by
    apply Finset.filter_congr; intro x _; norm_num; omega
  rw [e, h2, Src_card k n z hz, Src_card k (n+2) z hz] at h1
  omega

lemma band_eq_Src (L k y : ℕ) (hk : 1 ≤ k) (hy1 : 3 ^ k ≤ y) (hy2 : y < 2 * 3 ^ k) :
    (Finset.Ico (2 ^ L) (2 ^ (L+1))).filter (fun x => Kc L x = k ∧ Tc^[L] x = y)
      = Src k L y := by
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  ext x
  simp only [Src, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hk', hy⟩
    refine ⟨⟨?_, ?_⟩, hk', hy⟩
    · have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      omega
    · have : 2 ^ (L+1) = 2 ^ L * 2 := pow_succ 2 L
      have : 2 ^ L * 2 ≤ 2 ^ L * y := Nat.mul_le_mul_left _ (by omega)
      omega
  · rintro ⟨⟨h1, _⟩, hk', hy⟩
    refine ⟨?_, hk', hy⟩
    have hpos : 0 < 2 ^ L := by positivity
    have hdec : x = 2 ^ L * (x / 2 ^ L) + x % 2 ^ L := (Nat.div_add_mod x (2 ^ L)).symm
    obtain ⟨e1, e2⟩ := band_shift L (x / 2 ^ L) (x % 2 ^ L)
    have hl := low_bound L (x % 2 ^ L) 1 (by rw [mul_one]; exact Nat.mod_lt _ hpos)
    rw [← hdec] at e1 e2
    rw [← e2, hk'] at e1
    rw [← e2, hk'] at hl
    rw [hy] at e1
    generalize x / 2 ^ L = b at e1 hdec
    have hb1 : b ≤ 1 := by
      by_contra hb
      have : 3 ^ k * 2 ≤ 3 ^ k * b := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, mul_zero, zero_add] at e1
      omega
    have hb : b = 1 := by omega
    have hm : x % 2 ^ L < 2 ^ L := Nat.mod_lt _ hpos
    rw [hb, mul_one] at hdec
    rw [pow_succ]
    omega

/-! ## RB6: assembly -/

lemma Kc_le (n x : ℕ) : Kc n x ≤ n := by
  unfold Kc
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma Tc_unit_stays (n : ℕ) : ∀ v, v % 3 ≠ 0 → Tc^[n] v % 3 ≠ 0 := by
  induction n with
  | zero => intro v h; simpa using h
  | succ n ih =>
    intro v h
    rw [Function.iterate_succ_apply]
    apply ih
    unfold Tc
    split_ifs with hv
    · omega
    · omega

lemma Tc_unit (n : ℕ) : ∀ x, 1 ≤ Kc n x → Tc^[n] x % 3 ≠ 0 := by
  induction n with
  | zero => intro x h; simp [Kc] at h
  | succ n ih =>
    intro x h
    rw [Function.iterate_succ_apply]
    rw [Kc_succ] at h
    by_cases hx : x % 2 = 1
    · apply Tc_unit_stays
      unfold Tc; rw [if_neg (by omega)]; omega
    · rw [if_neg hx, zero_add] at h
      exact ih _ h

def fk (L x : ℕ) : ℕ × ℕ := (Kc L x, Tc^[L] x)

def band (L : ℕ) : Finset ℕ := Finset.Ico (2 ^ L) (2 ^ (L+1))

lemma fib_of_image (L : ℕ) (Φ : ℕ × ℕ → Prop) [DecidablePred Φ] (p : ℕ × ℕ)
    (hp : p ∈ ((band L).filter (fun x => Φ (fk L x))).image (fk L)) :
    ((band L).filter (fun x => Φ (fk L x))).filter (fun x => fk L x = p)
      = (band L).filter (fun x => Kc L x = p.1 ∧ Tc^[L] x = p.2) := by
  obtain ⟨x0, hx0, e0⟩ := Finset.mem_image.mp hp
  have hΦ : Φ p := by
    rw [Finset.mem_filter] at hx0; rw [← e0]; exact hx0.2
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hb, _⟩, he⟩
    rw [← he]; exact ⟨hb, rfl, rfl⟩
  · rintro ⟨hb, h1, h2⟩
    have he : fk L x = p := by
      unfold fk; rw [h1, h2]
    exact ⟨⟨hb, by rw [he]; exact hΦ⟩, he⟩

lemma fib_facts (L : ℕ) (Φ : ℕ × ℕ → Prop) [DecidablePred Φ] (p : ℕ × ℕ)
    (hp : p ∈ ((band L).filter (fun x => Φ (fk L x))).image (fk L)) :
    Φ p ∧ p.1 ≤ L ∧ 3 ^ p.1 ≤ p.2 ∧ p.2 < 2 * 3 ^ p.1 ∧ (1 ≤ p.1 → p.2 % 3 ≠ 0) := by
  obtain ⟨x0, hx0, e0⟩ := Finset.mem_image.mp hp
  rw [Finset.mem_filter] at hx0
  obtain ⟨hb, hΦ⟩ := hx0
  unfold band at hb
  rw [Finset.mem_Ico] at hb
  have hbi := band_identity L x0 hb.1 hb.2
  rw [← e0]
  unfold fk at hΦ ⊢
  exact ⟨hΦ, Kc_le L x0, hbi.1, hbi.2, fun h => Tc_unit L x0 h⟩

lemma fiber_sum (s : Finset ℕ) (f : ℕ → ℕ × ℕ) (Q : ℕ → Prop) [DecidablePred Q] (a b : ℕ)
    (h : ∀ p ∈ s.image f, a * (s.filter (fun x => f x = p)).card
      ≤ b * ((s.filter (fun x => f x = p)).filter Q).card) :
    a * s.card ≤ b * (s.filter Q).card := by
  rw [Finset.card_eq_sum_card_image f s, Finset.mul_sum]
  have hQ : (s.filter Q).card = ∑ p ∈ s.image f, ((s.filter Q).filter (fun x => f x = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f
      (Finset.mem_filter.mp hx).1)
  rw [hQ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [Finset.filter_comm]
  exact h p hp

lemma long_fibre_nat (d k L G H C' : ℕ) (hd : d ≤ k) (hk : 1 ≤ k)
    (h : k * G ≤ (L + C' * k) * H) : d * G ≤ (L + C' * d) * H := by
  have h1 : k * (d * G) ≤ k * ((L + C' * d) * H) := by
    calc k * (d * G) = d * (k * G) := by ring
      _ ≤ d * ((L + C' * k) * H) := Nat.mul_le_mul_left _ h
      _ = (d * L + C' * d * k) * H := by ring
      _ ≤ (k * L + C' * d * k) * H := by
          apply Nat.mul_le_mul_right; apply Nat.add_le_add_right
          exact Nat.mul_le_mul_right _ hd
      _ = k * ((L + C' * d) * H) := by ring
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

def Fc (n k z : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => Vn n x = z ∧
    ((Finset.range n).filter (fun j => Vn j x % 2 = 1)).card = k)).card

noncomputable def gz (z : ℕ) : ℝ :=
  (7 - (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
    (fun b => (b : ℝ)))) / 2

lemma bias : ∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 →
    |((2 * 3 ^ (k-1) * Fc n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - gz z * ((k : ℝ) / (n : ℝ))|
      ≤ C * ((k : ℝ) / (n : ℝ)) ^ 2 := by
  have h := Conjectures.Collatz.InverseSublinearBias
  exact h

lemma gz_bound (z : ℕ) : |gz z| ≤ 7 := by
  unfold gz
  set s := (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
    (fun b => (b : ℝ))) with hs
  have h0 : 0 ≤ s := Finset.sum_nonneg (fun b _ => by positivity)
  have h21 : s ≤ 21 := by
    have : s ≤ ∑ b ∈ Finset.Icc (1:ℕ) 6, ((b:ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun b _ _ => by positivity)
    have e : ∑ b ∈ Finset.Icc (1:ℕ) 6, ((b:ℕ) : ℝ) = 21 := by
      simp [Finset.sum_Icc_succ_top]
      norm_num
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma ratio_algebra (x x' g P Q C0 Cr : ℝ) (hx : 0 < x) (hx1 : x ≤ 1/2) (hxx' : x ≤ x')
    (hx'2 : x' ≤ 2*x) (hdiff : x' - x ≤ 2*x^2) (hg : |g| ≤ 7) (hC0 : 0 ≤ C0)
    (h1 : |P - 1 - g*x| ≤ C0*x^2) (h2 : |Q - 1 - g*x'| ≤ C0*x'^2)
    (hD : (28+5*C0)*x ≤ 1/2) (hC : 2*((28+5*C0) + (7+C0)) ≤ Cr) :
    x * P ≤ (1 + Cr*x)*(P - (1-x)*Q) := by
  obtain ⟨hg1, hg2⟩ := abs_le.mp hg
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have hx0 : 0 ≤ x := hx.le
  have hP1 : P ≤ 1 + (7+C0)*x := by
    have e1 : g * x ≤ 7 * x := by nlinarith
    have e2 : C0 * x^2 ≤ C0 * x := by
      have : x^2 ≤ x := by nlinarith
      exact mul_le_mul_of_nonneg_left this hC0
    nlinarith
  have hQ : (1-x)*Q ≤ (1-x)*(1 + g*x' + C0*x'^2) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have t1 : g*(x - x') ≥ -14*x^2 := by
    have : 0 ≤ x' - x := by linarith
    nlinarith
  have t2 : g*x*x' ≥ -14*x^2 := by
    have hx'0 : 0 ≤ x' := by linarith
    have : x*x' ≤ 2*x^2 := by nlinarith
    have : -(7 * (x*x')) ≤ g*(x*x') := by
      have := mul_le_mul_of_nonneg_right hg1 (mul_nonneg hx0 hx'0)
      linarith
    nlinarith
  have t3 : (1-x)*(C0*x'^2) ≤ 4*C0*x^2 := by
    have hx'0 : 0 ≤ x' := by linarith
    have : x'^2 ≤ 4*x^2 := by nlinarith
    have : C0*x'^2 ≤ C0*(4*x^2) := mul_le_mul_of_nonneg_left this hC0
    have : (1-x)*(C0*x'^2) ≤ C0*x'^2 := by
      have : 0 ≤ C0*x'^2 := by positivity
      nlinarith
    linarith
  have hlow : x - (28+5*C0)*x^2 ≤ P - (1-x)*Q := by
    have : P - (1-x)*Q ≥ 1 + g*x - C0*x^2 - (1-x)*(1 + g*x' + C0*x'^2) := by linarith
    have e : 1 + g*x - C0*x^2 - (1-x)*(1 + g*x' + C0*x'^2)
        = x + g*(x - x') + g*x*x' - C0*x^2 - (1-x)*(C0*x'^2) := by ring
    linarith
  have hCr0 : 0 ≤ Cr := by linarith
  have hfac : 0 ≤ 1 + Cr*x := by positivity
  have step1 : (1 + Cr*x)*(x - (28+5*C0)*x^2) ≤ (1 + Cr*x)*(P - (1-x)*Q) :=
    mul_le_mul_of_nonneg_left hlow hfac
  have step2 : x * P ≤ x * (1 + (7+C0)*x) := mul_le_mul_of_nonneg_left hP1 hx0
  have step3 : x * (1 + (7+C0)*x) ≤ (1 + Cr*x)*(x - (28+5*C0)*x^2) := by
    have key : (1 + Cr*x)*(x - (28+5*C0)*x^2) - x * (1 + (7+C0)*x)
        = x^2 * (Cr - (28+5*C0) - (7+C0) - Cr*((28+5*C0)*x)) := by ring
    have : Cr*((28+5*C0)*x) ≤ Cr*(1/2) := mul_le_mul_of_nonneg_left hD hCr0
    have : 0 ≤ Cr - (28+5*C0) - (7+C0) - Cr*((28+5*C0)*x) := by linarith
    have : 0 ≤ x^2 * (Cr - (28+5*C0) - (7+C0) - Cr*((28+5*C0)*x)) := by positivity
    linarith
  linarith

lemma long_x_facts (n k N1 : ℕ) (D : ℝ) (hD0 : 0 ≤ D) (hk : 2 ≤ k) (hn2 : 2 * k ≤ n)
    (hceil : 2 * D ≤ (N1 : ℝ)) (hN1k : N1 * k ≤ n) :
    0 < (k:ℝ) / n ∧ (k:ℝ) / n ≤ 1/2 ∧ (k:ℝ) / n ≤ (k:ℝ) / ((n:ℝ) - 1) ∧
    (k:ℝ) / ((n:ℝ) - 1) ≤ 2 * ((k:ℝ) / n) ∧
    (k:ℝ) / ((n:ℝ) - 1) - (k:ℝ) / n ≤ 2 * ((k:ℝ) / n)^2 ∧ D * ((k:ℝ) / n) ≤ 1/2 := by
  have hnr : (2:ℝ) * k ≤ n := by exact_mod_cast hn2
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hnpos : (0:ℝ) < n := by linarith
  have hn1pos : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hk0 : (0:ℝ) ≤ k := by linarith
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hnpos]; linarith
  · apply div_le_div_of_nonneg_left (by positivity) hn1pos (by linarith)
  · rw [div_le_iff₀ hn1pos]
    have : 2 * ((k:ℝ) / n) * ((n:ℝ) - 1) = k * (2 * ((n:ℝ) - 1) / n) := by ring
    rw [this]
    have : 1 ≤ 2 * ((n:ℝ) - 1) / n := by
      rw [le_div_iff₀ hnpos]; linarith
    nlinarith
  · have e : (k:ℝ) / ((n:ℝ) - 1) - (k:ℝ) / n = (k:ℝ) / (n * ((n:ℝ) - 1)) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : 2 * ((k:ℝ) / n) ^ 2 * (n * ((n:ℝ) - 1)) = k * (2 * k * ((n:ℝ) - 1) / n) := by
      field_simp
    rw [e2]
    have : 1 ≤ 2 * k * ((n:ℝ) - 1) / n := by
      rw [le_div_iff₀ hnpos]; nlinarith
    nlinarith
  · have hN1kr : (N1:ℝ) * k ≤ n := by exact_mod_cast hN1k
    rw [mul_div_assoc', div_le_iff₀ hnpos]
    nlinarith

lemma long_finish (n k Fn Fm Cn : ℕ) (a c c' : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hk : 2 ≤ k) (hn2 : 2 * k ≤ n) (hchr : c' * n = c * ((n:ℝ) - k))
    (halg : ((k:ℝ) / n) * (a * Fn / c)
      ≤ (1 + Cn * ((k:ℝ) / n)) * (a * Fn / c - (1 - (k:ℝ) / n) * (a * Fm / c'))) :
    Fm ≤ Fn ∧ k * Fn ≤ (n + Cn * k) * (Fn - Fm) := by
  have hnr : (2:ℝ) * k ≤ n := by exact_mod_cast hn2
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hnpos : (0:ℝ) < n := by linarith
  have hnk : (0:ℝ) < (n:ℝ) - k := by linarith
  have hQ : (1 - (k:ℝ) / n) * (a * Fm / c') = a * Fm / c := by
    have e : c' = c * ((n:ℝ) - k) / n := by
      field_simp; linarith [hchr]
    rw [e]
    field_simp
  rw [hQ] at halg
  have hreal : (k:ℝ) * Fn ≤ ((n:ℝ) + Cn * k) * ((Fn:ℝ) - Fm) := by
    have l : ((k:ℝ) / n) * (a * Fn / c) = (a / (n * c)) * ((k:ℝ) * Fn) := by
      field_simp
    have r : (1 + Cn * ((k:ℝ) / n)) * (a * Fn / c - a * Fm / c)
        = (a / (n * c)) * (((n:ℝ) + Cn * k) * ((Fn:ℝ) - Fm)) := by
      field_simp
    rw [l, r] at halg
    exact le_of_mul_le_mul_left halg (by positivity)
  have hle : Fm ≤ Fn := by
    refine le_of_not_gt (fun hlt => ?_)
    have : (Fn:ℝ) < Fm := by exact_mod_cast hlt
    have h1 : ((n:ℝ) + Cn * k) * ((Fn:ℝ) - Fm) < 0 := by
      apply mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have h2 : (0:ℝ) ≤ (k:ℝ) * Fn := by positivity
    exact absurd (lt_of_le_of_lt hreal h1) (not_lt.mpr h2)
  refine ⟨hle, ?_⟩
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hle]
  exact hreal

/-- Long budgets: the odd share of a fibre is at least about k/n. -/
lemma long_ratio : ∃ M Cn : ℕ, 1 ≤ M ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 →
    Fc (n-1) k z ≤ Fc n k z ∧ k * Fc n k z ≤ (n + Cn * k) * (Fc n k z - Fc (n-1) k z) := by
  obtain ⟨M0, C0, hM0, hC0, hb⟩ := bias
  refine ⟨M0 + 1 + ⌈2*(28+5*C0)⌉₊, ⌈2*((28+5*C0) + (7+C0))⌉₊, by omega, ?_⟩
  intro n k z hk hn hz
  have hceil : 2 * (28 + 5*C0) ≤ ((⌈2*(28+5*C0)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hCr : 2*((28+5*C0) + (7+C0)) ≤ ((⌈2*((28+5*C0) + (7+C0))⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  generalize ⌈2*((28+5*C0) + (7+C0))⌉₊ = Cn at hCr ⊢
  generalize ⌈2*(28+5*C0)⌉₊ = N1 at hceil hn
  have hexp : (M0 + 1 + N1) * k = M0 * k + k + N1 * k := by ring
  have hkn1 : M0 * k ≤ n - 1 := by omega
  have hkn : M0 * k ≤ n := by omega
  have hk1 : k ≤ n - 1 := by nlinarith
  have hn2 : 2 * k ≤ n := by
    have : 1 * k ≤ M0 * k := Nat.mul_le_mul_right k hM0
    omega
  have hN1k : N1 * k ≤ n := by omega
  have hbn := hb n k z hk hkn hz
  have hbm := hb (n-1) k z hk hkn1 hz
  generalize Fc n k z = Fn at hbn ⊢
  generalize Fc (n-1) k z = Fm at hbm ⊢
  have hn1r : ((n-1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hch : (Nat.choose (n-1) k) * n = Nat.choose n k * (n - k) := by
    have := Nat.choose_mul_succ_eq (n-1) k
    have e : n - 1 + 1 = n := by omega
    rw [e] at this
    exact this
  have hchr : ((Nat.choose (n-1) k : ℕ) : ℝ) * n = (Nat.choose n k : ℝ) * ((n:ℝ) - k) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hch
    simp only [Nat.cast_mul] at this
    rw [this, Nat.cast_sub (by omega)]
  have hc : (0:ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos (by omega)
  have hcastn : ((2 * 3 ^ (k-1) * Fn : ℕ) : ℝ) = (2 * 3 ^ (k-1) : ℝ) * Fn := by simp
  have hcastm : ((2 * 3 ^ (k-1) * Fm : ℕ) : ℝ) = (2 * 3 ^ (k-1) : ℝ) * Fm := by simp
  rw [hcastn] at hbn
  rw [hcastm, hn1r] at hbm
  obtain ⟨hx, hx1, hxx', hx'2, hdiff, hD⟩ :=
    long_x_facts n k N1 (28 + 5*C0) (by linarith) hk hn2 hceil hN1k
  have halg := ratio_algebra _ _ (gz z) _ _ C0 Cn hx hx1 hxx' hx'2
    hdiff (gz_bound z) hC0.le hbn hbm hD hCr
  exact long_finish n k Fn Fm Cn _ _ _ (by positivity) hc hk hn2 hchr halg


lemma gap_fibre : ∀ k n z : ℕ, 0 < z → Fc n k z = Gn k n z := by
  have h := Conjectures.Collatz.GapFibre
  intro k n z hz
  have h1 : ((Finset.Icc 1 (2 ^ n * z)).filter (fun x =>
      ((Finset.range n).filter (fun j => Vn j x % 2 = 1)).card = k ∧ Vn n x = z)).card
      = Gn k n z := h.1 k n z hz
  rw [← h1]
  unfold Fc
  congr 1
  apply Finset.filter_congr
  intro x _
  exact and_comm

lemma Fc_eq_Gr (k n z : ℕ) (hz : 0 < z) : Fc n k z = Gr k n z := by
  rw [gap_fibre k n z hz, Gn_eq_Gr]

/-- RA2's interface for short_share: the long-regime bound on the inverse-gap recursion. -/
theorem long_regime_Gr : ∃ B C' : ℕ, 1 ≤ B ∧ ∀ d n w : ℕ, 2 ≤ d → B * d ≤ n → w % 3 ≠ 0 →
    d * Gr d n w ≤ (n + C' * d) * (Gr d n w - Gr d (n-1) w) := by
  obtain ⟨M, Cn, hM, h⟩ := long_ratio
  refine ⟨M, Cn, hM, ?_⟩
  intro d n w hd hn hw
  have hw0 : 0 < w := by omega
  have := (h n d w hd hn hw).2
  rwa [Fc_eq_Gr d n w hw0, Fc_eq_Gr d (n-1) w hw0] at this


open Classical in
/-- assembly, given the long regime, the short-share bound and the rewrite lemma (4). -/
theorem assembly (B C' C2 : ℕ)
    (hLong : ∀ d n w, 2 ≤ d → B * d ≤ n → w % 3 ≠ 0 →
      d * Gr d n w ≤ (n + C' * d) * (Gr d n w - Gr d (n-1) w))
    (hShort : ∀ k, 2 ≤ k → ∀ n w, n < B * k → w % 3 ≠ 0 → Gr k n w ≤ C2 * Vr k n w)
    (hRew : ∀ (L d : ℕ) (P : ℕ → ℕ → Prop), 2 ≤ d →
      ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
        |>.filter (fun x => x % 4 = 2)).card
        ≤ 2 * ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
          |>.filter (fun x => x % 2 = 1)).card + 4 ∧
      ((∀ x ∈ (Finset.Ico (2^L) (2^(L+1))).filter
          (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x)), Kc L x + 5 ≤ L) →
        ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
          |>.filter (fun x => x % 4 = 2)).card
        ≤ 2 * ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
          |>.filter (fun x => x % 2 = 1)).card)) :
    ∀ (L d : ℕ) (P : ℕ → ℕ → Prop), 2 ≤ d →
      let A := (Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x));
      let O := (A.filter (fun x => x % 2 = 1)).card;
      d * A.card ≤ (L + (C' + 7 * C2 + 1) * d) * O + (C' + 7 * C2 + 1) * d ∧
      ((∀ x ∈ A, Kc L x + 5 ≤ L) → d * A.card ≤ (L + (C' + 7 * C2 + 1) * d) * O) := by
  intro L d P hd
  intro A O
  -- the two parts
  set Φl : ℕ × ℕ → Prop := fun p => (d ≤ p.1 ∧ P p.1 p.2) ∧ B * p.1 ≤ L with hΦl
  set Φs : ℕ × ℕ → Prop := fun p => (d ≤ p.1 ∧ P p.1 p.2) ∧ ¬ B * p.1 ≤ L with hΦs
  set Al := (band L).filter (fun x => Φl (fk L x)) with hAl
  set As := (band L).filter (fun x => Φs (fk L x)) with hAs
  have hsplitA : A.card = Al.card + As.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := A) (fun x => B * Kc L x ≤ L)]
    congr 2 <;> (rw [Finset.filter_filter]; rfl)
  have hsplitO : O = (Al.filter (fun x => x % 2 = 1)).card + (As.filter (fun x => x % 2 = 1)).card := by
    show (A.filter (fun x => x % 2 = 1)).card = _
    rw [← Finset.card_filter_add_card_filter_not (s := A.filter (fun x => x % 2 = 1))
      (fun x => B * Kc L x ≤ L)]
    congr 2 <;> (ext x; simp only [A, hAl, hAs, band, fk, Finset.mem_filter, hΦl, hΦs]; tauto)
  -- long part
  have hlong : d * Al.card ≤ (L + C' * d) * (Al.filter (fun x => x % 2 = 1)).card := by
    apply fiber_sum
    intro p hp
    rw [fib_of_image L Φl p hp]
    obtain ⟨⟨⟨hdk, _⟩, hBL⟩, hkL, hy1, hy2, hy3⟩ := fib_facts L Φl p hp
    have hk1 : 1 ≤ p.1 := by omega
    have hL1 : 1 ≤ L := by omega
    unfold band; rw [band_eq_Src L p.1 p.2 hk1 hy1 hy2]
    have hy0 : 0 < p.2 := by have : 1 ≤ 3 ^ p.1 := Nat.one_le_pow _ _ (by norm_num); omega
    rw [Src_card _ _ _ hy0]
    have e : L = (L - 1) + 1 := by omega
    rw [e, Src_odd_card _ _ _ hy0, ← e]
    have := hLong p.1 L p.2 (by omega) hBL (hy3 hk1)
    exact long_fibre_nat d p.1 L _ _ C' hdk hk1 this
  -- short part: at most C2 times the sources with at most one leading even step
  have hshort : As.card ≤ C2 * (As.filter (fun x => x % 4 ≠ 0)).card := by
    have := fiber_sum As (fk L) (fun x => x % 4 ≠ 0) 1 C2 ?_
    · simpa using this
    intro p hp
    rw [fib_of_image L Φs p hp]
    obtain ⟨⟨⟨hdk, _⟩, hBL⟩, hkL, hy1, hy2, hy3⟩ := fib_facts L Φs p hp
    have hk1 : 1 ≤ p.1 := by omega
    have hL2 : 2 ≤ L := by omega
    unfold band; rw [band_eq_Src L p.1 p.2 hk1 hy1 hy2]
    have hy0 : 0 < p.2 := by have : 1 ≤ 3 ^ p.1 := Nat.one_le_pow _ _ (by norm_num); omega
    rw [Src_card _ _ _ hy0]
    have e : L = (L - 2) + 2 := by omega
    rw [e, Src_v2_card _ _ _ hy0, ← e, one_mul]
    have := hShort p.1 (by omega) L p.2 (by omega) (hy3 hk1)
    unfold Vr at this
    rw [if_pos hL2] at this
    exact this
  -- the short part is again a selection of fibres, so (4) applies to it
  have hAs_form : As = (Finset.Ico (2^L) (2^(L+1))).filter
      (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x) ∧ ¬ B * Kc L x ≤ L) := by
    rw [hAs]; unfold band fk
    apply Finset.filter_congr
    intro x _
    simp only [hΦs]
    tauto
  have hR : (As.filter (fun x => x % 4 = 2)).card ≤ 2 * (As.filter (fun x => x % 2 = 1)).card + 4 ∧
      ((∀ x ∈ As, Kc L x + 5 ≤ L) →
        (As.filter (fun x => x % 4 = 2)).card ≤ 2 * (As.filter (fun x => x % 2 = 1)).card) := by
    have h := hRew L d (fun k y => P k y ∧ ¬ B * k ≤ L) hd
    rw [hAs_form]
    convert h
  have hW : (As.filter (fun x => x % 4 ≠ 0)).card
      = (As.filter (fun x => x % 2 = 1)).card + (As.filter (fun x => x % 4 = 2)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := As.filter (fun x => x % 4 ≠ 0))
      (fun x => x % 2 = 1)]
    congr 1
    · congr 1; rw [Finset.filter_filter]; apply Finset.filter_congr; intro x _; omega
    · congr 1; rw [Finset.filter_filter]; apply Finset.filter_congr; intro x _; omega
  set Ol := (Al.filter (fun x => x % 2 = 1)).card
  set Os := (As.filter (fun x => x % 2 = 1)).card
  set Vs := (As.filter (fun x => x % 4 = 2)).card
  have hOs : O = Ol + Os := hsplitO
  rw [hW] at hshort
  have hC1 : C' ≤ C' + 7 * C2 + 1 := by omega
  have hC3 : 3 * C2 ≤ C' + 7 * C2 + 1 := by omega
  have hC4 : 4 * C2 ≤ C' + 7 * C2 + 1 := by omega
  generalize C' + 7 * C2 + 1 = Cc at hC1 hC3 hC4 ⊢
  have h2 : (L + C' * d) * Ol ≤ (L + Cc * d) * Ol :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC1) _)
  have hOsd : d * (C2 * (3 * Os)) ≤ (L + Cc * d) * Os := by
    calc d * (C2 * (3 * Os)) = (3 * C2) * d * Os := by ring
      _ ≤ Cc * d * Os := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC3)
      _ ≤ (L + Cc * d) * Os := by
          rw [show Cc * d * Os = (Cc * d) * Os by ring]
          exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h4d : d * (C2 * 4) ≤ Cc * d := by
    calc d * (C2 * 4) = (4 * C2) * d := by ring
      _ ≤ Cc * d := Nat.mul_le_mul_right _ hC4
  constructor
  · have hV := hR.1
    rw [hsplitA, hOs]
    have h1 : d * As.card ≤ d * (C2 * (3 * Os)) + d * (C2 * 4) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      apply Nat.mul_le_mul_left
      calc As.card ≤ C2 * (Os + Vs) := hshort
        _ ≤ C2 * (3 * Os + 4) := Nat.mul_le_mul_left _ (by omega)
    calc d * (Al.card + As.card) = d * Al.card + d * As.card := by ring
      _ ≤ (L + C' * d) * Ol + (d * (C2 * (3 * Os)) + d * (C2 * 4)) := Nat.add_le_add hlong h1
      _ ≤ (L + Cc * d) * Ol + ((L + Cc * d) * Os + Cc * d) :=
          Nat.add_le_add h2 (Nat.add_le_add hOsd h4d)
      _ = (L + Cc * d) * (Ol + Os) + Cc * d := by ring
  · intro hall
    have hall' : ∀ x ∈ As, Kc L x + 5 ≤ L := by
      intro x hx
      apply hall
      have : As ⊆ A := by
        intro y hy
        rw [hAs] at hy
        simp only [band, fk, Finset.mem_filter, hΦs] at hy
        exact Finset.mem_filter.mpr ⟨hy.1, hy.2.1⟩
      exact this hx
    have hV := hR.2 hall'
    rw [hsplitA, hOs]
    have h1 : d * As.card ≤ d * (C2 * (3 * Os)) := by
      apply Nat.mul_le_mul_left
      calc As.card ≤ C2 * (Os + Vs) := hshort
        _ ≤ C2 * (3 * Os) := Nat.mul_le_mul_left _ (by omega)
    calc d * (Al.card + As.card) = d * Al.card + d * As.card := by ring
      _ ≤ (L + C' * d) * Ol + d * (C2 * (3 * Os)) := Nat.add_le_add hlong h1
      _ ≤ (L + Cc * d) * Ol + (L + Cc * d) * Os := Nat.add_le_add h2 hOsd
      _ = (L + Cc * d) * (Ol + Os) := by ring


open Classical in
/-- RA2's initial comparison (4) in the form the assembly uses. -/
theorem rew_glue : ∀ (L d : ℕ) (P : ℕ → ℕ → Prop), 2 ≤ d →
      ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
        |>.filter (fun x => x % 4 = 2)).card
        ≤ 2 * ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
          |>.filter (fun x => x % 2 = 1)).card + 4 ∧
      ((∀ x ∈ (Finset.Ico (2^L) (2^(L+1))).filter
          (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x)), Kc L x + 5 ≤ L) →
        ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
          |>.filter (fun x => x % 4 = 2)).card
        ≤ 2 * ((Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
          |>.filter (fun x => x % 2 = 1)).card) := by
  intro L d P hd
  set S := (Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ Kc L x ∧ P (Kc L x) (Tc^[L] x))
    with hSdef
  have hS : ∀ x ∈ S, 2 ^ L ≤ x ∧ x < 2 ^ (L+1) := by
    intro x hx
    rw [hSdef, Finset.mem_filter, Finset.mem_Ico] at hx
    exact hx.1
  have hk : ∀ x ∈ S, 2 ≤ Kc L x := by
    intro x hx
    rw [hSdef, Finset.mem_filter] at hx
    omega
  have hclosed : ∀ x ∈ S, ∀ x', (2 ^ L ≤ x' ∧ x' < 2 ^ (L+1)) → Kc L x' = Kc L x →
      Tc^[L] x' = Tc^[L] x → x' ∈ S := by
    intro x hx x' hb hK hT
    rw [hSdef, Finset.mem_filter] at hx ⊢
    rw [Finset.mem_Ico]
    refine ⟨hb, ?_⟩
    rw [hK, hT]
    exact hx.2
  have h := word_compare L S hS hk hclosed
  have e : S.filter (fun x => x % 4 = 2) = S.filter (fun x => x % 2 = 0 ∧ (x / 2) % 2 = 1) := by
    apply Finset.filter_congr; intro x _; omega
  rw [e]
  exact h

end ReturnOddSourcesAux

theorem Conjectures.Collatz.ReturnOddSources : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card;
    ∃ C : ℕ, 0 < C ∧ ∀ (L d : ℕ) (P : ℕ → ℕ → Prop), 2 ≤ d →
      let A := (Finset.Ico (2^L) (2^(L+1))).filter (fun x => d ≤ K L x ∧ P (K L x) (T^[L] x));
      let O := (A.filter (fun x => x % 2 = 1)).card;
      d * A.card ≤ (L + C*d) * O + C*d ∧
      ((∀ x ∈ A, K L x + 5 ≤ L) → d * A.card ≤ (L + C*d) * O))) := by
  obtain ⟨B, C', hB, hL⟩ := ReturnOddSourcesAux.long_regime_Gr
  have hS := ReturnOddSourcesAux.short_share B C' hB hL
  have hA := ReturnOddSourcesAux.assembly B C' (2*B + C' + 1) hL hS ReturnOddSourcesAux.rew_glue
  exact ⟨C' + 7 * (2*B + C' + 1) + 1, by omega, hA⟩
