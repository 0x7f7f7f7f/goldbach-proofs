import Mathlib
import Conjectures.Collatz.BasinUnitDensity

namespace BasinEntryTrichotomyProof

open Classical

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

lemma step_even {x : ℕ} (h : x % 2 = 0) : step x = x / 2 := by simp [step, h]

lemma step_odd {x : ℕ} (h : x % 2 = 1) : step x = (3 * x + 1) / 2 := by simp [step, h]

lemma step_double (w : ℕ) : step (2 * w) = w := by
  rw [step_even (by omega)]; omega

lemma step_pos {x : ℕ} (hx : 0 < x) : 0 < step x := by
  unfold step; split_ifs <;> omega

lemma step_gt_of_odd {x : ℕ} (h : x % 2 = 1) : x < step x := by
  rw [step_odd h]; omega

lemma step_odd_mod3 {x : ℕ} (h : x % 2 = 1) : step x % 3 ≠ 0 := by
  rw [step_odd h]; omega

lemma iter_pos {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < step^[n] x := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_pos ih

lemma iter_pow_mul (k w : ℕ) : step^[k] (2^k * w) = w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show 2^k * 2 * w = 2 * (2^k * w) by ring, step_double, ih]

lemma iter_pow_mul_le {k j : ℕ} (y : ℕ) (hk : k ≤ j) : step^[k] (2^j * y) = 2^(j-k) * y := by
  have : 2^j * y = 2^k * (2^(j-k) * y) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  rw [this, iter_pow_mul]

lemma pull_back_three {z : ℕ} (hz : z % 3 = 0) : ∀ k x, step^[k] x = z → x = 2^k * z := by
  intro k
  induction k with
  | zero => intro x h; simpa using h
  | succ k ih =>
    intro x h
    rw [Function.iterate_succ_apply] at h
    have h1 := ih _ h
    have h3 : step x % 3 = 0 := by
      rw [h1]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero hz) _)
    have hev : x % 2 = 0 := by
      by_contra hne
      exact step_odd_mod3 (by omega) h3
    rw [step_even hev] at h1
    have hx2 : x = 2 * (x / 2) := by omega
    rw [hx2, h1, pow_succ]; ring

def Hit (S : Finset ℕ) (v x n : ℕ) : Prop := step^[n] x = v ∧ ∀ i, i < n → step^[i] x ∉ S

lemma hit_no_repeat {S : Finset ℕ} {v w n : ℕ} (hv : v ∈ S) (h : Hit S v w n) {i j : ℕ}
    (hij : i < j) (hjn : j ≤ n) : step^[i] w ≠ step^[j] w := by
  intro he
  have e1 : step^[n] w = step^[n-j] (step^[j] w) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjn]
  have e2 : step^[n-j+i] w = step^[n-j] (step^[i] w) := by
    rw [← Function.iterate_add_apply]
  have hval : step^[n-j+i] w = v := by rw [e2, he, ← e1, h.1]
  exact h.2 (n-j+i) (by omega) (hval ▸ hv)

lemma hit_len {S : Finset ℕ} {t v w n : ℕ} (hv : v ∈ S) (h : Hit S v w n) (hw : 0 < w)
    (hb : ∀ j ≤ n, step^[j] w ≤ t) : n < t := by
  have hcard : (Finset.range (n+1)).card ≤ (Finset.Icc 1 t).card := by
    apply Finset.card_le_card_of_injOn (fun j => step^[j] w)
    · intro j hj
      have hj' : j < n + 1 := by simpa using hj
      have h1 := iter_pos hw j
      have h2 := hb j (by omega)
      simp only [Finset.mem_coe, Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc]
      exact ⟨h1, h2⟩
    · intro j1 hj1 j2 hj2 he
      have hj1' : j1 < n + 1 := by simpa using hj1
      have hj2' : j2 < n + 1 := by simpa using hj2
      rcases lt_trichotomy j1 j2 with hl | hl | hl
      · exact absurd he (hit_no_repeat hv h hl (by omega))
      · exact hl
      · exact absurd he.symm (hit_no_repeat hv h hl (by omega))
  simp at hcard
  omega

lemma last_crossing {S : Finset ℕ} {t v x n : ℕ} (hS : S ⊆ Finset.Icc 1 t) (hv : v ∈ S)
    (hx : t < x) (h : Hit S v x n) :
    ∃ i z, step^[i] x = z ∧ t < z ∧ z ≤ 2*t ∧ z % 2 = 0 ∧
      ∃ n', n' < t ∧ Hit S v (z/2) n' ∧ ∀ j ≤ n', step^[j] (z/2) ≤ t := by
  have hvt : 1 ≤ v ∧ v ≤ t := Finset.mem_Icc.1 (hS hv)
  let P : ℕ → Prop := fun k => t < step^[k] x
  have hP0 : P 0 := by simpa [P] using hx
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.findGreatest P n := ⟨_, rfl⟩
  have hi_le : i ≤ n := hi ▸ Nat.findGreatest_le n
  have hPi : t < step^[i] x := by
    have := Nat.findGreatest_spec (P := P) (Nat.zero_le n) hP0
    rw [← hi] at this; exact this
  have hafter : ∀ k, i < k → k ≤ n → step^[k] x ≤ t := by
    intro k hk hkn
    have := Nat.findGreatest_is_greatest (P := P) (hi ▸ hk) hkn
    simp only [P, not_lt] at this
    exact this
  have hin : i < n := by
    rcases lt_or_eq_of_le hi_le with h' | h'
    · exact h'
    · exfalso; rw [h', h.1] at hPi; omega
  obtain ⟨z, hz⟩ : ∃ z, step^[i] x = z := ⟨_, rfl⟩
  rw [hz] at hPi
  have hz1 : step z ≤ t := by
    have := hafter (i+1) (by omega) (by omega)
    rwa [Function.iterate_succ_apply', hz] at this
  have hz2 : z % 2 = 0 := by
    by_contra hc
    have := step_gt_of_odd (x := z) (by omega)
    omega
  have hzs : step z = z / 2 := step_even hz2
  have shift : ∀ k, step^[k] (z/2) = step^[k + (i+1)] x := by
    intro k
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', hz, hzs]
  have hhit : Hit S v (z/2) (n - (i+1)) := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [shift, Nat.sub_add_cancel hin]; exact h.1
    · rw [shift]; exact h.2 _ (by omega)
  have hbd : ∀ j ≤ n - (i+1), step^[j] (z/2) ≤ t := by
    intro j hj
    rw [shift]; exact hafter _ (by omega) (by omega)
  have hlen : n - (i+1) < t := hit_len hv hhit (by omega) hbd
  exact ⟨i, z, hz, hPi, by omega, hz2, n - (i+1), hlen, hhit, hbd⟩

lemma chain_hit {S : Finset ℕ} {t v y n x m j : ℕ} (hS : S ⊆ Finset.Icc 1 t) (hy : t < y)
    (hy2 : y % 2 = 0) (hn : Hit S v (y/2) n) (hm : ∀ i ≤ m, step^[i] x ∉ S)
    (hx : step^[m] x = 2^j * y) : Hit S v x (n + 1 + j + m) := by
  have e2 : step^[j+m] x = y := by rw [Function.iterate_add_apply, hx, iter_pow_mul]
  constructor
  · have e3 : step^[n + 1 + j + m] x = step^[n+1] (step^[j+m] x) := by
      rw [← Function.iterate_add_apply, show n + 1 + (j + m) = n + 1 + j + m by omega]
    rw [e3, e2, Function.iterate_succ_apply, step_even hy2]
    exact hn.1
  · intro i hi
    by_cases him : i ≤ m
    · exact hm i him
    by_cases hij : i ≤ j + m
    · have e1 : step^[i] x = step^[i-m] (step^[m] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [e1, hx, iter_pow_mul_le y (show i - m ≤ j by omega)]
      intro hs
      have h1 := (Finset.mem_Icc.1 (hS hs)).2
      have h2 : y ≤ 2^(j - (i-m)) * y := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    · have e1 : step^[i] x = step^[i - (j+m) - 1] (y/2) := by
        have hh : i = (i - (j+m) - 1) + 1 + (j+m) := by omega
        calc step^[i] x = step^[(i - (j+m) - 1) + 1 + (j+m)] x := by rw [← hh]
        _ = step^[i - (j+m) - 1] (step (step^[j+m] x)) := by
            rw [Function.iterate_add_apply, Function.iterate_succ_apply]
        _ = _ := by rw [e2, step_even hy2]
      rw [e1]
      exact hn.2 _ (by omega)

lemma double_chain_inj {t z z' k k' : ℕ} (hz : t < z) (hz2 : z ≤ 2*t) (hz' : t < z')
    (hz2' : z' ≤ 2*t) (h : 2^k * z = 2^k' * z') : k = k' ∧ z = z' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  · exfalso
    have hp : 2^k' = 2^k * 2^(k'-k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    rw [hp, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have h3 : 2 ≤ 2^(k'-k) := by
      calc 2 = 2^1 := by norm_num
      _ ≤ 2^(k'-k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 * z' ≤ 2^(k'-k) * z' := Nat.mul_le_mul_right _ h3
    omega
  · subst hk; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · exfalso
    have hp : 2^k = 2^k' * 2^(k-k') := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    rw [hp, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have h3 : 2 ≤ 2^(k-k') := by
      calc 2 = 2^1 := by norm_num
      _ ≤ 2^(k-k') := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 * z ≤ 2^(k-k') * z := Nat.mul_le_mul_right _ h3
    omega

lemma periodic_mem {s N p : ℕ} (hp0 : 0 < p) (hp : step^[N + p] s = step^[N] s) :
    ∀ k, step^[k] s ∈ (Finset.range (N + p)).image (fun i => step^[i] s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < N + p
    · exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
    · have h1 : step^[k] s = step^[k - (N+p)] (step^[N+p] s) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      have h2 : step^[k - p] s = step^[k - (N+p)] (step^[N] s) := by
        rw [← Function.iterate_add_apply, show k - (N + p) + N = k - p by omega]
      rw [h1, hp, ← h2]
      exact ih _ (by omega)

lemma orbit_hits_bounded {y : ℕ} (hy : 0 < y) (s : ℕ) :
    ∃ M, ∀ i j, step^[i] s = 2^j * y → j ≤ M := by
  have key : ∀ (Z : Finset ℕ) (i j : ℕ), step^[i] s = 2^j * y → step^[i] s ∈ Z → j ≤ Z.sup id := by
    intro Z i j h hm
    have hle : step^[i] s ≤ Z.sup id := Finset.le_sup (f := id) hm
    have h1 : j < 2^j := Nat.lt_two_pow_self
    have h2 : 2^j ≤ 2^j * y := Nat.le_mul_of_pos_right _ hy
    omega
  by_cases hit : ∃ i0 j0, step^[i0] s = 2^j0 * y
  · obtain ⟨i0, j0, h0⟩ := hit
    have hN : step^[j0 + i0] s = y := by rw [Function.iterate_add_apply, h0, iter_pow_mul]
    by_cases per : ∃ p, 0 < p ∧ step^[(j0+i0) + p] s = step^[j0+i0] s
    · obtain ⟨p, hp, hpe⟩ := per
      exact ⟨_, fun i j h => key _ i j h (periodic_mem hp hpe i)⟩
    · push_neg at per
      refine ⟨_, fun i j h => key ((Finset.range (j0+i0+1)).image (fun i => step^[i] s)) i j h ?_⟩
      have hij : step^[j + i] s = y := by rw [Function.iterate_add_apply, h, iter_pow_mul]
      have hle_i : j + i ≤ j0 + i0 := by
        by_contra hc
        push_neg at hc
        apply per (j + i - (j0+i0)) (by omega)
        rw [show j0 + i0 + (j + i - (j0 + i0)) = j + i by omega, hij, hN]
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  · push_neg at hit
    exact ⟨0, fun i j h => absurd h (hit i j)⟩

lemma mod9_lift {u : ℕ} (hu : u % 3 ≠ 0) :
    ∃ b, 1 ≤ b ∧ ((2^b * u) % 9 = 4 ∨ (2^b * u) % 9 = 7) := by
  have hr : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr
  · exact ⟨2, by norm_num, Or.inl (by rw [Nat.mul_mod, hr]; norm_num)⟩
  · exact ⟨1, by norm_num, Or.inl (by rw [Nat.mul_mod, hr]; norm_num)⟩
  · exact ⟨2, by norm_num, Or.inr (by rw [Nat.mul_mod, hr]; norm_num)⟩
  · exact ⟨3, by norm_num, Or.inl (by rw [Nat.mul_mod, hr]; norm_num)⟩
  · exact ⟨4, by norm_num, Or.inl (by rw [Nat.mul_mod, hr]; norm_num)⟩
  · exact ⟨5, by norm_num, Or.inl (by rw [Nat.mul_mod, hr]; norm_num)⟩

lemma odd_preimage {u : ℕ} (hu : u % 3 ≠ 0) :
    ∃ a b, 0 < a ∧ a % 2 = 1 ∧ a % 3 ≠ 0 ∧ step^[b] a = u := by
  obtain ⟨b, hb1, hb9⟩ := mod9_lift hu
  have hw : 2^b * u = 2 * (2^(b-1) * u) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hb1]
  obtain ⟨w, hwdef⟩ : ∃ w, w = 2^b * u := ⟨_, rfl⟩
  rw [← hwdef] at hb9
  have hw2 : w % 2 = 0 := by rw [hwdef, hw]; omega
  refine ⟨(w - 1) / 3, b, by omega, by omega, by omega, ?_⟩
  have hs : step ((w - 1) / 3) = 2^(b-1) * u := by
    rw [step_odd (by omega)]
    have : (3 * ((w - 1) / 3) + 1) / 2 = w / 2 := by omega
    rw [this, hwdef, hw]; omega
  rw [show b = (b - 1) + 1 by omega, Function.iterate_succ_apply, hs, iter_pow_mul]

theorem entry_main (hdens : ∀ a, 0 < a → a % 2 = 1 → a % 3 ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ,
      ∀ X, A ≤ X → c * X ≤ (((Finset.range X).filter (fun i => ∃ k, step^[k] (i+1) = a)).card : ℝ))
    (t v : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 t) (hv : v ∈ S) :
      let F : ℕ → ℕ := fun X => ((Finset.Icc 1 X).filter (fun x => ∃ n, Hit S v x n)).card
      let B := (Finset.Ioc t (2*t)).filter (fun y => y % 2 = 0 ∧
        ∃ n : ℕ, n < t ∧ Hit S v (y/2) n ∧ ∀ j : ℕ, j ≤ n → step^[j] (y/2) ≤ t)
      (B = ∅ → ∀ X : ℕ, t ≤ X → F X = F t) ∧
      ((∀ y ∈ B, y % 3 = 0) → ∀ X : ℕ, 2*t ≤ X →
        F X = F t + ∑ y ∈ B, (1 + Nat.log 2 (X/y))) ∧
      ((∃ y ∈ B, y % 3 ≠ 0) → ∃ c X₀ : ℕ, 0 < c ∧ ∀ X : ℕ, X₀ ≤ X → X ≤ c * F X) := by
  intro F B
  have hvt : 1 ≤ v ∧ v ≤ t := Finset.mem_Icc.1 (hS hv)
  have hnotS : ∀ x, t < x → x ∉ S := fun x hx hs => by
    have := (Finset.mem_Icc.1 (hS hs)).2; omega
  -- high starts that first enter at v pass through a boundary point
  have high : ∀ x, t < x → (∃ n, Hit S v x n) → ∃ i z, step^[i] x = z ∧ z ∈ B := by
    intro x hx ⟨n, hn⟩
    obtain ⟨i, z, hz, h1, h2, h3, n', h4, h5, h6⟩ := last_crossing hS hv hx hn
    exact ⟨i, z, hz, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, h2⟩, h3, n', h4, h5, h6⟩⟩
  -- splitting the count at t
  have split : ∀ X, t ≤ X → F X = F t +
      ((Finset.Ioc t X).filter (fun x => ∃ n, Hit S v x n)).card := by
    intro X hX
    have hu : Finset.Icc 1 X = Finset.Icc 1 t ∪ Finset.Ioc t X := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 1 t) (Finset.Ioc t X) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    show ((Finset.Icc 1 X).filter _).card = ((Finset.Icc 1 t).filter _).card + _
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  refine ⟨?_, ?_, ?_⟩
  · intro hB X hX
    rw [split X hX]
    have : (Finset.Ioc t X).filter (fun x => ∃ n, Hit S v x n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hfe
      obtain ⟨i, z, _, hzB⟩ := high x (Finset.mem_Ioc.1 hx).1 hfe
      rw [hB] at hzB; simp at hzB
    rw [this]; simp
  · intro hall X hX
    rw [split X (by omega)]
    congr 1
    have hBmem : ∀ z ∈ B, t < z ∧ z ≤ 2*t ∧ z % 2 = 0 ∧ ∃ n : ℕ, n < t ∧ Hit S v (z/2) n ∧
        ∀ j : ℕ, j ≤ n → step^[j] (z/2) ≤ t := by
      intro z hz
      obtain ⟨h1, h2, n, h3⟩ := Finset.mem_filter.1 hz
      exact ⟨(Finset.mem_Ioc.1 h1).1, (Finset.mem_Ioc.1 h1).2, h2, n, h3⟩
    let g : ℕ → Finset ℕ := fun z =>
      ((Finset.range (X+1)).filter (fun k => 2^k * z ≤ X)).image (fun k => 2^k * z)
    have heq : (Finset.Ioc t X).filter (fun x => ∃ n, Hit S v x n) = B.biUnion g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, g, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hfe⟩
        obtain ⟨i, z, hz, hzB⟩ := high x hx1 hfe
        have hx' := pull_back_three (hall z hzB) i x hz
        have hzpos : 0 < z := by have := (hBmem z hzB).1; omega
        have h1 : i < 2^i := Nat.lt_two_pow_self
        have h2 : 2^i ≤ 2^i * z := Nat.le_mul_of_pos_right _ hzpos
        refine ⟨z, hzB, i, ⟨by omega, by omega⟩, hx'.symm⟩
      · rintro ⟨z, hzB, k, ⟨hk1, hk2⟩, rfl⟩
        obtain ⟨hz1, hz2, hz3, n, hn1, hn2, hn3⟩ := hBmem z hzB
        have h2 : z ≤ 2^k * z := Nat.le_mul_of_pos_left _ (by positivity)
        refine ⟨⟨by omega, hk2⟩, n + 1 + k + 0, ?_⟩
        exact chain_hit hS hz1 hz3 hn2 (fun i hi => by
          have : i = 0 := by omega
          subst this; simp only [Function.iterate_zero, id]; exact hnotS _ (by omega)) (by simp)
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro z hzB
      obtain ⟨hz1, hz2, _⟩ := hBmem z hzB
      have hzpos : 0 < z := by omega
      simp only [g]
      rw [Finset.card_image_of_injective _ (fun k1 k2 h =>
        Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hzpos h))]
      have hXz : X / z ≠ 0 := by
        have : 1 ≤ X / z := (Nat.le_div_iff_mul_le hzpos).2 (by omega)
        omega
      have : (Finset.range (X+1)).filter (fun k => 2^k * z ≤ X) = Finset.range (Nat.log 2 (X/z) + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        rw [← Nat.le_div_iff_mul_le hzpos, ← Nat.le_log_iff_pow_le (by norm_num) hXz]
        have : Nat.log 2 (X/z) ≤ X/z := (Nat.log_lt_self 2 hXz).le
        have : X / z ≤ X := Nat.div_le_self _ _
        omega
      rw [this, Finset.card_range, add_comm]
    · intro z1 hz1 z2 hz2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [g, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx1 hx2
      obtain ⟨k1, _, rfl⟩ := hx1
      obtain ⟨k2, _, he⟩ := hx2
      obtain ⟨a1, a2, _⟩ := hBmem z1 hz1
      obtain ⟨b1, b2, _⟩ := hBmem z2 hz2
      exact hne (double_chain_inj b1 b2 a1 a2 he).2.symm
  · rintro ⟨y, hyB, hy3⟩
    obtain ⟨hyI, hy2, n, hn1, hn2, hn3⟩ := Finset.mem_filter.1 hyB
    have hy1 := (Finset.mem_Ioc.1 hyI).1
    have hy0 : 0 < y := by omega
    let Mtot := S.sup (fun s => Classical.choose (orbit_hits_bounded hy0 s))
    have hunreach : ∀ s ∈ S, ∀ i, step^[i] s ≠ 2^(Mtot+1) * y := by
      intro s hs i he
      have h1 := Classical.choose_spec (orbit_hits_bounded hy0 s) i (Mtot+1) he
      have h2 : Classical.choose (orbit_hits_bounded hy0 s) ≤ Mtot :=
        Finset.le_sup (f := fun s => Classical.choose (orbit_hits_bounded hy0 s)) hs
      omega
    have hu3 : (2^(Mtot+1) * y) % 3 ≠ 0 := by
      intro h
      have hd := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with h' | h'
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h'; omega
      · exact hy3 (Nat.mod_eq_zero_of_dvd h')
    obtain ⟨a, b, ha0, ha2, ha3, hab⟩ := odd_preimage hu3
    obtain ⟨c, hc, A, hA⟩ := hdens a ha0 ha2 ha3
    refine ⟨⌈1/c⌉₊, A, ?_, ?_⟩
    · have : 0 < 1/c := by positivity
      exact Nat.ceil_pos.2 this
    intro X hX
    have hG : ((Finset.range X).filter (fun i => ∃ k, step^[k] (i+1) = a)).card ≤ F X := by
      apply Finset.card_le_card_of_injOn (fun i => i + 1)
      · intro i hi
        have hi' : i ∈ (Finset.range X).filter (fun i => ∃ k, step^[k] (i+1) = a) := by
          simpa using hi
        obtain ⟨hi1, k, hk⟩ := Finset.mem_filter.1 hi'
        have hm : step^[b + k] (i+1) = 2^(Mtot+1) * y := by
          rw [Function.iterate_add_apply, hk, hab]
        have hmS : ∀ j ≤ b + k, step^[j] (i+1) ∉ S := by
          intro j hj hs
          apply hunreach _ hs (b + k - j)
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hm]
        have hfe := chain_hit hS hy1 hy2 hn2 hmS hm
        have : i + 1 ∈ (Finset.Icc 1 X).filter (fun x => ∃ n, Hit S v x n) :=
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by simp at hi1; omega⟩, _, hfe⟩
        simpa using this
      · intro i1 _ i2 _ h
        simpa using h
    have h1 := hA X hX
    have h2 : (((Finset.range X).filter (fun i => ∃ k, step^[k] (i+1) = a)).card : ℝ) ≤ (F X : ℝ) := by
      exact_mod_cast hG
    have h3 : (X : ℝ) ≤ (1/c) * F X := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
      linarith
    have h4 : (1/c) * (F X : ℝ) ≤ (⌈1/c⌉₊ : ℝ) * F X :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    exact_mod_cast h3.trans h4

lemma rec_eq (k x : ℕ) : (Nat.rec (motive := fun _ => ℕ) x (fun _ y => step y) k : ℕ) = step^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]

lemma density_bridge : ∀ a, 0 < a → a % 2 = 1 → a % 3 ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ,
    ∀ X, A ≤ X → c * X ≤ (((Finset.range X).filter (fun i => ∃ k, step^[k] (i+1) = a)).card : ℝ) := by
  intro a h0 h2 h3
  obtain ⟨c, hc, A, hA⟩ := Conjectures.Collatz.BasinUnitDensity a h0 h2 h3
  refine ⟨c, hc, A, fun X hX => ?_⟩
  have key := hA X hX
  simp only at key
  refine key.trans (le_of_eq ?_)
  norm_cast
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, k, hk⟩
    exact ⟨h1, k, (rec_eq k (i+1)).symm.trans hk⟩
  · rintro ⟨h1, k, hk⟩
    exact ⟨h1, k, (rec_eq k (i+1)).trans hk⟩

end BasinEntryTrichotomyProof

theorem Conjectures.Collatz.BasinEntryTrichotomy : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    ∀ (t v : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 t → v ∈ S →
      let H : ℕ → ℕ → Prop := fun x n => T^[n] x = v ∧ (∀ i : ℕ, i < n → T^[i] x ∉ S);
      let F : ℕ → ℕ := fun X => ((Finset.Icc 1 X).filter (fun x => ∃ n, H x n)).card;
      let B := (Finset.Ioc t (2*t)).filter (fun y => y % 2 = 0 ∧
        ∃ n : ℕ, n < t ∧ H (y/2) n ∧ ∀ j : ℕ, j ≤ n → T^[j] (y/2) ≤ t);
      (B = ∅ → ∀ X : ℕ, t ≤ X → F X = F t) ∧
      ((∀ y ∈ B, y % 3 = 0) → ∀ X : ℕ, 2*t ≤ X →
        F X = F t + ∑ y ∈ B, (1 + Nat.log 2 (X/y))) ∧
      ((∃ y ∈ B, y % 3 ≠ 0) → ∃ c X₀ : ℕ, 0 < c ∧ ∀ X : ℕ, X₀ ≤ X → X ≤ c * F X))) := by
  intro T t v S hS hv
  have h := BasinEntryTrichotomyProof.entry_main BasinEntryTrichotomyProof.density_bridge t v S hS hv
  dsimp only [T] at h ⊢
  convert h <;> first | exact Iff.rfl | rfl
