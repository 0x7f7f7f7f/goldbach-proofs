import Mathlib

noncomputable section
namespace HcRanks

open Set

variable (p : ℕ) [Fact p.Prime] {h : ℕ}

theorem prime_one : 1 < p := (Fact.out : p.Prime).one_lt

theorem base_gt : 1 < (p : ℝ) := by exact_mod_cast prime_one p

theorem base_pos : 0 < (p : ℝ) := zero_lt_one.trans (base_gt p)

def k (x : Fin h → ℝ) (t : ℝ) (i : Fin h) :=
  Nat.card {b : ℕ // (p : ℝ)^b * t < x i}

abbrev T (x : Fin h → ℝ) :=
  {t : ℝ // 0 < t ∧ ∃ i : Fin h, ∃ b : ℕ, x i = (p : ℝ)^b * t}

def Y (x : Fin h → ℝ) (A : Finset (Fin h)) (ε : ℝ) (i : Fin h) :=
  if i ∈ A then (1 + ε) * x i else x i

def active (x : Fin h → ℝ) (t : T p x) (i : Fin h) :=
  x i = (p : ℝ)^(k p x t.val i) * t.val

variable (x : Fin h → ℝ)

theorem lt_k {t : ℝ} (ht : 0 < t) (i : Fin h) (b : ℕ) :
    b < k p x t i ↔ (p : ℝ)^b * t < x i := by
  have he : ∃ n : ℕ, x i ≤ (p : ℝ)^n * t := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x i / t) (base_gt p)
    exact ⟨n, ((div_lt_iff₀ ht).mp hn).le⟩
  have hc : ∀ n : ℕ, (p : ℝ)^n * t < x i ↔ n < Nat.find he := by
    intro n
    refine ⟨fun hn => lt_of_not_ge fun hle => hn.not_ge ?_, fun hn =>
      lt_of_not_ge (Nat.find_min he hn)⟩
    exact (Nat.find_spec he).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (base_gt p).le hle) ht.le)
  have eq : {n : ℕ | (p : ℝ)^n * t < x i} = Iio (Nat.find he) := Set.ext hc
  change b < Nat.card ↥{n : ℕ | (p : ℝ)^n * t < x i} ↔ _
  rw [eq, Nat.card_eq_fintype_card, Fintype.card_Iio, Nat.card_Iio, hc]

theorem k_bound {t : ℝ} (ht : 0 < t) (i : Fin h) :
    x i ≤ (p : ℝ)^(k p x t i) * t :=
  le_of_not_gt fun hh => (lt_irrefl _) ((lt_k p x ht i _).mpr hh)

theorem k_anti : AntitoneOn (k p x) (Ioi 0) := by
  intro t ht u hu htu i
  by_contra! hh
  exact ((lt_k p x hu i _).mp hh).not_ge ((k_bound p x ht i).trans
    (mul_le_mul_of_nonneg_left htu (pow_nonneg (base_pos p).le _)))

theorem k_shift {t : ℝ} (ht : 0 < t) :
    k p x ((p : ℝ) * t) = fun i => k p x t i - 1 := by
  funext i
  apply eq_of_forall_lt_iff
  intro b
  rw [lt_k p x (mul_pos (base_pos p) ht), ← mul_assoc, ← pow_succ, ← lt_k p x ht]
  omega

theorem k_zero {t : ℝ} (ht : 0 < t) (hx : ∀ i, x i ≤ t) : k p x t = 0 := by
  funext i
  exact Nat.eq_zero_of_not_pos fun hh =>
    (hx i).not_gt (by simpa using (lt_k p x ht i 0).mp hh)

theorem count_T : Countable (T p x) := by
  have hs : {t : ℝ | 0 < t ∧ ∃ i : Fin h, ∃ b : ℕ, x i = (p : ℝ)^b * t} ⊆
      range (fun z : Fin h × ℕ => x z.1 / (p : ℝ)^z.2) := by
    rintro t ⟨_, i, b, hb⟩
    exact ⟨(i,b), (div_eq_iff (pow_ne_zero b (base_pos p).ne')).mpr
      (hb.trans (mul_comm _ _))⟩
  exact ((countable_range _).mono hs).to_subtype

theorem ratio (a b : ℝ) : ∃ c : ℝ, 1 < c ∧
    ∀ m n : ℕ, 0 < a → 0 < b → a / b < (p : ℝ)^m / (p : ℝ)^n →
      c * (a / b) ≤ (p : ℝ)^m / (p : ℝ)^n := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · have hq := div_pos ha hb
      obtain ⟨d, hd, he⟩ := exists_mem_Ico_zpow hq (base_gt p)
      refine ⟨(p : ℝ)^(d+1) / (a/b), (one_lt_div hq).mpr he, ?_⟩
      intro m n _ _ hlt
      have hp := base_pos p
      have heq : (p : ℝ)^m / (p : ℝ)^n = (p : ℝ)^((m : ℤ) - n) := by
        rw [zpow_sub₀ hp.ne', zpow_natCast, zpow_natCast]
      rw [heq] at hlt ⊢
      have hd' := (zpow_lt_zpow_iff_right₀ (base_gt p)).mp (hd.trans_lt hlt)
      rw [div_mul_cancel₀ _ hq.ne']
      exact zpow_le_zpow_right₀ (base_gt p).le (by omega)
    · exact ⟨p, base_gt p, fun _ _ _ h => (hb h).elim⟩
  · exact ⟨p, base_gt p, fun _ _ h => (ha h).elim⟩

def separated (δ : ℝ) : Prop :=
  ∀ t u : T p x, t.val < u.val → (1+δ)*t.val ≤ u.val

theorem gap : ∃ δ : ℝ, 0 < δ ∧ 1 + δ ≤ p ∧ separated p x δ := by
  classical
  choose c hc hc' using fun z : Fin h × Fin h => ratio p (x z.1) (x z.2)
  let s := insert (p : ℝ) (Finset.univ.image c)
  obtain ⟨d, hd, hm⟩ := Finset.exists_min_image s id ⟨p, Finset.mem_insert_self ..⟩
  have hd1 : 1 < d := by
    rcases Finset.mem_insert.mp hd with eq | hh
    · exact eq.symm ▸ base_gt p
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hh
      exact hc z
  refine ⟨d-1, sub_pos.mpr hd1, ?_, ?_⟩
  · rw [add_sub_cancel]
    exact hm p (Finset.mem_insert_self ..)
  intro t u htu
  obtain ⟨i, m, hi⟩ := t.property.2
  obtain ⟨j, n, hj⟩ := u.property.2
  have hp := base_pos p
  have ht := t.property.1
  have hu := u.property.1
  have hai : 0 < x i := hi.symm ▸ mul_pos (pow_pos hp m) ht
  have haj : 0 < x j := hj.symm ▸ mul_pos (pow_pos hp n) hu
  have hr : x i / x j < (p : ℝ)^m / (p : ℝ)^n := by
    rw [hi, hj, div_lt_div_iff₀ (mul_pos (pow_pos hp _) hu) (pow_pos hp _)]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (mul_lt_mul_of_pos_left htu (mul_pos (pow_pos hp m) (pow_pos hp n)))
  have hl : d ≤ c (i,j) :=
    hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ (i,j))))
  have hb := (mul_le_mul_of_nonneg_right hl (div_pos hai haj).le).trans
    (hc' (i,j) m n hai haj hr)
  rw [hi, hj, ← mul_div_assoc, div_le_div_iff₀ (mul_pos (pow_pos hp _) hu) (pow_pos hp _)] at hb
  rw [add_sub_cancel]
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hp m) (pow_pos hp n))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hb

end HcRanks
