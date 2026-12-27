import Mathlib

private theorem adicSpacing (t ℓ b b' : ℕ) (ht : 0 < t) (hℓ : Nat.Prime ℓ)
    (hb : 2 ≤ b) (hbb : b < b') (h0 : ℓ ∣ 2 ^ (6 * t - 1) + 1)
    (hh : (ℓ ∣ 3 ^ b + 2 ∧ ℓ ∣ 3 ^ b' + 2) ∨
          (ℓ ∣ 2 * 3 ^ b + 1 ∧ ℓ ∣ 2 * 3 ^ b' + 1)) :
    ∃ m d : ℕ, 0 < m ∧ m ∣ b' - b ∧ (3 : ZMod ℓ) ^ m = 1 ∧ (∀ f : ℕ, (3 : ZMod ℓ) ^ f = 1 → m ∣ f) ∧ 0 < d ∧ 5 ≤ d ∧ d ∣ 6 * t - 1 ∧ Odd ((6 * t - 1) / d) ∧ d ≤ m ∧ (2 : ZMod ℓ) ^ d = -1 := by
  letI : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have ho : Odd (6*t-1) := ⟨3*t-1, by omega⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr h0
  push_cast at h
  have two : (2 : ZMod ℓ) ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : 6*t-1 ≠ 0), zero_add] at h
    exact one_ne_zero h
  have hh' : (3 : ZMod ℓ)^b = 3^b' ∧
      ((3 : ZMod ℓ)^b = -2 ∨ (-2 : ZMod ℓ) * 3^b = 1) := by
    rcases hh with ⟨ha,hc⟩ | ⟨ha,hc⟩
    · have ha' := (ZMod.natCast_eq_zero_iff _ _).mpr ha
      have hc' := (ZMod.natCast_eq_zero_iff _ _).mpr hc
      push_cast at ha' hc'
      exact ⟨add_right_cancel (ha'.trans hc'.symm),Or.inl (eq_neg_of_add_eq_zero_left ha')⟩
    · have ha' := (ZMod.natCast_eq_zero_iff _ _).mpr ha
      have hc' := (ZMod.natCast_eq_zero_iff _ _).mpr hc
      push_cast at ha' hc'
      refine ⟨mul_left_cancel₀ two (add_right_cancel (ha'.trans hc'.symm)),Or.inr ?_⟩
      rw [neg_mul,eq_neg_of_add_eq_zero_left ha',neg_neg]
  have h3b : (3 : ZMod ℓ)^b ≠ 0 := by
    intro he
    rcases hh'.2 with heq | heq
    · exact (neg_ne_zero.mpr two) (heq.symm.trans he)
    · rw [he,mul_zero] at heq
      exact zero_ne_one heq
  have h3 : (3 : ZMod ℓ) ≠ 0 := fun he => h3b (by rw [he,zero_pow (by omega : b ≠ 0)])
  let m := orderOf (3 : ZMod ℓ)
  let d := orderOf (-2 : ZMod ℓ)
  have hm : (3 : ZMod ℓ)^m = 1 := pow_orderOf_eq_one _
  have hd : (-2 : ZMod ℓ)^d = 1 := pow_orderOf_eq_one _
  have hmdiv : m ∣ b'-b := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply mul_left_cancel₀ h3b
    rw [← pow_add,Nat.add_sub_of_le hbb.le,mul_one,hh'.1]
  have hmp : 0 < m := Nat.pos_of_dvd_of_pos hmdiv (by omega)
  have hdd : d ∣ 6*t-1 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [ho.neg_pow,eq_neg_of_add_eq_zero_left h,neg_neg]
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdd (by omega)
  have hodd : Odd d ∧ Odd ((6*t-1)/d) :=
    Nat.odd_mul.mp (by rw [Nat.mul_div_cancel' hdd]; exact ho)
  have hdm : d ∣ m := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have he : ((3:ZMod ℓ)^b)^m = 1 := by rw [pow_right_comm,hm,one_pow]
    rcases hh'.2 with hh | hh
    · rw [← hh,he]
    · have e := congrArg (fun x : ZMod ℓ => x^m) hh
      rw [mul_pow,he,mul_one,one_pow] at e
      exact e
  have big : 5 ≤ d := by
    by_contra hlt
    obtain ⟨k,hk⟩ := hodd.1
    rcases (show d = 1 ∨ d = 3 by omega) with hh | hh
    · rw [hh,pow_one] at hd
      apply h3
      linear_combination -hd
    · rw [hh] at hd
      apply pow_ne_zero 2 h3
      linear_combination -hd
  refine ⟨m,d,hmp,hmdiv,hm,fun _ he => orderOf_dvd_iff_pow_eq_one.mpr he,
    hdp,big,hdd,hodd.2,Nat.le_of_dvd hmp hdm,?_⟩
  rw [hodd.1.neg_pow] at hd
  exact neg_eq_iff_eq_neg.mp hd

theorem Conjectures.ArxivProblems.EvenBandThreeAdicBlockingSpacing : ((∀ t ℓ b b' : ℕ, 0 < t → Nat.Prime ℓ → 2 ≤ b → b < b' → ℓ ∣ 2 ^ (6 * t - 1) + 1 → ℓ ∣ 3 ^ b + 2 → ℓ ∣ 3 ^ b' + 2 → ∃ m d : ℕ, 0 < m ∧ m ∣ b' - b ∧ (3 : ZMod ℓ) ^ m = 1 ∧ (∀ f : ℕ, (3 : ZMod ℓ) ^ f = 1 → m ∣ f) ∧ 0 < d ∧ 5 ≤ d ∧ d ∣ 6 * t - 1 ∧ Odd ((6 * t - 1) / d) ∧ d ≤ m ∧ (2 : ZMod ℓ) ^ d = -1) ∧ (∀ t ℓ b b' : ℕ, 0 < t → Nat.Prime ℓ → 2 ≤ b → b < b' → ℓ ∣ 2 ^ (6 * t - 1) + 1 → ℓ ∣ 2 * 3 ^ b + 1 → ℓ ∣ 2 * 3 ^ b' + 1 → ∃ m d : ℕ, 0 < m ∧ m ∣ b' - b ∧ (3 : ZMod ℓ) ^ m = 1 ∧ (∀ f : ℕ, (3 : ZMod ℓ) ^ f = 1 → m ∣ f) ∧ 0 < d ∧ 5 ≤ d ∧ d ∣ 6 * t - 1 ∧ Odd ((6 * t - 1) / d) ∧ d ≤ m ∧ (2 : ZMod ℓ) ^ d = -1)) := by
  constructor
  · intro t l b c ht hl hb hbc h0 h1 h2
    exact adicSpacing t l b c ht hl hb hbc h0 (.inl ⟨h1,h2⟩)
  · intro t l b c ht hl hb hbc h0 h1 h2
    exact adicSpacing t l b c ht hl hb hbc h0 (.inr ⟨h1,h2⟩)
