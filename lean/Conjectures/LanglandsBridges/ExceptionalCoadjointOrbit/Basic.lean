import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common

noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r}

theorem ht_zero : ht (0 : Vec r) = 0 := by
  simp [ht]

theorem ht_add (x y : Vec r) : ht (x + y) = ht x + ht y := by
  simp only [ht, Pi.add_apply, Finset.sum_add_distrib]

theorem ht_neg (x : Vec r) : ht (-x) = -ht x := by
  simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]

theorem ht_nsmul (d : ℕ) (x : Vec r) : ht (d • x) = (d : ℤ) * ht x := by
  simp only [ht, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]

theorem ht_e (b : Fin r) : ht (e b) = 1 := by
  simp [ht, e]

theorem root_neg (a : Fin n → Vec r) (i : Fin n) :
    root a (.inr (false, i)) = -a i := rfl

theorem root_pos (a : Fin n → Vec r) (i : Fin n) :
    root a (.inr (true, i)) = a i := rfl

theorem root_cart (a : Fin n → Vec r) (b : Fin r) :
    root a (.inl b) = 0 := rfl

theorem pos_nonneg (ha : Good p a) (i : Fin n) (b : Fin r) : 0 ≤ a i b :=
  ((ha.2 (a i)).mp ⟨i, rfl⟩).1 b

theorem pos_ne (ha : Good p a) (i : Fin n) : a i ≠ 0 := by
  have hn := ((ha.2 (a i)).mp ⟨i, rfl⟩).2
  intro he
  rw [he] at hn
  simp [B] at hn

theorem ht_pos (ha : Good p a) (i : Fin n) : 0 < ht (a i) := by
  have hn : 0 ≤ ht (a i) := Finset.sum_nonneg fun j _ => pos_nonneg ha i j
  refine lt_of_le_of_ne hn ?_
  intro he
  apply pos_ne ha i
  funext j
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => pos_nonneg ha i b)).mp
    he.symm j (Finset.mem_univ j)

theorem ht_wt (ha : Good p a) (i : Fin n) : ht (a i) = (wt a i : ℤ) :=
  (Int.toNat_of_nonneg (ht_pos ha i).le).symm

theorem wt_pos (ha : Good p a) (i : Fin n) : 0 < wt a i := by
  have hh := ht_pos ha i
  rw [ht_wt ha] at hh
  exact_mod_cast hh

theorem root_unique (ha : Good p a) {l j : Slot r n}
    (heq : root a l = root a j) (hne : root a j ≠ 0) : l = j := by
  rcases l with b | ⟨s, i⟩
  · exact (hne (heq.symm.trans (root_cart a b))).elim
  rcases j with b | ⟨t, k⟩
  · exact (hne (root_cart a b)).elim
  have hi := ht_pos ha i
  have hk := ht_pos ha k
  have he := congrArg ht heq
  cases s <;> cases t
  · exact congrArg (fun m => Sum.inr (false, m)) (ha.1 (neg_inj.mp heq))
  · rw [root_neg, root_pos, ht_neg] at he
    omega
  · rw [root_pos, root_neg, ht_neg] at he
    omega
  · exact congrArg (fun m => Sum.inr (true, m)) (ha.1 heq)

private theorem ht_one_pos (x : Vec r) (hx : ∀ i, 0 ≤ x i) (hh : ht x = 1) :
    ∃ b : Fin r, x = e b := by
  have hn : ∑ i, x i ≠ 0 := hh.trans_ne one_ne_zero
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hm (i : Fin r) : 0 ≤ x i - e b i := by
    have hp := hx i
    by_cases h : b = i
    · subst i
      rw [e, ite_eq_left rfl]
      omega
    · rw [e, ite_eq_right h, sub_zero]
      exact hp
  have hs : ∑ i, (x i - e b i) = 0 := by
    rw [Finset.sum_sub_distrib]
    change ht x - ht (e b) = 0
    rw [hh, ht_e, sub_self]
  refine ⟨b, funext fun i => sub_eq_zero.mp ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hm j)).mp hs i (Finset.mem_univ i)

theorem ht_one_iff (ha : Good p a) {j : Slot r n} :
    ht (root a j) = 1 ↔ ∃ b : Fin r, root a j = e b := by
  constructor
  · intro hh
    rcases j with b | ⟨s, i⟩
    · rw [root_cart, ht_zero] at hh
      omega
    cases s
    · have hp := ht_pos ha i
      rw [root_neg, ht_neg] at hh
      omega
    · exact ht_one_pos (a i) (pos_nonneg ha i) hh
  · rintro ⟨b, hb⟩
    rw [hb, ht_e]

private theorem B_simple (p : ℕ) (b : Fin r) : B p (e b) (e b) = len p b := by
  have hn : ¬ edge b b := by
    simp only [edge, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hz (i j : Fin r) : (if edge i j then len p j * e b i * e b j else 0) = 0 := by
    by_cases hi : b = i
    · subst i
      by_cases hj : b = j
      · subst j
        exact ite_eq_right hn
      · simp [e, hj]
    · simp [e, hi]
  simp only [B, hz, Finset.sum_const_zero, sub_zero]
  simp [e, mul_ite]

theorem simple_mem (ha : Good p a) (b : Fin r) : e b ∈ Set.range a := by
  apply (ha.2 _).mpr
  constructor
  · intro i
    unfold e
    split <;> omega
  · rw [B_simple, len]
    split <;> omega

end ECO
