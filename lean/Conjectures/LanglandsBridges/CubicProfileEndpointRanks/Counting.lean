import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Asymptotic
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Words

section
/- One letter of degree j contributes at positive multiples d of j.
   Its coefficient changes by the factor (-1)^j at each repetition. -/
noncomputable section
namespace EPR.PBW.Count

def pulse (j d : ℕ) : ℝ :=
  if j ≤ d ∧ j ∣ d then (-1 : ℝ) ^ (d-j) else 0

theorem pulse_short {j d : ℕ} (h : d < j) : pulse j d = 0 :=
  ite_eq_right (fun hh => h.not_ge hh.1)

theorem pulse_step {j : ℕ} (hj : 0 < j) (d : ℕ) :
    pulse j (j+d) = (if d = 0 then 1 else 0) + (-1 : ℝ)^j * pulse j d := by
  by_cases hd : d = 0
  · subst d
    rw [pulse_short hj]
    simp [pulse]
  rw [ite_eq_right hd, zero_add]
  by_cases h : j ∣ d
  · have he := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h
    simp only [pulse, Nat.le_add_right, Nat.dvd_add_self_left, h, he, and_self, ite_true,
      Nat.add_sub_cancel_left]
    rw [← pow_add, Nat.add_sub_of_le he]
  · simp [pulse, Nat.dvd_add_self_left, h]

def pulseSum (u : ℕ → ℕ) (j n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n+1), pulse j d * u (n-d)

theorem pulseSum_short (u : ℕ → ℕ) {j n : ℕ} (h : n < j) : pulseSum u j n = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  rw [pulse_short ((Nat.le_of_lt_succ (Finset.mem_range.mp hd)).trans_lt h), zero_mul]

theorem pulseSum_step (u : ℕ → ℕ) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    pulseSum u j (j+n) = u n + (-1 : ℝ)^j * pulseSum u j n := by
  unfold pulseSum
  rw [Nat.add_assoc j n 1, Finset.sum_range_add]
  have hz : (∑ d ∈ Finset.range j, pulse j d * (u (j+n-d) : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    rw [pulse_short (Finset.mem_range.mp hd), zero_mul]
  rw [hz, zero_add]
  simp only [pulse_step hj, Nat.add_sub_add_left, add_mul, ite_mul, one_mul, zero_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq']
  simp

theorem ghost_pulse (l : ℕ → ℕ) {d n : ℕ} (hd : d ≤ n) :
    ghost l d = ∑ i ∈ Finset.range n,
      ((i+1 : ℕ) : ℝ) * (l (i+1) : ℝ) * pulse (i+1) d := by
  rw [ghost, Finset.sum_filter, Finset.sum_range_succ']
  simp only [lt_self_iff_false, false_and, ite_false, add_zero]
  have hs : Finset.range d ⊆ Finset.range n := Finset.range_mono hd
  rw [← Finset.sum_subset (f := fun i => ((i+1 : ℕ) : ℝ) *
    (l (i+1) : ℝ) * pulse (i+1) d) hs]
  · apply Finset.sum_congr rfl
    intro i hi
    have hle : i+1 ≤ d := Finset.mem_range.mp hi
    by_cases hm : i+1 ∣ d
    · rw [ite_eq_left ⟨Nat.succ_pos _, hm⟩, pulse, ite_eq_left ⟨hle, hm⟩]
      ring
    · simp [pulse, hm]
  · intro i _ hi
    rw [pulse_short (Nat.lt_succ_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi))), mul_zero]

end EPR.PBW.Count
end
end

section
/- Counting occurrences of a fixed PBW letter.  Insertion into a sorted
   word is allowed whenever the degree is even or that letter is absent. -/
noncomputable section
open scoped Classical
namespace EPR.PBW.Count
variable {l : ℕ → ℕ} {n : ℕ} {a : Letter l} {s : List (Letter l)}

def allowed (a : Letter l) (s : List (Letter l)) : Prop :=
  Even (degree a) ∨ a ∉ s

theorem insert_order (ho : Ordered s) (ha : allowed a s) :
    Ordered (s.orderedInsert (· ≤ ·) a) := by
  induction s with
  | nil => simp [Ordered]
  | cons b s ih =>
    obtain ⟨hb,hs⟩ := ordered_cons.mp ho
    rw [List.orderedInsert_cons]
    split
    next hab =>
      have h : before a b := by
        rcases lt_or_eq_of_le hab with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, Or.resolve_right ha (fun hn => hn (List.mem_cons.mpr (.inl heq)))⟩
      refine ordered_cons.mpr ⟨?_,ho⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact h
      · exact before_trans h (hb _ hc)
    next hab =>
      have ha' : allowed a s := Or.imp_right
        (fun h hm => h (List.mem_cons_of_mem _ hm)) ha
      refine ordered_cons.mpr ⟨?_, ih hs ha'⟩
      intro c hc
      rw [List.mem_orderedInsert] at hc
      rcases hc with rfl|hc
      · exact Or.inl (lt_of_not_ge hab)
      · exact hb _ hc

theorem odd_once (ho : Ordered s) (ha : ¬Even (degree a)) (hm : a ∈ s) :
    s.count a = 1 := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil hm)
  | cons b s ih =>
    obtain ⟨hb,hs⟩ := ordered_cons.mp ho
    by_cases h : b = a
    · subst b
      have hn : a ∉ s := by
        intro ht
        rcases hb a ht with hlt|he
        · exact lt_irrefl _ hlt
        · exact ha he.2
      rw [List.count_cons_self, List.count_eq_zero_of_not_mem hn]
    · have ht := ih hs ((List.mem_cons.mp hm).resolve_left (Ne.symm h))
      simp [h, ht]

theorem erase_allowed (ho : Ordered s) (hm : a ∈ s) : allowed a (s.erase a) := by
  by_cases h : Even (degree a)
  · exact Or.inl h
  · right
    rw [← List.count_pos_iff, List.count_erase_self, odd_once ho h hm]
    decide

theorem weight_erase (hm : a ∈ s) : weight s = degree a + weight (s.erase a) := by
  rw [← weight_cons]
  exact ((List.perm_cons_erase hm).map degree).sum_eq

theorem degree_le (hm : a ∈ s) : degree a ≤ weight s := by
  rw [weight_erase hm]; exact Nat.le_add_right _ _

def put (a : Letter l) (s : Sorted l n) (h : allowed a s.val) : Sorted l (degree a + n) :=
  ⟨s.val.orderedInsert (· ≤ ·) a, insert_order s.property.1 h,
    (show weight _ = weight (a :: s.val) from
      ((List.perm_orderedInsert (· ≤ ·) a s.val).map degree).sum_eq).trans
        (by rw [weight_cons, s.property.2])⟩

def remove (a : Letter l) (s : Sorted l (degree a + n)) (h : a ∈ s.val) : Sorted l n :=
  ⟨s.val.erase a, List.Pairwise.erase _ s.property.1,
    Nat.add_left_cancel ((weight_erase h).symm.trans s.property.2)⟩

theorem put_has (s : Sorted l n) (h : allowed a s.val) : a ∈ (put a s h).val := by
  change a ∈ s.val.orderedInsert (· ≤ ·) a
  simp

theorem remove_ok (s : Sorted l (degree a + n)) (h : a ∈ s.val) :
    allowed a (remove a s h).val := erase_allowed s.property.1 h

theorem remove_put (s : Sorted l n) (h : allowed a s.val) :
    remove a (put a s h) (put_has _ h) = s :=
  Subtype.ext (List.erase_orderedInsert (r := (· ≤ ·)) a s.val)

theorem put_remove (s : Sorted l (degree a + n)) (h : a ∈ s.val) :
    put a (remove a s h) (remove_ok _ h) = s :=
  Subtype.ext (List.orderedInsert_erase (r := (· ≤ ·)) a s.val h
    (List.Pairwise.imp before_le s.property.1))

theorem put_count (s : Sorted l n) (h : allowed a s.val) :
    (put a s h).val.count a = s.val.count a + 1 := by
  change (s.val.orderedInsert (· ≤ ·) a).count a = _
  exact ((List.perm_orderedInsert (· ≤ ·) a s.val).count_eq a).trans List.count_cons_self

theorem letter_sign {s : List (Letter l)} (ho : Ordered s) (a : Letter l) :
    (if allowed a s then (s.count a : ℝ) + 1 else 0) =
      1 + (-1 : ℝ) ^ degree a * (s.count a : ℝ) := by
  by_cases he : Even (degree a)
  · rw [ite_eq_left (show allowed a s from Or.inl he), he.neg_one_pow, one_mul, add_comm]
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]
  by_cases hm : a ∈ s
  · have h : ¬allowed a s := fun h => (h.resolve_left he) hm
    rw [ite_eq_right h, odd_once ho he hm]; norm_num
  · rw [ite_eq_left (show allowed a s from Or.inr hm), List.count_eq_zero_of_not_mem hm]
    norm_num

end EPR.PBW.Count
end
end

section
/- Summed occurrences of a fixed letter satisfy a first-order recurrence.
   No division is needed, since insertion has an explicit inverse. -/
noncomputable section
open scoped Classical
namespace EPR.PBW.Count
variable {l : ℕ → ℕ} [∀ n, Fintype (Sorted l n)]

def hits (a : Letter l) (n : ℕ) : ℝ :=
  ∑ s : Sorted l n, (s.val.count a : ℝ)

theorem hits_short (a : Letter l) {n : ℕ} (h : n < degree a) : hits a n = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  have hn : a ∉ s.val := fun ha => h.not_ge ((degree_le ha).trans_eq s.property.2)
  rw [List.count_eq_zero_of_not_mem hn, Nat.cast_zero]

theorem count_by_put (a : Letter l) (n : ℕ) :
    (∑ s : Sorted l n with allowed a s.val, ((s.val.count a : ℝ) + 1)) =
      ∑ t : Sorted l (degree a + n) with a ∈ t.val, (t.val.count a : ℝ) := by
  refine Finset.sum_bij' (fun s h => put a s (Finset.mem_filter.mp h).2)
    (fun t h => remove a t (Finset.mem_filter.mp h).2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,put_has s (Finset.mem_filter.mp hs).2⟩
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,remove_ok t (Finset.mem_filter.mp ht).2⟩
  · intro s hs
    exact remove_put s (Finset.mem_filter.mp hs).2
  · intro t ht
    exact put_remove t (Finset.mem_filter.mp ht).2
  · intro s hs
    rw [put_count, Nat.cast_add, Nat.cast_one]

theorem hits_step (a : Letter l) (n : ℕ) :
    hits a (degree a + n) =
      Nat.card (Sorted l n) + (-1 : ℝ) ^ degree a * hits a n := by
  have he := count_by_put a n
  rw [Finset.sum_filter_of_ne (s := Finset.univ) (p := fun t : Sorted l (degree a + n) => a ∈ t.val)
    (fun t _ hn => by
      by_contra h
      exact hn (by rw [List.count_eq_zero_of_not_mem h, Nat.cast_zero])), Finset.sum_filter] at he
  have hsum : hits a (degree a + n) = ∑ s : Sorted l n,
      (1 + (-1 : ℝ) ^ degree a * (s.val.count a : ℝ)) := by
    refine he.symm.trans (Finset.sum_congr rfl ?_)
    intro s _
    exact letter_sign s.property.1 a
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [hits, Nat.card_eq_fintype_card]

end EPR.PBW.Count
end
end

section
/- In a word of weight n, all occurrences are accounted for by the
   n finite alphabets of degrees 1,...,n.  We sum their contributions
   before exchanging the two finite summations. -/
noncomputable section
namespace EPR.PBW.Count
variable {l : ℕ → ℕ} {n : ℕ}

def atom (l : ℕ → ℕ) (j : ℕ) (i : Fin (l (j+1))) : Letter l := toLex ⟨j,i⟩

theorem atom_inj (l : ℕ → ℕ) (j : ℕ) : Function.Injective (atom l j) := by
  intro i k h
  have he : (⟨j,i⟩ : Σ j : ℕ, Fin (l (j+1))) = ⟨j,k⟩ := h
  exact eq_of_heq (Sigma.mk.inj he).2

theorem atom_weight (a : Letter l) (h : degree a ≤ n) :
    (∑ j ∈ Finset.range n, ∑ i : Fin (l (j+1)),
      ((j+1 : ℕ) : ℝ) * (if a = atom l j i then 1 else 0)) = degree a := by
  rw [Finset.sum_eq_single a.fst]
  · rw [Finset.sum_eq_single a.snd]
    · rw [ite_eq_left (show a = atom l a.fst a.snd from rfl), mul_one]; rfl
    · intro i _ hi
      have hn : a ≠ atom l a.fst i :=
        fun e => hi ((atom_inj l a.fst) (show atom l a.fst i = atom l a.fst a.snd from e.symm))
      rw [ite_eq_right hn, mul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    have hn : a ≠ atom l j i := fun h' => hj (congrArg (fun b : Letter l => b.fst) h'.symm)
    rw [ite_eq_right hn, mul_zero]
  · exact fun hn => (hn (Finset.mem_range.mpr h)).elim

theorem word_weight (s : List (Letter l)) (h : weight s ≤ n) :
    (∑ j ∈ Finset.range n, ∑ i : Fin (l (j+1)),
      ((j+1 : ℕ) : ℝ) * (s.count (atom l j i) : ℝ)) = weight s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [weight_cons] at h ⊢
    have h₁ : degree a ≤ n := (Nat.le_add_right _ _).trans h
    have h₂ : weight s ≤ n := (Nat.le_add_left _ _).trans h
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_add, Finset.sum_add_distrib]
    have e₁ := atom_weight a h₁
    have e₂ := ih h₂
    simp only [Nat.cast_add, Nat.cast_one] at e₁ e₂
    rw [e₂, e₁, add_comm]

variable [∀ n, Fintype (Sorted l n)]

theorem sum_hits (n : ℕ) :
    (n : ℝ) * Nat.card (Sorted l n) = ∑ j ∈ Finset.range n, ∑ i : Fin (l (j+1)),
      ((j+1 : ℕ) : ℝ) * hits (atom l j i) n := by
  have he : (n : ℝ) * Nat.card (Sorted l n) = ∑ _s : Sorted l n, (n : ℝ) := by
    simp [Nat.card_eq_fintype_card, mul_comm]
  rw [he]
  simp only [hits, Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.range n)]
  apply Finset.sum_congr rfl
  intro s _
  exact (congrArg Nat.cast s.property.2.symm).trans (word_weight s.val s.property.2.le).symm

end EPR.PBW.Count
end
end

section
/- Summing the single-letter recurrence by degree gives the logarithmic
   derivative identity, coefficient by coefficient in real numbers. -/
noncomputable section
namespace EPR.PBW
namespace Count
variable {l u : ℕ → ℕ} [∀ n, Fintype (Sorted l n)]

theorem hits_eq (hu : ∀ n, u n = Nat.card (Sorted l n)) (a : Letter l) (n : ℕ) :
    hits a n = pulseSum u (degree a) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < degree a
    · rw [hits_short a h, pulseSum_short u h]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [hits_step, pulseSum_step u (degree_pos a), hu m, ih m (Nat.lt_add_of_pos_left (degree_pos a))]

theorem degree_hits (hu : ∀ n, u n = Nat.card (Sorted l n)) (j n : ℕ) :
    (∑ i : Fin (l (j+1)), ((j+1 : ℕ) : ℝ) * hits (atom l j i) n) =
      ∑ d ∈ Finset.range (n+1),
        ((j+1 : ℕ) : ℝ) * (l (j+1) : ℝ) * pulse (j+1) d * u (n-d) := by
  have hd (i : Fin (l (j+1))) : degree (atom l j i) = j+1 := rfl
  simp_rw [hits_eq hu, hd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pulseSum,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem assemble (hu : ∀ n, u n = Nat.card (Sorted l n)) (n : ℕ) :
    (n : ℝ) * u n = ∑ d ∈ Finset.range (n+1), ghost l d * u (n-d) := by
  rw [hu n, sum_hits]
  simp_rw [fun j => degree_hits hu j n]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_mul, ghost_pulse l (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]

end Count

theorem euler (l u : ℕ → ℕ) (hu : ∀ n, u n = Nat.card (Sorted l n))
    (hf : ∀ n, Finite (Sorted l n)) (n : ℕ) :
    (n : ℝ) * u n = ∑ d ∈ Finset.range (n+1), ghost l d * u (n-d) := by
  let inst (m : ℕ) : Fintype (Sorted l m) := @Fintype.ofFinite _ (hf m)
  exact Count.assemble hu n

end EPR.PBW
end
end
