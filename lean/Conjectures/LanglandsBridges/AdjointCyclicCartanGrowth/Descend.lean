import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RootOrder

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {a b c : L} {i : I}

private theorem above_simple (ha : Rt a) (hi : 0 < a i) : Positive a ∧ e i ≤ a := by
  have hp : Positive a := by
    rcases root_sign ha with hp | hn
    · exact hp
    · have h := hn.1 i
      rw [Pi.neg_apply] at h
      omega
  refine ⟨hp, fun j => ?_⟩
  by_cases he : i = j
  · subst j
    rw [e, ite_eq_left rfl]
    exact Int.add_one_le_of_lt hi
  · rw [e, ite_eq_right he]
    exact hp.1 j

private theorem below_simple (ha : Rt a) (hi : a i < 0) : Positive (-a) ∧ e i ≤ -a :=
  above_simple (rt_neg ha) (by rw [Pi.neg_apply]; omega)

private theorem ht_strict (hle : b ≤ a) (hne : a ≠ b) : ht b < ht a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum (fun j _ => hle j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) (Ne.symm hi)⟩

theorem std_degree {x y : Letter} (h : Std x y) (hne : x ≠ y) : degree y < degree x := by
  rcases x with a | i <;> rcases y with b | j
  · change precedes a.val b.val at h
    exact ht_strict h.1 (fun he => hne (congrArg Sum.inl (Subtype.ext he)))
  · exact (above_simple a.property (i := j) h).1.ht_pos
  · have hn := (below_simple b.property (i := i) h).1.ht_pos
    rw [ht_neg] at hn
    exact neg_pos.mp hn
  · exact False.elim h

private theorem disjoint_D (ha : Nonneg a) (hb : Nonneg b)
    (hz : ∀ i, a i * b i = 0) : D a b ≤ 0 := by
  unfold D
  rw [Finset.sum_eq_zero (fun i _ => hz i)]
  simp only [sub_eq_add_neg]
  repeat' first
    | exact le_rfl
    | exact neg_nonpos.mpr (mul_nonneg (ha _) (hb _))
    | apply add_nonpos

private theorem disjoint_ip (ha : Nonneg a) (hb : Nonneg b)
    (hd : ∀ i, 0 < a i → 0 < b i → False) : ip a b ≤ 0 := by
  have hz (i : I) : a i * b i = 0 := by
    apply mul_eq_zero.mpr
    rcases (ha i).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm (le_of_not_gt (hd i h)) (hb i))
  exact add_nonpos (disjoint_D ha hb hz)
    (disjoint_D hb ha (fun i => (mul_comm _ _).trans (hz i)))

private theorem precedes_trans (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hab : precedes a b) (hbc : precedes b c) : precedes a c := by
  refine ⟨hbc.1.trans hab.1, ?_⟩
  by_cases hcp : Nonneg c
  · exact Or.inl hcp
  right
  by_cases han : Nonneg (-a)
  · exact Or.inl han
  right
  by_cases ho : ∃ i, 0 < a i ∧ c i < 0
  · exact Or.inl ho
  right
  have hp := ((root_sign ha).resolve_right (fun h => han h.1)).1
  have hn := ((root_sign hc).resolve_left (fun h => hcp h.1)).1
  rcases root_sign hb with hp' | hn'
  · rcases hbc.2 with h | h | ⟨i, hi, hj⟩ | h
    · exact (hcp h).elim
    · exact (hp'.not_neg ⟨h, rt_ne_zero (rt_neg hb)⟩).elim
    · exact (ho ⟨i, hi.trans_le (hab.1 i), hj⟩).elim
    · have h₁ : Nonneg (a - b) := fun i => sub_nonneg.mpr (hab.1 i)
      have h₂ := disjoint_ip h₁ hn (by
        intro i hi hj
        rw [Pi.sub_apply] at hi
        rw [Pi.neg_apply] at hj
        exact ho ⟨i, (hp'.1 i).trans_lt (sub_pos.mp hi), neg_pos.mp hj⟩)
      rw [ip_neg_right, ip_sub_left] at h₂
      omega
  · rcases hab.2 with h | h | ⟨i, hi, hj⟩ | h
    · exact ((show Positive b from ⟨h, rt_ne_zero hb⟩).not_neg hn').elim
    · exact (han h).elim
    · exact (ho ⟨i, hi, (hbc.1 i).trans_lt hj⟩).elim
    · have h₁ : Nonneg (b - c) := fun i => sub_nonneg.mpr (hbc.1 i)
      have h₂ := disjoint_ip hp h₁ (by
        intro i hi hj
        rw [Pi.sub_apply] at hj
        have hi' := hn'.1 i
        rw [Pi.neg_apply] at hi'
        exact ho ⟨i, hi, (sub_pos.mp hj).trans_le (neg_nonneg.mp hi')⟩)
      rw [ip_sub_right] at h₂
      omega

theorem std_poset : Poset Std := by
  constructor
  · rintro (a | i) (b | j) (c | k) hab hbc
    · exact precedes_trans a.property b.property c.property hab hbc
    · exact lt_of_lt_of_le hbc ((show precedes a.val b.val from hab).1 k)
    · have hp := (above_simple a.property (i := j) hab).1
      have hn := (below_simple c.property (i := j) hbc).1
      refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨j, hab, hbc⟩))⟩
      intro i
      exact (neg_nonneg.mp (hn.1 i)).trans (hp.1 i)
    · exact False.elim hbc
    · exact lt_of_le_of_lt ((show precedes b.val c.val from hbc).1 i) hab
    · exact (above_simple b.property (i := k) hbc).1.not_neg
        (below_simple b.property (i := i) hab).1
    · exact False.elim hab
    · exact False.elim hab
  · intro x y hxy hyx
    by_contra hne
    exact (std_degree hxy hne).not_ge (std_degree hyx (Ne.symm hne)).le

private theorem ip_expansion (u v : L) :
    ∑ i, u i * ip (e i) v = ip u v := by
  let F : L →+ ℤ := ⟨⟨fun x => ip x v, ip_zero_left v⟩, fun x y => ip_add_left x y v⟩
  have hu : ∑ i, u i • e i = u := by
    funext j
    simp [Finset.sum_apply, e]
  have h := congrArg F hu
  rw [map_sum] at h
  change ∑ i, ip (u i • e i) v = ip u v at h
  simpa only [ip_smul_left] using h

private theorem simple_between (ha : Rt a) (hb : Rt b) (hp : Positive a) (hq : Positive b)
    (hle : b ≤ a) (hne : a ≠ b) :
    ∃ i, Rt (a - e i) ∧ Positive (a - e i) ∧ b ≤ a - e i := by
  have hd := norm_pos (a - b) (sub_ne_zero.mpr hne)
  rw [D_sub_left, D_sub_right, D_sub_right] at hd
  have hsum : 0 < ∑ i, (a - b) i * ip (e i) a := by
    rw [ip_expansion, ip, D_sub_left, D_sub_right]
    unfold Rt at ha hb
    omega
  have hex : ∃ i, b i < a i ∧ 0 < ip (e i) a := by
    by_contra! h
    apply hsum.not_ge
    apply Finset.sum_nonpos
    intro i _
    rw [Pi.sub_apply]
    rcases (hle i).eq_or_lt with hi | hi
    · rw [hi, sub_self, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) (h i hi)
  obtain ⟨i, hi, hip⟩ := hex
  have hle' : b ≤ a - e i := by
    intro j
    rw [Pi.sub_apply, e]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact le_sub_iff_add_le.mpr (Int.add_one_le_of_lt hi)
    · rw [ite_eq_right he, sub_zero]
      exact hle j
  have h₁ : a ≠ e i := by
    intro h
    rw [h, sub_self] at hle'
    exact hq.2 (le_antisymm hle' hq.1)
  have h₂ : a ≠ -e i := fun h => (pos_simple i).not_neg (h ▸ hp)
  have hu := (ip_bound (rt_e i) ha h₁ h₂).2
  have hr : Rt (a - e i) := by
    rw [rt_sub_iff ha (rt_e i), ip_comm]
    omega
  exact ⟨i, hr, ⟨fun j => (hq.1 j).trans (hle' j), rt_ne_zero hr⟩, hle'⟩

variable (P : L → Prop)
  (step : ∀ {a r : L}, Rt a → Rt r → Positive r → Rt (a - r) → P a → P (a - r))
  (opposite : ∀ {a : L}, Rt a → Positive a → P a → P (-a))

include step

private theorem same_direction (ha : Rt a) (hb : Rt b) (hp : Positive a) (hq : Positive b)
    (hle : b ≤ a) : (P a → P b) ∧ (P (-b) → P (-a)) := by
  have aux (n : ℕ) : ∀ x, Rt x → Positive x → b ≤ x → (ht x).toNat ≤ n →
      (P x → P b) ∧ (P (-b) → P (-x)) := by
    induction n with
    | zero =>
      intro x _ hx _ hn
      have h := hx.ht_pos
      omega
    | succ n ih =>
      intro x hr hx hl hn
      by_cases he : x = b
      · subst x
        exact ⟨id, id⟩
      obtain ⟨i, hr', hx', hl'⟩ := simple_between hr hb hx hq hl he
      have hn' : (ht (x - e i)).toNat ≤ n := by
        rw [ht_sub_simple]
        omega
      obtain ⟨h₁, h₂⟩ := ih _ hr' hx' hl' hn'
      refine ⟨fun h => h₁ (step hr (rt_e i) (pos_simple i) hr' h), ?_⟩
      intro h
      have he' : -(x - e i) - e i = -x := by abel
      rw [← he']
      exact step (rt_neg hr') (rt_e i) (pos_simple i) (by rw [he']; exact rt_neg hr) (h₂ h)
  exact aux _ a ha hp hle le_rfl

include opposite

private theorem precedes_descent (ha : Rt a) (hb : Rt b) (h : precedes a b) :
    P a → P b := by
  obtain ⟨hle, hpos | hneg | ⟨i, hi, hj⟩ | hip⟩ := h
  · have hp : Positive a := ⟨fun i => (hpos i).trans (hle i), rt_ne_zero ha⟩
    exact (same_direction P step ha hb hp ⟨hpos, rt_ne_zero hb⟩ hle).1
  · have hle' : -a ≤ -b := neg_le_neg hle
    have hp : Positive (-b) := ⟨fun i => (hneg i).trans (hle' i), rt_ne_zero (rt_neg hb)⟩
    simpa only [neg_neg] using
      (same_direction P step (rt_neg hb) (rt_neg ha) hp ⟨hneg, rt_ne_zero (rt_neg ha)⟩ hle').2
  · obtain ⟨hp, hia⟩ := above_simple ha hi
    obtain ⟨hn, hib⟩ := below_simple hb hj
    have h₁ := (same_direction P step ha (rt_e i) hp (pos_simple i) hia).1
    have h₂ := (same_direction P step (rt_neg hb) (rt_e i) hn (pos_simple i) hib).2
    rw [neg_neg] at h₂
    exact fun h => h₂ (opposite (rt_e i) (pos_simple i) (h₁ h))
  · by_cases he : a = b
    · rw [he]
      exact id
    have hm : b ≠ -a := by
      intro h
      rw [h, ip_neg_right, ip_self ha] at hip
      omega
    have hu := (ip_bound ha hb (Ne.symm he) hm).2
    have hr : Rt (a - b) := (rt_sub_iff ha hb).mpr (by omega)
    have hp : Positive (a - b) :=
      ⟨fun i => sub_nonneg.mpr (hle i), rt_ne_zero hr⟩
    intro hv
    have hh := step ha hr hp (by rw [sub_sub_cancel]; exact hb) hv
    rwa [sub_sub_cancel] at hh

theorem std_descend {A B : Letter} (h : Std A B) : P (bot A) → P (top B) := by
  rcases A with a | i <;> rcases B with b | j
  · exact precedes_descent P step opposite a.property b.property h
  · obtain ⟨hp, he⟩ := above_simple a.property (i := j) h
    exact (same_direction P step a.property (rt_e j) hp (pos_simple j) he).1
  · obtain ⟨hn, he⟩ := below_simple b.property (i := i) h
    have hh := (same_direction P step (rt_neg b.property) (rt_e i) hn (pos_simple i) he).2
    rw [neg_neg] at hh
    exact hh
  · exact False.elim h

end ACG
