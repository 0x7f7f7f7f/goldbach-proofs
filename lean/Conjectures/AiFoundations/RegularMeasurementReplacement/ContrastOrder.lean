import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastCoupling

/-!
在有限偏序上给每个样本两个端点。把所有互不冲突的样本放在同一个单调判定的两侧。
对任意非负权重，先把链长限制转为有界单调函数，再逐层剥去最小正值。
-/
noncomputable section
namespace ContrastOrder

open Finset
open scoped Classical

variable {A B : Type} [PartialOrder B] {s t : A → B}

/-- 前一个样本的右端点不超过另一个的左端点。端点相等也算碰撞。 -/
def clash (s t : A → B) (a b : A) := t a ≤ s b ∨ t b ≤ s a

def linkedSet (s t : A → B) (K : Finset A) :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → clash s t a b

def crosses (s t : A → B) (f : B → Prop) (a : A) := ¬ f (s a) ∧ f (t a)

theorem separate (f : B → Prop) (hf : Monotone f) {a b : A}
    (ha : crosses s t f a) (hb : crosses s t f b) : ¬clash s t a b := by
  rintro (h | h)
  · exact hb.1 (hf h ha.2)
  exact ha.1 (hf h hb.2)

/-- 任意相容族都能用同一个上集分开。 -/
theorem separator {ok : A → Prop} (h : ∀ a b, ok a → ok b → ¬clash s t a b) :
    ∃ f : B → Prop, Monotone f ∧ ∀ a, ok a → crosses s t f a := by
  refine ⟨fun x => ∃ a, ok a ∧ t a ≤ x, ?_, ?_⟩
  · rintro x y hxy ⟨a, ha, hx⟩
    exact ⟨a, ha, hx.trans hxy⟩
  intro a ha
  refine ⟨?_, a, ha, le_rfl⟩
  rintro ⟨b, hb, he⟩
  exact h b a hb ha (.inl he)

variable [Fintype A] [Fintype B]

def cutMass (s t : A → B) (w : A → ℝ) (f : B → Prop) :=
  ∑ a ∈ univ.filter (crosses s t f), w a

def tests (B : Type) [Fintype B] [PartialOrder B] : Finset (B → Prop) :=
  univ.filter Monotone

theorem tests_nonempty (B : Type) [Fintype B] [PartialOrder B] : (tests B).Nonempty :=
  ⟨fun _ => False, mem_filter.mpr ⟨mem_univ _, fun _ _ _ h => h⟩⟩

def optimum (s t : A → B) (w : A → ℝ) :=
  (tests B).sup' (tests_nonempty B) (cutMass s t w)

theorem cut_le (s t : A → B) (w : A → ℝ) {f : B → Prop} (hf : Monotone f) :
    cutMass s t w f ≤ optimum s t w :=
  le_sup' (cutMass s t w) (mem_filter.mpr ⟨mem_univ _, hf⟩)

theorem attain (s t : A → B) (w : A → ℝ) :
    ∃ f : B → Prop, Monotone f ∧ optimum s t w = cutMass s t w f := by
  obtain ⟨f, hf, he⟩ := exists_mem_eq_sup' (tests_nonempty B) (cutMass s t w)
  exact ⟨f, (mem_filter.mp hf).2, he⟩

theorem optimum_nonneg (s t : A → B) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    0 ≤ optimum s t w := by
  obtain ⟨_, _, h⟩ := attain s t w
  rw [h]
  exact sum_nonneg fun a _ => hw a

/-- 一维分层。任意有界非负单调函数的加权增量不超过最佳单调判定乘上高度。 -/
theorem layer (hst : ∀ a, s a ≤ t a) (w : A → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (H : B → ℝ) (hm : Monotone H) (h0 : ∀ b, 0 ≤ H b) (hK : ∀ b, H b ≤ K) :
    ∑ a, w a * (H (t a) - H (s a)) ≤ K * optimum s t w := by
  let U := univ.filter (fun b => 0 < H b)
  by_cases pos : U.Nonempty
  · obtain ⟨b, hb, small⟩ := exists_min_image U H pos
    have hb' := (mem_filter.mp hb).2
    let F := fun x => 0 < H x
    let R := fun x => max 0 (H x - H b)
    have mf : Monotone F := fun _ _ he h => lt_of_lt_of_le h (hm he)
    have mr : Monotone R := fun _ _ he => max_le_max le_rfl (sub_le_sub (hm he) le_rfl)
    have hbK : 0 ≤ K - H b := sub_nonneg.mpr (hK b)
    have lower (x) : 0 ≤ R x := le_max_left _ _
    have upper (x) : R x ≤ K - H b := max_le hbK (sub_le_sub (hK x) le_rfl)
    have dec : (univ.filter (fun b => 0 < R b)).card < U.card := by
      apply card_lt_card
      have sub : univ.filter (fun b => 0 < R b) ⊆ U := by
        intro y hy
        have e := (mem_filter.mp hy).2
        change 0 < max 0 (H y - H b) at e
        exact mem_filter.mpr ⟨mem_univ _, hb'.trans (sub_pos.mp (lt_max_iff.mp e |>.resolve_left (lt_irrefl _)))⟩
      exact (ssubset_iff_of_subset sub).mpr ⟨b, hb, by simp [R]⟩
    have ih := layer hst w hbK R mr lower upper
    have eq (x : B) : H x = R x + if F x then H b else 0 := by
      by_cases hx : 0 < H x
      · have le := small x (mem_filter.mpr ⟨mem_univ _, hx⟩)
        rw [ite_eq_left (show F x from hx)]
        unfold R
        rw [max_eq_right (sub_nonneg.mpr le), sub_add_cancel]
      have he : H x = 0 := le_antisymm (le_of_not_gt hx) (h0 x)
      rw [ite_eq_right (show ¬ F x from hx), add_zero]
      exact le_antisymm (he.le.trans (lower x)) (max_le (h0 x) (sub_le_self _ hb'.le))
    have each (a) : w a * (H (t a) - H (s a)) =
        w a * (R (t a) - R (s a)) + H b * (if crosses s t F a then w a else 0) := by
      have step := mf (hst a)
      conv_lhs => rw [eq (t a), eq (s a)]
      by_cases l : F (s a)
      · simp only [crosses, l, step l, not_true_eq_false, false_and, ite_false, ite_true]
        ring
      by_cases r : F (t a) <;> simp [crosses, l, r]
      ring
    simp only [each, sum_add_distrib, ← mul_sum, ← sum_filter]
    have bound := mul_le_mul_of_nonneg_left (cut_le s t w mf) hb'.le
    unfold cutMass at bound
    linarith only [ih, bound]
  have hz (b) : H b = 0 :=
    le_antisymm (le_of_not_gt fun h => pos ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩) (h0 b)
  have base : Monotone (fun _ : B => False) := fun _ _ _ h => h
  have h := cut_le s t w base
  have eq0 : cutMass s t w (fun _ => False) = 0 :=
    sum_eq_zero (fun _ ha => ((mem_filter.mp ha).2.2).elim)
  rw [eq0] at h
  simpa only [hz, sub_self, mul_zero, sum_const_zero] using mul_nonneg hk h
termination_by (univ.filter (fun b => 0 < H b)).card
decreasing_by exact dec

/-- 满足链和界的配额，可以改写为某个有界单调函数在两个端点间的增量下界。 -/
theorem chain_bound (hst : ∀ a, s a ≤ t a) {w r : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    {K : ℝ} (hk : 0 ≤ K) (collapse : ∀ a, t a ≤ s a → r a = 0)
    (cap : ∀ C, linkedSet s t C → ∑ a ∈ C, r a ≤ K) :
    ∑ a, w a * r a ≤ K * optimum s t w := by
  let Q (b : B) := univ.filter (fun C : Finset A => linkedSet s t C ∧ ∀ a ∈ C, t a ≤ b)
  have ex (b : B) : (Q b).Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [linkedSet]⟩⟩
  let value (C : Finset A) := ∑ a ∈ C, r a
  let H (b : B) := (Q b).sup' (ex b) value
  have zero (b) : 0 ≤ H b := by
    have e : ∅ ∈ Q b := mem_filter.mpr ⟨mem_univ _, by simp [linkedSet]⟩
    exact (show 0 ≤ value ∅ by simp [value]).trans (le_sup' value e)
  have top (b) : H b ≤ K :=
    sup'_le _ _ (fun C hC => cap C (mem_filter.mp hC).2.1)
  have inc : Monotone H := by
    intro b c he
    apply sup'_le
    intro C hC
    obtain ⟨l, h⟩ := (mem_filter.mp hC).2
    exact le_sup' value (mem_filter.mpr ⟨mem_univ C, l, fun a ha => (h a ha).trans he⟩)
  refine le_trans (sum_le_sum ?_) (layer hst w hk H inc zero top)
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  by_cases eq : t a ≤ s a
  · rw [collapse a eq]
    exact sub_nonneg.mpr (inc (hst a))
  obtain ⟨C, hC, hc⟩ := exists_mem_eq_sup' (ex (s a)) value
  obtain ⟨lc, tc⟩ := (mem_filter.mp hC).2
  have out : a ∉ C := fun ha => eq (tc a ha)
  have bigger : insert a C ∈ Q (t a) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro u hu v hv ne
      rcases mem_insert.mp hu with rfl | gu <;> rcases mem_insert.mp hv with rfl | gv
      · exact (ne rfl).elim
      · exact .inr (tc v gv)
      · exact .inl (tc u gu)
      exact lc u gu v gv ne
    intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact le_rfl
    exact (tc u h).trans (hst a)
  refine le_sub_iff_add_le.mpr ?_
  have hi : value (insert a C) ≤ H (t a) := le_sup' value bigger
  rw [show H (s a) = value C from hc]
  simpa only [value, sum_insert out] using hi

end ContrastOrder
