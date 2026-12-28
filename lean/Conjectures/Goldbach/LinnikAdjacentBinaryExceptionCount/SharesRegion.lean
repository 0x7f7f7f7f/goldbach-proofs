import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesLimit

/-! From rational columns to bounded measurable functions on their open admissible set.
Finite unions use inclusion-exclusion. Pointwise limits use the strict charge inequality. -/
namespace AdjacentPair.Shares
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

variable {n : ℕ}

abbrev Box (n : ℕ) := (Fin n → ℚ) × (Fin n → ℚ)

def Box.col (b : Box n) : Column := ⟨n,b.1,b.2,1⟩

def Box.good (b : Box n) : Prop := ∃ δ : ℝ, 0 < δ ∧ admitted δ b.col

def Box.inside (b : Box n) : Set (Fin n → ℝ) :=
  {x | ∀ i, (b.1 i : ℝ) < x i ∧ x i < b.2 i}

def region (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ b : Box n, b.good ∧ x ∈ b.inside}

theorem Box.isOpen_inside (b : Box n) : IsOpen b.inside := by
  simp only [inside, Set.ofPred_forall, Set.ofPred_and]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

theorem isOpen_region (n : ℕ) : IsOpen (region n) := by
  simp only [region, Set.ofPred_exists]
  refine isOpen_iUnion fun b => ?_
  by_cases hb : b.good
  · simp only [hb,true_and]
    exact b.isOpen_inside
  · simp [hb]

theorem Box.good.subbox {b c : Box n} (hb : b.good)
    (h : ∀ i, b.1 i ≤ c.1 i ∧ c.1 i < c.2 i ∧ c.2 i ≤ b.2 i) : c.good := by
  obtain ⟨δ,hδ,h₁,h₅,hb,hshort⟩ := hb
  have hs : ∀ x : Fin n → ℝ, c.col.contains x → b.col.contains x := by
    intro x hx i
    exact ⟨le_trans (Rat.cast_le.mpr (h i).1) (hx i).1,
      le_trans (hx i).2 (Rat.cast_le.mpr (h i).2.2)⟩
  refine ⟨δ,hδ,h₁,h₅,fun i => ⟨(hb i).1.trans_le (h i).1, (h i).2.1,
    (h i).2.2.trans_lt (hb i).2.2⟩, ?_⟩
  rcases hshort with hh | ⟨t, ht, ht', hh⟩
  · exact .inl fun x hx => hh x (hs x hx)
  · exact .inr ⟨t,ht,ht',fun x hx => hh x (hs x hx)⟩

def test (s : Set (Fin n → ℝ)) := s.indicator (fun _ => (1:ℝ))

theorem local_test_empty : Local (test (n := n) ∅) := by simpa [test] using (local_zero (n := n))

theorem local_test_limit {S : ℕ → Set (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (hl : ∀ m, Local (test (S m))) (h : ∀ x, ∀ᶠ m in atTop, x ∈ S m ↔ x ∈ s) :
    Local (test s) := by
  refine local_limit hl (C := 1) ?_ ?_
  · intro m x
    simp only [test, Set.indicator]
    split <;> norm_num
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [h x] with m hm
    simp [test,Set.indicator,hm]

theorem Box.good.inside {b : Box n} (hb : b.good) : Local (test b.inside) := by
  have heps : ∀ m : ℕ, ∀ i : Fin n, ∃ l h : ℚ,
      b.1 i < l ∧ l < h ∧ h < b.2 i ∧
      (l : ℝ) < b.1 i + 1/(m+1:ℝ) ∧ (b.2 i : ℝ) - 1/(m+1:ℝ) < h := by
    intro m i
    obtain ⟨_,_,_,_,hw,_⟩ := hb
    have h : (b.1 i : ℝ) < b.2 i := Rat.cast_lt.mpr (hw i).2.1
    have hp : (0:ℝ) < 1/(m+1:ℝ) := by positivity
    obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right _ hp))
    obtain ⟨y,hy,hy'⟩ := exists_rat_btwn (max_lt (lt_min_iff.mp hx').1 (sub_lt_self _ hp))
    exact ⟨x,y,Rat.cast_lt.mp hx,Rat.cast_lt.mp (max_lt_iff.mp hy).1,
      Rat.cast_lt.mp hy',(lt_min_iff.mp hx').2,(max_lt_iff.mp hy).2⟩
  choose l h hh using heps
  let c : ℕ → Box n := fun m => (l m,h m)
  refine local_test_limit (S := fun m => {x | (c m).col.contains x}) ?_ ?_
  · intro m
    obtain ⟨δ, hδ, hc⟩ := hb.subbox (c := c m)
      fun i => ⟨(hh m i).1.le,(hh m i).2.1,(hh m i).2.2.1.le⟩
    exact local_box hδ hc
  · intro x
    by_cases hx : x ∈ b.inside
    · simp only [hx, iff_true, Set.mem_ofPred_eq, Column.contains]
      change ∀ᶠ m in atTop, ∀ i : Fin n, (l m i : ℝ) ≤ x i ∧ x i ≤ h m i
      refine eventually_all.mpr fun i => ?_
      have hl := (tendsto_const_nhds (x := (b.1 i : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hu := (tendsto_const_nhds (x := (b.2 i : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at hl
      rw [sub_zero] at hu
      filter_upwards [hl.eventually (gt_mem_nhds (hx i).1), hu.eventually (lt_mem_nhds (hx i).2)]
        with m h1 h2
      exact ⟨((hh m i).2.2.2.1.trans h1).le, (h2.trans (hh m i).2.2.2.2).le⟩
    · refine Eventually.of_forall fun m => ⟨fun hm => ?_, fun hh' => (hx hh').elim⟩
      intro i
      exact ⟨(Rat.cast_lt.mpr (hh m i).1).trans_le (hm i).1,
        (hm i).2.trans_lt (Rat.cast_lt.mpr (hh m i).2.2.1)⟩

def Cell (s : Set (Fin n → ℝ)) : Prop := s = ∅ ∨ ∃ b : Box n, b.good ∧ s = b.inside

theorem Cell.local_test {s : Set (Fin n → ℝ)} (h : Cell s) : Local (test s) := by
  rcases h with rfl | ⟨b,hb,rfl⟩
  · exact local_test_empty
  · exact hb.inside

theorem Cell.inter {s t : Set (Fin n → ℝ)} (hs : Cell s) (ht : Cell t) :
    Cell (s ∩ t) := by
  rcases hs with rfl | ⟨b,hb,rfl⟩
  · exact .inl (Set.empty_inter _)
  rcases ht with rfl | ⟨c,_,rfl⟩
  · exact .inl (Set.inter_empty _)
  let d : Box n := (fun i => max (b.1 i) (c.1 i), fun i => min (b.2 i) (c.2 i))
  have he : b.inside ∩ c.inside = d.inside := by
    ext x
    simp only [Set.mem_inter_iff, Box.inside, d, Set.mem_ofPred_eq, Rat.cast_max, Rat.cast_min,
      max_lt_iff, lt_min_iff]
    simp [forall_and, and_assoc, and_left_comm]
  rw [he]
  rcases Set.eq_empty_or_nonempty d.inside with hem | ⟨x,hx⟩
  · exact .inl hem
  · exact .inr ⟨d, hb.subbox fun i => ⟨le_max_left _ _,
      Rat.cast_lt.mp ((hx i).1.trans (hx i).2), min_le_left _ _⟩, rfl⟩

theorem local_test_union {s t : Set (Fin n → ℝ)}
    (hs : Local (test s)) (ht : Local (test t)) (hi : Local (test (s ∩ t))) :
    Local (test (s ∪ t)) := by
  convert (hs.add ht).sub hi using 1
  funext x
  by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [test, Set.indicator, h, h']

theorem local_test_cells {ι : Type*} (u : Finset ι) (f : ι → Set (Fin n → ℝ))
    (hf : ∀ i ∈ u, Cell (f i)) : Local (test (⋃ i ∈ u, f i)) := by
  induction u using Finset.induction_on generalizing f with
  | empty => simpa using (local_test_empty (n := n))
  | @insert i u hi ih =>
    have hs := hf i (mem_insert_self i u)
    have hu := fun j (hj : j ∈ u) => hf j (mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert]
    refine local_test_union hs.local_test (ih f hu) ?_
    simp only [Set.inter_iUnion]
    exact ih (fun j => f i ∩ f j) (fun j hj => hs.inter (hu j hj))

theorem Box.refine {b : Box n} (hb : b.good) {x : Fin n → ℝ} (hx : x ∈ b.inside)
    {s : Set (Fin n → ℝ)} (hs : IsOpen s) (hxs : x ∈ s) :
    ∃ c : Box n, c.good ∧ x ∈ c.inside ∧ c.inside ⊆ s := by
  obtain ⟨ε,hε,hd⟩ := Metric.isOpen_iff.mp hs x hxs
  have hl : ∀ i, ∃ a : ℚ, max (b.1 i : ℝ) (x i - ε) < a ∧ (a : ℝ) < x i :=
    fun i => exists_rat_btwn (max_lt (hx i).1 (sub_lt_self _ hε))
  have hu : ∀ i, ∃ a : ℚ, x i < a ∧ (a : ℝ) < min (b.2 i : ℝ) (x i + ε) :=
    fun i => exists_rat_btwn (lt_min (hx i).2 (lt_add_of_pos_right _ hε))
  choose l hlow using hl
  choose u hupp using hu
  refine ⟨(l,u), hb.subbox (fun i => ⟨Rat.cast_le.mp (max_lt_iff.mp (hlow i).1).1.le,
    Rat.cast_lt.mp ((hlow i).2.trans (hupp i).1),Rat.cast_le.mp (lt_min_iff.mp (hupp i).2).1.le⟩),
    fun i => ⟨(hlow i).2,(hupp i).1⟩, ?_⟩
  intro y hy
  apply hd
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  have h1 : x i - ε < y i := (max_lt_iff.mp (hlow i).1).2.trans (hy i).1
  have h2 : y i < x i + ε := (hy i).2.trans (lt_min_iff.mp (hupp i).2).2
  constructor <;> linarith

theorem local_test_open {s : Set (Fin n → ℝ)} (hs : IsOpen s) :
    Local (test (s ∩ region n)) := by
  let f : Box n → Set (Fin n → ℝ) := fun b =>
    if b.good ∧ b.inside ⊆ s then b.inside else ∅
  have hf : ∀ b, Cell (f b) := by
    intro b
    unfold f
    split
    next h => exact .inr ⟨b,h.1,rfl⟩
    next => exact .inl rfl
  obtain ⟨u,hu⟩ := exists_seq_tendsto (atTop : Filter (Finset (Box n)))
  refine local_test_limit (fun m => local_test_cells (u m) f (fun b _ => hf b)) ?_
  intro x
  by_cases hx : x ∈ s ∩ region n
  · obtain ⟨b,hb,hx'⟩ := hx.2
    obtain ⟨c,hc,hy,hh⟩ := Box.refine hb hx' hs hx.1
    filter_upwards [hu.eventually (eventually_ge_atTop {c})] with m hm
    exact iff_of_true (Set.mem_iUnion₂.mpr ⟨c,hm (mem_singleton_self _),
      by simp only [f,hc,hh,and_self,ite_true]; exact hy⟩) hx
  · refine Eventually.of_forall fun m => ⟨fun hm => ?_, fun h => (hx h).elim⟩
    obtain ⟨c,_,hc⟩ := Set.mem_iUnion₂.mp hm
    unfold f at hc
    split at hc
    next h => exact ⟨h.2 hc,c,h.1,hc⟩
    next => contradiction

theorem local_test_measurable {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    Local (test (s ∩ region n)) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen t ht => exact local_test_open ht
  | compl t _ ht =>
    have hΩ : Local (test (region n)) := by
      simpa using (local_test_open (n := n) isOpen_univ)
    convert hΩ.sub ht using 1
    funext x
    by_cases h : x ∈ t <;> by_cases h' : x ∈ region n <;> simp [test, Set.indicator, h, h']
  | iUnion f hd _ hf =>
    have he (m : ℕ) : Local (test ((⋃ i ∈ range m, f i) ∩ region n)) := by
      induction m with
      | zero => simpa using (local_test_empty (n := n))
      | succ m ih =>
        rw [range_add_one, Finset.set_biUnion_insert, Set.union_inter_distrib_right]
        refine local_test_union (hf m) ih ?_
        have heq : (f m ∩ region n) ∩ ((⋃ i ∈ range m, f i) ∩ region n) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨i,hi,hix⟩ := Set.mem_iUnion₂.mp hx.2.1
          exact Set.disjoint_left.mp (hd (mem_range.mp hi).ne) hix hx.1.1
        rw [heq]
        exact local_test_empty
    refine local_test_limit he fun x => ?_
    by_cases hx : x ∈ (⋃ i, f i) ∩ region n
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.1
      filter_upwards [eventually_gt_atTop i] with m hm
      exact iff_of_true ⟨Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hm,hi⟩,hx.2⟩ hx
    · refine Eventually.of_forall fun m => ⟨fun hm => ?_, fun h => (hx h).elim⟩
      obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hm.1
      exact ⟨Set.mem_iUnion.mpr ⟨i,hi⟩,hm.2⟩

theorem local_simple (f : SimpleFunc (Fin n → ℝ) ℝ) : Local ((region n).indicator f) := by
  have h (a : ℝ) := (local_test_measurable (f.measurableSet_fiber a)).mul a
  convert local_sum (f := fun a x => a * test (f ⁻¹' {a} ∩ region n) x)
    f.range (fun a _ => h a) using 1
  funext x
  rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
  · by_cases hx : x ∈ region n <;> simp [test,Set.indicator,hx]
  · intro a _ ha
    simp [test,Set.indicator,ha.symm]

/-- A measurable column supported on the open admitted region needs no regularity
on its internal walls. Repeated approximation yields one fixed finite list. -/
theorem local_of_measurable {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (hs : ∀ x, f x ≠ 0 → x ∈ region n) : Local f := by
  let g := hm.stronglyMeasurable.approxBounded C
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  refine local_limit (fun m => local_simple (g m)) (C := C) ?_ ?_
  · intro m x
    by_cases hx : x ∈ region n
    · rw [Set.indicator_of_mem hx, ← Real.norm_eq_abs]
      exact hm.stronglyMeasurable.norm_approxBounded_le hc m x
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact hc
  · intro x
    by_cases hx : x ∈ region n
    · simp only [Set.indicator_of_mem hx]
      exact hm.stronglyMeasurable.tendsto_approxBounded_of_norm_le
        (by simpa only [Real.norm_eq_abs] using hb x)
    · have hzero : f x = 0 := by_contra fun h => hx (hs x h)
      simp only [Set.indicator_of_notMem hx, hzero]
      exact tendsto_const_nhds

def LongInside (t : Finset (Fin n)) (x : Fin n → ℝ) (δ : ℝ) : Prop :=
  let w := ∑ i, x i
  let v := ∑ i ∈ t, x i
  let j := 2 * w - 1
  let h := v - j
  5 / 9 + δ < w ∧ w + δ < 23 / 36 ∧ δ < h ∧ h + δ < 1 / 6 ∧
    v + δ < 11 / 36 ∧ j + 3 * v - 1 + δ < 1 / 9 ∧
    j + δ < w - v ∧ ∀ i ∈ t, h + δ < x i

theorem isOpen_longInside (t : Finset (Fin n)) :
    IsOpen {p : (Fin n → ℝ) × ℝ | LongInside t p.1 p.2} := by
  simp only [LongInside, Set.ofPred_and, Set.ofPred_forall]
  repeat' first
    | apply IsOpen.inter
    | apply isOpen_iInter_of_finite; intro i
  all_goals apply isOpen_lt <;> fun_prop

theorem region_of_open {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i ∧ x i < 1)
    {U : Set ((Fin n → ℝ) × ℝ)} (hu : IsOpen U) (hxu : (x,0) ∈ U)
    (h : ∀ (b : Box n) (δ : ℝ), (∀ y : Fin n → ℝ, b.col.contains y → (y,δ) ∈ U) →
      (∀ i, 0 < b.1 i ∧ b.1 i < b.2 i ∧ b.2 i < 1) → admitted δ b.col) :
    x ∈ region n := by
  obtain ⟨ε,hε,hu'⟩ := Metric.isOpen_iff.mp hu (x,0) hxu
  have hl : ∀ i, ∃ a : ℚ, max 0 (x i - ε) < a ∧ (a : ℝ) < x i :=
    fun i => exists_rat_btwn (max_lt (hx i).1 (sub_lt_self _ hε))
  have hh : ∀ i, ∃ a : ℚ, x i < a ∧ (a : ℝ) < min 1 (x i + ε) :=
    fun i => exists_rat_btwn (lt_min (hx i).2 (lt_add_of_pos_right _ hε))
  choose l hlow using hl
  choose u hupp using hh
  refine ⟨(l,u), ⟨ε/2, half_pos hε, h _ _ ?_ ?_⟩, fun i => ⟨(hlow i).2,(hupp i).1⟩⟩
  · intro y hy
    apply hu'
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, Real.dist_eq]
    refine ⟨?_, by rw [sub_zero, abs_of_pos (half_pos hε)]; linarith⟩
    intro i
    rw [Real.dist_eq, abs_lt]
    have h1 : x i - ε < y i := (max_lt_iff.mp (hlow i).1).2.trans_le (hy i).1
    have h2 : y i < x i + ε := (hy i).2.trans_lt (lt_min_iff.mp (hupp i).2).2
    constructor <;> linarith
  · intro i
    have hl' := (max_lt_iff.mp (hlow i).1).1
    have hh' := (lt_min_iff.mp (hupp i).2).1
    exact ⟨by exact_mod_cast hl', Rat.cast_lt.mp ((hlow i).2.trans (hupp i).1),
      by exact_mod_cast hh'⟩

theorem mem_region_short {x : Fin n → ℝ} (hn : 1 ≤ n) (hn' : n ≤ 5)
    (hx : ∀ i, 0 < x i ∧ x i < 1) (hw : ∑ i, x i < 5 / 9) : x ∈ region n := by
  refine region_of_open hx
    (U := {p | 2 * (∑ i, p.1 i) + p.2 < 1 + 1 / 9})
    (isOpen_lt (by fun_prop) continuous_const) (by simp only [Set.mem_ofPred_eq]; linarith) ?_
  exact fun _ _ h hh => ⟨hn,hn',hh,.inl fun y hy => (h y hy).le⟩

theorem mem_region_long {x : Fin n → ℝ} (hn : 1 ≤ n) (hn' : n ≤ 5)
    (hx : ∀ i, 0 < x i ∧ x i < 1) {t : Finset (Fin n)} (ht : t.Nonempty)
    (ht' : t ≠ univ) (hw : LongInside t x 0) : x ∈ region n := by
  refine region_of_open hx (isOpen_longInside t) hw ?_
  intro b δ h hh
  refine ⟨hn,hn',hh,.inr ⟨t, ht, ht', fun y hy => ?_⟩⟩
  obtain ⟨hw,hw',hh,hh',hv,hl,hj,hmin⟩ := h y hy
  exact ⟨hw.le,hw'.le,hh.le,hh'.le,hv.le,hl.le,hj.le, fun i hi => (hmin i hi).le⟩

end
end AdjacentPair.Shares
