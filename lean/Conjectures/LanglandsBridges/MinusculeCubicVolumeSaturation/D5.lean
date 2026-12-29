import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.GeoCert

noncomputable section
open scoped Classical
namespace MCV.Geo

theorem y_available {K : Type} [Field K] {G : Subgroup (AutV K)} (ha : Available G)
    (i j : Y) (hne : i ≠ j) (hb : i ≠ bar j) (t : K) :
    ∃ g ∈ G, g (e K 0) = e K 0 ∧ (∀ v, g v (y i) = v (y i) + t * v (y j)) ∧
      ∀ r : Y, r ≠ i → ∀ v, (r = bar j → v (y (bar i)) = 0) → g v (y r) = v (y r) := by
  obtain ⟨g,hg,hrow,hs⟩ := ha _ _ (adj_pair hne hb) t
  refine ⟨g,hg,?_,hrow,?_⟩
  · funext r
    apply hs
    intro s he
    have hn : s ≠ 0 := by
      rcases shift_pair hne hb he with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,hx⟩
      · exact y_ne_zero _
      · exact y_ne_zero _
      · exact hx.1
    simp [e, hn]
  · intro r hr v hv
    apply hs
    intro s he
    rcases shift_pair hne hb he with ⟨h,_⟩ | ⟨h,rfl⟩ | ⟨hx,_⟩
    · exact (hr (y_injective h)).elim
    · exact hv (y_injective h)
    · exact (hx.2 r rfl).elim

namespace PairElim

private theorem either (i j : Y) (h : i.1.val = j.1.val) : i = j ∨ i = bar j := by
  revert i j
  decide +kernel

variable {K : Type} [Field K]

private abbrev Block (K : Type) := Y → Y → K

private def Axis (T : Block K) (j i : Y) := ∀ r, T r j ≠ 0 ↔ r = i

private def First (n : ℕ) (T : Block K) := ∀ j : Y, j.1.val < n → Axis T j j

private structure Data (P : Block K → Prop) (c : Y → K) : Prop where
  nz : ∀ i, c i ≠ 0
  symm : ∀ i, c (bar i) = c i
  orth : ∀ T, P T → ∀ j k, (∑ i, c i * T i j * T (bar i) k) ≠ 0 ↔ k = bar j
  move : ∀ T, P T → ∀ i j, i ≠ j → i ≠ bar j → ∀ t : K, ∃ U, P U ∧
    (∀ a, U i a = T i a + t * T j a) ∧
    ∀ r, r ≠ i → ∀ a, (r = bar j → T (bar i) a = 0) → U r a = T r a

variable {P : Block K → Prop} {c : Y → K} {T : Block K} {i j : Y} {n : ℕ}

private theorem Axis.zero (h : Axis T j i) {r : Y} (hr : r ≠ i) : T r j = 0 :=
  by_contra fun hm => hr ((h r).mp hm)

private theorem col_exists (d : Data P c) (hT : P T) (j : Y) : ∃ r, T r j ≠ 0 := by
  by_contra! h
  exact (d.orth T hT j (bar j)).mpr rfl (by simp [h])

private theorem paired (d : Data P c) (hT : P T) (hj : Axis T j i) (k : Y) :
    T (bar i) k ≠ 0 ↔ k = bar j := by
  have h := d.orth T hT j k
  rw [Fintype.sum_eq_single i] at h
  · rw [mul_ne_zero_iff] at h
    exact ⟨fun ht => h.mp ⟨mul_ne_zero (d.nz i) ((hj i).mpr rfl),ht⟩, fun ht => (h.mpr ht).2⟩
  · intro r hr
    rw [hj.zero hr, mul_zero, zero_mul]

private theorem first_rows (d : Data P c) (hT : P T) (hf : First n T)
    (hj : n ≤ j.1.val) {r : Y} (hr : r.1.val < n) : T r j = 0 := by
  have hp := paired d hT (hf (bar r) hr) j
  rw [bar_bar] at hp
  by_contra h
  have : j = r := hp.mp h
  subst r
  omega

private theorem single_pair [CharZero K] (d : Data P c) (hT : P T) (hp : T i j ≠ 0)
    (hzero : ∀ r : Y, r ≠ i → r ≠ bar i → T r j = 0) : Axis T j i := by
  have hsum : (∑ r, c r * T r j * T (bar r) j) = 0 := by
    by_contra hn
    exact bar_ne j ((d.orth T hT j j).mp hn).symm
  have hs : (∑ r ∈ ({i, bar i} : Finset Y), c r * T r j * T (bar r) j) = 0 := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hzero r hr.1 hr.2, mul_zero, zero_mul]
  rw [Finset.sum_pair (Ne.symm (bar_ne i)), d.symm, bar_bar] at hs
  have he : 2 * c i * T i j * T (bar i) j = 0 := by
    rw [← hs]
    ring
  have hz := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (d.nz i)) hp)
  intro r
  constructor
  · intro h
    by_contra hn
    by_cases hr : r = bar i
    · exact h (hr.symm ▸ hz)
    · exact h (hzero r hn hr)
  · rintro rfl
    exact hp

private theorem diff_rows {i j : Y} (h : i.1.val ≠ j.1.val) : i ≠ j :=
  fun he => h (congrArg (fun r : Y => r.1.val) he)

-- A row operation between two as yet untreated pairs fixes all earlier columns.
private theorem move_after (d : Data P c) (hT : P T) (hf : First n T)
    {p q : Y} (hp : n ≤ p.1.val) (hq : n ≤ q.1.val) (hne : p.1.val ≠ q.1.val) (t : K) :
    ∃ U, P U ∧ First n U ∧ (∀ a, U p a = T p a + t * T q a) ∧
      ∀ r, r ≠ p → ∀ a, (r = bar q → T (bar p) a = 0) → U r a = T r a := by
  obtain ⟨U,hU,hr,hs⟩ := d.move T hT p q (diff_rows hne) (diff_rows hne) t
  refine ⟨U,hU,?_,hr,hs⟩
  intro a ha r
  have hf' := hf a ha
  have he : U r a = T r a := by
    by_cases he : r = p
    · rw [he, hr, hf'.zero (diff_rows (show q.1.val ≠ a.1.val by omega)), mul_zero, add_zero]
    · apply hs r he a
      intro _
      exact hf'.zero (diff_rows (show p.1.val ≠ a.1.val by omega))
  rw [he]
  exact hf' r

-- Before the final pair, a spare row can always be used to create a pivot.
private theorem pivot (d : Data P c) (hT : P T) (hf : First n T) (hn : n < 4)
    (j : Y) (hj : j.1.val = n) : ∃ U, P U ∧ First n U ∧ U j j ≠ 0 := by
  by_cases h0 : T j j = 0
  · have seed : ∃ U, P U ∧ First n U ∧ ∃ r : Y, n < r.1.val ∧ U r j ≠ 0 := by
      by_cases h : ∃ r : Y, n < r.1.val ∧ T r j ≠ 0
      · exact ⟨T,hT,hf,h⟩
      · let q : Y := (4,false)
        have hq : n < q.1.val := hn
        obtain ⟨r,hr⟩ := col_exists d hT j
        have hrn : n ≤ r.1.val := by
          by_contra! he
          exact hr (first_rows d hT hf hj.ge he)
        have hr' : r.1.val ≤ n := le_of_not_gt fun he => h ⟨r,he,hr⟩
        have hq0 : T q j = 0 := by_contra fun he => h ⟨q,hq,he⟩
        obtain ⟨U,hU,hf',hu,_⟩ := move_after d hT hf hq.le hrn (by omega) 1
        refine ⟨U,hU,hf',q,hq,?_⟩
        rwa [hu, hq0, zero_add, one_mul]
    obtain ⟨U,hU,hf',r,hr,hr'⟩ := seed
    by_cases hu : U j j = 0
    · obtain ⟨W,hW,hw,he,_⟩ := move_after d hU hf' hj.ge hr.le (by omega) 1
      refine ⟨W,hW,hw,?_⟩
      rwa [he,hu,zero_add,one_mul]
    · exact ⟨U,hU,hf',hu⟩
  · exact ⟨T,hT,hf,h0⟩

-- Clear all selected later rows in the pivot column. The second row changed
-- by each operation is the pivot's partner, which is never a selected row.
private theorem clear_rows (d : Data P c) (hT : P T) (hf : First n T)
    (hi : i.1.val = n) (hp : T i j ≠ 0) (s : Finset Y) (hs : ∀ r ∈ s, n < r.1.val) :
    ∃ U, P U ∧ First n U ∧ U i j ≠ 0 ∧ (∀ r ∈ s, U r j = 0) ∧
      ∀ a, Axis T a (bar i) → Axis U a (bar i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T,hT,hf,hp,by simp,fun _ h => h⟩
  | @insert r s hrs ih =>
    have hr := hs r (Finset.mem_insert_self _ _)
    have hs' : ∀ k ∈ s, n < k.1.val := fun k hk => hs k (Finset.mem_insert_of_mem hk)
    obtain ⟨U,hU,hf',hp',hz,hkeep⟩ := ih hs'
    obtain ⟨W,hW,hw,he,he'⟩ :=
      move_after d hU hf' hr.le hi.ge (by omega) (-U r j / U i j)
    refine ⟨W,hW,hw,?_,?_,?_⟩
    · rw [he' i (diff_rows (by omega)) j (fun h => (bar_ne i h.symm).elim)]
      exact hp'
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [he,div_mul_cancel₀ _ hp',add_neg_cancel]
      · have hne : k ≠ r := fun h => hrs (h ▸ hk')
        have hk1 := hs' k hk'
        have hk2 : k ≠ bar i := diff_rows (show k.1.val ≠ i.1.val by omega)
        rw [he' k hne j (fun h => (hk2 h).elim), hz k hk']
    · intro a ha k
      have hu := hkeep a ha
      have hek : W k a = U k a := by
        by_cases h : k = r
        · rw [h, he, hu.zero (Ne.symm (bar_ne i)), mul_zero, add_zero]
        · exact he' _ h _ (fun _ => hu.zero (diff_rows (show r.1.val ≠ i.1.val by omega)))
      rw [hek]
      exact hu _

variable [CharZero K]

private theorem clear_col (d : Data P c) (hT : P T) (hf : First n T)
    (hi : i.1.val = n) (hj : j.1.val = n) (hp : T i j ≠ 0) :
    ∃ U, P U ∧ First n U ∧ Axis U j i ∧ ∀ a, Axis T a (bar i) → Axis U a (bar i) := by
  let s := Finset.univ.filter (fun r : Y => n < r.1.val)
  obtain ⟨U,hU,hu,hp',hz,hkeep⟩ :=
    clear_rows d hT hf hi hp s (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨U,hU,hu,single_pair d hU hp' ?_,hkeep⟩
  intro r hr hr'
  rcases lt_trichotomy r.1.val n with h | h | h
  · exact first_rows d hU hu hj.ge h
  · exact ((either r i (h.trans hi.symm)).elim hr hr').elim
  · exact hz r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

private theorem clear_pair (d : Data P c) (hT : P T) (hf : First n T)
    (hi : i.1.val = n) (hj : j.1.val = n) (hp : T i j ≠ 0) :
    ∃ U, P U ∧ First n U ∧ Axis U j i ∧ Axis U (bar j) (bar i) := by
  obtain ⟨U,hU,hu,hax,_⟩ := clear_col d hT hf hi hj hp
  have hb := (paired d hU hax (bar j)).mpr rfl
  obtain ⟨W,hW,hw,hay,hkeep⟩ := clear_col (i := bar i) (j := bar j) d hU hu hi hj hb
  rw [bar_bar] at hkeep
  exact ⟨W,hW,hw,hkeep _ hax,hay⟩

private theorem initial (d : Data P c) (h0 : ∃ T, P T) (n : ℕ) (hn : n ≤ 4) :
    ∃ T, P T ∧ First n T := by
  induction n with
  | zero =>
    obtain ⟨T,hT⟩ := h0
    exact ⟨T,hT,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    let j : Y := (⟨n,by omega⟩,false)
    obtain ⟨T,hT,hf⟩ := ih (by omega)
    obtain ⟨U,hU,hu,hp⟩ := pivot d hT hf (by omega) j rfl
    obtain ⟨W,hW,hw,hj,hb⟩ := clear_pair d hU hu rfl rfl hp
    refine ⟨W,hW,fun k hk => ?_⟩
    by_cases he : k.1.val < n
    · exact hw k he
    · have hkn : k.1.val = n := by omega
      rcases either k j hkn with h | h
      · rw [h]; exact hj
      · rw [h]; exact hb

end PairElim

open PairElim

/-- Reduce the five hyperbolic pairs by root operations, leaving just the
possible interchange on the last pair. -/
theorem d5_reduce {K : Type} [Field K] [CharZero K] (P : (Y → Y → K) → Prop) (c : Y → K)
    (hc : ∀ i, c i ≠ 0) (hs : ∀ i, c (bar i) = c i) (h0 : ∃ T, P T)
    (hq : ∀ T, P T → ∀ j k, (∑ i, c i * T i j * T (bar i) k) ≠ 0 ↔ k = bar j)
    (hm : ∀ T, P T → ∀ i j, i ≠ j → i ≠ bar j → ∀ t : K, ∃ T', P T' ∧
      (∀ a, T' i a = T i a + t * T j a) ∧
      ∀ r, r ≠ i → ∀ a, (r = bar j → T (bar i) a = 0) → T' r a = T r a) :
    ∃ T, P T ∧ ((∀ j i, T i j ≠ 0 ↔ i = j) ∨ (∀ j i, T i j ≠ 0 ↔ i = tailSwap j)) := by
  let d : PairElim.Data P c := ⟨hc,hs,hq,hm⟩
  obtain ⟨T,hT,hf⟩ := initial d h0 4 le_rfl
  let j : Y := (4,false)
  obtain ⟨i,hi⟩ := col_exists d hT j
  have hi4 : i.1.val = 4 := by
    have hn : ¬ i.1.val < 4 := fun h => hi (first_rows d hT hf (by decide : 4 ≤ j.1.val) h)
    omega
  obtain ⟨U,hU,hu,hj,hb⟩ := clear_pair d hT hf hi4 rfl hi
  have hall (r : Y) : r.1.val < 4 ∨ r = j ∨ r = bar j := by
    by_cases h : r.1.val < 4
    · exact Or.inl h
    · exact Or.inr (either r j (show r.1.val = 4 by omega))
  refine ⟨U,hU,?_⟩
  rcases either i j hi4 with h | h
  · subst i
    left
    intro r
    rcases hall r with hr | rfl | rfl
    · exact hu r hr
    · exact hj
    · exact hb
  · subst i
    right
    intro r
    rcases hall r with hr | h | h
    · have hn : r.1 ≠ 4 := fun he => by rw [he] at hr; exact (by decide : ¬ (4 : Fin 5).val < 4) hr
      rw [tailSwap, ite_eq_right hn]
      exact hu r hr
    · rw [h, tailSwap, ite_eq_left (show j.1 = 4 from rfl)]
      exact hj
    · rw [h, tailSwap, ite_eq_left (show (bar j).1 = 4 from rfl)]
      exact hb

end MCV.Geo
