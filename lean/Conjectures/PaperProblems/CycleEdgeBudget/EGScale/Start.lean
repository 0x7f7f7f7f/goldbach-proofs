import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Level

namespace CyclePartitionProof

/-!
A sharper terminal cutoff and depth-first multiplicity bound.
The graph lemmas and the potential are the original ones.
-/

namespace EGScale
open SimpleGraph Finset EGReview
open scoped Classical

/-- The last scale has average degree at most 2^76. -/
theorem budget_low_average {s m : ℝ} (hs : 0 ≤ s)
    (h : 2 * m ≤ 2 ^ 76 * s) : budget s m ≤ 27 * s := by
  rw [budget]
  split
  · linarith
  · rename_i hm
    have hs' : 0 < s := by
      by_contra! he
      rw [le_antisymm he hs, mul_zero] at h
      linarith
    have hq : m / s ≤ 2 ^ 75 := (div_le_iff₀ hs').mpr (by linarith)
    have hl := Real.log_le_log (div_pos (hs'.trans (lt_of_not_ge hm)) hs') hq
    rw [Real.log_pow] at hl
    norm_num at hl
    have hb : 1 + Real.log (m / s) / 2 ≤ 27 := by
      linarith only [hl, Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_right hb hs]


variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A terminal graph of low average degree costs at most 27 parts per vertex. -/
theorem parts_low_average (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 * (G.edgeFinset.card : ℝ) ≤ 2 ^ 76 * (Fintype.card V : ℝ)) :
    ∃ k : ℕ, Parts G k ∧ (k : ℝ) ≤ 27 * Fintype.card V := by
  obtain ⟨k, hk, hc⟩ := greedy_bound G
  exact ⟨k, hk, hc.trans (budget_low_average (by positivity) h)⟩

/-- The order cutoff for strong induction, including the empty graph. -/
theorem base_case (G : SimpleGraph V) [DecidableRel G.Adj] (h : Fintype.card V ≤ 2 ^ 76) :
    ∃ k : ℕ, Parts G k ∧ (k : ℝ) ≤ 27 * Fintype.card V := by
  apply parts_low_average G
  have hc : 2 * G.edgeFinset.card ≤ 2 ^ 76 * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _v : V, (2 : ℕ) ^ 76 := sum_le_sum (fun v _ => (G.degree_lt_card_verts v).le.trans h)
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  exact_mod_cast hc


/-- Apply the low-average theorem separately to all terminal boxes. -/
theorem terminal {G : SimpleGraph V} {S : Finset V}
    {Y : ℕ} {B : List (Box V)} (hb : Boxes G S Y B)
    (havg : ∀ b ∈ B, 2 * (b.2.edgeSet.ncard : ℝ) ≤ 2 ^ 76 * (b.1.card : ℝ)) :
    ∃ n : ℕ, Parts G n ∧ (n : ℝ) ≤ 27 * boxOrder B := by
  classical
  apply hb.aggregate (by norm_num)
  intro b h
  let K := b.2.induce (b.1 : Set V)
  have hc : Fintype.card (b.1 : Set V) = b.1.card := Fintype.card_coe _
  have he := card_edgeFinset_induce_of_support_subset (hb.supported b h)
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at he
  have hk : 2 * (K.edgeFinset.card : ℝ) ≤ 2 ^ 76 * (Fintype.card (b.1 : Set V) : ℝ) := by
    rw [hc, edgeFinset_card, Set.fintypeCard_eq_ncard, he]
    exact havg b h
  simpa only [hc] using parts_low_average K hk


/-- The rounded stack size is at most e / 127 times the deletion threshold. -/
theorem round_stack {T Y e : ℝ} (hT : 512 ≤ T) (he : 0 < e) (he1 : e ≤ 1)
    (hscale : 256 * T ≤ e * Y) :
    ∃ L : ℕ, 0 < L ∧ 2 * L + ⌈T⌉₊ ≤ ⌊Y⌋₊ + 1 ∧
      127 * (⌈T⌉₊ : ℝ) ≤ L * e := by
  let t := ⌈T⌉₊
  let y := ⌊Y⌋₊
  have ht : (t : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have ht' : T ≤ (t : ℝ) := Nat.le_ceil _
  have hy : Y < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgap : 254 * (t : ℝ) ≤ ((y : ℝ) - t) * e := by
    have hte : (t : ℝ) * e ≤ t := mul_le_of_le_one_right (by positivity) he1
    linarith only [hscale, hte, hT, he1, ht, mul_lt_mul_of_pos_right hy he]
  have hy' : t < y := by
    have hpos : 0 < (y : ℝ) - t :=
      pos_of_mul_pos_left (show 0 < ((y : ℝ) - t) * e by linarith) he.le
    exact_mod_cast sub_pos.mp hpos
  let L := (y - t + 1) / 2
  have hL : (y : ℝ) - t ≤ 2 * L := by
    have hnat : y ≤ 2 * L + t := by unfold L; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hnat)
  refine ⟨L, by unfold L; omega, ?_, ?_⟩
  · change 2 * L + t ≤ y + 1
    unfold L
    omega
  · change 127 * (t : ℝ) ≤ (L : ℝ) * e
    linarith only [hgap, mul_le_mul_of_nonneg_right hL he.le]

omit [Fintype V] in
/-- Rounded depth-first splitting, with all isolated vertices retained. -/
theorem split_boxes (G : SimpleGraph V) (S : Finset V) (hs : G.support ⊆ (S : Set V))
    {T Y e : ℝ} (hT : 512 ≤ T) (he : 0 < e) (he1 : e ≤ 1) (hscale : 256 * T ≤ e * Y)
    (hcy : ∀ z (c : G.Walk z z), c.IsCycle → (c.length : ℝ) < T) :
    ∃ B, Boxes G S ⌊Y⌋₊ B ∧ (boxOrder B : ℝ) ≤ (1 + 0.0079 * e) * S.card := by
  obtain ⟨L, hl, hfit, hcost⟩ := round_stack hT he he1 hscale
  have ht : 2 ≤ ⌈T⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ ⌈T⌉₊ from (by linarith : (2 : ℝ) ≤ T).trans (Nat.le_ceil _))
  have hc (z : V) (c : G.Walk z z) (h : c.IsCycle) : c.length ≤ ⌈T⌉₊ := by
    exact_mod_cast (hcy z c h).le.trans (Nat.le_ceil T)
  obtain ⟨B, hb, hsum⟩ := dfs_boxes G ht hl hfit hc S hs
  refine ⟨B, hb, ?_⟩
  have hsum' : (L : ℝ) * boxOrder B ≤ (S.card : ℝ) * ((L : ℝ) + ⌈T⌉₊) := by
    exact_mod_cast hsum
  apply (mul_le_mul_iff_right₀ (show 0 < (L : ℝ) by positivity)).mp
  linarith only [hsum', mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α := ℝ) S.card),
    show 0 ≤ (L : ℝ) * e * S.card by positivity]


theorem strip_and_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hs : G.support ⊆ (S : Set V)) {D e : ℝ}
    (hD : 0 < D) (he : 0 < e) (he1 : e ≤ 1) (hT : 512 ≤ 2 * D / e)
    (havg : 2 * (G.edgeFinset.card : ℝ) ≤ D * S.card) :
    ∃ (H : SimpleGraph V) (k : ℕ) (B : List (Box V)), H ≤ G ∧
      (k : ℝ) ≤ S.card * e / 4 ∧ Boxes H S ⌊512 * D / e ^ 2⌋₊ B ∧
      (boxOrder B : ℝ) ≤ (1 + 0.0079 * e) * S.card ∧
      Parts (G \ H) k ∧ (∀ n, Parts H n → Parts G (n + k)) := by
  obtain ⟨H, k, hle, hshort, hcost, hpaid, hlift⟩ := strip_realized G (2 * D / e)
  have hscale : 256 * (2 * D / e) ≤ e * (512 * D / e ^ 2) := by
    apply le_of_eq
    field_simp
    ring
  obtain ⟨B, hb, hsize⟩ := split_boxes H S ((support_mono hle).trans hs) hT he he1 hscale hshort
  refine ⟨H, k, B, hle, ?_, hb, hsize, hpaid, hlift⟩
  rw [← mul_div_assoc, div_le_iff₀ he] at hcost
  apply (mul_le_mul_iff_right₀ hD).mp
  linarith only [hcost, mul_le_mul_of_nonneg_right havg he.le]


/-- A direct induction closes the order and cumulative cycle costs. -/
private theorem accumulate {n e x y c d : ℝ} (hn : 0 ≤ n) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hx : x ≤ (1 + 0.016 * (1 / 2 * e)) * n)
    (hc : c ≤ 0.51 * (1 / 2 * e) * n)
    (hy : y ≤ (1 + 0.0079 * e) * x) (hd : d ≤ c + x * e / 4) :
    y ≤ (1 + 0.016 * e) * n ∧ d ≤ 0.51 * e * n := by
  have hpoly : (1 + 0.0079 * e) * (1 + 0.016 * (1 / 2 * e)) ≤ 1 + 0.016 * e := by
    linarith only [he, mul_nonneg he (sub_nonneg.mpr he1)]
  have hsmall : x ≤ 1.016 * n :=
    hx.trans (mul_le_mul_of_nonneg_right (by linarith only [he1]) hn)
  constructor
  · refine hy.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpoly hn
  · linarith only [hc, hd, mul_le_mul_of_nonneg_right hsmall he, mul_nonneg hn he]

/-- N and C are indexed by the number of completed levels. The bounds
hold at each fixed depth, also for a subtree starting inside one box. -/
theorem order_caps {n : ℝ} (hn : 0 ≤ n) {m : ℕ} (e N C : ℕ → ℝ)
    (hn0 : N 0 = n) (hc0 : C 0 = 0)
    (he : ∀ j < m, 0 ≤ e j ∧ e j ≤ 1)
    (hratio : ∀ j, j + 1 < m → e j ≤ (1 / 2) * e (j + 1))
    (hstep : ∀ j < m, N j ≤ N (j + 1) ∧
      N (j + 1) ≤ (1 + 0.0079 * e j) * N j ∧ C (j + 1) ≤ C j + N j * e j / 4)
    (j : ℕ) (hj : j < m) :
    n ≤ N (j + 1) ∧ N (j + 1) ≤ (1 + 0.016 * e j) * n ∧
      C (j + 1) ≤ 0.51 * e j * n := by
  induction j with
  | zero =>
    obtain ⟨hlo, hup, hc⟩ := hstep 0 hj
    obtain ⟨he0, he1⟩ := he 0 hj
    refine ⟨hn0.ge.trans hlo, accumulate hn he0 he1 ?_ ?_ hup hc⟩
    · rw [hn0]
      exact le_mul_of_one_le_left hn (by linarith only [he0])
    · rw [hc0]
      positivity
  | succ j ih =>
    obtain ⟨hlo, hup, hc⟩ := hstep (j + 1) hj
    obtain ⟨he0, he1⟩ := he (j + 1) hj
    obtain ⟨hnj, hnj', hcj⟩ := ih (by omega)
    have hratio' := hratio j hj
    refine ⟨hnj.trans hlo, accumulate hn he0 he1 ?_ ?_ hup hc⟩
    · exact hnj'.trans (mul_le_mul_of_nonneg_right (by linarith only [hratio']) hn)
    · exact hcj.trans (mul_le_mul_of_nonneg_right (by linarith only [hratio']) hn)

/-- The terminal cost estimate with the constants used by the stopping argument. -/
theorem total_cap {n q N C M e : ℝ} (hn : 0 ≤ n) (he : e ≤ 1)
    (hN : N ≤ (1 + 0.016 * e) * n) (hC : C ≤ 0.51 * e * n)
    (hq : q ≤ C + M + 27 * N) :
    q ≤ (0.51 + 1.016 * 27) * n + M := by
  linarith only [hN, hC, hq, mul_le_mul_of_nonneg_right he hn]


end EGScale

end CyclePartitionProof
