import Conjectures.Goldbach.LiLiuRampFloor.Checks.Checked100000
import Conjectures.Goldbach.LiLiuRampFloor.Checks.Domination
import Conjectures.Goldbach.LiLiuRampFloor.Checks.Initial
import Conjectures.Goldbach.LiLiuRampFloor.Checks.Chunks
import Conjectures.Goldbach.LiLiuRampFloor.Checks.Bands

section

/-!
Interpret the numerical certificates in the original real statement.
Both conversions are checked once on arbitrary sieve blocks and tickets.
They do not evaluate any concrete row or table.
-/

namespace CentralRamp.Kernel2
noncomputable section

def Calc.Shared.toShared (G : Calc.Shared) : CentralRamp.Kernel2.Shared :=
  ⟨G.start, G.width, G.bits⟩

def Calc.Packed.toPacked (b : Calc.Packed) : Block.Packed :=
  ⟨b.A, b.B, b.K, b.inner, b.outer, b.code, b.bits⟩

private theorem remove_eq (u w : ℕ) (ts : List ℕ) :
    Calc.removeMultiples u w ts = removeMultiples u w ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Calc.removeMultiples, removeMultiples, ih]; rfl

private theorem sieve_eq (r u w : ℕ) : Calc.sieve r u w = sieve r u w :=
  remove_eq u w (rootIndices r)

theorem Calc.Shared.sound {G : Calc.Shared} {r : ℕ} (h : G.valid r) :
    G.toShared.Valid := by
  obtain ⟨hr, hu, hru, hw, hbits⟩ := h
  rw [sieve_eq] at hbits
  exact CentralRamp.Kernel2.Shared.valid_of_eq (G := G.toShared) (r := r)
    ⟨hr, hu, hru, hw⟩ hbits

private theorem compress_eq (d b n z k : ℕ) :
    Calc.compress d b n z k = compress d b n z k := by
  induction k generalizing b n z with
  | zero => rfl
  | succ k ih =>
    rw [Calc.compress, compress]
    exact ih _ _ _

private theorem histogram_eq_calc (k s u w d : ℕ) :
    Calc.histogram k s u w d = histogram k s u w d := by
  simp only [Calc.histogram, histogram, Calc.rawHistogram, rawHistogram,
    compress_eq]; rfl

private theorem words_eq_calc (b k s u d : ℕ) (ws : List ℕ) :
    Calc.words b k s u d ws = words b k s u d ws := by
  induction ws generalizing s u with
  | nil => rfl
  | cons w ws ih =>
    simp only [Calc.words, words, histogram_eq_calc, ih]; rfl

private theorem budget_eq_calc (b u : ℕ) (ws : List ℕ) :
    Calc.budget b u ws = budget b u ws := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    simp only [Calc.budget, budget, ih]; rfl

private theorem layout_iff_calc (b : Calc.Packed) (G : Calc.Shared) :
    b.layout G ↔ b.toPacked.layout G.toShared := by
  simp only [Calc.Packed.layout, Block.Packed.layout, Calc.safeWidth, safeWidth,
    budget_eq_calc]; rfl

private theorem lane_iff_calc (b : Calc.Packed) (G : Calc.Shared) (d : ℕ) :
    b.lane G d ↔ b.toPacked.lane G.toShared d := by
  simp only [Calc.Packed.lane, Block.Packed.lane, Calc.BinWindow.lowWord,
    Calc.BinWindow.highWord, BinWindow.lowWord, BinWindow.highWord, words_eq_calc]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem prices_eq_calc (bits A B K : ℕ) (lo hi : ℕ → ℕ) :
    Calc.check (Calc.dyadic bits) A B K ⟨lo, hi⟩ =
      Block.check (Block.dyadic bits) A B K ⟨lo, hi⟩ := by
  rfl

private theorem check_eq_calc (b : Calc.Packed) (G : Calc.Shared) :
    Calc.check (Calc.dyadic b.bits) b.A b.B b.K (b.extrema G) =
      Block.check (Block.dyadic b.bits) b.A b.B b.K (b.toPacked.extrema G.toShared) := by
  have hlo : (b.extrema G).lower = (b.toPacked.extrema G.toShared).lower := by
    funext d
    simp only [Calc.Packed.extrema, Block.Packed.extrema, Calc.BinWindow.lowWord,
      BinWindow.minWeight, BinWindow.lowWord, words_eq_calc]; rfl
  have hhi : (b.extrema G).upper = (b.toPacked.extrema G.toShared).upper := by
    funext d
    simp only [Calc.Packed.extrema, Block.Packed.extrema, Calc.BinWindow.highWord,
      BinWindow.maxWeight, BinWindow.highWord, words_eq_calc]; rfl
  exact (prices_eq_calc b.bits b.A b.B b.K (b.extrema G).lower
    (b.extrema G).upper).trans (by rw [hlo, hhi])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem Calc.Packed.accepts_iff (b : Calc.Packed) (G : Calc.Shared) :
    b.accepts G ↔ b.toPacked.accepts G.toShared := by
  constructor
  · rintro ⟨hl, hr, hc⟩
    exact ⟨(layout_iff_calc b G).mp hl, fun d hd => (lane_iff_calc b G d).mp (hr d hd),
      (check_eq_calc b G).symm.trans hc⟩
  · rintro ⟨hl, hr, hc⟩
    exact ⟨(layout_iff_calc b G).mpr hl, fun d hd => (lane_iff_calc b G d).mpr (hr d hd),
      (check_eq_calc b G).trans hc⟩

def goal (X : ℕ) : Prop := (1/3 : ℝ) * X ≤ total X (short X)

theorem start_span : Calc.Span goal 128 10000 :=
  fun _ hl hu he => Kernel.floor_through_10000 hl hu (Nat.even_iff.mpr he)

theorem check_rule : Calc.Rule goal := by
  intro G r b hg hb X hl hu he
  exact Block.Packed.sound (b := b.toPacked) (G := G.toShared)
    (Calc.Shared.sound hg) ((b.accepts_iff G).mp hb)
    X (Finset.mem_Icc.mpr ⟨hl, hu⟩) (Nat.even_iff.mpr he)

theorem floor_of_proved {B X : ℕ} (h : Calc.Proved B) (hl : 128 ≤ X) (hu : X ≤ B)
    (he : Even X) : (1/3 : ℝ) * X ≤ total X (short X) :=
  h goal start_span check_rule X hl hu (Nat.even_iff.mp he)

theorem floorThrough100000 {X : ℕ} (hl : 128 ≤ X) (hu : X ≤ 100000) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) :=
  floor_of_proved Calc.proved100000 hl hu he

end
end CentralRamp.Kernel2

end

section

/-!
A common initial segment works for either sign. The assembly below converts the
lightweight stripe comparisons back to the checked Packed.accepts theorem.
-/

namespace CentralRamp.Kernel2.Calc.Slide
noncomputable section

private theorem append_words (s u d : ℕ) (xs ys : List ℕ) :
    Calc.words 12 6 s u d (xs ++ ys) =
      let l := Calc.words 12 6 s u d xs
      let r := Calc.words 12 6 (s >>> xs.sum) (u+xs.sum) d ys
      (l.1+r.1, l.2+r.2) := by
  induction xs generalizing s u with
  | nil => simp [Calc.words]
  | cons w xs ih =>
    simp only [List.cons_append, List.sum_cons, Calc.words, ih, Nat.shiftRight_add, Nat.add_assoc]

private def addPair (x y : ℕ × ℕ) : ℕ × ℕ := (x.1+y.1,x.2+y.2)

/-- Compare two scans with the same increments, keeping the histogram
and the prices out of the induction proof. -/
private theorem prefix_sum (p q inc : ℕ → ℕ × ℕ) (n : ℕ)
    (hp : ∀ i, p (i+1) = addPair (p i) (inc i))
    (hz : q 0 = (0,0))
    (hq : ∀ i < n, q (i+1) = addPair (q i) (inc i)) :
    p n = addPair (p 0) (q n) := by
  induction n with
  | zero => simp [hz, addPair]
  | succ n ih =>
    rw [hp n, ih (fun i hi => hq i (by omega)), hq n (by omega)]
    simp only [addPair, Nat.add_assoc]

private theorem add_empty (x y : ℕ × ℕ) (hy : y = (0,0)) : addPair x y = x := by
  simp [hy, addPair]

private theorem cons_word (b k s u d w : ℕ) (ws : List ℕ) :
    Calc.words b k s u d (w :: ws) =
      addPair (Calc.binWeight b u w (Calc.histogram k s u w d))
        (Calc.words b k (s >>> w) (u+w) d ws) := by
  simp only [Calc.words, addPair]

private theorem singleton_word (b k s u d w : ℕ) :
    Calc.words b k s u d [w] = Calc.binWeight b u w (Calc.histogram k s u w d) :=
  (cons_word b k s u d w []).trans
    (add_empty (Calc.binWeight b u w (Calc.histogram k s u w d))
      (Calc.words b k (s >>> w) (u+w) d []) rfl)

private theorem append_bin {s u t v : ℕ} (d w : ℕ) (xs : List ℕ)
    (hs : s >>> xs.sum = t) (hu : u+xs.sum = v) :
    Calc.words 12 6 s u d (xs ++ [w]) =
      addPair (Calc.words 12 6 s u d xs)
        (Calc.binWeight 12 v w (Calc.histogram 6 t v w d)) := by
  have shift := congrArg₂ (fun x y => Calc.words 12 6 x y d [w]) hs hu
  exact (append_words s u d xs [w]).trans
    (congrArg (addPair (Calc.words 12 6 s u d xs))
      (shift.trans (singleton_word 12 6 t v d w)))

namespace Grid

private theorem widths_succ (g : Grid) (a n : ℕ) :
    g.widths a (n+1) = g.widths a n ++ [g.span (a+n)] := by
  simp only [widths, List.range_succ, List.map_append, List.map_cons, List.map_nil]

private theorem cut_sum {g : Grid} (hg : g.ordered) {a n : ℕ} (h : a+n ≤ g.count) :
    g.atCut a + (g.widths a n).sum = g.atCut (a+n) := by
  induction n with
  | zero => simp [widths]
  | succ n ih =>
    have hle := hg.2.2 (a+n) (by omega)
    rw [widths_succ, List.sum_append, List.sum_singleton, ← Nat.add_assoc, ih (by omega),
      span, Nat.add_sub_of_le hle, Nat.add_assoc]

private theorem initial {g : Grid} (hg : g.ordered) {a : ℕ} (h : a ≤ g.count) :
    g.page.start ≤ g.atCut a := by
  have hsum := cut_sum hg (a := 0) (n := a) (by omega)
  rw [Nat.zero_add] at hsum
  exact hg.1.trans (by omega)

private theorem startBits_shift {g : Grid} (hg : g.ordered) {a n : ℕ} (h : a+n ≤ g.count) :
    g.startBits a >>> (g.widths a n).sum = g.startBits (a+n) := by
  have hsum := cut_sum hg h
  have hs := initial hg (a := a) (by omega)
  unfold startBits
  rw [← Nat.shiftRight_add]
  congr 1
  omega

private theorem extend {g : Grid} (hg : g.ordered) (d a n : ℕ)
    (h : a+n ≤ g.count) :
    g.running d (a+n) = addPair (g.running d a)
      (Calc.words 12 6 (g.startBits a) (g.atCut a) d (g.widths a n)) := by
  refine prefix_sum (fun i => g.running d (a+i))
    (fun i => Calc.words 12 6 (g.startBits a) (g.atCut a) d (g.widths a i))
    (fun i => g.bin d (a+i)) n ?_ ?_ ?_
  · intro i
    exact (congrArg (g.running d) (Nat.add_assoc a i 1).symm).trans (running_succ g d (a+i))
  · rfl
  · intro i hi
    have hn : a+i ≤ g.count := by omega
    exact (congrArg (Calc.words 12 6 (g.startBits a) (g.atCut a) d) (widths_succ g a i)).trans
      (append_bin d (g.span (a+i)) (g.widths a i) (startBits_shift hg hn) (cut_sum hg hn))

theorem between_eq {g : Grid} (hg : g.ordered) (d a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ g.count) :
    g.between d a b =
      Calc.words 12 6 (g.startBits a) (g.atCut a) d (g.widths a (b-a)) := by
  have he := extend hg d a (b-a) (by omega)
  rw [Nat.add_sub_of_le hab] at he
  simp only [between, he, addPair, Nat.add_sub_cancel_left, Prod.eta]

end Grid

theorem accepts {g : Grid} {ts : List Job} {K : ℕ} (hc : certified g ts K)
    {t : Job} (ht : t ∈ ts) : (t.ticket g).accepts g.page := by
  obtain ⟨⟨hg,hp⟩,hr⟩ := hc
  have ht' : t.K ≤ K ∧ t.priced g := of_decide_eq_true (List.all_eq_true.mp hp t ht)
  obtain ⟨hk, hf, hbill⟩ := ht'
  refine Packed.accepts_of_chunks (values := t.values) ?_ hbill
  intro d hd
  rw [Nat.zero_add]
  change d < t.K+1 at hd
  have hc' := CentralRamp.Tile.Calc.run hr d (by omega)
  have hrow : t.row g d := of_decide_eq_true (List.all_eq_true.mp hc' t ht)
  obtain ⟨hi,ho⟩ := hrow hd
  obtain ⟨h1,h2,h3,h4,h5,h6,_,_⟩ := hf
  have hinside : g.between d t.leftInner t.rightInner =
      Calc.words 12 6 ((t.ticket g).inside g.page).bits (left t.B) d
        ((t.ticket g).inside g.page).widths := by
    rw [Grid.between_eq hg d t.leftInner t.rightInner h2 (by omega), Grid.startBits, h6]
    rfl
  have houtside : g.between d t.leftOuter t.rightOuter =
      Calc.words 12 6 ((t.ticket g).outside g.page).bits (left t.A) d
        ((t.ticket g).outside g.page).widths := by
    rw [Grid.between_eq hg d t.leftOuter t.rightOuter (by omega) h4, Grid.startBits, h5]
    rfl
  rw [hinside] at hi
  rw [houtside] at ho
  exact ⟨⟨fun hm hcube => CentralRamp.Tile.Calc.minFlags_sound (hi hm hcube).1,
    fun hm => CentralRamp.Tile.Calc.maxFlags_sound (ho hm).1⟩,
    fun hm hcube => (hi hm hcube).2, fun hm => (ho hm).2⟩

theorem page_valid {g : Calc.Shared} (hp : Page g) : g.toShared.Valid :=
  CentralRamp.Tile.Wide.built hp

private theorem covered {ts : List Job} {a b X : ℕ} (h : covers ts a b = true)
    (ha : a ≤ X) (hb : X ≤ b) : ∃ t ∈ ts, t.A ≤ X ∧ X ≤ t.B := by
  induction ts generalizing a with
  | nil =>
    rw [covers, decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hu : X ≤ t.B
    · exact ⟨t, List.mem_cons_self, h.1.trans ha, hu⟩
    obtain ⟨j,hj,hx⟩ := ih h.2 (by omega)
    exact ⟨j, List.mem_cons_of_mem _ hj, hx⟩

theorem floor {a b X : ℕ} (h : Section a b) (hl : a ≤ X) (hu : X ≤ b) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  obtain ⟨g,ts,K,hp,hc,hcov⟩ := h
  obtain ⟨t,ht,ha,hb⟩ := covered hcov hl hu
  exact Block.Packed.sound (b := (t.ticket g).toPacked) (G := g.page.toShared)
    (page_valid hp) (((t.ticket g).accepts_iff g.page).mp (accepts hc ht))
    X (Finset.mem_Icc.mpr ⟨ha,hb⟩) he

end
end CentralRamp.Kernel2.Calc.Slide

end
