import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base0
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory0
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

section
namespace ReciprocalSeed

open Finset
noncomputable section

/-- Columns are numbered from the left, rows from the bottom.
    Widths decrease up each column. Heights decrease to the right. -/
structure Grid (board : Shape) where
  r : Nat
  c : Nat
  w : Nat → Nat → ℝ
  h : Nat → Nat → ℝ
  room : 0 ≤ board.w ∧ 0 ≤ board.h
  wnon : ∀ i j, 0 ≤ w i j
  hnon : ∀ i j, 0 ≤ h i j
  wdown : ∀ i k j : Nat, i ≤ k → w k j ≤ w i j
  hdown : ∀ i j l : Nat, j ≤ l → h i l ≤ h i j
  wsum : ∑ j ∈ Ico 0 c, w 0 j ≤ board.w
  hsum : ∑ i ∈ range r, h i 0 ≤ board.h

namespace Grid
variable {board : Shape} (g : Grid board)

def fromRight (i j : Nat) := ∑ u ∈ Ico j g.c, g.w i u

def fromBase (i j : Nat) := ∑ u ∈ range i, g.h u j

def edgeX (i : Nat) : Nat → ℝ
  | 0 => 0
  | j+1 => board.w - g.fromRight (min i (g.r-1)) j

def edgeY (i j : Nat) :=
  if i ≤ g.r then g.fromBase i (j-1) else board.h

theorem right_anti {i k j l : Nat} (hi : i ≤ k) (hj : j ≤ l) :
    g.fromRight k l ≤ g.fromRight i j := by
  unfold fromRight
  refine (sum_le_sum (s:=Ico l g.c) (fun u _ => g.wdown i k u hi)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    exact mem_Ico.mpr ⟨hj.trans (mem_Ico.mp hu).1,(mem_Ico.mp hu).2⟩
  · exact fun u _ _ => g.wnon i u

theorem base_mono {i k j l : Nat} (hi : i ≤ k) (hj : l ≤ j) :
    g.fromBase i j ≤ g.fromBase k l := by
  unfold fromBase
  refine (sum_le_sum (s:=range i) (fun u _ => g.hdown u l j hj)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun u _ _ => g.hnon u l

theorem edgeX_bound (i j : Nat) : 0 ≤ g.edgeX i j ∧ g.edgeX i j ≤ board.w := by
  cases j with
  | zero => exact ⟨le_rfl,g.room.1⟩
  | succ j =>
    rw [edgeX]
    refine ⟨sub_nonneg.mpr ((g.right_anti (Nat.zero_le _) (Nat.zero_le j)).trans g.wsum),
      sub_le_self _ ?_⟩
    exact sum_nonneg fun u _ => g.wnon _ u

theorem edgeY_bound (i j : Nat) : 0 ≤ g.edgeY i j ∧ g.edgeY i j ≤ board.h := by
  unfold edgeY
  split
  · rename_i hi
    exact ⟨sum_nonneg fun u _ => g.hnon u _, (g.base_mono hi (Nat.zero_le _)).trans g.hsum⟩
  · exact ⟨g.room.2,le_rfl⟩

theorem edgeX_mono {i k j l : Nat} (hi : i ≤ k) (hj : j ≤ l) :
    g.edgeX i j ≤ g.edgeX k l := by
  cases j with
  | zero => exact (g.edgeX_bound k l).1
  | succ j =>
    cases l with
    | zero => omega
    | succ l =>
      rw [edgeX,edgeX]
      exact sub_le_sub_left (g.right_anti (min_le_min_right _ hi) (Nat.le_of_succ_le_succ hj)) _

theorem edgeY_mono {i k j l : Nat} (hi : i ≤ k) (hj : l ≤ j) :
    g.edgeY i j ≤ g.edgeY k l := by
  by_cases hk : k ≤ g.r
  · simp only [edgeY,hi.trans hk,hk,ite_true]
    exact g.base_mono hi (Nat.sub_le_sub_right hj _)
  · rw [show g.edgeY k l = board.h by simp [edgeY,hk]]
    exact (g.edgeY_bound i j).2

def stair : Stair board where
  x := g.edgeX
  y := g.edgeY
  xb := g.edgeX_bound
  yb := g.edgeY_bound
  xm := g.edgeX_mono
  ym := g.edgeY_mono

theorem edgeX_step {i j : Nat} (hi : i < g.r) (hj : j < g.c) :
    g.edgeX i (j+2) - g.edgeX i (j+1) = g.w i j := by
  have er : Ico j g.c = insert j (Ico (j+1) g.c) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  have hmem : j ∉ Ico (j+1) g.c := by simp
  rw [edgeX,edgeX,min_eq_left (show i ≤ g.r-1 by omega)]
  unfold fromRight
  rw [er,sum_insert hmem]
  ring

theorem edgeY_step {i : Nat} (j : Nat) (hi : i < g.r) :
    g.edgeY (i+1) (j+1) - g.edgeY i (j+1) = g.h i j := by
  simp only [edgeY,show i+1 ≤ g.r from hi,hi.le,Nat.add_sub_cancel,ite_true]
  unfold fromBase
  rw [sum_range_succ]
  ring

theorem block_size {i j : Nat} (hi : i < g.r) (hj : j < g.c) :
    size (g.stair.block (i,j+1)) = ⟨g.w i j,g.h i j⟩ := by
  change Shape.mk (g.edgeX i (j+2) - g.edgeX i (j+1))
    (g.edgeY (i+1) (j+1) - g.edgeY i (j+1)) = _
  rw [g.edgeX_step hi hj,g.edgeY_step j hi]

theorem left_size {i : Nat} (hi : i < g.r) :
    size (g.stair.block (i,0)) = ⟨board.w-g.fromRight i 0,g.h i 0⟩ := by
  have h0 (k : Nat) : g.edgeY k 0 = g.edgeY k 1 := rfl
  change Shape.mk (g.edgeX i 1 - g.edgeX i 0) (g.edgeY (i+1) 0 - g.edgeY i 0) = _
  rw [h0 (i+1),h0 i,g.edgeY_step 0 hi]
  simp [edgeX,min_eq_left (show i ≤ g.r-1 by omega)]

theorem top_size {j : Nat} (hr : 0 < g.r) (hj : j < g.c) :
    size (g.stair.block (g.r,j+1)) = ⟨g.w (g.r-1) j,board.h-g.fromBase g.r j⟩ := by
  have hr' : g.r-1 < g.r := by omega
  have hx (k : Nat) : g.edgeX g.r k = g.edgeX (g.r-1) k := by
    cases k <;> simp [edgeX]
  change Shape.mk (g.edgeX g.r (j+2) - g.edgeX g.r (j+1))
    (g.edgeY (g.r+1) (j+1) - g.edgeY g.r (j+1)) = _
  rw [hx (j+2),hx (j+1),g.edgeX_step hr' hj]
  simp [edgeY]

theorem seam_size {i j : Nat} (hi : i+1 < g.r) :
    size (g.stair.seam (i,j+1)) =
      ⟨g.fromRight i (j+1)-g.fromRight (i+1) (j+1),
       g.fromBase (i+1) j-g.fromBase (i+1) (j+1)⟩ := by
  have h1 : i+1 ≤ g.r-1 := by omega
  have h2 : i ≤ g.r-1 := by omega
  simp only [size,Stair.seam,stair,edgeX,edgeY,min_eq_left h1,min_eq_left h2,
    hi.le,ite_true,Nat.add_sub_cancel]
  congr 1
  ring

end Grid
end
end ReciprocalSeed
end

section
namespace ReciprocalSeed

noncomputable section

def Budget.below (q : Budget) (d : Shape) : Prop :=
  (q.w : ℝ) ≤ quantum * d.w ∧ (q.h : ℝ) ≤ quantum * d.h

def Budget.fits (q : Budget) (d : Shape) : Prop := q.below d ∨ q.below d.flip

theorem quantum_pos : (0:ℝ) < quantum := by
  exact_mod_cast (by decide : 0 < quantum)

theorem below_zero {q : Nat} {x : ℝ} (h : (q : ℝ) ≤ quantum * x) : 0 ≤ x := by
  apply nonneg_of_mul_nonneg_right ((Nat.cast_nonneg q).trans h) quantum_pos

theorem below_sub {q t : Nat} {x y : ℝ} (hq : (q : ℝ) ≤ quantum * x)
    (ht : quantum * y ≤ (t : ℝ)) (hy : y ≤ x) :
    ((q-t : Nat) : ℝ) ≤ quantum * (x-y) := by
  rcases le_total t q with h|h
  · rw [Nat.cast_sub h,mul_sub]
    exact sub_le_sub hq ht
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg quantum_pos.le (sub_nonneg.mpr hy)

theorem fits_wide {q t : Nat} {x y : ℝ} (hq : (q : ℝ) ≤ quantum * x)
    (ht : (t : ℝ) ≤ quantum * y) : (wide q t).fits ⟨x,y⟩ := by
  rcases le_total q t with h|h
  · unfold wide
    rw [max_eq_right h,min_eq_left h]
    exact Or.inr ⟨ht,hq⟩
  · unfold wide
    rw [max_eq_left h,min_eq_right h]
    exact Or.inl ⟨hq,ht⟩

theorem fits_narrow {q t : Nat} {x y : ℝ} (hq : (q : ℝ) ≤ quantum * x)
    (ht : (t : ℝ) ≤ quantum * y) : (narrow q t).fits ⟨x,y⟩ := by
  rcases le_total q t with h|h
  · unfold narrow
    rw [max_eq_right h,min_eq_left h]
    exact Or.inl ⟨hq,ht⟩
  · unfold narrow
    rw [max_eq_left h,min_eq_right h]
    exact Or.inr ⟨ht,hq⟩

theorem Budget.fits.use {q : Budget} {d : Shape} {xs : List Shape}
    (hq : q.fits d) (h : ∀ e, q.below e → Pack e xs) : Pack d xs := by
  rcases hq with hq|hq
  · exact h _ hq
  · exact (h _ hq).turn

theorem inverse_bounds {n : Nat} (hn : 0 < n) :
    (under n : ℝ) ≤ quantum * (1 / (n : ℝ)) ∧
    quantum * (1 / (n : ℝ)) ≤ (above n : ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self quantum n
  · have hx : quantum < above n * n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
    exact_mod_cast hx.le

theorem tile_w {n : Nat} (hn : 0 < n) :
    (under n : ℝ) ≤ quantum * (Shape.tile n).w ∧
    quantum * (Shape.tile n).w ≤ (above n : ℝ) := inverse_bounds hn

theorem tile_h (n : Nat) :
    (under (n+1) : ℝ) ≤ quantum * (Shape.tile n).h ∧
    quantum * (Shape.tile n).h ≤ (above (n+1) : ℝ) := by
  simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one,Shape.tile] using inverse_bounds (Nat.succ_pos n)

theorem tile_h_anti {m n : Nat} (h : m ≤ n) : (Shape.tile n).h ≤ (Shape.tile m).h := by
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (by exact_mod_cast h) _

theorem tile_w_anti {m n : Nat} (hm : 0 < m) (h : m ≤ n) :
    (Shape.tile n).w ≤ (Shape.tile m).w :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

theorem line_cast (f : Nat → Nat) (n : Nat) :
    (line f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [line]
  | succ n ih => simp only [line,Nat.cast_add,Finset.sum_range_succ,ih]

theorem scaled_bound {x y : ℝ} {s t : Nat} (hs : quantum * x ≤ (s : ℝ)) (h : s < t)
    (ht : (t : ℝ) ≤ quantum * y) : x ≤ y :=
  le_of_mul_le_mul_left (hs.trans ((Nat.cast_le.mpr h.le).trans ht)) quantum_pos

def Window.budgets (w : Window) := (List.range' w.first w.count).map w.dim

def pending (ws : List Window) := ws.flatMap Window.budgets

theorem pending_cons (w : Window) (ws : List Window) :
    pending (w::ws) = w.budgets ++ pending ws := by simp [pending]

theorem start_below : firstRoom.below primary := by
  norm_num [Budget.below,firstRoom,primary,quantum,Nat.shiftLeft_eq]

theorem flank_fits : List.Forall₂ Budget.fits flank.budgets sideGaps := by
  apply List.Forall₂.cons
  · left
    norm_num [Budget.below,flank,quantum,under,Nat.shiftLeft_eq]
  apply List.Forall₂.cons
  · right
    norm_num [Budget.below,flank,Shape.flip,quantum,under,Nat.shiftLeft_eq]
  apply List.Forall₂.cons
  · left
    norm_num [Budget.below,flank,quantum,under,Nat.shiftLeft_eq]
  exact .nil

end
end ReciprocalSeed
end

section
namespace ReciprocalSeed

theorem ordered_spec {ss : List Span} {n : Nat} (h : ordered n ss = true) :
    (∀ x ∈ ss.flatMap Span.labels, n < x ∧ x < 131072) ∧
    (ss.flatMap Span.labels).Pairwise (· ≤ ·) := by
  induction ss generalizing n with
  | nil => simp
  | cons s ss ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn,hs⟩,hu⟩,ht⟩ := h
    obtain ⟨hb,hp⟩ := ih ht
    rw [List.flatMap_cons]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · have := List.mem_range'_1.mp hx
        omega
      · have := hb x hx
        omega
    · refine List.pairwise_append.mpr ⟨List.pairwise_le_range' 1,hp,?_⟩
      intro x hx y hy
      have := List.mem_range'_1.mp hx
      have := hb y hy
      omega

theorem digit_bank {xs : List Nat} (h : ∀ x ∈ xs, x < 131072) {i : Nat} (hi : i < xs.length) :
    digit (bank xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hmod : x < 2^17 := hx
    cases i with
    | zero =>
      rw [digit,bank,Nat.mul_zero,Nat.shiftRight_zero,Nat.shiftLeft_eq]
      change (x + bank xs * 131072) % 131072 = x
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [digit,bank,show 17 * (i + 1) = 17 + 17*i by omega,Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow (x+_) 17,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt hmod,Nat.zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hi)

namespace Pattern

def regular (p : Pattern) : Prop :=
  0 < p.r ∧ 0 < p.c ∧
  (∀ i < p.r * p.c, 0 < digit p.data i) ∧
  ∀ i j, i ≤ j → j < p.r * p.c → digit p.data i ≤ digit p.data j

def numbers (p : Pattern) := (List.range (p.r*p.c)).map (digit p.data)

def label (p : Pattern) (i j : Nat) :=
  digit p.data (min (j*p.r+i) (p.r*p.c-1))

variable {p : Pattern}

theorem label_eq {i j : Nat} (hi : i < p.r) (hj : j < p.c) :
    p.label i j = p.atPos i j := by
  have h : j*p.r+i < p.r*p.c := calc
    _ < j*p.r+p.r := Nat.add_lt_add_left hi _
    _ = p.r*(j+1) := by rw [Nat.mul_succ,Nat.mul_comm j p.r]
    _ ≤ _ := Nat.mul_le_mul_left _ hj
  unfold label atPos
  rw [min_eq_left (show j*p.r+i ≤ p.r*p.c-1 by omega)]

theorem label_pos (hp : p.regular) (i j : Nat) : 0 < p.label i j := by
  have hl := Nat.mul_pos hp.1 hp.2.1
  exact hp.2.2.1 _ (by omega)

theorem label_mono (hp : p.regular) {i j k l : Nat} (hi : i ≤ k) (hj : j ≤ l) :
    p.label i j ≤ p.label k l := by
  have hl := Nat.mul_pos hp.1 hp.2.1
  have h := Nat.add_le_add (Nat.mul_le_mul_right p.r hj) hi
  unfold label
  exact hp.2.2.2 _ _ (by omega) (by omega)

theorem pos_at (hp : p.regular) {i j : Nat} (hi : i < p.r) (hj : j < p.c) :
    0 < p.atPos i j := by rw [← label_eq hi hj]; exact label_pos hp i j

end Pattern

theorem decode {q : Budget} {z : Nat} (h : gridCheck z q = true) :
    (mkPattern z).regular ∧ (mkPattern z).fits q = true ∧
    (mkPattern z).numbers = (gridRuns z).flatMap Span.labels := by
  simp only [gridCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr,hc⟩,ho⟩,hlen⟩,hf⟩ := h
  have hc' (s : Span) : s.key.1 = s.labels.length ∧ ∀ i, s.key.2.testBit i = true ↔
      i ∈ s.labels := ⟨by simp [Span.key,Span.labels],mask_spec s⟩
  rw [(total_spec Span.key Span.labels hc' _).1] at hlen
  obtain ⟨hb,hp⟩ := ordered_spec ho
  let xs := (gridRuns z).flatMap Span.labels
  have hbank {i : Nat} (hi : i < xs.length) : digit (mkPattern z).data i = xs[i] :=
    digit_bank (fun y hy => (hb y hy).2) hi
  refine ⟨⟨hr,hc,?_,?_⟩,hf,?_⟩
  · intro i hi
    rw [← hlen] at hi
    rw [hbank hi]
    exact (hb _ (List.getElem_mem hi)).1
  · intro i j hij hj
    rw [← hlen] at hj
    obtain h|rfl := Nat.lt_or_eq_of_le hij
    · rw [hbank (Nat.lt_trans h hj),hbank hj]
      exact List.pairwise_iff_getElem.mp hp i j _ _ h
    · exact Nat.le_refl _
  · rw [Pattern.numbers,← hlen]
    apply List.ext_getElem
    · simp
    · intro i _ hi
      rw [List.getElem_map,List.getElem_range,hbank hi]

end ReciprocalSeed
end

section
namespace ReciprocalSeed

open ReciprocalStrips

abbrev Place := (Nat × Nat) ⊕ (Nat × Nat)

namespace Place

def main (r k : Nat) : Place := Sum.inl (k % r,k / r + 1)

def gap (r k : Nat) : Place :=
  if k / r = 0 then Sum.inl (k % r,0)
  else if k % r = 0 then Sum.inl (r,k / r + 1)
  else Sum.inr (k % r - 1,k / r)

def serial (r : Nat) : Place → Nat
  | .inl (i,0) => i
  | .inl (i,j+1) => (if i = r then 0 else i) + r*j
  | .inr (i,j) => i+1+r*j

theorem main_serial {r : Nat} (hr : 0 < r) (k : Nat) : serial r (main r k) = k := by
  have hne := (Nat.mod_lt k hr).ne
  simp only [main,serial,hne,ite_false,Nat.mod_add_div]

theorem gap_serial (r k : Nat) : serial r (gap r k) = k := by
  have h := Nat.mod_add_div k r
  by_cases hj : k/r = 0
  · rw [hj,Nat.mul_zero,Nat.add_zero] at h
    simp only [gap,hj,ite_true,serial,h]
  by_cases hi : k % r = 0
  · rw [hi] at h
    simp only [gap,hj,hi,ite_false,ite_true,serial,h]
  · simp only [gap,hj,hi,ite_false,serial]
    omega

theorem main_ne_gap {r : Nat} (hr : 0 < r) (k l : Nat) : main r k ≠ gap r l := by
  have hne := (Nat.mod_lt k hr).ne
  unfold gap
  split
  · simp [main]
  · split <;> simp [main,hne]

theorem no_repeat {r : Nat} (hr : 0 < r) (n : Nat) :
    ((List.range n).map (main r) ++ (List.range n).map (gap r)).Nodup := by
  have hm : Function.Injective (main r) := Function.LeftInverse.injective (main_serial hr)
  have hg : Function.Injective (gap r) := Function.LeftInverse.injective (gap_serial r)
  refine List.nodup_append.mpr ⟨List.nodup_range.map hm,List.nodup_range.map hg,?_⟩
  intro a ha b hb
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
  exact main_ne_gap hr k l

end Place

namespace Stair

variable {board : Shape} (s : Stair board)

def piece : Place → Cell
  | .inl v => s.block v
  | .inr v => s.seam v

theorem piece_apart (i j : Place) (h : i ≠ j) : (s.piece i).apart (s.piece j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact s.block_apart _ _ (fun h' => h (congrArg Sum.inl h'))
    | inr j => exact s.cross i j
  | inr i =>
    cases j with
    | inl j => exact apart_symm (s.cross j i)
    | inr j => exact s.seam_apart _ _ (fun h' => h (congrArg Sum.inr h'))

theorem piece_inside (i : Place) : (s.piece i).inside board.w board.h := by
  cases i with
  | inl u => exact s.block_inside u
  | inr u => exact s.seam_inside u

theorem pieces {l : List Place} (h : l.Nodup) :
    Pack board ((l.map s.piece).map size) := by
  apply Pack.from_cells _ (List.Pairwise.map _ s.piece_apart h)
  intro d hd
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
  exact s.piece_inside i

def mainSize (r k : Nat) : Shape := size (s.piece (Place.main r k))

def gapSize (r k : Nat) : Shape := size (s.piece (Place.gap r k))

theorem pattern {r : Nat} (hr : 0 < r) (n : Nat) :
    Pack board ((List.range n).map (s.mainSize r) ++ (List.range n).map (s.gapSize r)) := by
  have hp := s.pieces (Place.no_repeat hr n)
  simp only [List.map_append,List.map_map,Function.comp_def] at hp
  exact hp

end Stair

end ReciprocalSeed
end

section
namespace ReciprocalSeed

noncomputable section

def Offers (board : Shape) (placed : List Shape) (free : List Budget) : Prop :=
  ∃ ds : List Shape, List.Forall₂ Budget.fits free ds ∧ Pack board (placed ++ ds)

theorem Offers.perm {board : Shape} {xs ys : List Shape} {free : List Budget}
    (h : Offers board xs free) (e : xs.Perm ys) : Offers board ys free := by
  obtain ⟨ds,hd,hp⟩ := h
  exact ⟨ds,hd,hp.perm (e.append_right _)⟩

theorem Offers.perm_free {board : Shape} {xs : List Shape} {free free' : List Budget}
    (h : Offers board xs free) (e : free.Perm free') : Offers board xs free' := by
  obtain ⟨ds,hd,hp⟩ := h
  obtain ⟨ds',hd',hp'⟩ := List.perm_comp_forall₂ e.symm hd
  exact ⟨ds',hd',hp.perm (hp'.symm.append_left _)⟩

theorem Offers.put {board : Shape} {xs ys : List Shape} {free free' : List Budget}
    {a : Budget} (h : Offers board xs (a :: free))
    (p : ∀ e, a.below e → Offers e ys free') :
    Offers board (xs ++ ys) (free' ++ free) := by
  obtain ⟨ds,hd,hp⟩ := h
  obtain ⟨d,ds',he,hd',rfl⟩ := List.forall₂_cons_left_iff.mp hd
  have hd : Offers d ys free' := by
    rcases he with he|he
    · exact p _ he
    · obtain ⟨cs,hc,hp'⟩ := p _ he
      exact ⟨cs,hc,hp'.turn⟩
  obtain ⟨cs,hc,hcp⟩ := hd
  refine ⟨cs ++ ds',List.rel_append hc hd',?_⟩
  simpa only [List.append_assoc] using hp.replace_at hcp

theorem range_sum (f : Nat → ℝ) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,ih,Finset.sum_range_succ]

theorem Span.tile_map (s : Span) :
    s.labels.map Shape.tile = (List.range s.count).map (fun i => Shape.tile (s.first+i)) := by
  simp only [Span.labels,List.range'_eq_map_range,List.map_map,Function.comp_def]

theorem Span.long_bound {s : Span} (hs : 0 < s.first) :
    (quantum:ℝ) * long (s.labels.map Shape.tile) ≤ runWidth s := by
  rw [s.tile_map,long,List.map_map,range_sum,Finset.mul_sum,runWidth,line_cast]
  exact Finset.sum_le_sum fun i _ => (tile_w (Nat.add_pos_left hs i)).2

theorem for_range {α β : Type} {r : α → β → Prop} {f : Nat → α} {g : Nat → β}
    {n : Nat} (h : ∀ i < n, r (f i) (g i)) :
    List.Forall₂ r ((List.range n).map f) ((List.range n).map g) := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  exact fun i hi => h i (List.mem_range.mp hi)

theorem offer_row {board : Shape} {a : Budget} {s : Span} (ha : a.below board)
    (h : 0 < s.first ∧ above (s.first+1) < a.h ∧ runWidth s < a.w) :
    Offers board (s.labels.map Shape.tile) (Window.budgets ⟨0,s.count+1,rowGaps s a⟩) := by
  rcases h with ⟨hs,hy,hx⟩
  have hw := scaled_bound (Span.long_bound hs) hx ha.1
  have hh : (Shape.tile s.first).h ≤ board.h := scaled_bound (tile_h _).2 hy ha.2
  have ht (n : Nat) (hn : s.first ≤ n) : (Shape.tile n).h ≤ board.h :=
    (tile_h_anti hn).trans hh
  let xs := s.labels.map Shape.tile
  have inside (d : Shape) (hd : d ∈ xs) : 0 ≤ d.w ∧ 0 ≤ d.h ∧ d.h ≤ board.h := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    have hsn := (List.mem_range'_1.mp hn).1
    exact ⟨below_zero (tile_w (hs.trans_le hsn)).1,below_zero (tile_h n).1,ht n hsn⟩
  refine ⟨xs.map (over board.h) ++ [⟨board.w-long xs,board.h⟩],?_,?_⟩
  · simp only [Window.budgets,← List.range_eq_range',List.range_succ,List.map_append,
      List.map_singleton]
    apply List.rel_append
    · unfold xs
      rw [s.tile_map,List.map_map]
      apply for_range
      intro i hi
      simp only [rowGaps,hi,ite_true]
      exact fits_wide (tile_w (Nat.add_pos_left hs i)).1
        (below_sub ha.2 (tile_h _).2 (ht _ (Nat.le_add_right _ _)))
    · apply List.Forall₂.cons _ .nil
      simp only [rowGaps,Nat.lt_irrefl,ite_false]
      exact fits_wide (below_sub ha.1 (Span.long_bound hs) hw) ha.2
  · rw [← List.append_assoc]
    exact pack_row board xs inside hw (below_zero ha.2)

end
end ReciprocalSeed
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Moments Finset

structure Interval where
  lo : Nat
  hi : Nat

def Interval.holds (z : Interval) (x : ℝ) : Prop :=
  (z.lo:ℝ) ≤ quantum*x ∧ quantum*x ≤ (z.hi:ℝ)

def Interval.increase (u v : Interval) : Interval := ⟨u.lo+v.lo,u.hi+v.hi⟩

def Interval.decrease (u v : Interval) : Interval := ⟨u.lo-v.hi,u.hi-v.lo⟩

def enclose (num den : Nat) : Interval :=
  ⟨quantum*num/den,(quantum*num-1)/den+1⟩

def summandBound (s m d t : Nat) : Interval :=
  let v := d*d*(m*m-1)
  let u := 10*m*s*(3*s*s+v)
  let k := m*v*d*d*(3*m*m-7)
  enclose (u*t+k) (15*s*s*s*s*t)

def harmonic (a m d : Nat) : Interval :=
  if m = 1 then enclose 1 a
  else
    let b := a+d*(m-1)
    let s := a+b
    ⟨(summandBound s m d b).lo,(summandBound s m d a).hi⟩

theorem enclose_holds (num : Nat) {den : Nat} (hd : 0 < den) :
    (enclose num den).holds ((num:ℝ)/den) := by
  have he : quantum * num ≤ ((quantum*num-1)/den+1) * den := by
    have := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((quantum*num-1)/den))
    rw [Nat.succ_eq_add_one] at this
    omega
  have hp : (0:ℝ) < den := by exact_mod_cast hd
  unfold Interval.holds enclose
  rw [← mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (quantum*num) den
  · exact_mod_cast he

theorem Interval.holds.increase {u v : Interval} {x y : ℝ} (hu : u.holds x)
    (hv : v.holds y) : (u.increase v).holds (x+y) := by
  simp only [Interval.holds,Interval.increase,Nat.cast_add,mul_add]
  exact ⟨add_le_add hu.1 hv.1,add_le_add hu.2 hv.2⟩

theorem Interval.holds.decrease {u v : Interval} {x y : ℝ} (hu : u.holds x)
    (hv : v.holds y) (h : v.hi < u.lo) : (u.decrease v).holds (x-y) := by
  have hxy := scaled_bound hv.2 h hu.1
  have ht : (v.lo:ℝ) ≤ u.hi := hv.1.trans
    ((mul_le_mul_of_nonneg_left hxy quantum_pos.le).trans hu.2)
  refine ⟨below_sub hu.1 hv.2 hxy,?_⟩
  simp only [Interval.decrease,Nat.cast_sub (Nat.cast_le.mp ht),mul_sub]
  exact sub_le_sub hu.2 hv.1

theorem summandBound_holds {s m t : Nat} (hs : 0 < s) (hm : 2 ≤ m) (ht : 0 < t) (d : Nat) :
    (summandBound s m d t).holds (center s d m + rem s d t m) := by
  have h₂ : 1 ≤ m*m := by have := Nat.mul_le_mul hm hm; omega
  have h₇ : 7 ≤ 3*m*m := by
    rw [Nat.mul_assoc]
    have := Nat.mul_le_mul hm hm
    omega
  unfold summandBound
  dsimp only
  have h := enclose_holds
    (10*m*s*(3*s*s+d*d*(m*m-1))*t+m*(d*d*(m*m-1))*d*d*(3*m*m-7))
    (show 0 < 15*s*s*s*s*t by positivity)
  refine Eq.mp (congrArg (Interval.holds _) ?_) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₂,Nat.cast_sub h₇,Nat.cast_ofNat,
    Nat.cast_one,center,rem]
  field_simp
  ring

theorem harmonic_holds {a m : Nat} (ha : 0 < a) (hm : 0 < m) (d : Nat) :
    (harmonic a m d).holds (∑ i ∈ range m, 1/((a:ℝ)+(d:ℝ)*i)) := by
  by_cases he : m = 1
  · subst m
    simpa only [harmonic,ite_true,sum_range_one,Nat.cast_zero,mul_zero,add_zero,Nat.cast_one]
      using enclose_holds 1 ha
  let b := a+d*(m-1)
  let s := a+b
  have hb : 0 < b := Nat.add_pos_left ha _
  have hs : 0 < s := Nat.add_pos_left ha _
  have h₂ : 2 ≤ m := by omega
  have hlo := summandBound_holds hs h₂ hb d
  have hhi := summandBound_holds hs h₂ ha d
  have hx := harmonic_bounds a b d s m (by positivity) (by positivity)
    (by rw [show b = a+d*(m-1) by rfl,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one])
    (by rw [show s = a+b by rfl,Nat.cast_add])
  simp only [harmonic,he,ite_false]
  exact ⟨hlo.1.trans (mul_le_mul_of_nonneg_left hx.1 quantum_pos.le),
    (mul_le_mul_of_nonneg_left hx.2 quantum_pos.le).trans hhi.2⟩

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed

open Finset
noncomputable section

def Shape.area (a : Shape) := a.w*a.h

def mass (xs : List Shape) := (xs.map Shape.area).sum

theorem mass_cons (a : Shape) (xs : List Shape) :
    mass (a::xs) = a.area + mass xs := by simp [mass]

theorem mass_append (xs ys : List Shape) : mass (xs ++ ys) = mass xs + mass ys :=
  by simp [mass]

theorem mass_perm {xs ys : List Shape} (h : xs.Perm ys) : mass xs = mass ys :=
  (h.map Shape.area).sum_eq

theorem mass_span {a : Nat} (ha : 0 < a) (n : Nat) :
    mass ((List.range' a n).map Shape.tile) = 1/(a : ℝ) - 1/(a+n:ℝ) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.range'_concat,List.map_append,List.map_singleton,mass_append,ih]
    have hap : (0:ℝ) < a := by exact_mod_cast ha
    simp only [mass,List.map_singleton,List.sum_singleton,Shape.area,Shape.tile,Nat.one_mul,
      Nat.cast_add,Nat.cast_succ]
    field_simp
    ring

theorem starter_mass :
    mass (((List.range' 1 9).map Shape.tile) ++ primary :: sideGaps) = unitBoard.area := by
  rw [mass_append,mass_span (by decide)]
  norm_num [mass,Shape.area,sideGaps,primary,unitBoard]

theorem over_mass (xs : List Shape) (h : ℝ) :
    mass xs + mass (xs.map (over h)) = long xs*h := by
  induction xs with
  | nil => simp [mass,long]
  | cons a xs ih =>
    have he : long (a::xs) = a.w + long xs := by simp [long]
    rw [List.map_cons,mass_cons,mass_cons,he,add_add_add_comm,ih]
    simp only [over,Shape.area]
    ring

theorem row_mass (d : Shape) (xs : List Shape) :
    mass (xs ++ (xs.map (over d.h) ++ [⟨d.w-long xs,d.h⟩])) = d.area := by
  rw [mass_append,mass_append,← add_assoc,over_mass]
  simp only [mass,List.map_singleton,List.sum_singleton,Shape.area]
  ring

theorem flat_columns {r : Nat} (hr : 0 < r) (c : Nat) (f : Nat → Nat → ℝ) :
    ∑ k ∈ range (r*c), f (k % r) (k/r) = ∑ j ∈ range c, ∑ i ∈ range r, f i j := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.add_comm (r*c),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',
      Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt hi',Nat.zero_add]

theorem range_tel (n : Nat) (f : Nat → ℝ) :
    ∑ i ∈ range n, (f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    ring

end
end ReciprocalSeed
end

section
namespace ReciprocalSeed

theorem find_split {ws tail : List Window} {skip : Nat} {a : Budget}
    (h : findParent skip ws = some (a,tail)) :
    ∃ before : List Budget, before.length = skip ∧
      pending ws = before ++ a :: pending tail := by
  induction ws generalizing skip with
  | nil => simp [findParent] at h
  | cons w ws ih =>
    rw [findParent] at h
    split at h
    · rename_i hs
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨(List.range' w.first skip).map w.dim,by simp,?_⟩
      rw [pending_cons,pending_cons]
      simp only [Window.budgets]
      have hr : List.range' w.first w.count =
          List.range' w.first skip ++ List.range' (w.first+skip) (w.count-(skip+1)+1) := by
        rw [List.range'_append_1,show skip+(w.count-(skip+1)+1) = w.count by omega]
      rw [hr,List.range'_succ,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
    · rename_i hs
      obtain ⟨t,ht,he⟩ := ih h
      refine ⟨w.budgets ++ t,?_,?_⟩
      · simp only [Window.budgets,List.length_append,List.length_map,List.length_range',ht]
        omega
      · rw [pending_cons,he,List.append_assoc]

theorem find_order {ws tail : List Window} {skip : Nat} {a : Budget}
    (h : findParent skip ws = some (a,tail)) :
    (pending ws).Perm (a :: (pending tail ++ (pending ws).take skip)) := by
  obtain ⟨t,ht,he⟩ := find_split h
  rw [he,List.take_left' ht]
  exact List.perm_append_comm

noncomputable section

def remains (ws : List Window) : List Row → List Budget
  | [] => pending ws
  | r::rs =>
    match addRow r ws with
    | none => []
    | some fresh => remains fresh rs ++ (pending ws).take r.skip

def rowTiles (rs : List Row) : List Shape :=
  ((rs.map Row.span).flatMap Span.labels).map Shape.tile

theorem batch_correct {ws out : List Window} {board : Shape} {xs : List Shape}
    {rs : List Row} {acc : List Budget} (hp : Offers board xs (pending ws ++ acc))
    (h : batch ws rs = some out) :
    Offers board (xs ++ rowTiles rs) (remains ws rs ++ acc) := by
  induction rs generalizing ws xs acc with
  | nil => simpa [rowTiles,remains] using hp
  | cons r rs ih =>
    rw [batch] at h
    cases e : addRow r ws with
    | none => simp [e] at h
    | some fresh =>
      simp only [e] at h
      rw [remains,e]
      simp only [rowTiles,List.map_cons,List.flatMap_cons,List.map_append]
      rw [← List.append_assoc,List.append_assoc (remains fresh rs)]
      apply ih _ h
      unfold addRow at e
      cases hf : findParent r.skip ws with
      | none => simp [hf] at e
      | some p =>
        obtain ⟨a,tail⟩ := p
        simp only [hf] at e
        split at e
        · rename_i he
          obtain rfl := Option.some.inj e
          have hk := hp.perm_free ((find_order hf).append_right acc)
          rw [List.cons_append] at hk
          have hy := hk.put (fun _ hb => offer_row hb he)
          rw [pending_cons]
          simpa only [List.append_assoc] using hy
        · contradiction

theorem batch_append {ws mid : List Window} {rs : List Row}
    (h : batch ws rs = some mid) (ys : List Row) :
    batch ws (rs ++ ys) = batch mid ys := by
  induction rs generalizing ws with
  | nil =>
    simp [batch] at h
    rw [h,List.nil_append]
  | cons r rs ih =>
    simp only [List.cons_append,batch] at h ⊢
    split at h
    · contradiction
    · exact ih h

theorem valid_batch {ws : List Window} {tasks : List Nat} (h : validRows ws tasks = true) :
    ∃ out, batch ws (tasks.flatMap rowChunk) = some out := by
  induction tasks generalizing ws with
  | nil => exact ⟨ws,rfl⟩
  | cons z zs ih =>
    rw [validRows] at h
    split at h
    · contradiction
    · rename_i fresh hf
      rw [List.flatMap_cons,batch_append hf]
      exact ih h

theorem chunks_correct {ws : List Window} {board : Shape} {xs : List Shape} {tasks : List Nat}
    (hp : Offers board xs (pending ws)) (hv : validRows ws tasks = true) :
    Offers board (xs ++ (payload (tasks.map (fun z => (rowChunk z).map Row.span))).map Shape.tile)
      (remains ws (tasks.flatMap rowChunk)) := by
  obtain ⟨out,ho⟩ := valid_batch hv
  have hp' : Offers board xs (pending ws ++ []) := by simpa using hp
  have hr := batch_correct hp' ho
  rw [List.append_nil] at hr
  have he (ts : List Nat) : ((ts.flatMap rowChunk).map Row.span).flatMap Span.labels =
      payload (ts.map fun z => (rowChunk z).map Row.span) := by
    unfold payload
    induction ts with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.flatMap_cons,List.map_append,List.flatMap_append,List.map_cons,ih]
  rw [rowTiles,he] at hr
  exact hr

end
end ReciprocalSeed
end

section
namespace ReciprocalSeed.Pattern

open Finset
noncomputable section

def X (p : Pattern) (i j : Nat) :=
  ∑ k ∈ Ico j p.c, (Shape.tile (p.label i k)).w

def Y (p : Pattern) (i j : Nat) :=
  ∑ k ∈ range i, (Shape.tile (p.label k j)).h

variable {p : Pattern}

theorem X_bounds (hp : p.regular) {i : Nat} (hi : i < p.r) (j : Nat) :
    (p.across i j under : ℝ) ≤ quantum * p.X i j ∧
    quantum * p.X i j ≤ (p.across i j above : ℝ) := by
  simp only [across,line_cast,X,sum_Ico_eq_sum_range,mul_sum]
  have ht (k : Nat) (hk : k ∈ range (p.c-j)) :
      (under (p.atPos i (j+k)) : ℝ) ≤ quantum * (Shape.tile (p.label i (j+k))).w ∧
      quantum * (Shape.tile (p.label i (j+k))).w ≤ (above (p.atPos i (j+k)) : ℝ) := by
    have h := mem_range.mp hk
    rw [← label_eq hi (show j+k < p.c by omega)]
    exact tile_w (label_pos hp _ _)
  exact ⟨sum_le_sum fun k hk => (ht k hk).1,sum_le_sum fun k hk => (ht k hk).2⟩

theorem Y_bounds {i j : Nat} (hi : i ≤ p.r) (hj : j < p.c) :
    (p.up i j under : ℝ) ≤ quantum * p.Y i j ∧
    quantum * p.Y i j ≤ (p.up i j above : ℝ) := by
  simp only [up,line_cast,Y,mul_sum]
  have ht (k : Nat) (hk : k ∈ range i) :
      (under (p.atPos k j+1) : ℝ) ≤ quantum * (Shape.tile (p.label k j)).h ∧
      quantum * (Shape.tile (p.label k j)).h ≤ (above (p.atPos k j+1) : ℝ) := by
    rw [← label_eq ((mem_range.mp hk).trans_le hi) hj]
    exact tile_h _
  exact ⟨sum_le_sum fun k hk => (ht k hk).1,sum_le_sum fun k hk => (ht k hk).2⟩

theorem Y_nonneg (p : Pattern) (i j : Nat) : 0 ≤ p.Y i j :=
  sum_nonneg fun k _ => below_zero (tile_h (p.label k j)).1

theorem inside (hp : p.regular) {q : Budget} {d : Shape} (hf : p.fits q = true)
    (hd : q.below d) : p.X 0 0 ≤ d.w ∧ p.Y p.r 0 ≤ d.h := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hf
  exact ⟨scaled_bound (X_bounds hp hp.1 0).2 hf.1 hd.1,
    scaled_bound (Y_bounds le_rfl hp.2.1).2 hf.2 hd.2⟩

def fabric (hp : p.regular) {w : ℝ} (hw : p.X 0 0 ≤ w) : Grid ⟨w,p.Y p.r 0⟩ where
  r := p.r
  c := p.c
  w i j := (Shape.tile (p.label i j)).w
  h i j := (Shape.tile (p.label i j)).h
  room := ⟨(show 0 ≤ p.X 0 0 from sum_nonneg fun j _ =>
    below_zero (tile_w (label_pos hp 0 j)).1).trans hw,p.Y_nonneg p.r 0⟩
  wnon i j := below_zero (tile_w (label_pos hp i j)).1
  hnon i j := below_zero (tile_h (p.label i j)).1
  wdown i _k j hi := tile_w_anti (label_pos hp i j) (label_mono hp hi le_rfl)
  hdown _i _j _l hj := tile_h_anti (label_mono hp le_rfl hj)
  wsum := hw
  hsum := le_rfl

theorem rc (hp : p.regular) {k : Nat} (hk : k < p.r*p.c) :
    k % p.r < p.r ∧ k/p.r < p.c :=
  ⟨Nat.mod_lt _ hp.1,(Nat.div_lt_iff_lt_mul hp.1).mpr (by rw [Nat.mul_comm]; exact hk)⟩

theorem mainSize_eq (hp : p.regular) {w : ℝ} (hw : p.X 0 0 ≤ w) {k : Nat}
    (hk : k < p.r*p.c) :
    (fabric hp hw).stair.mainSize p.r k = Shape.tile (digit p.data k) := by
  obtain ⟨hi,hj⟩ := rc hp hk
  let g := fabric hp hw
  change size (g.stair.block (k % p.r,k/p.r+1)) = _
  rw [g.block_size hi hj]
  change Shape.tile (p.label _ _) = _
  rw [label_eq hi hj,atPos,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

end
end ReciprocalSeed.Pattern
end

section
namespace ReciprocalSeed.Bridge

structure Site where
  w : Interval
  h : Interval

def Site.wide (u : Site) : Site :=
  if u.w.lo < u.h.lo then ⟨u.h,u.w⟩ else u

inductive Ticket where
  | box (u : Site)
  | panel (a count step : Nat) (height : Interval)

structure Queue where
  todo : List Ticket
  closed : List Ticket

def cap (a r : Nat) (height : Interval) : Site :=
  ⟨enclose 1 (a+r-1),height.decrease (harmonic (a+1) r 1)⟩

def draw (skip : Nat) (closed : List Ticket) : List Ticket → Option (Site × Queue)
  | [] => none
  | (.box u)::xs =>
    if skip = 0 then some (u,⟨xs,closed⟩)
    else draw (skip-1) (.box u::closed) xs
  | (.panel a c r h)::xs =>
    if skip < c then
      let b := a+skip*r
      let back := if skip = 0 then closed else Ticket.panel a skip r h :: closed
      let todo := if skip+1 < c then Ticket.panel (b+r) (c-(skip+1)) r h :: xs else xs
      some (cap b r h,⟨todo,back⟩)
    else draw (skip-c) (.panel a c r h :: closed) xs

def cut (u : Site) (a c : Nat) (q : Queue) : Option Queue :=
  let total := harmonic a c 1
  if 0 < a ∧ 0 < c ∧ (enclose 1 (a+1)).hi < u.h.lo ∧ total.hi < u.w.lo then
    some ⟨.panel a c 1 u.h :: .box ⟨u.w.decrease total,u.h⟩ :: q.todo,q.closed⟩
  else none

def step (q : Queue) (a c skip : Nat) : Option Queue :=
  match draw skip q.closed q.todo with
  | none => none
  | some (u,t) => cut u.wide a c t

def direct (q : Queue) : List Nat → Option Queue
  | [] => some q
  | w::ws =>
    match step q (w >>> 29) ((w >>> 15) % 16384) (w % 32768) with
    | none => none
    | some t => direct t ws

def checked (q : Queue) : List Nat → Bool
  | [] => true
  | z::zs =>
    match direct q (unpack 55 96 z) with
    | none => false
    | some t => checked t zs

def initialSite (e z : Nat) : Site :=
  let w := z >>> 88
  let h := z % quantum
  ⟨⟨w,w+e⟩,⟨h,h+e⟩⟩

def initial (e : Nat) (chips : List Nat) : Queue :=
  ⟨chips.flatMap (fun z => (unpack 176 32 z).map fun t => .box (initialSite e t)),[]⟩

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Grid

open Finset
noncomputable section
variable {d : Shape} (g : Grid d)

/-- Gap surface paired with the given grid cell, using column-major indexing. -/
def slack (i j : Nat) : ℝ :=
  if j = 0 then (d.w-g.fromRight i 0)*g.h i 0
  else if i = 0 then g.w (g.r-1) j*(d.h-g.fromBase g.r j)
  else (g.fromRight (i-1) j-g.fromRight i j)*(g.fromBase i (j-1)-g.fromBase i j)

def transfer (i j : Nat) : ℝ :=
  if i = 0 then g.w (g.r-1) (j+1)*(d.h-g.fromBase g.r (j+1))
  else g.fromRight (i-1) (j+1)*(g.fromBase i j-g.fromBase i (j+1))

def residual : Nat → ℝ
  | 0 => d.area
  | j+1 => (∑ i ∈ range g.r, g.fromRight i (j+1)*g.h i j) +
    g.fromRight (g.r-1) (j+1)*(d.h-g.fromBase g.r j)

theorem right_step (i : Nat) {j : Nat} (hj : j < g.c) :
    g.fromRight i j = g.w i j + g.fromRight i (j+1) := by
  have he : Ico j g.c = insert j (Ico (j+1) g.c) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  unfold fromRight
  rw [he,sum_insert (by simp)]

theorem base_step (i j : Nat) :
    g.fromBase (i+1) j = g.fromBase i j + g.h i j := by
  unfold fromBase
  rw [sum_range_succ]

theorem inner_balance (i : Nat) {j : Nat} (hj : j+1 < g.c) :
    g.w i (j+1)*g.h i (j+1) + g.slack i (j+1) =
      (g.fromRight i (j+1)*g.h i j - g.fromRight i (j+2)*g.h i (j+1)) +
      (g.transfer i j - g.transfer (i+1) j) := by
  have hnext : g.transfer (i+1) j =
      g.fromRight i (j+1)*(g.fromBase (i+1) j-g.fromBase (i+1) (j+1)) := by
    simp [transfer]
  rw [hnext,g.base_step i j,g.base_step i (j+1)]
  by_cases hi : i = 0
  · simp only [slack,transfer,hi,ite_true,ite_false,Nat.succ_ne_zero]
    have hz (k : Nat) : g.fromBase 0 k = 0 := by simp [fromBase]
    rw [g.right_step 0 hj,hz,hz]
    ring
  · simp only [slack,transfer,hi,ite_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
    rw [g.right_step i hj]
    ring

theorem inner_column (hr : 0 < g.r) {j : Nat} (hj : j+1 < g.c) :
    ∑ i ∈ range g.r, (g.w i (j+1)*g.h i (j+1) + g.slack i (j+1)) =
      g.residual (j+1) - g.residual (j+2) := by
  simp_rw [g.inner_balance _ hj]
  rw [sum_add_distrib,sum_sub_distrib,range_tel g.r (fun i => g.transfer i j)]
  simp only [residual,transfer,ite_true,hr.ne',ite_false]
  rw [g.right_step (g.r-1) hj]
  ring

theorem left_column (ht : d.h = g.fromBase g.r 0) (hc : 0 < g.c) :
    ∑ i ∈ range g.r, (g.w i 0*g.h i 0 + g.slack i 0) = g.residual 0 - g.residual 1 := by
  have h (i : Nat) : g.w i 0*g.h i 0 + g.slack i 0 = d.w*g.h i 0 - g.fromRight i 1*g.h i 0 := by
    simp only [slack,ite_true]
    rw [g.right_step i hc]
    ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum]
  simp only [residual,Shape.area,ht,fromBase]
  ring

theorem grid_balance (hr : 0 < g.r) (hc : 0 < g.c) (ht : d.h = g.fromBase g.r 0) :
    ∑ j ∈ range g.c, ∑ i ∈ range g.r, (g.w i j*g.h i j + g.slack i j) = d.area := by
  have h : g.residual g.c = 0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [hj,residual]
    simp [fromRight,hj]
  rw [← sub_zero d.area,← h,show d.area = g.residual 0 by rfl,← range_tel]
  apply sum_congr rfl
  intro j hj
  cases j with
  | zero => exact g.left_column ht hc
  | succ j => exact g.inner_column hr (mem_range.mp hj)

end
end ReciprocalSeed.Grid
end

section
namespace ReciprocalSeed.Pattern

noncomputable section
variable {p : Pattern}

theorem gapSize_fits (hp : p.regular) {q : Budget} {w : ℝ} (hw : p.X 0 0 ≤ w)
    (hq : (q.w:ℝ) ≤ quantum*w) {k : Nat} (hk : k < p.r*p.c) :
    (p.gap q k).fits ((fabric hp hw).stair.gapSize p.r k) := by
  obtain ⟨hi,hj⟩ := rc hp hk
  let g := fabric hp hw
  change (p.gap q k).fits (size (g.stair.piece (Place.gap p.r k)))
  cases hj' : k/p.r with
  | zero =>
    simp only [gap,Place.gap,hj',ite_true,Stair.piece]
    rw [g.left_size hi,← label_eq hi hp.2.1]
    exact fits_wide (below_sub hq (X_bounds hp hi 0).2
      ((g.right_anti (Nat.zero_le _) le_rfl).trans hw)) (tile_h _).1
  | succ j =>
    rw [hj'] at hj
    cases hi' : k % p.r with
    | zero =>
      simp only [gap,Place.gap,hj',hi',Nat.succ_ne_zero,ite_false,ite_true,Stair.piece]
      have hr : p.r-1 < p.r := Nat.sub_lt hp.1 (Nat.succ_pos 0)
      have he : size (g.stair.block (p.r,j+1+1)) =
          ⟨g.w (p.r-1) (j+1),p.Y p.r 0-g.fromBase p.r (j+1)⟩ := g.top_size hp.1 hj
      rw [he,← label_eq hr hj]
      exact fits_wide (tile_w (label_pos hp (p.r-1) (j+1))).1
        (below_sub (Y_bounds le_rfl hp.2.1).1 (Y_bounds le_rfl hj).2
          (g.base_mono le_rfl (Nat.zero_le _)))
    | succ i =>
      rw [hi'] at hi
      simp only [gap,Place.gap,hj',hi',Nat.succ_ne_zero,ite_false,Stair.piece,Nat.add_sub_cancel]
      rw [g.seam_size hi]
      exact fits_wide
        (below_sub (X_bounds hp (Nat.lt_of_succ_lt hi) (j+1)).1 (X_bounds hp hi (j+1)).2
          (g.right_anti (Nat.le_succ i) le_rfl))
        (below_sub (Y_bounds hi.le (Nat.lt_of_succ_lt hj)).1 (Y_bounds hi.le hj).2
          (g.base_mono le_rfl (Nat.le_succ j)))

def gaps (p : Pattern) (q : Budget) : Window := ⟨0,p.r*p.c,p.gap q⟩

theorem offer_grid (hp : p.regular) {q : Budget} {d : Shape} (hf : p.fits q = true)
    (hd : q.below d) :
    Offers d (p.numbers.map Shape.tile) (p.remainder q :: (p.gaps q).budgets) := by
  obtain ⟨hw,hh⟩ := inside hp hf hd
  let g := fabric hp hw
  let xs := (List.range (p.r*p.c)).map (g.stair.gapSize p.r)
  have main : (List.range (p.r*p.c)).map (g.stair.mainSize p.r) = p.numbers.map Shape.tile := by
    rw [numbers,List.map_map]
    exact List.map_congr_left fun k hk => mainSize_eq hp hw (List.mem_range.mp hk)
  have packed := g.stair.pattern hp.1 (p.r*p.c)
  rw [main] at packed
  have room := Pack.rows (p.Y_nonneg p.r 0) hh (below_zero hd.1)
  let last : Shape := ⟨d.w,d.h-p.Y p.r 0⟩
  refine ⟨last::xs,List.Forall₂.cons ?_ ?_,?_⟩
  · exact fits_narrow hd.1 (below_sub hd.2 (Y_bounds le_rfl hp.2.1).2 hh)
  · simp only [gaps,Window.budgets,← List.range_eq_range']
    exact for_range fun _ hk => gapSize_fits hp hw hd.1 hk
  · have h := room.replace packed
    rw [List.append_assoc] at h
    exact h.perm (List.perm_append_comm.append_left _)

end
end ReciprocalSeed.Pattern
end

section
namespace ReciprocalSeed.Bridge

def caps (a n r : Nat) (h : Interval) := (List.range n).map fun i => cap (a+i*r) r h

def Ticket.sites : Ticket → List Site
  | .box u => [u]
  | .panel a c r h => caps a c r h

def expand (xs : List Ticket) := xs.flatMap Ticket.sites

def Queue.sites (q : Queue) := expand q.todo ++ expand q.closed

theorem expand_cons (t : Ticket) (xs : List Ticket) :
    expand (t::xs) = t.sites ++ expand xs := by simp [expand]

theorem caps_add (a m n r : Nat) (h : Interval) :
    caps a (m+n) r h = caps a m r h ++ caps (a+m*r) n r h := by
  simp only [caps,List.range_add,List.map_append,List.map_map,Function.comp_def,
    Nat.add_mul,Nat.add_assoc]

theorem caps_step (a n r : Nat) (h : Interval) :
    caps a (n+1) r h = cap a r h :: caps (a+r) n r h := by
  rw [Nat.add_comm,caps_add]
  simp [caps]

theorem caps_split {a c i r : Nat} {h : Interval} (hi : i < c) :
    caps a c r h =
      caps a i r h ++ cap (a+i*r) r h :: caps (a+i*r+r) (c-(i+1)) r h := by
  calc
    _ = caps a (i+(c-(i+1)+1)) r h := by rw [show i+(c-(i+1)+1) = c by omega]
    _ = _ := by rw [caps_add,caps_step]

theorem exchange {α : Type} (xs ys zs : List α) :
    ((xs ++ ys) ++ zs).Perm (ys ++ (xs ++ zs)) := by
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem draw_perm {skip : Nat} {closed todo : List Ticket} {u : Site} {q : Queue}
    (h : draw skip closed todo = some (u,q)) :
    (expand todo ++ expand closed).Perm (u :: q.sites) := by
  induction todo generalizing closed skip with
  | nil => simp [draw] at h
  | cons t xs ih =>
    cases t with
    | box v =>
      rw [draw] at h
      rw [expand_cons]
      split at h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp [Ticket.sites,Queue.sites]
      · have hx := ih h
        rw [expand_cons] at hx
        exact (exchange _ _ _).trans hx
    | panel a c r H =>
      rw [draw] at h
      rw [expand_cons]
      split at h
      · rename_i hs
        dsimp only at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hback : expand (if skip = 0 then closed else .panel a skip r H :: closed) =
            caps a skip r H ++ expand closed := by
          split
          · rename_i hz
            simp [hz,caps]
          · rw [expand_cons,Ticket.sites]
        have htodo : expand (if skip+1 < c then .panel (a+skip*r+r) (c-(skip+1)) r H :: xs else xs) =
            caps (a+skip*r+r) (c-(skip+1)) r H ++ expand xs := by
          split
          · rw [expand_cons,Ticket.sites]
          · rename_i hx
            simp [caps,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hx)]
        rw [Ticket.sites,caps_split hs,Queue.sites,htodo,hback]
        rw [List.append_assoc (caps a skip r H),List.cons_append]
        exact exchange _ _ _
      · have hx := ih h
        rw [expand_cons] at hx
        exact (exchange _ _ _).trans hx

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Grid

open Finset
noncomputable section
variable {d : Shape} (g : Grid d)

theorem slot_area (hr : 0 < g.r) {k : Nat} (hk : k < g.r*g.c) :
    (g.stair.mainSize g.r k).area + (g.stair.gapSize g.r k).area =
      g.w (k % g.r) (k/g.r)*g.h (k % g.r) (k/g.r) + g.slack (k % g.r) (k/g.r) := by
  have hi := Nat.mod_lt k hr
  have hj := (Nat.div_lt_iff_lt_mul hr).mpr (show k < g.c*g.r by rw [Nat.mul_comm]; exact hk)
  change (size (g.stair.block (k % g.r,k/g.r+1))).area + _ = _
  rw [g.block_size hi hj]
  congr 1
  cases hj' : k/g.r with
  | zero =>
    simp only [slack,Stair.gapSize,Place.gap,hj',ite_true,Stair.piece]
    rw [g.left_size hi]
    rfl
  | succ j =>
    rw [hj'] at hj
    cases hi' : k % g.r with
    | zero =>
      simp only [slack,Stair.gapSize,Place.gap,hj',hi',Nat.succ_ne_zero,ite_false,ite_true,
        Stair.piece]
      rw [g.top_size hr hj]
      rfl
    | succ i =>
      rw [hi'] at hi
      simp only [slack,Stair.gapSize,Place.gap,hj',hi',Nat.succ_ne_zero,ite_false,
        Stair.piece,Nat.add_sub_cancel]
      rw [g.seam_size hi]
      rfl

theorem conservation (hr : 0 < g.r) (hc : 0 < g.c) (ht : d.h = g.fromBase g.r 0) :
    mass ((List.range (g.r*g.c)).map (g.stair.mainSize g.r) ++
      (List.range (g.r*g.c)).map (g.stair.gapSize g.r)) = d.area := by
  rw [mass_append]
  simp only [mass,List.map_map,range_sum,Function.comp_def]
  rw [← sum_add_distrib]
  refine Eq.trans ?_ (g.grid_balance hr hc ht)
  rw [← flat_columns hr g.c (fun i j => g.w i j*g.h i j + g.slack i j)]
  exact sum_congr rfl (fun _ hk => g.slot_area hr (mem_range.mp hk))

end
end ReciprocalSeed.Grid
end

section
namespace ReciprocalSeed

noncomputable section

def gridTiles (zs : List Nat) : List Shape := (payload (zs.map gridRuns)).map Shape.tile

theorem reserve_sound {q last : Budget} {zs : List Nat} {ws : List Window}
    {board : Shape} {xs : List Shape} {acc : List Budget}
    (hp : Offers board xs (q :: acc)) (h : reserves q zs = some (last,ws)) :
    Offers board (xs ++ gridTiles zs) (last :: (acc ++ pending ws)) := by
  induction zs generalizing q ws xs acc with
  | nil =>
    simp only [reserves,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa [gridTiles,payload,pending] using hp
  | cons z zs ih =>
    rw [reserves] at h
    split at h
    · rename_i hz
      obtain ⟨hp',hf,he⟩ := decode hz
      have ho := hp.put (fun _ hb => Pattern.offer_grid hp' hf hb)
      rw [List.cons_append,he] at ho
      have ho' := ho.perm_free (List.Perm.cons _ List.perm_append_comm)
      cases e : reserves ((mkPattern z).remainder q) zs with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨d,tail⟩ := pair
        simp only [e,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have hx := ih ho' e
        simp only [gridTiles,payload,List.map_cons,List.flatMap_cons,List.map_append,
          List.append_assoc,pending_cons,Pattern.gaps] at hx ⊢
        exact hx
    · contradiction

theorem starter_offer :
    Offers unitBoard ((List.range' 1 9).map Shape.tile) (firstRoom :: flank.budgets) :=
  ⟨primary :: sideGaps,.cons (Or.inl start_below) flank_fits,first_nine⟩

theorem resume_sound {board : Shape} {xs : List Shape} {last : Budget}
    {ws : List Window} {ts : List Nat} (hp : Offers board xs (last :: pending ws))
    (hv : validRows ws ts = true) :
    Offers board (xs ++ (payload (ts.map fun z => (rowChunk z).map Row.span)).map Shape.tile)
      (last :: remains ws (ts.flatMap rowChunk)) := by
  change Offers board xs ([last] ++ pending ws) at hp
  have hp' : Offers board xs (pending ws ++ [last]) :=
    hp.perm_free List.perm_append_comm
  obtain ⟨out,ho⟩ := valid_batch hv
  have h := batch_correct hp' ho
  have he (tasks : List Nat) : ((tasks.flatMap rowChunk).map Row.span).flatMap Span.labels =
      payload (tasks.map fun z => (rowChunk z).map Row.span) := by
    unfold payload
    induction tasks with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.flatMap_cons,List.map_append,List.flatMap_append,List.map_cons,ih]
  rw [rowTiles,he] at h
  exact h.perm_free List.perm_append_comm

def freeBudgets (zs ts : List Nat) :=
  match reserves firstRoom zs with
  | none => []
  | some (last,ws) => last :: remains (flank::ws) (ts.flatMap rowChunk)

def tileWork (zs ts : List Nat) : List (List Span) :=
  [⟨1,9⟩] :: zs.map gridRuns ++ ts.map (fun z => (rowChunk z).map Row.span)

theorem assembled {zs ts : List Nat} {n : Nat}
    (hzs : zs = grids) (h : seedOK ts = true)
    (he : (payload (tileWork zs ts)).Perm (List.range' 1 n)) :
    Offers unitBoard ((List.range' 1 n).map Shape.tile) (freeBudgets zs ts) := by
  unfold seedOK at h
  rw [← hzs] at h
  unfold freeBudgets
  cases hr : reserves firstRoom zs with
  | none => simp [hr] at h
  | some pair =>
    obtain ⟨last,ws⟩ := pair
    simp only [hr] at h
    have hg := reserve_sound starter_offer hr
    rw [← pending_cons] at hg
    have hx := resume_sound hg h
    apply Offers.perm _ (he.map Shape.tile)
    simp only [tileWork,gridTiles,payload,List.cons_append,List.flatMap_cons,List.flatMap_nil,
      List.flatMap_append,List.append_nil,List.map_append,List.append_assoc,Span.labels] at hx ⊢
    exact hx

set_option maxRecDepth 10000 in
theorem prefix_verified :
    Offers unitBoard ((List.range' 1 71494).map Shape.tile) (freeBudgets grids rows) :=
  assembled (zs:=grids) (ts:=rows) (n:=71494) rfl seed_valid labels_full

end
end ReciprocalSeed
end

section
namespace ReciprocalSeed.Grid

open ReciprocalStrips
noncomputable section
variable {d : Shape} (g : Grid d)

def raisedY (i j : Nat) :=
  if j = 0 ∧ g.r ≤ i then d.h else g.edgeY i j

theorem raised_bound (i j : Nat) : 0 ≤ g.raisedY i j ∧ g.raisedY i j ≤ d.h := by
  unfold raisedY
  split
  · exact ⟨g.room.2,le_rfl⟩
  · exact g.edgeY_bound i j

theorem raised_mono {i k j l : Nat} (hi : i ≤ k) (hj : l ≤ j) :
    g.raisedY i j ≤ g.raisedY k l := by
  by_cases h : l = 0 ∧ g.r ≤ k
  · rw [show g.raisedY k l = d.h by simp [raisedY,h]]
    exact (g.raised_bound i j).2
  · have hn : ¬(j = 0 ∧ g.r ≤ i) := by omega
    simp only [raisedY,h,hn,ite_false]
    exact g.edgeY_mono hi hj

def raised : Stair d where
  x := g.edgeX
  y := g.raisedY
  xb := g.edgeX_bound
  yb := g.raised_bound
  xm := g.edgeX_mono
  ym := g.raised_mono

theorem raised_block (i j : Nat) :
    g.raised.block (i,j+1) = g.stair.block (i,j+1) := by
  simp [raised,Stair.block,stair,raisedY]

theorem raised_seam (i j : Nat) :
    g.raised.seam (i,j+1) = g.stair.seam (i,j+1) := by
  simp [raised,Stair.seam,stair,raisedY]

def elevation := d.h - g.fromBase g.r 0

def rim (i : Nat) : Shape := ⟨d.w-g.fromRight i 0,
  if i+1 = g.r then g.h i 0 + g.elevation else g.h i 0⟩

theorem raised_rim {i : Nat} (hi : i < g.r) : size (g.raised.block (i,0)) = g.rim i := by
  have hy : g.raisedY i 0 = g.edgeY i 0 := by simp [raisedY,hi.not_ge]
  by_cases h : i+1 = g.r
  · have he : g.raisedY (i+1) 0 = d.h := by simp [raisedY,h]
    have hx : g.edgeX i 1 - g.edgeX i 0 = d.w-g.fromRight i 0 :=
      congrArg Shape.w (g.left_size hi)
    change Shape.mk (g.edgeX i 1 - g.edgeX i 0) (g.raisedY (i+1) 0 - g.raisedY i 0) = _
    rw [hx,hy,he,rim,elevation]
    simp only [h,ite_true,edgeY,hi.le,Nat.zero_sub]
    rw [← h,g.base_step]
    congr 1
    ring
  · have he : g.raisedY (i+1) 0 = g.edgeY (i+1) 0 :=
      by simp [raisedY,show ¬g.r ≤ i+1 by omega]
    have hcell : g.raised.block (i,0) = g.stair.block (i,0) := by
      simp only [Stair.block,raised,stair,he,hy]
    rw [hcell,g.left_size hi,rim]
    simp [h]

def lid (j : Nat) : Shape :=
  ⟨g.w (g.r-1) j,d.h-g.fromBase g.r j⟩

def inner (i j : Nat) : Shape :=
  ⟨g.fromRight i (j+1)-g.fromRight (i+1) (j+1),
    g.fromBase (i+1) j-g.fromBase (i+1) (j+1)⟩

def interior : List Shape :=
  (List.range ((g.r-1)*(g.c-1))).map fun k => g.inner (k % (g.r-1)) (k/(g.r-1))

def actual : List Shape :=
  (List.range (g.r*g.c)).map fun k => ⟨g.w (k % g.r) (k/g.r),g.h (k % g.r) (k/g.r)⟩

def margin : List Shape :=
  (List.range g.c).map g.lid ++ (List.range g.r).map g.rim ++ g.interior

end
end ReciprocalSeed.Grid
end

section
namespace ReciprocalSeed

noncomputable section

/-- A stored lower endpoint, with error in units of 1/quantum. -/
def Low (e v : Nat) (x : ℝ) : Prop :=
  (v:ℝ) ≤ quantum*x ∧ quantum*x ≤ (v:ℝ) + e

/-- An upper endpoint for a quantity which is about to be subtracted. -/
def High (e v : Nat) (x : ℝ) : Prop :=
  quantum*x ≤ (v:ℝ) ∧ (v:ℝ) ≤ quantum*x + e

def Budget.box (e : Nat) (q : Budget) (d : Shape) : Prop :=
  Low e q.w d.w ∧ Low e q.h d.h

def Budget.tight (e : Nat) (q : Budget) (d : Shape) : Prop :=
  Budget.box e q d ∨ Budget.box e q d.flip

def Tight (e : Nat) (board : Shape) (placed : List Shape) (free : List Budget) : Prop :=
  ∃ ds : List Shape, List.Forall₂ (Budget.tight e) free ds ∧
    Pack board (placed ++ ds) ∧ mass (placed ++ ds) = board.area

theorem Low.mono {e f v : Nat} {x : ℝ} (h : Low e v x) (hef : e ≤ f) : Low f v x :=
  ⟨h.1,h.2.trans (add_le_add_right (Nat.cast_le.mpr hef) _)⟩

theorem Low.subtract {e f q v : Nat} {x y : ℝ} (hx : Low e q x) (hy : High f v y)
    (h : y ≤ x) : Low (e+f) (q-v) (x-y) := by
  refine ⟨below_sub hx.1 hy.1 h,?_⟩
  have hn : (q:ℝ) ≤ ((q-v:Nat):ℝ) + (v:ℝ) := by exact_mod_cast (by omega : q ≤ q-v+v)
  rw [mul_sub,Nat.cast_add]
  linarith only [hn,hx.2,hy.2]

theorem tight_pair {n v a : Nat} {x : ℝ} (hn : a = v+n)
    (h : (v:ℝ) ≤ quantum*x ∧ quantum*x ≤ (a:ℝ)) :
    Low n v x ∧ High n a x := by
  subst a
  rw [Nat.cast_add] at h
  refine ⟨h,by rw [Nat.cast_add]; exact h.2,?_⟩
  rw [Nat.cast_add]
  exact add_le_add_left h.1 _

theorem w_tight {n : Nat} (hn : 0 < n) :
    Low 1 (under n) (Shape.tile n).w ∧ High 1 (above n) (Shape.tile n).w :=
  tight_pair rfl (tile_w hn)

theorem h_tight (n : Nat) :
    Low 1 (under (n+1)) (Shape.tile n).h ∧ High 1 (above (n+1)) (Shape.tile n).h :=
  tight_pair rfl (tile_h n)

theorem line_above (f : Nat → Nat) (n : Nat) :
    line (fun i => above (f i)) n = line (fun i => under (f i)) n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line,line,ih,above]
    omega

theorem Budget.box.lower {e : Nat} {q : Budget} {d : Shape} (h : Budget.box e q d) :
    q.below d := ⟨h.1.1,h.2.1⟩

theorem Budget.box.mono {e f : Nat} {q : Budget} {d : Shape} (h : Budget.box e q d)
    (hef : e ≤ f) : Budget.box f q d := ⟨h.1.mono hef,h.2.mono hef⟩

theorem Budget.tight.mono {e f : Nat} {q : Budget} {d : Shape} (h : Budget.tight e q d)
    (hef : e ≤ f) : Budget.tight f q d :=
  h.imp (fun hx => hx.mono hef) (fun hx => hx.mono hef)

theorem tight_wide {e q v : Nat} {x y : ℝ} (hx : Low e q x) (hy : Low e v y) :
    Budget.tight e (wide q v) ⟨x,y⟩ := by
  unfold wide
  rcases le_total q v with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact Or.inr ⟨hy,hx⟩
  · rw [max_eq_left h,min_eq_right h]
    exact Or.inl ⟨hx,hy⟩

theorem tight_narrow {e q v : Nat} {x y : ℝ} (hx : Low e q x) (hy : Low e v y) :
    Budget.tight e (narrow q v) ⟨x,y⟩ := by
  unfold narrow
  rcases le_total q v with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact Or.inl ⟨hx,hy⟩
  · rw [max_eq_left h,min_eq_right h]
    exact Or.inr ⟨hy,hx⟩

namespace Pattern
variable {p : Pattern}

theorem X_tight (hp : p.regular) {i : Nat} (hi : i < p.r) (j : Nat) :
    Low (p.c-j) (p.across i j under) (p.X i j) ∧
    High (p.c-j) (p.across i j above) (p.X i j) :=
  tight_pair (line_above (fun v => p.atPos i (j+v)) _) (X_bounds hp hi j)

theorem Y_tight {i j : Nat} (hi : i ≤ p.r) (hj : j < p.c) :
    Low i (p.up i j under) (p.Y i j) ∧ High i (p.up i j above) (p.Y i j) :=
  tight_pair (line_above (fun v => p.atPos v j+1) _) (Y_bounds hi hj)

end Pattern

theorem Span.run_tight {s : Span} (hs : 0 < s.first) :
    High s.count (runWidth s) (long (s.labels.map Shape.tile)) := by
  refine ⟨Span.long_bound hs,?_⟩
  rw [s.tile_map,long,List.map_map,range_sum,Finset.mul_sum,runWidth,line_cast]
  have he : (s.count : ℝ) = ∑ _i ∈ Finset.range s.count, ((1:Nat):ℝ) := by simp
  rw [he,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (w_tight (Nat.add_pos_left hs i)).2.2

end
end ReciprocalSeed
end

section
namespace ReciprocalSeed.Grid

open ReciprocalStrips
noncomputable section
variable {d : Shape} (g : Grid d)

def pos (r k : Nat) := (k % r,k/r+1)

theorem pos_inj (r : Nat) : Function.Injective (pos r) := by
  have h (k : Nat) : (pos r k).1+r*((pos r k).2-1) = k := by
    simp [pos,Nat.mod_add_div]
  intro a b he
  exact (h a).symm.trans (by rw [he,h])

def cores := (List.range (g.r*g.c)).map (pos g.r)

def roofs := (List.range g.c).map fun j => (g.r,j+1)

def walls := (List.range g.r).map fun i => (i,0)

def crossings := (List.range ((g.r-1)*(g.c-1))).map (pos (g.r-1))

theorem block_nodup (hr : 0 < g.r) : (g.cores ++ g.roofs ++ g.walls).Nodup := by
  have h1 : g.cores.Nodup := List.nodup_range.map (pos_inj g.r)
  have h2 : g.roofs.Nodup := List.nodup_range.map (by
    intro i j h
    simpa using congrArg Prod.snd h)
  have h3 : g.walls.Nodup := List.nodup_range.map (by
    intro i j h
    exact congrArg Prod.fst h)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1,h2,?_⟩,h3,?_⟩
  · intro a ha b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact fun h => (Nat.mod_lt k hr).ne (congrArg Prod.fst h)
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
      exact fun h => Nat.succ_ne_zero _ (congrArg Prod.snd h)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact fun h => Nat.succ_ne_zero _ (congrArg Prod.snd h)

theorem cores_actual (hr : 0 < g.r) :
    (g.cores.map g.raised.block).map size = g.actual := by
  rw [cores,actual,List.map_map,List.map_map]
  apply List.map_congr_left
  intro k hk
  have hj := (Nat.div_lt_iff_lt_mul hr).mpr
    (show k < g.c*g.r by rw [Nat.mul_comm]; exact List.mem_range.mp hk)
  simp only [Function.comp_def,pos]
  rw [g.raised_block,g.block_size (Nat.mod_lt _ hr) hj]

theorem roofs_lid (hr : 0 < g.r) :
    (g.roofs.map g.raised.block).map size = (List.range g.c).map g.lid := by
  rw [roofs,List.map_map,List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_def]
  rw [g.raised_block,g.top_size hr (List.mem_range.mp hj),lid]

theorem walls_rim :
    (g.walls.map g.raised.block).map size = (List.range g.r).map g.rim := by
  rw [walls,List.map_map,List.map_map]
  exact List.map_congr_left fun _ hi => g.raised_rim (List.mem_range.mp hi)

theorem crossings_interior (hr : 1 < g.r) :
    (g.crossings.map g.raised.seam).map size = g.interior := by
  rw [crossings,interior,List.map_map,List.map_map]
  apply List.map_congr_left
  intro k _
  have hi : k % (g.r-1)+1 < g.r := by
    have := Nat.mod_lt k (show 0 < g.r-1 by omega)
    omega
  simp only [Function.comp_def,pos]
  rw [g.raised_seam,g.seam_size hi,inner]

theorem raised_pack (hr : 1 < g.r) : Pack d (g.actual ++ g.margin) := by
  have h0 : 0 < g.r := by omega
  have hseams : g.crossings.Nodup := List.nodup_range.map (pos_inj (g.r-1))
  have hp := g.raised.pack (g.block_nodup h0) hseams
  simp only [Stair.mosaic,List.map_append,g.cores_actual h0,g.roofs_lid h0,g.walls_rim,
    g.crossings_interior hr,List.append_assoc] at hp
  simpa only [margin,List.append_assoc] using hp

end
end ReciprocalSeed.Grid
end

section
namespace ReciprocalSeed
noncomputable section

theorem tight_row {e : Nat} {board : Shape} {a : Budget} {s : Span} (ha : Budget.box e a board)
    (h : 0 < s.first ∧ above (s.first+1) < a.h ∧ runWidth s < a.w) :
    Tight (e+2*(s.labels.map Shape.tile).length) board (s.labels.map Shape.tile) (Window.budgets ⟨0,s.count+1,rowGaps s a⟩) := by
  rw [List.length_map,show s.labels.length = s.count by simp [Span.labels]]
  rcases h with ⟨hs,hy,hx⟩
  have hw := scaled_bound (Span.long_bound hs) hx ha.1.1
  have hh : (Shape.tile s.first).h ≤ board.h := scaled_bound (tile_h _).2 hy ha.2.1
  have ht (n : Nat) (hn : s.first ≤ n) : (Shape.tile n).h ≤ board.h :=
    (tile_h_anti hn).trans hh
  let xs := s.labels.map Shape.tile
  have inside (d : Shape) (hd : d ∈ xs) : 0 ≤ d.w ∧ 0 ≤ d.h ∧ d.h ≤ board.h := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    have hsn := (List.mem_range'_1.mp hn).1
    exact ⟨below_zero (tile_w (hs.trans_le hsn)).1,below_zero (tile_h n).1,ht n hsn⟩
  refine ⟨xs.map (over board.h) ++ [⟨board.w-long xs,board.h⟩],?_,?_,row_mass _ _⟩
  · simp only [Window.budgets,← List.range_eq_range',List.range_succ,List.map_append,
      List.map_singleton]
    apply List.rel_append
    · unfold xs
      rw [s.tile_map,List.map_map]
      apply for_range
      intro i hi
      simp only [rowGaps,hi,ite_true]
      exact tight_wide ((w_tight (Nat.add_pos_left hs i)).1.mono (by omega))
        ((ha.2.subtract (h_tight _).2 (ht _ (Nat.le_add_right _ _))).mono (by omega))
    · apply List.Forall₂.cons _ .nil
      simp only [rowGaps,Nat.lt_irrefl,ite_false]
      exact tight_wide ((ha.1.subtract (Span.run_tight hs) hw).mono (by omega))
        (ha.2.mono (by omega))
  · rw [← List.append_assoc]
    exact pack_row board xs inside hw (below_zero ha.2.1)

end
namespace Pattern

noncomputable section
variable {p : Pattern}

theorem gapSize_tight {e : Nat} (hp : p.regular) {q : Budget} {w : ℝ} (hw : p.X 0 0 ≤ w)
    (hq : Low e q.w w) {k : Nat} (hk : k < p.r*p.c) :
    Budget.tight (e+2*(p.r*p.c)) (p.gap q k) ((fabric hp hw).stair.gapSize p.r k) := by
  obtain ⟨hi,hj⟩ := rc hp hk
  have hr₀ : p.r ≤ p.r*p.c := Nat.le_mul_of_pos_right _ hp.2.1
  have hc₀ : p.c ≤ p.r*p.c := Nat.le_mul_of_pos_left _ hp.1
  let g := fabric hp hw
  change Budget.tight (e+2*(p.r*p.c)) (p.gap q k) (size (g.stair.piece (Place.gap p.r k)))
  cases hj' : k/p.r with
  | zero =>
    simp only [gap,Place.gap,hj',ite_true,Stair.piece]
    rw [g.left_size hi,← label_eq hi hp.2.1]
    exact tight_wide ((hq.subtract (X_tight hp hi 0).2
      ((g.right_anti (Nat.zero_le _) le_rfl).trans hw)).mono (by omega))
      ((h_tight _).1.mono (by omega))
  | succ j =>
    rw [hj'] at hj
    cases hi' : k % p.r with
    | zero =>
      simp only [gap,Place.gap,hj',hi',Nat.succ_ne_zero,ite_false,ite_true,Stair.piece]
      have hr : p.r-1 < p.r := Nat.sub_lt hp.1 (Nat.succ_pos 0)
      have he : size (g.stair.block (p.r,j+1+1)) =
          ⟨g.w (p.r-1) (j+1),p.Y p.r 0-g.fromBase p.r (j+1)⟩ := g.top_size hp.1 hj
      rw [he,← label_eq hr hj]
      exact tight_wide ((w_tight (label_pos hp (p.r-1) (j+1))).1.mono (by omega))
        (((Y_tight le_rfl hp.2.1).1.subtract (Y_tight le_rfl hj).2
          (g.base_mono le_rfl (Nat.zero_le _))).mono (by omega))
    | succ i =>
      rw [hi'] at hi
      simp only [gap,Place.gap,hj',hi',Nat.succ_ne_zero,ite_false,Stair.piece,Nat.add_sub_cancel]
      rw [g.seam_size hi]
      exact tight_wide
        (((X_tight hp (Nat.lt_of_succ_lt hi) (j+1)).1.subtract (X_tight hp hi (j+1)).2
          (g.right_anti (Nat.le_succ i) le_rfl)).mono (by omega))
        (((Y_tight hi.le (Nat.lt_of_succ_lt hj)).1.subtract (Y_tight hi.le hj).2
          (g.base_mono le_rfl (Nat.le_succ j))).mono (by omega))

theorem tight_grid {e : Nat} (hp : p.regular) {q : Budget} {d : Shape} (hf : p.fits q = true)
    (hd : Budget.box e q d) :
    Tight (e+2*(p.numbers.map Shape.tile).length) d (p.numbers.map Shape.tile) (p.remainder q :: (p.gaps q).budgets) := by
  rw [List.length_map,show p.numbers.length = p.r*p.c by simp [numbers]]
  have hr : p.r ≤ p.r*p.c := Nat.le_mul_of_pos_right _ hp.2.1
  obtain ⟨hw,hh⟩ := inside hp hf hd.lower
  let g := fabric hp hw
  let xs := (List.range (p.r*p.c)).map (g.stair.gapSize p.r)
  have main : (List.range (p.r*p.c)).map (g.stair.mainSize p.r) = p.numbers.map Shape.tile := by
    rw [numbers,List.map_map]
    exact List.map_congr_left fun k hk => mainSize_eq hp hw (List.mem_range.mp hk)
  have packed := g.stair.pattern hp.1 (p.r*p.c)
  rw [main] at packed
  have room := Pack.rows (p.Y_nonneg p.r 0) hh (below_zero hd.1.1)
  let last : Shape := ⟨d.w,d.h-p.Y p.r 0⟩
  refine ⟨last::xs,List.Forall₂.cons ?_ ?_,?_,?_⟩
  · exact tight_narrow (hd.1.mono (by omega))
      ((hd.2.subtract (Y_tight le_rfl hp.2.1).2 hh).mono (by omega))
  · simp only [gaps,Window.budgets,← List.range_eq_range']
    exact for_range fun _ hk => gapSize_tight hp hw hd.1 hk
  · have h := room.replace packed
    rw [List.append_assoc] at h
    exact h.perm (List.perm_append_comm.append_left _)
  · have hm : mass ((List.range (p.r*p.c)).map (g.stair.mainSize p.r) ++ xs) =
        d.w * p.Y p.r 0 := g.conservation hp.1 hp.2.1 rfl
    rw [main,mass_append] at hm
    rw [mass_append,mass_cons]
    change _ + (d.w * (d.h - p.Y p.r 0) + _) = d.w * d.h
    linarith only [hm]

end
end Pattern
end ReciprocalSeed
end

section
namespace ReciprocalSeed.Grid

open Finset
noncomputable section
variable {d : Shape} (g : Grid d)

theorem range_head {n : Nat} (hn : 0 < n) (f : Nat → ℝ) :
    ∑ i ∈ range n, f i = (∑ i ∈ range (n-1), f (i+1)) + f 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact sum_range_succ' f m

def offsetArea := (d.w-g.fromRight (g.r-1) 1)*g.elevation

theorem raised_first (hc : 0 < g.c) :
    (∑ i ∈ range g.r, (g.w i 0*g.h i 0 + g.slack i 0)) + g.offsetArea =
      g.residual 0 - g.residual 1 := by
  have h (i : Nat) : g.w i 0*g.h i 0 + g.slack i 0 = d.w*g.h i 0 - g.fromRight i 1*g.h i 0 := by
    simp only [slack,ite_true]
    rw [g.right_step i hc]
    ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum]
  simp only [residual,offsetArea,elevation,Shape.area,fromBase]
  ring

theorem raised_balance (hr : 0 < g.r) (hc : 0 < g.c) :
    (∑ j ∈ range g.c, ∑ i ∈ range g.r, (g.w i j*g.h i j + g.slack i j)) +
      g.offsetArea = d.area := by
  have h : g.residual g.c = 0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [hj,residual]
    simp [fromRight,hj]
  have hcol : (∑ j ∈ range (g.c-1), ∑ i ∈ range g.r,
      (g.w i (j+1)*g.h i (j+1)+g.slack i (j+1))) =
      ∑ j ∈ range (g.c-1), (g.residual (j+1)-g.residual (j+2)) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    exact g.inner_column hr (by omega)
  rw [range_head hc,add_assoc,g.raised_first hc,hcol]
  have he := range_tel g.c g.residual
  rw [range_head hc,h,sub_zero] at he
  exact he

theorem rim_mass (hr : 0 < g.r) :
    mass ((List.range g.r).map g.rim) = (∑ i ∈ range g.r, g.slack i 0) +
      (d.w-g.fromRight (g.r-1) 0)*g.elevation := by
  rw [mass,List.map_map,range_sum]
  have he (i : Nat) : (Shape.area ∘ g.rim) i = g.slack i 0 +
      (if g.r-1 = i then (d.w-g.fromRight i 0)*g.elevation else 0) := by
    simp only [Function.comp_def,rim,Shape.area,slack,ite_true]
    by_cases h : i+1 = g.r
    · rw [show g.r-1 = i by omega]
      simp [h,mul_add]
    · simp [h,show g.r-1 ≠ i by omega]
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq]
  simp [show g.r-1 < g.r by omega]

theorem interior_mass (hr : 1 < g.r) :
    mass g.interior = ∑ j ∈ range (g.c-1), ∑ i ∈ range (g.r-1), (g.inner i j).area := by
  rw [mass,interior,List.map_map,range_sum]
  exact flat_columns (show 0 < g.r-1 by omega) (g.c-1) fun i j => (g.inner i j).area

theorem slack_col (hr : 0 < g.r) (j : Nat) :
    (∑ i ∈ range g.r, g.slack i (j+1)) =
      (∑ i ∈ range (g.r-1), (g.inner i j).area) + (g.lid (j+1)).area := by
  rw [range_head hr]
  simp only [slack,inner,lid,Shape.area,Nat.succ_ne_zero,ite_false,ite_true,Nat.add_sub_cancel]

theorem margin_mass (hr : 1 < g.r) (hc : 0 < g.c) :
    mass g.margin =
      (∑ j ∈ range g.c, ∑ i ∈ range g.r, g.slack i j) + g.offsetArea := by
  have h0 : 0 < g.r := by omega
  rw [margin,mass_append,mass_append,g.rim_mass h0,g.interior_mass hr]
  rw [mass,List.map_map,range_sum,range_head hc,range_head hc]
  simp_rw [g.slack_col h0]
  rw [sum_add_distrib]
  have h : (Shape.area ∘ g.lid) 0 = g.w (g.r-1) 0*g.elevation := rfl
  rw [h,g.right_step (g.r-1) hc,offsetArea]
  simp only [Function.comp_def]
  ring

theorem raised_mass (hr : 1 < g.r) (hc : 0 < g.c) :
    mass (g.actual ++ g.margin) = d.area := by
  have h0 : 0 < g.r := by omega
  have hm : mass g.actual = ∑ j ∈ range g.c, ∑ i ∈ range g.r, g.w i j*g.h i j := by
    rw [mass,actual,List.map_map,range_sum]
    exact flat_columns h0 g.c fun i j => g.w i j*g.h i j
  rw [mass_append,hm,g.margin_mass hr hc,← add_assoc]
  have he := g.raised_balance h0 hc
  simp only [sum_add_distrib] at he
  exact he

end
end ReciprocalSeed.Grid
end

section
namespace ReciprocalSeed

noncomputable section

def Complete (board : Shape) (placed : List Shape) (free : List Budget) : Prop :=
  Tight (2*placed.length) board placed free

namespace Complete

variable {board : Shape} {xs ys : List Shape} {free free' : List Budget}

theorem perm (h : Complete board xs free) (e : xs.Perm ys) : Complete board ys free := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  rw [e.length_eq] at hd
  exact ⟨ds,hd,hp.perm (e.append_right _),(mass_perm (e.append_right _)).symm.trans hm⟩

theorem perm_free (h : Complete board xs free) (e : free.Perm free') :
    Complete board xs free' := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨ds',hd',hp'⟩ := List.perm_comp_forall₂ e.symm hd
  exact ⟨ds',hd',hp.perm (hp'.symm.append_left _),(mass_perm (hp'.append_left _)).trans hm⟩

theorem put {a : Budget} (h : Complete board xs (a :: free))
    (p : ∀ d, Budget.box (2*xs.length) a d →
      Tight (2*xs.length+2*ys.length) d ys free') :
    Complete board (xs ++ ys) (free' ++ free) := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨d,ds',he,hd',rfl⟩ := List.forall₂_cons_left_iff.mp hd
  have hd : Tight (2*xs.length+2*ys.length) d ys free' := by
    rcases he with he|he
    · exact p _ he
    · obtain ⟨cs,hc,hp',hm'⟩ := p _ he
      exact ⟨cs,hc,hp'.turn,hm'.trans (mul_comm _ _)⟩
  obtain ⟨cs,hc,hcp,hcm⟩ := hd
  unfold Complete
  rw [List.length_append,Nat.mul_add]
  have he : 2*xs.length ≤ 2*xs.length+2*ys.length := Nat.le_add_right _ _
  refine ⟨cs ++ ds',List.rel_append hc (hd'.imp fun _ _ h' => h'.mono he),?_,?_⟩
  · simpa only [List.append_assoc] using hp.replace_at hcp
  · rw [mass_append,mass_cons] at hm
    rw [mass_append] at hcm
    rw [mass_append,mass_append,mass_append]
    linarith only [hm,hcm]

end Complete

theorem start_complete :
    Complete unitBoard ((List.range' 1 9).map Shape.tile) (firstRoom :: flank.budgets) := by
  refine ⟨primary :: sideGaps,?_,first_nine,starter_mass⟩
  rw [List.length_map,List.length_range']
  apply List.Forall₂.cons
  · left
    norm_num [Budget.box,Low,firstRoom,primary,quantum,Nat.shiftLeft_eq]
  apply List.Forall₂.cons
  · left
    norm_num [Budget.box,Low,flank,quantum,under,Nat.shiftLeft_eq]
  apply List.Forall₂.cons
  · right
    norm_num [Budget.box,Low,flank,Shape.flip,quantum,under,Nat.shiftLeft_eq]
  apply List.Forall₂.cons
  · left
    norm_num [Budget.box,Low,flank,quantum,under,Nat.shiftLeft_eq]
  exact .nil

end
end ReciprocalSeed
end

section
namespace ReciprocalSeed

noncomputable section

theorem batch_complete {ws out : List Window} {board : Shape} {xs : List Shape}
    {rs : List Row} {acc : List Budget} (hp : Complete board xs (pending ws ++ acc))
    (h : batch ws rs = some out) :
    Complete board (xs ++ rowTiles rs) (remains ws rs ++ acc) := by
  induction rs generalizing ws xs acc with
  | nil => simpa [rowTiles,remains] using hp
  | cons r rs ih =>
    rw [batch] at h
    cases e : addRow r ws with
    | none => simp [e] at h
    | some fresh =>
      simp only [e] at h
      rw [remains,e]
      simp only [rowTiles,List.map_cons,List.flatMap_cons,List.map_append]
      rw [← List.append_assoc,List.append_assoc (remains fresh rs)]
      apply ih _ h
      unfold addRow at e
      cases hf : findParent r.skip ws with
      | none => simp [hf] at e
      | some p =>
        obtain ⟨a,tail⟩ := p
        simp only [hf] at e
        split at e
        · rename_i he
          obtain rfl := Option.some.inj e
          have hk := hp.perm_free ((find_order hf).append_right acc)
          rw [List.cons_append] at hk
          have hy := hk.put (fun _ hb => tight_row hb he)
          rw [pending_cons]
          simpa only [List.append_assoc] using hy
        · contradiction

theorem reserve_complete {q last : Budget} {zs : List Nat} {ws : List Window}
    {board : Shape} {xs : List Shape} {acc : List Budget}
    (hp : Complete board xs (q :: acc)) (h : reserves q zs = some (last,ws)) :
    Complete board (xs ++ gridTiles zs) (last :: (acc ++ pending ws)) := by
  induction zs generalizing q ws xs acc with
  | nil =>
    simp only [reserves,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa [gridTiles,payload,pending] using hp
  | cons z zs ih =>
    rw [reserves] at h
    split at h
    · rename_i hz
      obtain ⟨hp',hf,he⟩ := decode hz
      have ho := hp.put (fun _ hb => Pattern.tight_grid hp' hf hb)
      rw [List.cons_append,he] at ho
      have ho' := ho.perm_free (List.Perm.cons _ List.perm_append_comm)
      cases e : reserves ((mkPattern z).remainder q) zs with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨d,tail⟩ := pair
        simp only [e,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have hx := ih ho' e
        simp only [gridTiles,payload,List.map_cons,List.flatMap_cons,List.map_append,
          List.append_assoc,pending_cons,Pattern.gaps] at hx ⊢
        exact hx
    · contradiction

theorem resume_complete {board : Shape} {xs : List Shape} {last : Budget}
    {ws : List Window} {ts : List Nat} (hp : Complete board xs (last :: pending ws))
    (hv : validRows ws ts = true) :
    Complete board (xs ++ (payload (ts.map fun z => (rowChunk z).map Row.span)).map Shape.tile)
      (last :: remains ws (ts.flatMap rowChunk)) := by
  change Complete board xs ([last] ++ pending ws) at hp
  have hp' : Complete board xs (pending ws ++ [last]) :=
    hp.perm_free List.perm_append_comm
  obtain ⟨out,ho⟩ := valid_batch hv
  have h := batch_complete hp' ho
  have he (tasks : List Nat) : ((tasks.flatMap rowChunk).map Row.span).flatMap Span.labels =
      payload (tasks.map fun z => (rowChunk z).map Row.span) := by
    unfold payload
    induction tasks with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.flatMap_cons,List.map_append,List.flatMap_append,List.map_cons,ih]
  rw [rowTiles,he] at h
  exact h.perm_free List.perm_append_comm

theorem complete_all {zs ts : List Nat} {n : Nat}
    (hzs : zs = grids) (h : seedOK ts = true)
    (he : (payload (tileWork zs ts)).Perm (List.range' 1 n)) :
    Complete unitBoard ((List.range' 1 n).map Shape.tile) (freeBudgets zs ts) := by
  unfold seedOK at h
  rw [← hzs] at h
  unfold freeBudgets
  cases hr : reserves firstRoom zs with
  | none => simp [hr] at h
  | some pair =>
    obtain ⟨last,ws⟩ := pair
    simp only [hr] at h
    have hg := reserve_complete start_complete hr
    rw [← pending_cons] at hg
    have hx := resume_complete hg h
    apply Complete.perm _ (he.map Shape.tile)
    simp only [tileWork,gridTiles,payload,List.cons_append,List.flatMap_cons,List.flatMap_nil,
      List.flatMap_append,List.append_nil,List.map_append,List.append_assoc,Span.labels] at hx ⊢
    exact hx

theorem tight_all {ts : List Nat} {n : Nat} (h : seedOK ts = true)
    (he : (payload (tileWork grids ts)).Perm (List.range' 1 n)) :
    Tight (2*n) unitBoard ((List.range' 1 n).map Shape.tile) (freeBudgets grids ts) := by
  have hm := complete_all (zs:=grids) (ts:=ts) (n:=n) rfl h he
  unfold Complete at hm
  rw [List.length_map,List.length_range'] at hm
  exact hm

theorem tight_prefix :
    Tight 142988 unitBoard ((List.range' 1 71494).map Shape.tile) (freeBudgets grids rows) :=
  tight_all (ts:=rows) (n:=71494) seed_valid labels_full

theorem tight_area {e n : Nat} {bs : List Budget}
    (h : Tight e unitBoard ((List.range' 1 n).map Shape.tile) bs) :
    ∃ ds, List.Forall₂ (Budget.tight e) bs ds ∧
      Pack unitBoard (((List.range' 1 n).map Shape.tile) ++ ds) ∧ mass ds = 1/(1+(n:ℝ)) := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  refine ⟨ds,hd,hp,?_⟩
  rw [mass_append,mass_span (by decide)] at hm
  norm_num [unitBoard,Shape.area] at hm
  rw [one_div]
  linarith only [hm]

theorem prefix_with_area :
    ∃ ds, List.Forall₂ (Budget.tight 142988) (freeBudgets grids rows) ds ∧
      Pack unitBoard (((List.range' 1 71494).map Shape.tile) ++ ds) ∧ mass ds = 1/71495 := by
  have h := tight_area tight_prefix
  rw [show (1:ℝ)+(71494:Nat) = 71495 by norm_num] at h
  exact h

end
end ReciprocalSeed
end
