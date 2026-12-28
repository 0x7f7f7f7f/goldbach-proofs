import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory0
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory1
import Mathlib.Algebra.BigOperators.Intervals

section
section
namespace ReciprocalStrips.Tail
open ReciprocalSeed Reservoir
noncomputable section

theorem oldTip_nonneg (k : ℕ) {r : Shape} (hr : regular r) : 0 ≤ oldTip k r := by
  have hh := hr.1
  have hw := hh.trans_le hr.2
  have ht := lower_pos k
  unfold oldTip EndBound.price
  split <;> positivity

theorem oldTip_high (k : ℕ) {r : Shape} (hr : regular r) :
    oldTip k r ≤ 14/5*(r.h + 90/(index r.h:ℝ)*r.w) := by
  have hh := hr.1
  have hw := hh.trans_le hr.2
  have ht := lower_pos k
  unfold oldTip
  split
  · positivity
  · linarith [mul_le_mul_of_nonneg_right
      (min_le_left (14/5:ℝ) (EndBound.price (lower k/r.h)))
      (show 0 ≤ 90/(index r.h:ℝ)*r.w by positivity)]

theorem oldTip_ge (k : ℕ) {r : Shape} {ns : List ℕ}
    (hr : r.h ≤ level base) (ho : Ordinary r ns)
    (hn : ∀ n ∈ ns, Takes (index r.h) n) :
    ends k (tip r ns) ≤ oldTip k r := by
  have hb := index_bin ho.reg.1 hr
  have hj : first ≤ index r.h := (show first ≤ base by decide).trans (index_ge ho.reg.1 hr)
  have hm := ho.tip_fine (j:=index r.h) (fun n h => (stripe_bounds hj (hn n h) hb).2.1)
  have hs := small_pos ho.tip_usable
  have ht : (tip r ns).h = r.h := rfl
  have h₁ : 0 ≤ 90/(index r.h:ℝ)*r.w := by
    have hw := ho.reg.1.trans_le ho.reg.2
    positivity
  by_cases h : small (tip r ns) < lower k
  · rw [ends,EndBound.potential,ite_eq_left h]
    exact oldTip_nonneg k ho.reg
  have h₂ := le_of_not_gt h
  have hx : lower k ≤ r.h := h₂.trans ((min_le_right _ _).trans_eq ht)
  rw [oldTip,ite_eq_right (not_lt.mpr hx),ends,EndBound.potential,ite_eq_right h]
  rcases le_total (tip r ns).w (tip r ns).h with he|he
  · have h₃ := min_le_left (14/5:ℝ) (EndBound.price (lower k/small (tip r ns)))
    have h₄ := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr (small_le_big (tip r ns)))
    have h₅ : 0 ≤ min (14/5) (EndBound.price (lower k/r.h)) := by
      have := ho.reg.1
      have := lower_pos k
      unfold EndBound.price
      positivity
    have h₆ : big (tip r ns) = r.h := (max_eq_right he).trans ht
    rw [h₆] at h₄ ⊢
    linarith [mul_nonneg h₅ h₁]
  · have h₃ : small (tip r ns) = r.h := (min_eq_right he).trans ht
    have h₄ : big (tip r ns) = (tip r ns).w := max_eq_left he
    rw [h₃,h₄,add_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [div_mul_eq_mul_div]
      linarith
    · have := ho.reg.1
      have := lower_pos k
      unfold EndBound.price
      positivity

def jobs (r : Shape) : ℕ := ⌊r.w/r.h⌋₊

theorem ordinary_of_takes {r : Shape} (h : regular r) (hr : r.h ≤ level base)
    {ns : List ℕ} (hq : ns.length = jobs r) (hn : ∀ n ∈ ns, Takes (index r.h) n) :
    Ordinary r ns := by
  have hb := index_bin h.1 hr
  have hj : first ≤ index r.h := (show first ≤ base by decide).trans (index_ge h.1 hr)
  refine ⟨h,?_,?_,?_⟩
  · intro n hn'
    have hs := stripe_bounds hj (hn n hn') hb
    exact ⟨label_pos (hn n hn').1,hs.1,hs.2.2⟩
  · rw [hq,← le_div_iff₀ h.1]
    exact Nat.floor_le (div_nonneg (h.1.le.trans h.2) h.1.le)
  · rw [hq,← div_lt_iff₀ h.1]
    exact Nat.lt_floor_add_one _

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed Reservoir
noncomputable section

abbrev Spent := List (ℕ × ℝ)
abbrev Orders := List (Shape × List ℕ)
abbrev Defaults := List (ℕ × ℕ)
abbrev History := ℕ → List Shape → Spent → Prop

def charged (l : ℕ) (z : ℕ × ℝ) := ordinaryCost l (roof z.2 z.1)

def rowUse (o : Shape × List ℕ) : Spent := o.2.map fun n => (n,o.1.h)
def spareUse (d : ℕ × ℕ) : ℕ × ℝ := (d.1,level d.2)
def extendUse (z : Spent) (os : Orders) (ds : Defaults) : Spent :=
  z ++ os.flatMap rowUse ++ ds.map spareUse

def earlier (i : ℕ) (x : List Shape) :=
  x.filter fun r => decide (index r.h < q i)
def due (i : ℕ) (x : List Shape) :=
  x.filter fun r => decide (index r.h < atPlace (i+1))
def carry (i : ℕ) (x : List Shape) :=
  x.filter fun r => decide (atPlace (i+1) ≤ index r.h ∧ index r.h < q (i+1))

structure Earned (i : ℕ) (z : Spent) : Prop where
  lower : ∀ p ∈ z, start ≤ p.1
  unique : (z.map Prod.fst).Nodup
  covers : ∀ n, start ≤ n → column n < atPlace i+10 → n ∈ z.map Prod.fst
  payment : ∀ l, base ≤ l → (z.map (charged l)).sum ≤ newLimit l

structure Available (i : ℕ) (h x : List Shape) : Prop where
  heights : ∀ r ∈ x, regular r ∧ r.h ≤ level base ∧ atPlace i ≤ index r.h
  known : (earlier i x).Perm h
  capacity : ∀ l, base ≤ l → (x.map (rows l)).sum / width l ≤ 124/125

structure Delivery (i : ℕ) (x : List Shape) (os : Orders) (ds : Defaults) : Prop where
  exact_rows : os.map Prod.fst = due i x
  orders : ∀ o ∈ os, o.2.length = jobs o.1 ∧ ∀ n ∈ o.2, Takes (index o.1.h) n
  defaults : ∀ d ∈ ds, first ≤ d.2 ∧ atPlace i ≤ d.2 ∧ d.2 < atPlace (i+1) ∧ Takes d.2 d.1

structure Scheduler (H : History) : Prop where
  initial : H 0 [] []
  invariant : ∀ {i h z}, H i h z → Earned i z
  advance : ∀ {i h z x}, H i h z → Available i h x →
    ∃ os ds, Delivery i x os ds ∧ H (i+1) (carry i x) (extendUse z os ds)

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section

structure Block where
  col : ℕ
  lo : ℕ
  size : ℕ
  deriving DecidableEq

def Block.stock (g : Block) := Ico g.lo (g.lo+g.size)

theorem Block.card_stock (g : Block) : g.stock.card = g.size := by
  rw [Block.stock,Nat.card_Ico]
  omega

structure Tiling (k a b : ℕ) (G : Finset Block) : Prop where
  within : ∀ g ∈ G, g.col = k ∧ a ≤ g.lo ∧ g.lo+g.size ≤ b ∧ 494 ≤ g.size ∧ g.size ≤ 512
  total : ∀ f : ℕ → ℝ, ∑ g ∈ G, ∑ n ∈ g.stock, f n = ∑ n ∈ Ico a b, f n

theorem tiling (k p a b : ℕ) (h₁ : a+494*p ≤ b) (h₂ : b ≤ a+512*p) :
    ∃ G : Finset Block, Tiling k a b G := by
  induction p generalizing a with
  | zero =>
    have h : a = b := by omega
    exact ⟨∅,by constructor <;> simp [h]⟩
  | succ p ih =>
    let c := max (a+494) (b-512*p)
    have hc₁ : a+494 ≤ c := le_max_left _ _
    have hc₂ : c ≤ a+512 := by unfold c; omega
    have hc₃ : c+494*p ≤ b := by unfold c; omega
    have hc₄ : b ≤ c+512*p := by unfold c; omega
    obtain ⟨G,hg⟩ := ih c hc₃ hc₄
    let d : Block := ⟨k,a,c-a⟩
    have hd : d ∉ G := fun h => by
      have hx : c ≤ a := (hg.within d h).2.1
      omega
    refine ⟨insert d G,?_,?_⟩
    · intro g h
      rcases mem_insert.mp h with rfl|h
      · dsimp [d]; omega
      · obtain ⟨he,hl,ht⟩ := hg.within g h
        exact ⟨he,by omega,ht⟩
    · intro f
      have hstock : d.stock = Ico a c := by
        unfold Block.stock d
        simp [Nat.add_sub_of_le (show a ≤ c by omega)]
      rw [sum_insert hd,hg.total,hstock]
      exact sum_Ico_consecutive f (by omega) (by omega)

theorem tiles_exist {k : ℕ} (h : base ≤ k) :
    ∃ G, Tiling k (beginAt k) (beginAt (k+1)) G := by
  have he := (count_bounds h).1
  rw [labels,Nat.card_Ico] at he
  apply tiling k ((beginAt (k+1)-beginAt k+511)/512) <;> omega

open scoped Classical in
def pieces (k : ℕ) : Finset Block :=
  if h : base ≤ k then Classical.choose (tiles_exist h) else ∅

theorem pieces_spec {k : ℕ} (h : base ≤ k) : Tiling k (beginAt k) (beginAt (k+1)) (pieces k) := by
  rw [pieces,dite_eq_left h]
  exact Classical.choose_spec (tiles_exist h)

theorem in_piece {k : ℕ} {g : Block} (h : g ∈ pieces k) :
    base ≤ k ∧ g.col = k ∧ 494 ≤ g.size ∧ g.size ≤ 512 ∧ g.stock ⊆ labels k := by
  by_cases hk : base ≤ k
  · obtain ⟨he,hl,ht,hs⟩ := (pieces_spec hk).within g h
    refine ⟨hk,he,hs.1,hs.2,?_⟩
    intro n hn
    exact mem_Ico.mpr ⟨hl.trans (mem_Ico.mp hn).1,(mem_Ico.mp hn).2.trans_le ht⟩
  · simp [pieces,hk] at h

theorem pieces_total {k : ℕ} (h : base ≤ k) (f : ℕ → ℝ) :
    ∑ g ∈ pieces k, ∑ n ∈ g.stock, f n = ∑ n ∈ labels k, f n :=
  (pieces_spec h).total f

def groups (j : ℕ) := (Ico (j+10) (j+30)).biUnion pieces

theorem group_of {j : ℕ} {g : Block} :
    g ∈ groups j ↔ (j+10 ≤ g.col ∧ g.col < j+30) ∧ g ∈ pieces g.col := by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp h
    rw [(in_piece he).2.1]
    exact ⟨mem_Ico.mp hk,he⟩
  · rintro ⟨h,he⟩
    exact mem_biUnion.mpr ⟨g.col,mem_Ico.mpr h,he⟩

theorem group_takes {n j : ℕ} {g : Block} (h : g ∈ groups j) (hn : n ∈ g.stock) :
    Takes j n := by
  obtain ⟨hs,hg⟩ := group_of.mp h
  obtain ⟨hk,_,_,_,hs'⟩ := in_piece hg
  obtain ⟨hl,ht⟩ := (mem_labels (base_pos hk)).mp (hs' hn)
  exact ⟨hl,ht.symm ▸ hs⟩

theorem group_sum (s : Finset ℕ) (f : Block → ℝ) :
    ∑ g ∈ s.biUnion pieces, f g = ∑ k ∈ s, ∑ g ∈ pieces k, f g := by
  apply sum_biUnion
  intro i _ j _ h
  exact disjoint_left.mpr fun g hi hj =>
    h ((in_piece hi).2.1.symm.trans (in_piece hj).2.1)

theorem column_sum {i j : ℕ} (h : i ≤ j) (f : ℕ → ℝ) :
    ∑ k ∈ Ico i j, ∑ n ∈ labels k, f n = ∑ n ∈ Ico (beginAt i) (beginAt j), f n := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [sum_Ico_succ_top h,ih]
    exact sum_Ico_consecutive f (begin_mono h) (begin_mono (by omega))

theorem group_total {j : ℕ} (hj : base ≤ j) (f : ℕ → ℝ) :
    ∑ g ∈ groups j, ∑ n ∈ g.stock, f n = ∑ n ∈ band j, f n := by
  rw [groups,group_sum,band,← column_sum (show j+10 ≤ j+30 by omega)]
  refine sum_congr rfl fun k hk => pieces_total ?_ f
  have := (mem_Ico.mp hk).1
  omega

theorem group_size {j : ℕ} (hj : base ≤ j) :
    ∑ g ∈ groups j, (g.size:ℝ) = (band j).card := by
  simpa [Block.card_stock] using group_total hj (fun _ => 1)

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

def density (j k : ℕ) : ℝ :=
  if j+10 ≤ k ∧ k < j+30 then 1/((band j).card:ℝ) else 0
def requests (k : ℕ) (r : Shape) := (jobs r:ℝ)*density (index r.h) k
def cover (k : ℕ) := max base (k-29)

theorem density_nonneg (j k : ℕ) : 0 ≤ density j k := by
  unfold density
  split <;> positivity

theorem requests_nonneg (k : ℕ) (r : Shape) : 0 ≤ requests k r :=
  mul_nonneg (Nat.cast_nonneg _) (density_nonneg _ _)

theorem cover_bounds {j k : ℕ} (hj : base ≤ j) (hk : j+10 ≤ k ∧ k < j+30) :
    base ≤ cover k ∧ cover k ≤ j ∧ j < cover k+20 := by
  unfold cover
  omega

theorem jobs_bound {r : Shape} {j : ℕ} (hr : regular r) (hb : Bin j r.h) (hj : base ≤ j) :
    (jobs r:ℝ)*60 ≤ ((band j).card:ℝ)*j*r.w := by
  have hq : (jobs r:ℝ)*r.h ≤ r.w :=
    (le_div_iff₀ hr.1).mp (Nat.floor_le (div_nonneg (hr.1.le.trans hr.2) hr.1.le))
  have hm : (jobs r:ℝ)*level (j+1) ≤ r.w :=
    (mul_le_mul_of_nonneg_left hb.1.le (Nat.cast_nonneg _)).trans hq
  have hs : (60:ℝ) ≤ ((band j).card:ℝ)*j*level (j+1) := by
    rw [level,Nat.cast_add,Nat.cast_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [band_size hj]
  have h₁ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (jobs r))
  have h₂ := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ ((band j).card:ℝ)*j by positivity)
  linarith

theorem requests_bound {r : Shape} (k : ℕ) (hr : regular r) (ht : r.h ≤ level base) :
    requests k r ≤ rows (cover k) r/width (cover k) := by
  have hb := index_bin hr.1 ht
  have hj := index_ge hr.1 ht
  have hw := hr.1.trans_le hr.2
  unfold requests density
  split
  · rename_i hk
    obtain ⟨hx,hl,hu⟩ := cover_bounds hj hk
    have he : lower (cover k) < r.h ∧ r.h ≤ level (cover k) :=
      (bin_hit hb (base_pos hx)).mpr ⟨hl,hu⟩
    rw [rows,ite_eq_left he,width]
    have hi : (index r.h:ℝ) ≤ (cover k:ℝ)+19 :=
      by exact_mod_cast (show index r.h ≤ cover k+19 by omega)
    have hs : (0:ℝ) < (band (index r.h)).card := by exact_mod_cast band_pos hj
    have hh := mul_le_mul_of_nonneg_right hi
      (show 0 ≤ ((band (index r.h)).card:ℝ)*r.w by positivity)
    field_simp
    linarith [jobs_bound hr hb hj]
  · rw [mul_zero]
    apply div_nonneg _ (width_pos _).le
    unfold rows
    split <;> linarith

theorem requests_list {rs : List Shape} (k : ℕ)
    (hr : ∀ r ∈ rs, regular r ∧ r.h ≤ level base)
    (ht : ∀ j, base ≤ j → (rs.map (rows j)).sum/width j ≤ 124/125) :
    (rs.map (requests k)).sum ≤ 124/125 := by
  apply le_trans _ (ht (cover k) (le_max_left _ _))
  rw [div_eq_inv_mul]
  apply map_le
  intro r h
  rw [← div_eq_inv_mul]
  exact requests_bound k (hr r h).1 (hr r h).2

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section

theorem sum_over {I : Type} (s : Finset I) (f : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) /a = ∑ i ∈ s, f i /a := by
  simp only [div_eq_mul_inv,sum_mul]

def Block.avg (g : Block) (f : ℕ → ℝ) := (∑ n ∈ g.stock, f n)/g.size
def uniform (j : ℕ) (f : ℕ → ℝ) := (∑ n ∈ band j, f n)/(band j).card
def prob (j : ℕ) (g : Block) := (g.size:ℝ)/(band j).card

theorem Block.avg_nonneg {g : Block} {f : ℕ → ℝ}
    (h : ∀ n ∈ g.stock, 0 ≤ f n) : 0 ≤ g.avg f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem Block.avg_sub (g : Block) (f t : ℕ → ℝ) :
    g.avg f - g.avg t = g.avg (fun n => f n - t n) := by
  rw [Block.avg,Block.avg,Block.avg,← sub_div,sum_sub_distrib]

theorem Block.avg_total {g : Block} {f : ℕ → ℝ} {S : ℝ} (hs : 0 < g.size)
    (h : ∀ n ∈ g.stock, f n ≤ S) : g.avg f ≤ S := by
  have h₁ : (0:ℝ) < g.size := by exact_mod_cast hs
  rw [Block.avg,div_le_iff₀ h₁]
  have he := sum_le_sum (s:=g.stock) (f:=f) (g:=fun _ => S) h
  simpa [Block.card_stock,mul_comm] using he

theorem Block.avg_sum {A : Type} (g : Block) (s : Finset A) (f : A → ℕ → ℝ) :
    ∑ b ∈ s, g.avg (f b) = g.avg (fun n => ∑ b ∈ s, f b n) := by
  simp only [Block.avg,← sum_over]
  rw [sum_comm]

theorem uniform_sum {A : Type} (j : ℕ) (s : Finset A) (f : A → ℕ → ℝ) :
    ∑ b ∈ s, uniform j (f b) = uniform j (fun n => ∑ b ∈ s, f b n) := by
  simp only [uniform,← sum_over]
  rw [sum_comm]

theorem sum_on {α : Type} (s : Finset α) (f : α → ℝ) :
    ∑ g : s, f g = ∑ g ∈ s, f g := by
  rw [Finset.univ_eq_attach]
  exact s.sum_attach f

theorem prob_sum {j : ℕ} (h : base ≤ j) : ∑ g : groups j, prob j g = 1 := by
  rw [sum_on _ (prob j)]
  simp only [prob,← sum_over,group_size h]
  exact div_self (by have := band_pos h; positivity)

theorem average_prob {j : ℕ} (h : base ≤ j) (f : ℕ → ℝ) :
    ∑ g : groups j, g.val.avg f * prob j g = uniform j f := by
  rw [sum_on _ (fun g => g.avg f * prob j g)]
  rw [uniform,← group_total h,sum_over]
  refine sum_congr rfl fun g hg => ?_
  have hs : 0 < g.size :=
    (show 0 < 494 by decide).trans_le (in_piece (group_of.mp hg).2).2.2.1
  unfold Block.avg prob
  field_simp

theorem pick_prob {j : ℕ} {g : Block} (h : g ∈ pieces g.col) (w : ℝ) :
    ∑ a : groups j, (if a.val = g then w else 0)*prob j a =
      w * (g.size:ℝ) * density j g.col := by
  rw [sum_on _ (fun k : Block => (if k = g then w else 0)*prob j k)]
  simp only [ite_mul,zero_mul,sum_ite_eq',group_of,h,and_true,density]
  split <;> simp [prob]
  ring

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section

/-- Pair each left entry with the right entry at the same offset or the
next offset. When one right entry must be omitted, omit a maximum. -/
theorem compare_odd {m : ℕ} (f g : ℕ → ℝ) (hm : 0 < m)
    (h : ∀ i, i < m → f i ≤ g i + 1 ∧ f i ≤ g (1+i) + 1) :
    (∑ i ∈ range m, f i)/(m:ℝ) ≤ (∑ i ∈ range (m+1), g i)/((m+1:ℕ):ℝ) + 1 := by
  obtain ⟨t,ht,hg⟩ := exists_max_image (range (m+1)) g ⟨m,mem_range.mpr (by omega)⟩
  have ht' := mem_range.mp ht
  have h₁ : ∑ i ∈ range t, f i ≤ (∑ i ∈ range t, g i) + t := by
    have hs := sum_le_sum (s:=range t) (f:=f) (g:=fun i => g i+1)
      (fun i hi => (h i ((mem_range.mp hi).trans_le (by omega))).1)
    simpa [sum_add_distrib] using hs
  have h₂ : ∑ i ∈ Ico t m, f i ≤ (∑ i ∈ Ico (t+1) (m+1), g i) + ((m:ℝ)-t) := by
    have hs := sum_le_sum (s:=Ico t m) (f:=f) (g:=fun i => g (1+i)+1)
      (fun i hi => (h i (mem_Ico.mp hi).2).2)
    rw [sum_add_distrib,sum_Ico_add,sum_const,Nat.card_Ico,nsmul_eq_mul,
      Nat.cast_sub (by omega),mul_one] at hs
    exact hs
  have he : ∑ i ∈ range m, f i ≤ (∑ i ∈ range (m+1), g i) - g t + m := by
    rw [← sum_range_add_sum_Ico f (show t ≤ m by omega),
        ← sum_range_add_sum_Ico g (show t+1 ≤ m+1 by omega),sum_range_succ]
    linarith
  have hh : ∑ i ∈ range (m+1), g i ≤ ((m+1:ℕ):ℝ)*g t := by
    simpa using sum_le_sum (s:=range (m+1)) (f:=g) (g:=fun _ => g t) hg
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hq := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (m+1))
  push_cast at hh hq ⊢
  field_simp
  linarith

theorem compare_even {m : ℕ} (f g : ℕ → ℝ) (hm : 0 < m)
    (h : ∀ i, i < m → f i ≤ g i + 1) :
    (∑ i ∈ range m, f i)/(m:ℝ) ≤ (∑ i ∈ range m, g i)/(m:ℝ) + 1 := by
  have hs := sum_le_sum (s:=range m) (f:=f) (g:=fun i => g i+1)
    (fun i hi => h i (mem_range.mp hi))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hs
  field_simp
  linarith

namespace Block

def left (a : Block) : Block := ⟨a.col,a.lo,a.size/2⟩
def right (a : Block) : Block := ⟨a.col,a.lo+a.size/2,a.size-a.size/2⟩

variable (a : Block)

theorem left_stock : a.left.stock ⊆ a.stock := by
  intro n hn
  unfold stock left at hn
  simp only [mem_Ico] at hn
  exact mem_Ico.mpr ⟨hn.1,by omega⟩

theorem right_stock : a.right.stock ⊆ a.stock := by
  intro n hn
  unfold stock right at hn
  simp only [mem_Ico] at hn
  exact mem_Ico.mpr (by omega)

theorem disjoint : Disjoint a.left.stock a.right.stock := by
  exact disjoint_left.mpr fun _ h₁ h₂ => not_lt.mpr (mem_Ico.mp h₂).1 (mem_Ico.mp h₁).2

theorem divided (f : ℕ → ℝ) :
    (∑ n ∈ a.left.stock, f n) + ∑ n ∈ a.right.stock, f n = ∑ n ∈ a.stock, f n := by
  dsimp only [stock,left,right]
  rw [show a.lo+a.size/2+(a.size-a.size/2) = a.lo+a.size by omega]
  exact sum_Ico_consecutive f (by omega) (by omega)

theorem offsets (f : ℕ → ℝ) :
    a.avg f = (∑ i ∈ range a.size, f (a.lo+i))/(a.size:ℝ) := by
  rw [avg,stock,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

theorem compare (f : ℕ → ℝ) {D : ℕ} (hD : a.size ≤ 2*D) (hm : 2 ≤ a.size)
    (h : ∀ n ∈ a.stock, ∀ k ∈ a.stock, n < k → k ≤ n+D → f n ≤ f k + 1) :
    a.left.avg f ≤ a.right.avg f + 1 := by
  rw [offsets,offsets]
  dsimp only [left,right]
  let m := a.size/2
  have hb : a.size-a.size/2 = m ∨ a.size-a.size/2 = m+1 := by unfold m; omega
  have hm' : 0 < m := by unfold m; omega
  have h₁ (i : ℕ) (hi : i < m) : f (a.lo+i) ≤ f (a.lo+m+i)+1 := by
    unfold m at *
    exact h _ (mem_Ico.mpr (by omega)) _ (mem_Ico.mpr (by omega)) (by omega) (by omega)
  rcases hb with he|he
  · rw [he]
    exact compare_even (fun i => f (a.lo+i)) (fun i => f (a.lo+m+i)) hm' h₁
  · rw [he]
    apply compare_odd (fun i => f (a.lo+i)) (fun i => f (a.lo+m+i)) hm'
    intro i hi
    refine ⟨h₁ i hi,?_⟩
    unfold m at *
    exact h _ (mem_Ico.mpr (by omega)) _ (mem_Ico.mpr (by omega)) (by omega) (by omega)

end Block
end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset Allocation Allocation.Quota
open scoped Classical
noncomputable section

variable {A I B : Type} [Fintype I] [Fintype A]

theorem pos_sum {f : B → ℝ} (s : Finset B) (h : ∀ t : Finset B, ∑ b ∈ t, f b ≤ 1) :
    ∑ b ∈ s, max (f b) 0 ≤ 1 := by
  have hs := h (s.filter fun b => 0 ≤ f b)
  rw [sum_filter] at hs
  apply le_trans _ hs
  apply sum_le_sum
  intro b _
  split
  · rename_i ht
    exact (max_eq_left ht).le
  · rename_i ht
    exact (max_eq_right (le_of_not_ge ht)).le

theorem diff_round (o : I → A) (q : A → ℕ) (v : B → I → ℝ)
    (price : B → ℝ) (hp : ∀ b, 0 < price b)
    (h : ∀ i, ∀ s : Finset B, |∑ b ∈ s, v b i/price b| ≤ 1)
    (x : I → ℝ) (hx : Inside x) (ho : ∀ a, eval (ind o a) x = q a) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ a, eval (ind o a) y = q a) ∧
      (∀ b, eval (v b) y ≤ eval (v b) x+2*price b) ∧ Extends x y := by
  let p := fun b i => max (v b i/price b) 0
  let n := fun b i => max (-(v b i/price b)) 0
  have h₁ (i : I) (s : Finset B) : ∑ b ∈ s, p b i ≤ 1 :=
    pos_sum (f:=fun b => v b i/price b) s (fun t => (abs_le.mp (h i t)).2)
  have h₂ (i : I) (s : Finset B) : ∑ b ∈ s, n b i ≤ 1 := by
    apply pos_sum (f:=fun b => -(v b i/price b))
    intro t
    rw [sum_neg_distrib]
    linarith [(abs_le.mp (h i t)).1]
  obtain ⟨y,hy,hq,hb,he⟩ := unlimited o q p n (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) h₁ h₂ x hx ho
  refine ⟨y,hy,hq,?_,he⟩
  intro b
  have hn (z : I → ℝ) : eval (net p n b) z * price b = eval (v b) z := by
    unfold eval net
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have hw := hp b
    have hd : p b i - n b i = v b i/price b := by
      unfold p n
      rcases le_total (v b i/price b) 0 with hv|hv
      · rw [max_eq_right hv,max_eq_left (neg_nonneg.mpr hv)]
        ring
      · rw [max_eq_left hv,max_eq_right (neg_nonpos.mpr hv),sub_zero]
    rw [hd]
    field_simp
  have hh := mul_le_mul_of_nonneg_right (hb b) (hp b).le
  rw [hn,add_mul,hn] at hh
  linarith

namespace Block

def fraction (g : Block) : ℝ := (g.left.size:ℝ)/g.size

def variation (g : Block) (f : ℕ → ℝ) :=
  if 2 ≤ g.size then g.left.avg f - g.right.avg f else 0

theorem equivalent {g : Block} {D : ℕ} (hD : g.size ≤ D*2)
    (f : ℕ → ℝ)
    (h : ∀ n ∈ g.stock, ∀ m ∈ g.stock, n < m → m ≤ n+D → |f n-f m| ≤ 1) :
    |g.left.avg f - g.right.avg f| ≤ 1 ∨ g.size < 2 := by
  by_cases hs : 2 ≤ g.size
  · left
    have h₁ := g.compare f (D:=D) (by omega) hs (fun n hn m hm hnm hd => by
      linarith [(abs_le.mp (h n hn m hm hnm hd)).2])
    have h₂ := g.compare (fun i => -f i) (D:=D) (by omega) hs (fun n hn m hm hnm hd => by
      linarith [(abs_le.mp (h n hn m hm hnm hd)).1])
    have hneg (a : Block) : a.avg (fun i => -f i) = -a.avg f := by
      rw [avg,avg,sum_neg_distrib,neg_div]
    rw [hneg,hneg] at h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact .inr (lt_of_not_ge hs)

theorem div_avg (a : Block) (f : ℕ → ℝ) (v : ℝ) :
    a.avg f /v = a.avg (fun n => f n/v) := by
  rw [avg,avg,← sum_over]
  ring

theorem change_total {g : Block} {D : ℕ} (hD : g.size ≤ D*2)
    (f : B → ℕ → ℝ) (price : B → ℝ)
    (h : ∀ n ∈ g.stock, ∀ m ∈ g.stock, n < m → m ≤ n+D → ∀ t : Finset B,
      |∑ b ∈ t, (f b n-f b m)/price b| ≤ 1)
    (s : Finset B) : |∑ b ∈ s, g.variation (f b)/price b| ≤ 1 := by
  by_cases he : 2 ≤ g.size
  · simp only [variation,ite_eq_left he,sub_div,div_avg,sum_sub_distrib]
    rw [avg_sum,avg_sum]
    apply (equivalent hD _ ?_).resolve_right (not_lt.mpr he)
    intro n hn m hm hnm hd
    rw [← sum_sub_distrib]
    simpa only [sub_div] using h n hn m hm hnm hd s
  · simp [variation,he]

end Block
end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset Allocation
noncomputable section

variable {A : Type} [Fintype A]

def hits (f : A → Block) (g : Block) := (univ.filter (fun a => f a = g)).card

theorem hits_eq (f : A → Block) (g : Block) :
    (hits f g:ℝ) = ∑ a, if f a = g then (1:ℝ) else 0 := by
  simp [hits]

theorem size_pos {j : ℕ} {g : Block} (h : g ∈ groups j) : 0 < g.size :=
  (show 0 < 494 by decide).trans_le (in_piece (group_of.mp h).2).2.2.1

theorem charges {g : Block} {j : ℕ} {p : ℕ → ℕ → ℝ} {S : ℝ}
    (hg : g ∈ groups j)
    (hp : ∀ n ∈ band j, ∀ s : Finset ℕ, ∑ b ∈ s, p b n ≤ S)
    (s : Finset ℕ) :
    ∑ b ∈ s, g.avg (p b) ≤ S := by
  rw [Block.avg_sum]
  exact Block.avg_total (size_pos hg) (fun n hn => hp n (mem_band.mpr (group_takes hg hn)) s)

/-- Round all positions from one stage at the same time. Occupancies of
each block and the signed changes in every output bin are measured jointly. -/
theorem first_round {S : ℝ} (hS : 0 < S) (idx : A → ℕ) (hj : ∀ a, base ≤ idx a)
    (p d : A → ℕ → ℕ → ℝ)
    (hp : ∀ a b, ∀ n ∈ band (idx a), 0 ≤ p a b n)
    (hd : ∀ a b, ∀ n ∈ band (idx a), 0 ≤ d a b n)
    (hp' : ∀ a, ∀ n ∈ band (idx a), ∀ s : Finset ℕ, ∑ b ∈ s, p a b n ≤ S)
    (hd' : ∀ a, ∀ n ∈ band (idx a), ∀ s : Finset ℕ, ∑ b ∈ s, d a b n ≤ S) :
    ∃ f : A → Block, (∀ a, f a ∈ groups (idx a)) ∧
      (∀ g, g ∈ pieces g.col →
        (hits f g:ℝ) ≤ (g.size:ℝ)*(∑ a, density (idx a) g.col) + 42/17) ∧
      ∀ b, ∑ a, (f a).avg (fun n => p a b n - d a b n) ≤
        ∑ a, uniform (idx a) (fun n => p a b n - d a b n) + 84/25*S := by
  let O := fun a => ↥(groups (idx a))
  let w := 34/25*S
  let P : Block ⊕ ℕ → (a : A) → O a → ℝ :=
    Sum.elim (fun g _ u => if u.val = g then w else 0)
      (fun b a u => u.val.avg (p a b))
  let N : Block ⊕ ℕ → (a : A) → O a → ℝ :=
    Sum.elim (fun _ _ _ => 0)
      (fun b a u => u.val.avg (d a b))
  have hP (b : Block ⊕ ℕ) (a : A) (u : O a) : 0 ≤ P b a u := by
    cases b with
    | inl g =>
      simp only [P,Sum.elim_inl,w]
      split <;> positivity
    | inr b => exact Block.avg_nonneg fun n hn => hp a b n (mem_band.mpr (group_takes u.property hn))
  have hN (b : Block ⊕ ℕ) (a : A) (u : O a) : 0 ≤ N b a u := by
    cases b with
    | inl g => exact le_rfl
    | inr b => exact Block.avg_nonneg fun n hn => hd a b n (mem_band.mpr (group_takes u.property hn))
  have hP' (a : A) (u : O a) (s : Finset (Block ⊕ ℕ)) :
      ∑ b ∈ s, P b a u ≤ 59/25*S := by
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp only [P,Sum.elim_inl,Sum.elim_inr,sum_ite_eq]
    have h := charges u.property (hp' a) s.toRight
    unfold w
    split <;> linarith
  have hN' (a : A) (u : O a) (s : Finset (Block ⊕ ℕ)) :
      ∑ b ∈ s, N b a u ≤ S := by
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp only [N,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add]
    exact charges u.property (hd' a) s.toRight
  let x := fun (a : A) (u : O a) => prob (idx a) u
  have hx (a : A) (u : O a) : 0 ≤ x a u := by
    unfold x prob
    positivity
  obtain ⟨f,hf⟩ := Quota.option P N (by positivity : 0 ≤ 59/25*S) hS.le
    (by positivity) hP hN hP' hN' x hx (fun a => prob_sum (hj a))
  let F := fun a => (f a).val
  refine ⟨F,fun a => (f a).property,?_,?_⟩
  · intro g hg
    have h := hf (.inl g)
    simp only [P,N,x,Sum.elim_inl,sub_zero] at h
    have h₁ : ∑ a, (if (f a).val = g then w else 0) = w*hits F g := by
      rw [hits_eq,mul_sum]
      simp [F,mul_ite]
    have h₂ (a : A) : ∑ u : O a, (if u.val = g then w else 0)*prob (idx a) u =
        w * g.size * density (idx a) g.col := pick_prob hg w
    rw [h₁,sum_congr rfl (fun a _ => h₂ a),← mul_sum] at h
    unfold w at h
    apply le_of_mul_le_mul_right _ hS
    linarith
  · intro b
    have h := hf (.inr b)
    simp only [P,N,x,Sum.elim_inr,Block.avg_sub] at h
    have h₁ (a : A) : ∑ u : O a, u.val.avg (fun n => p a b n-d a b n)*prob (idx a) u =
        uniform (idx a) (fun n => p a b n-d a b n) :=
      average_prob (hj a) _
    rw [sum_congr rfl (fun a _ => h₁ a)] at h
    unfold F
    linarith

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section
namespace Block

def child (g : Block) (y : ℝ) : Block := if y = 1 then g.left else g.right

theorem child_stock (g : Block) (y : ℝ) : (g.child y).stock ⊆ g.stock := by
  rw [child]
  split
  · exact g.left_stock
  · exact g.right_stock

theorem child_size {g : Block} {D : ℕ} (y : ℝ) (h : g.size ≤ D*2) :
    (g.child y).size ≤ D := by
  rw [child]
  split
  · dsimp [left];omega
  · dsimp [right];omega

theorem total (g : Block) (f : ℕ → ℝ) :
    g.avg f * g.size = ∑ n ∈ g.stock, f n := by
  by_cases h : g.size = 0
  · simp [h,stock]
  · rw [avg,div_mul_cancel₀ _ (by exact_mod_cast h)]

theorem merge {g : Block} (h : 0 < g.size) (f : ℕ → ℝ) :
    g.avg f = g.right.avg f + g.variation f*g.fraction := by
  have h₁ : g.left.size + g.right.size = g.size := by dsimp [left,right];omega
  have h₂ : (g.left.size:ℝ) + g.right.size = g.size := by exact_mod_cast h₁
  have hs : (0:ℝ) < g.size := by exact_mod_cast h
  have h₃ := g.divided f
  rw [← total,← total,← total] at h₃
  apply mul_right_cancel₀ hs.ne'
  rw [add_mul,mul_assoc,fraction,div_mul_cancel₀ _ hs.ne']
  unfold variation
  split
  · linarith [congrArg (fun t => g.right.avg f * t) h₂]
  · rename_i ht
    have hz : g.left.size = 0 := by dsimp [left]; omega
    rw [hz,Nat.cast_zero] at h₂ h₃ ⊢
    simp only [zero_add] at h₂
    rw [h₂] at h₃
    linarith

theorem choose_avg {g : Block} {y : ℝ} (h : y = 0 ∨ y = 1)
    (h₀ : g.left.size = 0 → y = 0) (f : ℕ → ℝ) :
    (g.child y).avg f = g.right.avg f + g.variation f*y := by
  rcases h with rfl|rfl
  · simp [child]
  · have hg : 2 ≤ g.size := by
      by_contra! h'
      exact one_ne_zero (h₀ (by dsimp [left]; omega))
    simp [child,variation,hg]

theorem fraction_bounds {g : Block} (h : 0 < g.size) :
    0 ≤ g.fraction ∧ g.fraction ≤ 1 := by
  unfold fraction
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < g.size),one_mul]
  exact_mod_cast (show g.left.size ≤ g.size by dsimp [left];omega)

theorem child_positive {g : Block} {y : ℝ} (h : 0 < g.size)
    (h₀ : g.left.size = 0 → y = 0) : 0 < (g.child y).size := by
  rw [child]
  split
  · rename_i he
    by_contra! hh
    have hz := h₀ (by omega)
    linarith
  · dsimp [right];omega

theorem distinct {g : Block} (h : 0 < g.size) : g.left ≠ g.right := by
  intro he
  have h₁ := congrArg Block.lo he
  have h₂ := congrArg Block.size he
  dsimp [left,right] at h₁ h₂
  omega

theorem child_eq {g : Block} (h : 0 < g.size) {x y : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    g.child x = g.child y ↔ x = y := by
  have h₁ := distinct h
  have h₂ := h₁.symm
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [child,h₁,h₂]

end Block
end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset Allocation
noncomputable section

variable {A : Type} [Fintype A]

/-- All positions sharing one block together fill it, and different
blocks have disjoint label sets. -/
structure Full (u : A → Block) : Prop where
  pos : ∀ a, 0 < (u a).size
  count : ∀ a, hits u (u a) = (u a).size
  unique : ∀ a b n, n ∈ (u a).stock → n ∈ (u b).stock → u a = u b

def owners (u : A → Block) := univ.image u
def owner (u : A → Block) (a : A) : owners u := ⟨u a,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
def quotas (u : A → Block) (g : owners u) := g.val.left.size

namespace Full

variable {u : A → Block}

theorem identity (u : A → Block) (g : owners u) (z : A → ℝ) :
    eval (ind (owner u) g) z = ∑ a ∈ univ.filter (fun a => u a = g.val), z a := by
  rw [eval,sum_filter]
  apply sum_congr rfl
  intro a _
  have he : owner u a = g ↔ u a = g.val :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  simp [ind,he,ite_mul]

theorem initial (h : Full u) (g : owners u) :
    eval (ind (owner u) g) (fun a => (u a).fraction) = quotas u g := by
  rw [identity]
  have hg : g.val ∈ univ.image u := g.property
  obtain ⟨b,_,hb⟩ := mem_image.mp hg
  have he : hits u g.val = g.val.size := by rw [← hb,h.count]
  have hs : (0:ℝ) < g.val.size := by rw [← hb]; exact_mod_cast h.pos b
  rw [sum_congr rfl (g:=fun _ => g.val.fraction) (fun a ha => congrArg Block.fraction
    (mem_filter.mp ha).2),sum_const,nsmul_eq_mul]
  change (hits u g.val:ℝ)*g.val.fraction = _
  rw [he,Block.fraction]
  unfold quotas
  field_simp

def refined (u : A → Block) (y : A → ℝ) := fun a => (u a).child (y a)

theorem refined_full (h : Full u) {y : A → ℝ}
    (hy : ∀ a, y a = 0 ∨ y a = 1)
    (h₀ : ∀ a, (u a).left.size = 0 → y a = 0)
    (hq : ∀ g, eval (ind (owner u) g) y = quotas u g) :
    Full (refined u y) := by
  have hpos (a : A) := Block.child_positive (h.pos a) (h₀ a)
  have hsub (a : A) : (refined u y a).stock ⊆ (u a).stock := Block.child_stock _ _
  have heq (a b : A) : refined u y a = refined u y b ↔ u a = u b ∧ y a = y b := by
    constructor
    · intro he
      have hr := hpos a
      change 0 < (refined u y a).size at hr
      have hn : (refined u y a).lo ∈ (refined u y a).stock := mem_Ico.mpr (by omega)
      have hn'' : (refined u y a).lo ∈ (refined u y b).stock := by rw [← he]; exact hn
      have ht := h.unique a b _ (hsub a hn) (hsub b hn'')
      refine ⟨ht,?_⟩
      unfold refined at he
      rw [← ht] at he
      exact (Block.child_eq (h.pos a) (hy a) (hy b)).mp he
    · rintro ⟨hu,hv⟩
      simp only [refined,hu,hv]
  refine ⟨hpos,?_,?_⟩
  · intro a
    have hq' := hq (owner u a)
    rw [identity] at hq'
    change ∑ b ∈ univ.filter (fun b => u b = u a), y b = ((u a).left.size:ℝ) at hq'
    let V := univ.filter (fun b => u b = u a)
    have hcount : ((hits (refined u y) (refined u y a)):ℝ) =
        ∑ b ∈ V, if y b = y a then 1 else 0 := by
      rw [hits_eq]
      unfold V
      rw [sum_filter]
      apply sum_congr rfl
      intro b _
      simp only [heq]
      by_cases h : u b = u a <;> simp [h]
    have hs : (∑ _ ∈ V, (1:ℝ)) = ((u a).size:ℝ) := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact congrArg Nat.cast (h.count a)
    change ∑ b ∈ V, y b = ((u a).left.size:ℝ) at hq'
    suffices (hits (refined u y) (refined u y a):ℝ) = ((refined u y a).size:ℝ) from
      by exact_mod_cast this
    rw [hcount]
    unfold refined
    rcases hy a with hy'|hy'
    · rw [hy',Block.child,ite_eq_right zero_ne_one]
      have ht : (∑ b ∈ V, if y b = 0 then (1:ℝ) else 0) = ∑ b ∈ V, (1-y b) := by
        refine sum_congr rfl fun b _ => ?_
        rcases hy b with hb|hb <;> simp [hb]
      rw [ht,sum_sub_distrib,hs,hq']
      dsimp [Block.right,Block.left]
      rw [Nat.cast_sub (by omega)]
    · rw [hy',Block.child,ite_eq_left rfl]
      apply Eq.trans _ hq'
      exact sum_congr rfl fun b _ => by rcases hy b with hb|hb <;> simp [hb]
  · intro a b n ha hb
    have ht := h.unique a b n (hsub a ha) (hsub b hb)
    unfold refined
    unfold refined at ha hb
    rw [← ht] at hb ⊢
    unfold Block.child at ha hb ⊢
    by_cases h₁ : y a = 1 <;> by_cases h₂ : y b = 1 <;> simp [h₁,h₂] at ha hb ⊢
    · exact False.elim (disjoint_left.mp (u a).disjoint ha hb)
    · exact False.elim (disjoint_left.mp (u a).disjoint hb ha)

end Full
end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset Allocation
noncomputable section

variable {A B : Type} [Fintype A]
namespace Full

theorem bisect {u : A → Block} (h : Full u) {D : ℕ} (hs : ∀ a, (u a).size ≤ D*2)
    (f : A → B → ℕ → ℝ) (price : B → ℝ) (hp : ∀ b, 0 < price b)
    (hc : ∀ a, ∀ n ∈ (u a).stock, ∀ m ∈ (u a).stock,
      n < m → m ≤ n+D → ∀ s : Finset B,
      |∑ b ∈ s, (f a b n-f a b m)/price b| ≤ 1) :
    ∃ u' : A → Block, Full u' ∧
    (∀ a, (u' a).stock ⊆ (u a).stock) ∧ (∀ a, (u' a).size ≤ D) ∧
    ∀ b, ∑ a, (u' a).avg (f a b) ≤ ∑ a, (u a).avg (f a b) + 2*price b := by
  let v := fun b a => (u a).variation (f a b)
  let x := fun a => (u a).fraction
  have h₁ := fun a => Block.change_total (hs a) (f a) price (hc a)
  have h₂ : Quota.Inside x := fun a => Block.fraction_bounds (h.pos a)
  obtain ⟨y,hy,hq,hv,he⟩ := diff_round (owner u) (quotas u) v price hp h₁ x h₂ h.initial
  have h₀ (a : A) (hz : (u a).left.size = 0) : y a = 0 := by
    have hx : x a = 0 := by simp [x,Block.fraction,hz]
    exact (he a (.inl hx)).trans hx
  refine ⟨refined u y,h.refined_full hy h₀ hq,fun a => (u a).child_stock (y a),
    fun a => Block.child_size _ (hs a),?_⟩
  intro b
  have he' (a : A) : (refined u y a).avg (f a b) =
      (u a).avg (f a b) + (v b a * y a - v b a*x a) := by
    rw [refined,Block.choose_avg (hy a) (h₀ a),Block.merge (h.pos a)]
    unfold v x
    ring
  rw [sum_congr rfl (fun a _ => he' a),sum_add_distrib,sum_sub_distrib]
  have ht := hv b
  unfold eval at ht
  linarith

theorem single {u : A → Block} (h : Full u) (hs : ∀ a, (u a).size ≤ 1) :
    ∃ g : A → ℕ, Function.Injective g ∧ (∀ a, g a ∈ (u a).stock) ∧
      ∀ a f, (u a).avg f = f (g a) := by
  have he (a : A) : (u a).size = 1 := le_antisymm (hs a) (h.pos a)
  have ht (a : A) : (u a).stock = {(u a).lo} := by
    ext n
    rw [Block.stock,he,mem_Ico,mem_singleton]
    omega
  have hmem (a : A) : (u a).lo ∈ (u a).stock := by rw [ht]; simp
  refine ⟨fun a => (u a).lo,?_,hmem,?_⟩
  · intro a b hab
    have hh : u b = u a := h.unique b a _ (show (u a).lo ∈ (u b).stock by
      rw [show (u a).lo = (u b).lo from hab]; exact hmem _) (hmem a)
    have hcard : (univ.filter (fun x => u x = u a)).card = 1 := (h.count a).trans (he a)
    obtain ⟨d,hd⟩ := card_eq_one.mp hcard
    have ha : a ∈ univ.filter (fun x => u x = u a) := by simp
    have hb : b ∈ univ.filter (fun x => u x = u a) := by simp [hh]
    rw [hd,mem_singleton] at ha hb
    exact ha.trans hb.symm
  · intro a f
    rw [Block.avg,ht,sum_singleton,he,Nat.cast_one,div_one]

theorem realize (d : ℕ) {u : A → Block} (h : Full u) (hs : ∀ a, (u a).size ≤ 2^d)
    (f : A → B → ℕ → ℝ) (price : ℕ → B → ℝ) (hp : ∀ D b, 0 < price D b)
    (hc : ∀ a, ∀ n ∈ (u a).stock, ∀ m ∈ (u a).stock,
      ∀ t < d, n < m → m ≤ n+2^t → ∀ s : Finset B,
      |∑ b ∈ s, (f a b n-f a b m)/price (2^t) b| ≤ 1) :
    ∃ g : A → ℕ, Function.Injective g ∧ (∀ a, g a ∈ (u a).stock) ∧
    ∀ b, ∑ a, f a b (g a) ≤ ∑ a, (u a).avg (f a b) +
      2*(∑ t ∈ range d, price (2^t) b) := by
  induction d generalizing u with
  | zero =>
    obtain ⟨g,hg,hu,hf⟩ := h.single hs
    refine ⟨g,hg,hu,fun b => ?_⟩
    simp [hf]
  | succ d ih =>
    have hsize (a : A) : (u a).size ≤ 2^d*2 := by rw [← pow_succ];exact hs a
    obtain ⟨u',h',hu,hz,hb⟩ := h.bisect hsize f (price (2^d)) (hp _)
      (fun a n hn m hm => hc a n hn m hm d (by omega))
    obtain ⟨g,hg,hu',hf⟩ := ih h' hz (fun a n hn m hm t ht =>
      hc a n (hu a hn) m (hu a hm) t (by omega))
    refine ⟨g,hg,fun a => hu a (hu' a),fun b => ?_⟩
    rw [sum_range_succ]
    linarith [hf b,hb b]

end Full
end
end ReciprocalStrips.Tail
end
end

section
section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


private theorem threshold_exists (l : ℕ) : ∃ k, base ≤ k ∧ 27*l^3 ≤ k^4 := by
  refine ⟨base+3*l,by omega,?_⟩
  have hm := Nat.pow_le_pow_left (show 3*l ≤ base+3*l by omega) 3
  rw [mul_pow] at hm
  exact le_trans hm (Nat.pow_le_pow_right (by unfold base; omega) (by decide))

/-- Every contributing band has a column index in [U,1.354 U]. -/
def U (l : ℕ) : ℕ := Nat.find (threshold_exists l)

theorem U_base (l : ℕ) : base ≤ U l := (Nat.find_spec (threshold_exists l)).1
theorem U_pow (l : ℕ) : 27*l^3 ≤ (U l)^4 := (Nat.find_spec (threshold_exists l)).2
theorem U_pos (l : ℕ) : 0 < U l := base_pos (U_base l)

theorem U_square (l : ℕ) :
    ((l:ℝ)+40)^2 ≤ 163150^2*((U l:ℝ)/18500)^3 := by
  have hu : (18500:ℝ) ≤ U l := by exact_mod_cast U_base l
  have hyp : (27:ℝ)*l^3 ≤ (U l:ℝ)^4 := by exact_mod_cast U_pow l
  let x := (U l:ℝ)/18500
  have hx : 1 ≤ x := by unfold x; linarith
  have hy : 1 ≤ x^3 := one_le_pow₀ hx
  have ha : (l:ℝ)^3 ≤ 163096^3*x^4 := by
    unfold x
    linarith [show (0:ℝ) ≤ (U l:ℝ)^4 by positivity]
  have hb : (l:ℝ)^2 ≤ 163096^2*x^3 := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    have hc := pow_le_pow_left₀ (by positivity) ha 2
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (show 8 ≤ 9 by decide))
      (show (0:ℝ) ≤ 163096^6 by norm_num)
    linarith
  have hc : (l:ℝ) ≤ 163096*x^3 := by
    linarith [sq_nonneg ((l:ℝ)-163096)]
  change _ ≤ 163150^2*x^3
  linarith

def nominal (k d : ℕ) := level (k-(10+d))
def defaultRow (l n : ℕ) :=
  (∑ d ∈ range 20, rows l (roof (nominal (column n) d) n))/20
def realRow (l : ℕ) (r : Shape) (n : ℕ) := rows l (roof r.h n)

/-- The inequalities hold for every eligible column, even if the output
came from a label in a different column of the same band. -/
theorem common_gap {j n k : ℕ} {h : ℝ} (hj : first ≤ j) (hn : Takes j n)
    (hh : Bin j h) (ha : j+10 ≤ k) (hb : k < j+30) :
    27*B/(k:ℝ)^4 ≤ h-high n ∧ h-high n ≤ 9057/100*B/(k:ℝ)^4 := by
  obtain ⟨hp,hl,hu⟩ := hn
  have hi : 0 < j := bin_pos hh
  have h₁ : (18471:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (0:ℝ) < j := by linarith
  have h₃ : (j:ℝ)+10 ≤ k := by exact_mod_cast ha
  have h₄ : (k:ℝ) ≤ (j:ℝ)+29 := by exact_mod_cast (show k ≤ j+29 by omega)
  have hcol : (column n:ℝ) ≤ (j:ℝ)+29 := by exact_mod_cast (show column n ≤ j+29 by omega)
  have hk : 0 < (k:ℝ) := by linarith
  constructor
  · have hlow := step_low (Nat.succ_pos j) (show j+1 ≤ j+10 by omega)
      (show (9:ℝ) ≤ ((j+10:ℕ):ℝ)-((j+1:ℕ):ℝ) by push_cast;linarith)
    have hleft := (column_bin hp).2.trans (level_down (by omega) hl)
    have he : 27*B/(k:ℝ)^4 ≤ 27*B/((↑(j+10:ℕ)):ℝ)^4 := by
      have := B_pos
      gcongr
    linarith [hh.1]
  · have hhi := step_high hi (show j ≤ column n+1 by omega)
      (show ((column n+1:ℕ):ℝ)-j ≤ (30:ℝ) by push_cast;linarith)
    have hw : (30:ℝ)*3*B/(j:ℝ)^4 ≤ 9057/100*B/(k:ℝ)^4 := by
      have hq : (k:ℝ) ≤ 18500/18471*(j:ℝ) := by linarith
      have hm := pow_le_pow_left₀ hk.le hq 4
      unfold B
      field_simp
      linarith [pow_pos h₂ 4]
    linarith [hh.2,(column_bin hp).1]

theorem gap_late {l k : ℕ} (hk : base ≤ k)
    (hh : lower l ≤ 9057/100*B/(k:ℝ)^4) : Y l ≤ 49/10000 := by
  have hp : (18500:ℝ) ≤ k := by exact_mod_cast hk
  have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18500) hp 4
  have hf := mul_le_mul_of_nonneg_left hh scale_pos.le
  unfold Y
  apply le_trans hf
  unfold scale B
  field_simp
  linarith

theorem gap_upper {l k : ℕ} (hk : base ≤ k) (hh : lower l ≤ 9057/100*B/(k:ℝ)^4) :
    1000*k ≤ 1354*U l := by
  have hl : (108900:ℝ) ≤ l := by exact_mod_cast late (gap_late hk hh)
  have hp : (0:ℝ) < k := by exact_mod_cast base_pos hk
  unfold lower level B at hh
  push_cast at hh
  field_simp at hh
  have h1 : (l:ℝ)+20 ≤ (108920/108900)*l := by linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  have hu : (27:ℝ)*l^3 ≤ (U l:ℝ)^4 := by exact_mod_cast U_pow l
  have h3 : ((1000:ℝ)*k)^4 ≤ (1354*(U l:ℝ))^4 := by
    linarith [show (0:ℝ) ≤ (U l:ℝ)^4 by positivity]
  exact_mod_cast (le_of_pow_le_pow_left₀ (by decide) (by positivity) h3)

theorem support_common {l j n k : ℕ} {h : ℝ} (hl : base ≤ l) (hj : first ≤ j)
    (hn : Takes j n) (hh : Bin j h) (ht : Hit l (h-high n))
    (hk : base ≤ k) (ha : j+10 ≤ k) (hb : k < j+30) :
    Y l ≤ 49/10000 ∧ U l ≤ k ∧ 1000*k ≤ 1354*U l := by
  obtain ⟨he,hu⟩ := common_gap hj hn hh ha hb
  have hq := ht.1.le.trans hu
  refine ⟨gap_late hk hq,?_,gap_upper hk hq⟩
  have hp : (0:ℝ) < k := by exact_mod_cast base_pos hk
  have h0 : (0:ℝ) < l := by exact_mod_cast base_pos hl
  have hw := he.trans ht.2
  unfold level B at hw
  field_simp at hw
  apply Nat.find_min' (threshold_exists l)
  refine ⟨hk,?_⟩
  exact_mod_cast (show (27:ℝ)*l^3 ≤ (k:ℝ)^4 by linarith)

theorem support {l j n : ℕ} {h : ℝ} (hl : base ≤ l) (hj : first ≤ j)
    (hn : Takes j n) (hh : Bin j h) (ht : Hit l (h-high n)) :
    Y l ≤ 49/10000 ∧ U l ≤ column n ∧ 1000*column n ≤ 1354*U l :=
  support_common hl hj hn hh ht (column_ge hn.1) hn.2.1 hn.2.2

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


theorem sum_cubes {u v : ℕ} (hu : u ≤ v) :
    ∑ k ∈ Ico u v, (k:ℝ)^3 ≤ ((v:ℝ)^4 - (u:ℝ)^4)/4 := by
  induction v,hu using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk,Nat.cast_succ]
    linarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α:=ℝ) k]

theorem sum_inv_cubes {u v : ℕ} (hu : base ≤ u) (hv : u ≤ v) :
    ∑ k ∈ Ico u v, 1/(k:ℝ)^3 ≤
      (1/((u:ℝ)-1)^2 - 1/((v:ℝ)-1)^2)/2 := by
  induction v,hv using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hp : (18500:ℝ) ≤ k := by exact_mod_cast hu.trans hk
    have hq : 0 < (k:ℝ)-1 := by linarith
    have h0 : 0 < (k:ℝ) := by linarith
    have he : 1/(k:ℝ)^3 ≤ (1/((k:ℝ)-1)^2 - 1/(k:ℝ)^2)/2 := by
      field_simp
      linarith
    rw [sum_Ico_succ_top hk,Nat.cast_succ,add_sub_cancel_right]
    linarith

theorem inverse_window {l v : ℕ} (hu : U l ≤ v) (hv : 1000*v ≤ 1354*U l) :
    ∑ k ∈ Icc (U l) v, 1/(k:ℝ)^3 ≤ (228/1000)/(U l:ℝ)^2 := by
  rw [← Ico_add_one_right_eq_Icc]
  have hm := sum_inv_cubes (U_base l) (Nat.le.step hu)
  rw [Nat.cast_succ,add_sub_cancel_right] at hm
  have h1 : (18500:ℝ) ≤ U l := by exact_mod_cast U_base l
  have h2 : (0:ℝ) < U l := by linarith
  have h3 : (0:ℝ) < v := by exact_mod_cast (U_pos l).trans_le hu
  have h4 : (1000:ℝ)*v ≤ 1354*U l := by exact_mod_cast hv
  have h5 : 18499/18500*(U l:ℝ) ≤ U l-1 := by linarith
  have h6 : (v:ℝ) ≤ 1354/1000*U l := by linarith
  have hx := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h5 2)
  have hy := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h3.le h6 2)
  apply hm.trans
  apply le_trans (div_le_div_of_nonneg_right (sub_le_sub hx hy) (by norm_num))
  field_simp
  norm_num

theorem cubic_window {l v : ℕ} (hl : 108900 ≤ l) (hu : U l ≤ v)
    (hh : lower l ≤ 9057/100*B/(v:ℝ)^4) :
    ∑ k ∈ Icc (U l) v, (k:ℝ)^3 ≤ 15903/1000*((l:ℝ)+20)^3 := by
  rw [← Ico_add_one_right_eq_Icc]
  have hm := sum_cubes (Nat.le.step hu)
  rw [Nat.cast_succ] at hm
  have ha : (18500:ℝ) ≤ v := by exact_mod_cast (U_base l).trans hu
  have hb : (108900:ℝ) ≤ l := by exact_mod_cast hl
  have hp : (0:ℝ) < v := by linarith
  have h1 : (v:ℝ)+1 ≤ 18501/18500*v := by linarith
  have h2 : (l:ℝ)+20 ≤ 108920/108900*l := by linarith
  have h3 := pow_le_pow_left₀ (by positivity) h1 4
  have h4 := pow_le_pow_left₀ (by positivity) h2 3
  have h5 : (27:ℝ)*l^3 ≤ (U l:ℝ)^4 := by exact_mod_cast U_pow l
  unfold lower level B at hh
  push_cast at hh
  field_simp at hh
  exact hm.trans (by linarith [show 0 ≤ (l:ℝ)^3 by positivity])

theorem window_slope {l : ℕ} (hl : 108900 ≤ l) :
    level l - lower l ≤ 10008/10000 * lower l * width l := by
  have h1 : (108900:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : 0 < (l:ℝ) := by linarith
  have he := step_high (show 0 < l by omega) (show l ≤ l+20 by omega)
    (show ((l+20:ℕ):ℝ)-l ≤ (20:ℝ) by push_cast;linarith)
  apply he.trans
  have h2 := pow_le_pow_left₀ (by positivity)
    (show (l:ℝ)+20 ≤ 108920/108900*l by linarith) 4
  have h3 := mul_le_mul_of_nonneg_right (show (l:ℝ)+19 ≤ l+20 by linarith)
    (show 0 ≤ ((l:ℝ)+20)^3 by positivity)
  unfold lower level width B
  push_cast
  field_simp
  linarith [pow_pos h0 4]

theorem U_linear (l : ℕ) :
    (l:ℝ)+19 ≤ 163150/18500^2*(U l:ℝ)^2 := by
  have hu : (18500:ℝ) ≤ U l := by exact_mod_cast U_base l
  have ht : 1 ≤ (U l:ℝ)/18500 := by linarith
  have he := pow_le_pow_right₀ ht (show 3 ≤ 4 by decide)
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ (163150:ℝ)^2 by positivity)
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  linarith [U_square l,Nat.cast_nonneg (α:=ℝ) l]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


theorem gap_index {k : ℕ} {g : ℝ} (hk : base ≤ k) (hg : 0 < g)
    (hu : g ≤ 9057/100*B/(k:ℝ)^4) :
    g ≤ level base ∧ 587*k ≤ 100*index g := by
  have h1 : (18500:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0:ℝ) < k := by linarith
  have h3 : g ≤ level base := by
    have hc : 9057/100*B/(k:ℝ)^4 ≤ level k := by
      unfold level B
      field_simp
      linarith
    exact hu.trans (hc.trans (level_down (by decide) hk))
  refine ⟨h3,?_⟩
  by_contra! h
  have h4 : 100*(index g:ℝ) < 587*k := by exact_mod_cast h
  have h5 : (index g:ℝ)+1 ≤ 588/100*k := by linarith
  have hh := pow_le_pow_left₀ (by positivity) h5 3
  have h6 := (index_bin hg h3).1.trans_le hu
  unfold level B at h6
  push_cast at h6
  field_simp at h6
  linarith [mul_le_mul_of_nonneg_right h1 (pow_pos h2 3).le,pow_pos h2 3]

/-- Uniform maximal charge of the new endpoint generated by one label. -/
def rootRate (k : ℕ) := 14/5*(106*B/(k:ℝ)^4)

theorem rootRate_nonneg (k : ℕ) : 0 ≤ rootRate k := by unfold rootRate B; positivity

theorem new_regular {j n : ℕ} {h : ℝ} (hj : first ≤ j) (hn : Takes j n)
    (hh : Bin j h) : regular (roof h n) := by
  obtain ⟨hl,_,hu⟩ := stripe_bounds hj hn hh
  have hc : Can h [n] := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨label_pos hn.1,hl,hu⟩
  exact (tile_bounds hc List.mem_cons_self).2.2.2

theorem rootRate_bound {j n : ℕ} {h : ℝ} (hj : first ≤ j) (hn : Takes j n)
    (hh : Bin j h) (l : ℕ) : oldTip l (roof h n) ≤ rootRate (column n) := by
  let k := column n
  let g := h - high n
  have hk := column_ge hn.1
  have hp : (0:ℝ) < k := by exact_mod_cast base_pos hk
  have hr := new_regular hj hn hh
  have hg : 0 < g := hr.1
  have hu : g ≤ 9057/100*B/(k:ℝ)^4 := (request_gap hj hn hh).2
  have hb := (gap_index hk hg hu).2
  have hi : 587*(k:ℝ) ≤ 100*(index g:ℝ) := by exact_mod_cast hb
  have ht : 0 < (index g:ℝ) := by linarith
  have hw : wide n ≤ 100000001/100000000*level k :=
    (wide_close hn.1).trans (mul_le_mul_of_nonneg_left (column_bin hn.1).2 (by norm_num))
  have he : 90/(index g:ℝ)*wide n ≤ 1543/100*B/(k:ℝ)^4 := by
    apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity))
    unfold level B
    field_simp
    linarith
  apply le_trans (oldTip_high l hr)
  change 14/5*(g+90/(index g:ℝ)*wide n) ≤ 14/5*(106*B/(k:ℝ)^4)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (add_le_add hu he).trans_eq (by ring)

theorem rootRate_column {k : ℕ} (hk : base ≤ k) :
    ((labels k).card:ℝ)*rootRate k ≤ 14/5*319/(k:ℝ)^2 := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast base_pos hk
  apply le_trans (mul_le_mul_of_nonneg_right (count_bounds hk).2 (rootRate_nonneg k))
  unfold rootRate B
  field_simp
  norm_num

theorem rootRate_support {j n : ℕ} {h : ℝ} (hj : first ≤ j) (hn : Takes j n)
    (hh : Bin j h) {l : ℕ} (hp : ¬ (roof h n).h < lower l) :
    Y l ≤ 49/10000 ∧ 1000*column n ≤ 1354*U l := by
  have hk := column_ge hn.1
  have he := (not_lt.mp hp).trans (request_gap hj hn hh).2
  exact ⟨gap_late hk he,gap_upper hk he⟩

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


/-- Common per-column cap for actual and default labels. -/
def offer (l k : ℕ) : ℝ :=
  (10033/10000*(level l-lower l)/level k + 201/200*level k)/20

def liveColumn (l k : ℕ) : Prop :=
  Y l ≤ 49/10000 ∧ U l ≤ k ∧ 1000*k ≤ 1354*U l ∧ lower l ≤ 9057/100*B/(k:ℝ)^4

instance instLiveColumn (l k : ℕ) : Decidable (liveColumn l k) := by
  unfold liveColumn
  infer_instance

def priceAt (l k : ℕ) := if liveColumn l k then offer l k else 0
def fractionLimit (l : ℕ) : ℝ := if Y l ≤ 49/10000 then 8032/10000 else 0

theorem offer_nonneg {l : ℕ} (hl : base ≤ l) (k : ℕ) : 0 ≤ offer l k := by
  have := sub_nonneg.mpr (lower_lt hl).le
  have := level_nonneg k
  unfold offer
  positivity

theorem priceAt_nonneg {l : ℕ} (hl : base ≤ l) (k : ℕ) : 0 ≤ priceAt l k := by
  unfold priceAt
  split
  · exact offer_nonneg hl k
  · exact le_rfl

theorem live_of_hit {l j n k : ℕ} {h : ℝ} (hl : base ≤ l) (hj : first ≤ j)
    (hn : Takes j n) (hh : Bin j h) (ht : Hit l (h-high n))
    (hk : base ≤ k) (ha : j+10 ≤ k) (hb : k < j+30) : liveColumn l k := by
  obtain ⟨h1,h2,h3⟩ := support_common hl hj hn hh ht hk ha hb
  exact ⟨h1,h2,h3,ht.1.le.trans (common_gap hj hn hh ha hb).2⟩

theorem offer_formula {k : ℕ} (hk : base ≤ k) (l : ℕ) :
    offer l k = (10033/10000*(level l-lower l)/B/20)*(k:ℝ)^3 +
      (201/200*B/20)*(1/(k:ℝ)^3) := by
  have hp : (0:ℝ) < k := by exact_mod_cast base_pos hk
  unfold offer level B
  rw [div_div_eq_mul_div]
  ring

theorem bulk_bound {l v : ℕ} (hl : base ≤ l) (hv : liveColumn l v) :
    (10033/10000*(level l-lower l)/B/20)*(∑ k ∈ Icc (U l) v, (k:ℝ)^3)
      ≤ 7985/10000*width l := by
  obtain ⟨hy,hu,_,hh⟩ := hv
  have hp := B_pos
  have := width_pos l
  have := lower_pos l
  have h0 := sub_nonneg.mpr (lower_lt hl).le
  have h1 := cubic_window (late hy) hu hh
  have h2 := window_slope (late hy)
  calc
    _ ≤ (10033/10000*(10008/10000*lower l*width l)/B/20)*
        (15903/1000*((l:ℝ)+20)^3) := by gcongr
    _ = (10033/10000*(10008/10000)/20*(15903/1000))*width l := by
      unfold lower level
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (width_pos l).le

theorem boundary_bound {l v : ℕ} (hv : liveColumn l v) :
    (201/200*B/20)*(∑ k ∈ Icc (U l) v, 1/(k:ℝ)^3) ≤ 47/10000*width l := by
  obtain ⟨_,hu,hm,_⟩ := hv
  have hp := B_pos
  have hq : 0 < (U l:ℝ) := by exact_mod_cast U_pos l
  have h1 := inverse_window hu hm
  apply le_trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  unfold width B
  field_simp
  linarith [U_linear l,sq_nonneg (U l:ℝ)]

theorem offer_interval {l v : ℕ} (hl : base ≤ l) (hv : liveColumn l v) :
    ∑ k ∈ Icc (U l) v, offer l k ≤ 8032/10000*width l := by
  rw [sum_congr (s₂:=Icc (U l) v) rfl (fun k hk =>
    offer_formula ((U_base l).trans (mem_Icc.mp hk).1) l)]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (bulk_bound hl hv) (boundary_bound hv)).trans_eq (by ring)

theorem price_total {l : ℕ} (hl : base ≤ l) (s : Finset ℕ) :
    ∑ k ∈ s, priceAt l k ≤ fractionLimit l * width l := by
  let t := s.filter (liveColumn l)
  have he : ∑ k ∈ s, priceAt l k = ∑ k ∈ t, offer l k := by
    unfold priceAt t
    rw [sum_filter]
  rw [he]
  rcases t.eq_empty_or_nonempty with ht|ht
  · rw [ht,sum_empty]
    apply mul_nonneg _ (width_pos l).le
    unfold fractionLimit
    split <;> norm_num
  let v := t.max' ht
  have hv : liveColumn l v := (mem_filter.mp (t.max'_mem ht)).2
  have hsub : t ⊆ Icc (U l) v := fun k hk =>
    mem_Icc.mpr ⟨(mem_filter.mp hk).2.2.1,t.le_max' k hk⟩
  rw [fractionLimit,ite_eq_left hv.1]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => offer_nonneg hl k)).trans
    (offer_interval hl hv)

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


def affects (i l : ℕ) : Prop :=
  Y l ≤ 49/10000 ∧ U l ≤ q (i+1)+30 ∧ 1000*q i ≤ 1354*U l

instance instDecidableAffects (i l : ℕ) : Decidable (affects i l) := by
  unfold affects
  infer_instance

def roundError (i l : ℕ) : ℝ :=
  if affects i l then
    20*(84/25)*level (q i) + 2*(∑ t ∈ range 9, changePrice (q i) (2^t) l) + 20*level (q i)
  else 0

def roundLimit (l : ℕ) : ℝ :=
  if Y l ≤ 49/10000 then 425/10000*(18500/(U l:ℝ)) else 0

theorem roundError_nonneg (i l : ℕ) : 0 ≤ roundError i l := by
  unfold roundError
  split
  · have := level_nonneg (q i)
    have hs : 0 ≤ ∑ t ∈ range 9, changePrice (q i) (2^t) l :=
      sum_nonneg (fun _ _ => mul_nonneg (level_nonneg _) (zero_le_one.trans
        (weight_ge (first_le_q i) _ _)))
    positivity
  · exact le_rfl

theorem first_impact {i l : ℕ} (h : affects i l) :
    (U l:ℝ) ≤ 1033/1000*q i := by
  have h1 := h.2.1
  have h2 := (q_bounds i).1
  have h3 := first_le_q i
  unfold first at h3
  have h4 : (1000:ℝ) * U l ≤ 1033*q i :=
    by exact_mod_cast (show 1000*U l ≤ 1033*q i by omega)
  linarith

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


def rootLimit (l : ℕ) : ℝ :=
  if Y l ≤ 49/10000 then 483/10000-355/10000*(18500/(U l:ℝ)) else 0

def terminal (l : ℕ) : ℕ := 1354 * U l / 1000

theorem terminal_ge (l : ℕ) : base ≤ terminal l := by
  have := U_base l
  unfold terminal
  omega

theorem terminal_le (l : ℕ) : (terminal l : ℝ) ≤ 1354/1000*U l := by
  have h : 1000 * (terminal l : ℝ) ≤ 1354*U l := by
    exact_mod_cast (show 1000*terminal l ≤ 1354*U l by unfold terminal; omega)
  linarith

theorem root_column_total {m : ℕ} (hm : base ≤ m) :
    ∑ k ∈ Ico base m, ((labels k).card:ℝ)*rootRate k ≤
      14/5*319*(1/18499-1/((m:ℝ)-1)) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [base]
  | succ k hk ih =>
    have hp : (18500:ℝ) ≤ k := by exact_mod_cast hk
    have hq : 0 < (k:ℝ)-1 := by linarith
    have h0 : 0 < (k:ℝ) := by linarith
    have he : 14/5*319/(k:ℝ)^2 ≤ 14/5*319*(1/((k:ℝ)-1)-1/(k:ℝ)) := by
      field_simp
      linarith
    rw [sum_Ico_succ_top hk,Nat.cast_succ,add_sub_cancel_right]
    refine (add_le_add ih ((rootRate_column hk).trans he)).trans_eq ?_
    ring

theorem root_range_sum (l : ℕ) :
    ∑ k ∈ Icc base (terminal l), ((labels k).card:ℝ)*rootRate k ≤
      483/10000-355/10000*(18500/(U l:ℝ)) := by
  rw [← Ico_add_one_right_eq_Icc]
  have hm := root_column_total (Nat.le.step (terminal_ge l))
  rw [Nat.cast_succ,add_sub_cancel_right] at hm
  have hp : 0 < (terminal l:ℝ) := by exact_mod_cast base_pos (terminal_ge l)
  have hu : 0 < (U l:ℝ) := by exact_mod_cast U_pos l
  have h := one_div_le_one_div_of_le hp (terminal_le l)
  refine hm.trans ((mul_le_mul_of_nonneg_left
    (sub_le_sub_left h (1/18499)) (show (0:ℝ) ≤ 14/5*319 by norm_num)).trans ?_)
  field_simp
  linarith

set_option maxRecDepth 3200 in
theorem root_list (l : ℕ) (us : List (ℕ × ℝ)) (hd : (us.map Prod.fst).Nodup)
    (hu : ∀ z ∈ us, ∃ j, first ≤ j ∧ Takes j z.1 ∧ Bin j z.2) :
    (us.map (fun z => oldTip l (roof z.2 z.1))).sum ≤ rootLimit l := by
  unfold rootLimit
  split
  · let T := Icc base (terminal l)
    let f (k n : ℕ) : ℝ := if n ∈ labels k then rootRate k else 0
    have hf (k n : ℕ) : 0 ≤ f k n := by unfold f; split <;> simp [rootRate_nonneg]
    let g (n : ℕ) := ∑ k ∈ T, f k n
    have hsingle (z : ℕ × ℝ) (hz : z ∈ us) : oldTip l (roof z.2 z.1) ≤ g z.1 := by
      obtain ⟨j,hj,hn,hh⟩ := hu z hz
      by_cases h : (roof z.2 z.1).h < lower l
      · rw [oldTip,ite_eq_left h]
        exact sum_nonneg fun k _ => hf _ _
      have hk := column_ge hn.1
      have hk' := (rootRate_support hj hn hh h).2
      have hc : column z.1 ∈ T :=
        mem_Icc.mpr ⟨hk,show column z.1 ≤ terminal l by unfold terminal; omega⟩
      have he := single_le_sum (f:=fun k => f k z.1) (fun k _ => hf k z.1) hc
      have hmem := (mem_labels (base_pos hk)).mpr ⟨hn.1,rfl⟩
      apply (rootRate_bound hj hn hh l).trans
      simpa only [f,ite_eq_left hmem] using he
    calc
      _ ≤ ((us.map Prod.fst).map g).sum := by
        simp only [List.map_map,Function.comp_def]
        apply List.sum_le_sum
        intro z hz
        exact hsingle z hz
      _ = ∑ n ∈ (us.map Prod.fst).toFinset, g n := (List.sum_toFinset g hd).symm
      _ ≤ ∑ k ∈ T, ((labels k).card:ℝ)*rootRate k := by
        unfold g
        rw [sum_comm]
        apply sum_le_sum
        intro k _
        simp only [f,← sum_filter,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (rootRate_nonneg k)
        exact_mod_cast card_le_card (show (us.map Prod.fst).toFinset.filter
          (fun n => n ∈ labels k) ⊆ labels k from fun n hn => (mem_filter.mp hn).2)
      _ ≤ _ := root_range_sum l
  · rename_i h
    apply le_of_eq
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,hn,hh⟩ := hu z hz
    have hb : (roof z.2 z.1).h < lower l :=
      Classical.byContradiction fun hv => h (rootRate_support hj hn hh hv).1
    exact ite_eq_left hb


end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


/-- Pack charges into a line. Only the first selected interval can
extend to the left of x. Using the rightmost interval for induction
does not require an order on the finite labels. -/
theorem spaced_total {α : Type} (s : Finset α) (e w : α → ℝ)
    {x z c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hz : x ≤ z)
    (h : ∀ a ∈ s, x < e a ∧ e a ≤ z ∧ 0 < w a ∧ w a ≤ b)
    (hp : ∀ a ∈ s, ∀ d ∈ s, a ≠ d → e a + c*w d ≤ e d ∨ e d + c*w a ≤ e a) :
    ∑ a ∈ s, w a ≤ (z-x)/c + b := by
  classical
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · rw [hs,sum_empty]
      exact add_nonneg (div_nonneg (sub_nonneg.mpr hz) hc.le) hb
    obtain ⟨m,hm,hmax⟩ := exists_max_image s e hs
    rw [← add_sum_erase s w hm]
    have ht (a : α) (ha : a ∈ s.erase m) : e a ≤ e m-c*w m := by
      obtain ⟨hne,hsa⟩ := mem_erase.mp ha
      have hh := hp a hsa m hm hne
      rcases hh with hr|hr
      · exact le_sub_iff_add_le.mpr hr
      · linarith [mul_pos hc (h a hsa).2.2.1,hmax a hsa]
    rcases (s.erase m).eq_empty_or_nonempty with he|he
    · rw [he,sum_empty,add_zero]
      exact le_add_of_nonneg_of_le (div_nonneg (sub_nonneg.mpr hz) hc.le) (h m hm).2.2.2
    obtain ⟨a,ha⟩ := he
    have hsub := erase_subset m s
    have hz' := (h a (hsub ha)).1.le.trans (ht a ha)
    have hs' := ih (s.erase m) (erase_ssubset hm) hz' (fun t h' =>
      ⟨(h t (hsub h')).1,ht t h',(h t (hsub h')).2.2⟩)
      (fun t ht' u hu => hp t (hsub ht') u (hsub hu))
    have h1 : e m ≤ z := (h m hm).2.1
    have h2 : w m + ((e m - c*w m - x)/c + b) = (e m - x)/c + b := by
      field_simp
      ring
    refine (add_le_add le_rfl hs').trans (h2.le.trans ?_)
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) hc.le) le_rfl

theorem width_area {n : ℕ} (hn : start ≤ n) : wide n = high n + wide n*high n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast label_pos hn
  unfold wide high Shape.tile
  dsimp
  field_simp

theorem width_mono {n m : ℕ} (_hn : start ≤ n) (h : n < m) : wide m ≤ high n := by
  have he : (n:ℝ)+1 ≤ m := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) he

theorem labels_separated {n m : ℕ} {H G c : ℝ} (hm : start ≤ m)
    (hh : c ≤ high m) (h : H-high n ≤ G-wide m) :
    H-high n + c*wide m ≤ G-high m := by
  have ha := mul_le_mul_of_nonneg_right hh (wide_pos hm).le
  linarith only [ha,h,width_area hm]

theorem band_width {n j k : ℕ} (hj : first ≤ j) (hn : Takes j n)
    (ha : j+10 ≤ k) (hb : k < j+30) :
    level (k+20) ≤ high n ∧ wide n ≤ 201/200*level k := by
  have h1 : 0 < j := by unfold first at hj;omega
  have h2 : (18471:ℝ) ≤ j := by exact_mod_cast hj
  have h3 : (k:ℝ) ≤ j+29 := by exact_mod_cast (show k ≤ j+29 by omega)
  obtain ⟨hs,hm,ht⟩ := hn
  have hc := column_bin hs
  have he : (k:ℝ) ≤ 18500/18471*(j:ℝ) := by linarith
  have hu := increment h1 (show j ≤ k by omega) he
  refine ⟨(level_down (by omega) (show column n+1 ≤ k+20 by omega)).trans hc.1.le,?_⟩
  have hq := wide_below hs hj (show j < column n by omega)
  linarith [level_nonneg k]

theorem offer_step {k l : ℕ} (hk : base ≤ k) (hl : base ≤ l) :
    (level l-lower l)/level (k+20) + 201/200*level k ≤ 20*offer l k := by
  have ha : (18500:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := increment (base_pos hk) (show k ≤ k+20 by omega)
    (show ((k+20:ℕ):ℝ) ≤ (18520/18500)*k by push_cast; linarith)
  have h₂ : level k ≤ 10033/10000*level (k+20) := by linarith [level_nonneg (k+20)]
  have hx := sub_nonneg.mpr (lower_lt hl).le
  have he : (level l-lower l)/level (k+20) ≤ 10033/10000*(level l-lower l)/level k := by
    rw [div_le_div_iff₀ (level_pos (by omega)) (level_pos (base_pos hk))]
    linarith only [mul_le_mul_of_nonneg_left h₂ hx]
  unfold offer
  linarith

def separation (a b : ℕ) (x y c : ℝ) : Prop :=
  x-high a + c*wide b ≤ y-high b ∨ y-high b + c*wide a ≤ x-high a

theorem row_window_bound {α : Type} (s : Finset α) (n : α → ℕ) (H : α → ℝ)
    {l k : ℕ} (hl : base ≤ l) (hk : base ≤ k)
    (hg : ∀ a ∈ s, ∃ j, first ≤ j ∧ Takes j (n a) ∧ Bin j (H a) ∧ j+10 ≤ k ∧ k < j+30)
    (hp : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → separation (n a) (n b) (H a) (H b) (level (k+20))) :
    ∑ a ∈ s, rows l (roof (H a) (n a)) ≤ 20*priceAt l k := by
  classical
  let t := s.filter (fun a => lower l < H a - high (n a) ∧ H a - high (n a) ≤ level l)
  have he : ∑ a ∈ s, rows l (roof (H a) (n a)) = ∑ a ∈ t, wide (n a) := by
    unfold t
    rw [sum_filter]
    rfl
  rw [he]
  rcases t.eq_empty_or_nonempty with ht|ht
  · rw [ht,sum_empty]
    exact mul_nonneg (by norm_num) (priceAt_nonneg hl k)
  obtain ⟨a,ha⟩ := ht
  obtain ⟨hsa,hha⟩ := mem_filter.mp ha
  obtain ⟨j,hj,hn,hh,h1,h2⟩ := hg a hsa
  have hv := live_of_hit hl hj hn hh hha hk h1 h2
  rw [priceAt,ite_eq_left hv]
  apply le_trans _ (offer_step hk hl)
  apply spaced_total t (fun a => H a-high (n a)) _ (level_pos (by omega))
    (mul_nonneg (by norm_num) (level_nonneg k)) (lower_lt hl).le
  · intro b hb
    obtain ⟨hs,hx,hz⟩ := mem_filter.mp hb
    obtain ⟨j',hj',hn',_,h1',h2'⟩ := hg b hs
    exact ⟨hx,hz,wide_pos hn'.1,(band_width hj' hn' h1' h2').2⟩
  · exact fun a ha b hb h => hp a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 h

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


namespace CostOfRounding

/-- Cubic decay from the first stage with a possible contribution. -/
def X (d : ℕ) : ℝ := 1103/1000*(912/1000)^d

theorem xpos (d : ℕ) : 0 < X d := by unfold X; positivity

theorem envelope {i l : ℕ} (ha : affects i l) (d : ℕ) :
    (U l:ℝ)^3 ≤ X d * (q (i+d):ℝ)^3 := by
  induction d with
  | zero =>
    have h := pow_le_pow_left₀ (by positivity) (first_impact ha) 3
    unfold X
    rw [Nat.add_zero,pow_zero]
    linarith [show 0 ≤ (q i:ℝ)^3 by positivity]
  | succ d ih =>
    have h := pow_le_pow_left₀ (by positivity) (q_growth (i+d)).1 3
    rw [show X (d+1) = X d*(912/1000) by unfold X; rw [pow_succ]; ring,← Nat.add_assoc]
    have h1 := mul_le_mul_of_nonneg_left h (xpos d).le
    linarith only [h1,ih,show 0 ≤ X d*(q (i+d):ℝ)^3 from
      mul_nonneg (xpos d).le (by positivity)]

theorem narrow {i l d : ℕ} (ha : affects i l) (hb : affects (i+d) l) : d < 11 := by
  by_contra! hd
  have hx : X d ≤ X 11 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by norm_num)
  have hq : (q (i+d):ℝ) ≤ 1354/1000*U l := by
    have hm : (1000:ℝ)*q (i+d) ≤ 1354*U l := by exact_mod_cast hb.2.2
    linarith
  have hs := (envelope ha d).trans (mul_le_mul hx (pow_le_pow_left₀ (by positivity) hq 3)
    (by positivity) (xpos _).le)
  have hp : 0 < (U l:ℝ) := by exact_mod_cast U_pos l
  unfold X at hs
  linarith [pow_pos hp 3]

theorem level_bound {i l : ℕ} (ha : affects i l) (d : ℕ) :
    level (q (i+d)) ≤ X d * level (U l) := by
  have hu : 0 < (U l:ℝ) := by exact_mod_cast U_pos l
  have hq : 0 < (q (i+d):ℝ) := by exact_mod_cast q_pos (i+d)
  unfold level B
  field_simp
  linarith [envelope ha d]

theorem enough_labels {k : ℕ} (hk : first ≤ k) :
    999999/1000000*((k:ℝ)^3/B) ≤ minLabel k := by
  have hp : (18471:ℝ) ≤ k := by exact_mod_cast hk
  unfold minLabel B
  linarith [pow_le_pow_left₀ (by norm_num) hp 3]

theorem jump_bound {i l : ℕ} (ha : affects i l) (d : ℕ) :
    334/100/(X d)^2 ≤ jump (q (i+d)) l := by
  let k := q (i+d)
  have he := mul_le_mul_of_nonneg_left (enough_labels (first_le_q (i+d))) (xpos d).le
  have hm : 125000000*(999999/1000000)/163150^2*((l:ℝ)+40)^2 ≤ X d * minLabel k := by
    have ht := U_square l
    have hs := envelope ha d
    unfold B at he
    unfold k
    linarith only [ht,hs,he]
  have hs := pow_le_pow_left₀ (by positivity) hm 2
  have hx := xpos d
  change _ ≤ jump k l
  unfold jump B
  field_simp
  linarith only [hs,show 0 ≤ ((l:ℝ)+40)^4 by positivity]

theorem change_bound {i l : ℕ} (ha : affects i l) (d D : ℕ) :
    changeWeight (q (i+d)) D l ≤ 1001/1000 + (D:ℝ)*(X d)^2/(334/100) := by
  have hx := xpos d
  have hh := jump_bound ha d
  unfold changeWeight
  apply le_trans (min_le_right _ _)
  apply add_le_add le_rfl
  apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hh)
  rw [div_div_eq_mul_div]

end CostOfRounding

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


theorem same_height {n m : ℕ} {h c : ℝ} (hn : start ≤ n) (hm : start ≤ m)
    (ha : c ≤ high n) (hb : c ≤ high m) (hne : n ≠ m) : separation n m h h c := by
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact Or.inl (labels_separated hm hb (by linarith [width_mono hn lt]))
  · exact Or.inr (labels_separated hn ha (by linarith [width_mono hm gt]))

theorem band_window {l j k : ℕ} {r : Shape} (hl : base ≤ l) (hk : base ≤ k)
    (hj : first ≤ j) (hh : Bin j r.h) (ha : j+10 ≤ k) (hb : k < j+30) :
    ∑ n ∈ band j, realRow l r n ≤ 20*priceAt l k := by
  refine row_window_bound (band j) id (fun _ => r.h) hl hk
    (fun n hn => ⟨j,hj,mem_band.mp hn,hh,ha,hb⟩) ?_
  intro n hn m hm hne
  have h₁ := mem_band.mp hn
  have h₂ := mem_band.mp hm
  exact same_height h₁.1 h₂.1 (band_width hj h₁ ha hb).1 (band_width hj h₂ ha hb).1 hne

/-- Extra gap obtained because all nominal heights precede their label
columns by at least ten steps. It absorbs even a full endpoint tile. -/
theorem early_gap {j k : ℕ} (hj : first ≤ j) (hk : base ≤ k) (h : j+10 ≤ k) :
    3*B/(k:ℝ)^4 + 2*(level k)^2 ≤ 3*B/(j:ℝ)^4 := by
  have hj' : (18471:ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (18500:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (j:ℝ) := by linarith
  have hq : 0 < (k:ℝ) := by linarith
  have h1 : (j:ℝ)+10 ≤ k := by exact_mod_cast h
  have h2 : 40*(j:ℝ)^3 ≤ (k:ℝ)^4-(j:ℝ)^4 := by
    linarith [pow_le_pow_left₀ (by positivity) h1 4,sq_nonneg (j:ℝ)]
  have h3 : 2*50653*(j:ℝ) ≤ 120*(k:ℝ)^2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (k:ℝ))
  have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hp 3).le
  unfold level B
  field_simp
  linarith only [h4,h5]

theorem late_width {k n : ℕ} (hk : base ≤ k) (hn : n ∈ labels k) :
    level (k+1) < high n ∧ wide n ≤ level k + 2*(level k)^2 := by
  obtain ⟨hs,he⟩ := (mem_labels (base_pos hk)).mp hn
  have hb := column_bin hs
  rw [he] at hb
  have h : wide n ≤ 2*level k := by
    linarith [wide_close hs,hb.2,level_nonneg k]
  have hu := mul_le_mul h hb.2 (high_pos n).le (mul_nonneg (by norm_num) (level_nonneg k))
  exact ⟨hb.1,by linarith [width_area hs,hb.2]⟩

theorem nominal_band {k d : ℕ} (hk : base ≤ k) (hd : d ∈ range 20) :
    first ≤ k-(10+d) ∧ Bin (k-(10+d)) (nominal k d) := by
  have h1 : first ≤ k-(10+d) := by
    have := mem_range.mp hd
    unfold first base at *
    omega
  exact ⟨h1,level_lt (show 0 < k-(10+d) by unfold first at h1; omega) (Nat.lt_succ_self _),
    le_rfl⟩

theorem nominal_takes {k n d : ℕ} (hk : base ≤ k) (hn : n ∈ labels k) (hd : d ∈ range 20) :
    Takes (k-(10+d)) n := by
  have h1 := mem_range.mp hd
  obtain ⟨hs,he⟩ := (mem_labels (base_pos hk)).mp hn
  exact ⟨hs,by unfold base at hk; omega,by unfold base at hk; omega⟩

theorem nominal_order {k n m d e : ℕ} (hk : base ≤ k) (hn : n ∈ labels k) (hm : m ∈ labels k)
    (hd : d ∈ range 20) (he : e ∈ range 20) (h : d < e) :
    nominal k d-high n + level (k+20)*wide m ≤ nominal k e-high m := by
  have hd' := mem_range.mp hd
  have he' := mem_range.mp he
  have hl : 18500 ≤ k := hk
  have hw := (nominal_band hk hd).1
  have hi := (nominal_band hk he).1
  have h1 := early_gap hw hk (by omega)
  have h2 := step_high (base_pos hk) (show k ≤ k+1 by omega)
    (show ((k+1:ℕ):ℝ)-k ≤ (1:ℝ) by push_cast;linarith)
  have h3 := step_low (show 0 < k-(10+e) by unfold first at hi; omega)
    (show k-(10+e) ≤ k-(10+d) by omega)
    (show (1:ℝ) ≤ ((k-(10+d):ℕ):ℝ)-↑(k-(10+e):ℕ) by
      have heq : ((k-(10+e):ℕ):ℝ)+1 ≤ ((k-(10+d):ℕ):ℝ) := by
        exact_mod_cast (show k-(10+e)+1 ≤ k-(10+d) by omega)
      linarith)
  have h4 := (late_width hk hn).1
  have h5 := late_width hk hm
  apply labels_separated ((mem_labels (base_pos hk)).mp hm).1
    ((level_down (by omega) (show k+1 ≤ k+20 by omega)).trans h5.1.le)
  unfold nominal
  rw [one_mul] at h2 h3
  linarith only [h1,h2,h3,h4,h5.2]

theorem default_window {k l : ℕ} (hk : base ≤ k) (hl : base ≤ l) :
    ∑ n ∈ labels k, defaultRow l n ≤ priceAt l k := by
  let s := labels k ×ˢ range 20
  have hr : ∑ x ∈ s, rows l (roof (nominal k x.2) x.1) ≤ 20*priceAt l k := by
    refine row_window_bound s Prod.fst (fun x => nominal k x.2) hl hk ?_ ?_
    · rintro ⟨n,d⟩ hx
      obtain ⟨hn,hd⟩ := mem_product.mp hx
      obtain ⟨h1,h2⟩ := nominal_band hk hd
      have := mem_range.mp hd
      refine ⟨_,h1,nominal_takes hk hn hd,h2,?_,?_⟩ <;> unfold base at hk <;> omega
    · rintro ⟨n,d⟩ hx ⟨m,e⟩ hy hne
      obtain ⟨hn,hd⟩ := mem_product.mp hx
      obtain ⟨hm,he⟩ := mem_product.mp hy
      rcases lt_trichotomy d e with h|rfl|h
      · exact Or.inl (nominal_order hk hn hm hd he h)
      · have hle := level_down (by omega : 0 < k+1) (show k+1 ≤ k+20 by omega)
        exact same_height ((mem_labels (base_pos hk)).mp hn).1
          ((mem_labels (base_pos hk)).mp hm).1
          (hle.trans (late_width hk hn).1.le) (hle.trans (late_width hk hm).1.le)
          (fun h => hne (Prod.ext h rfl))
      · exact Or.inr (nominal_order hk hm hn he hd h)
  unfold defaultRow
  rw [← sum_over,div_le_iff₀ (by norm_num),mul_comm]
  unfold s at hr
  rw [sum_product] at hr
  apply le_trans _ hr
  apply le_of_eq
  apply sum_congr rfl
  intro n hn
  rw [((mem_labels (base_pos hk)).mp hn).2]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


namespace CostOfRounding

def envelopeCost (d : ℕ) : ℝ := X d * (182+77*(X d)^2)

theorem change_sum {i l : ℕ} (ha : affects i l) (d : ℕ) :
    20*(84/25) + 2*(∑ t ∈ range 9, changeWeight (q (i+d)) (2^t) l) + 20 ≤
      182+77*(X d)^2 := by
  have h : ∑ t ∈ range 7, changeWeight (q (i+d)) (2^t) l ≤
      ∑ t ∈ range 7, (1001/1000 + ((2^t:ℕ):ℝ)*(X d)^2/(334/100)) :=
    sum_le_sum fun _ _ => change_bound ha _ _
  have hs : ∑ t ∈ range 7, (1001/1000 + ((2^t:ℕ):ℝ)*(X d)^2/(334/100))
      = 7*(1001/1000) + 127*(X d)^2/(334/100) := by
    norm_num [sum_range_succ]
    <;> ring
  rw [hs,div_div_eq_mul_div] at h
  have he (t : ℕ) : changeWeight (q (i+d)) (2^t) l ≤ 20 := min_le_left _ _
  rw [sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h (he 7)) (he 8)) (by norm_num : (0:ℝ) ≤ 2))) (le_refl _))
  linarith only [sq_nonneg (X d)]

theorem single_error {i l : ℕ} (ha : affects i l) (d : ℕ) :
    roundError (i+d) l ≤ envelopeCost d * level (U l) := by
  have hx := xpos d
  have hb := level_nonneg (U l)
  rw [roundError]
  split
  · simp only [changePrice,← mul_sum]
    have hh := mul_le_mul_of_nonneg_left (change_sum ha d) (level_nonneg (q (i+d)))
    have hu := mul_le_mul_of_nonneg_right (level_bound ha d)
      (show 0 ≤ 182+77*(X d)^2 by positivity)
    unfold envelopeCost
    linarith only [hh,hu]
  · unfold envelopeCost
    positivity

set_option maxHeartbeats 800000 in
theorem total_cost : ∑ d ∈ range 11, envelopeCost d ≤ 1900 := by
  norm_num [sum_range_succ,envelopeCost,X]

theorem error_bound (n l : ℕ) :
    ∑ i ∈ range n, roundError i l ≤ 1900 * level (U l) := by
  let s := (range n).filter fun i => affects i l
  have he : ∑ i ∈ range n, roundError i l = ∑ i ∈ s, roundError i l := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    exact ite_eq_right (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
  rw [he]
  rcases s.eq_empty_or_nonempty with hs|hs
  · rw [hs,sum_empty]
    exact mul_nonneg (by norm_num) (level_nonneg _)
  let a := s.min' hs
  have ha : affects a l := (mem_filter.mp (s.min'_mem hs)).2
  have hsub : s ⊆ Ico a (a+11) := by
    intro i hi
    have hl : a ≤ i := s.min'_le i hi
    have ht : affects (a+(i-a)) l := by rw [Nat.add_sub_of_le hl]; exact (mem_filter.mp hi).2
    have hg := narrow ha ht
    exact mem_Ico.mpr ⟨hl,by omega⟩
  calc
    _ ≤ ∑ i ∈ Ico a (a+11), roundError i l :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => roundError_nonneg i l)
    _ = ∑ d ∈ range 11, roundError (a+d) l := by
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    _ ≤ ∑ d ∈ range 11, envelopeCost d * level (U l) :=
      sum_le_sum (fun d _ => single_error ha d)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right total_cost (level_nonneg _)

end CostOfRounding

theorem round_total {l : ℕ} (n : ℕ) :
    (∑ i ∈ range n, roundError i l)/width l ≤ roundLimit l := by
  unfold roundLimit
  split
  · have hu : (0:ℝ) < U l := by exact_mod_cast U_pos l
    apply le_trans (div_le_div_of_nonneg_right (CostOfRounding.error_bound n l) (width_pos l).le)
    unfold level B width
    field_simp
    linarith [U_linear l,sq_nonneg (U l:ℝ)]
  · rename_i h
    have he (i : ℕ) : roundError i l = 0 := ite_eq_right fun hi => h hi.1
    simp [he]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


theorem request_price {K l : ℕ} (hl : base ≤ l) {r : Shape}
    (hr : 0 < r.h) (ht : r.h ≤ level base) (hK : index r.h+30 ≤ K) :
    uniform (index r.h) (realRow l r) ≤
      ∑ k ∈ Ico base K, density (index r.h) k * priceAt l k := by
  let j := index r.h
  have hj : base ≤ j := index_ge hr ht
  have hh : Bin j r.h := index_bin hr ht
  have hp : (0:ℝ) < (band j).card := by exact_mod_cast band_pos hj
  let xs := Ico (j+10) (j+30)
  have hs : xs ⊆ Ico base K := by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨by omega,h2.trans_le hK⟩
  have hc : xs.card = 20 := by unfold xs; rw [Nat.card_Ico]; omega
  calc
    _ = ∑ _k ∈ xs, uniform j (realRow l r)/20 := by
      rw [sum_const,hc,nsmul_eq_mul]
      change uniform j _ = _
      push_cast
      ring
    _ ≤ ∑ k ∈ xs, density j k * priceAt l k := by
      apply sum_le_sum
      intro k hk
      obtain ⟨ha,hb⟩ := mem_Ico.mp hk
      have he := band_window hl (mem_Ico.mp (hs hk)).1 ((by decide : first ≤ base).trans hj)
        hh ha hb
      rw [density,ite_eq_left (show j+10 ≤ k ∧ k < j+30 from ⟨ha,hb⟩),uniform]
      field_simp
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun k _ _ =>
      mul_nonneg (density_nonneg _ _) (priceAt_nonneg hl k))

theorem list_price {K l : ℕ} (hl : base ≤ l) {rs : List Shape}
    (hr : ∀ r ∈ rs, 0 < r.h ∧ r.h ≤ level base)
    (hK : ∀ r ∈ rs, index r.h + 30 ≤ K) :
    (rs.map (fun r => uniform (index r.h) (realRow l r))).sum ≤
      ∑ k ∈ Ico base K, (rs.map (fun r => density (index r.h) k)).sum * priceAt l k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hp := hr r List.mem_cons_self
    have ha := request_price hl hp.1 hp.2 (hK r List.mem_cons_self)
    have hb := ih (fun t ht => hr t (List.mem_cons_of_mem r ht))
      (fun t ht => hK t (List.mem_cons_of_mem r ht))
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    exact add_le_add ha hb

/-- The total includes the unrequested mass in every label column.
The same column price is used for both terms. -/
theorem fraction_total {K l : ℕ} (hl : base ≤ l) (rs : List Shape)
    (hr : ∀ r ∈ rs, 0 < r.h ∧ r.h ≤ level base)
    (hd : ∀ k, base ≤ k → (rs.map (fun r => density (index r.h) k)).sum ≤ 124/125)
    (hK : ∀ r ∈ rs, index r.h + 30 ≤ K) :
    ((rs.map (fun r => uniform (index r.h) (realRow l r))).sum +
      ∑ k ∈ Ico base K, (1-(rs.map (fun r => density (index r.h) k)).sum)*
        (∑ n ∈ labels k, defaultRow l n))/width l ≤ fractionLimit l := by
  apply (div_le_iff₀ (width_pos l)).mpr
  apply le_trans _ (price_total hl (Ico base K))
  apply le_trans (add_le_add (list_price hl hr hK) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have h := (mem_Ico.mp hk).1
  have hm : 0 ≤ 1-(rs.map (fun r => density (index r.h) k)).sum := by linarith [hd k h]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (default_window h hl) hm)).trans_eq (by ring)

end
end ReciprocalStrips.Tail
end
end
