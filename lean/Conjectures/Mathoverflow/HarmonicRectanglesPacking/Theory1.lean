import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base1
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory0
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Multiset.AddSub
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

def base : ℕ := 18500
def first : ℕ := 18471
def start : ℕ := 125000006
def scale : ℝ := 125000000
def B : ℝ := 50653
def level (j : ℕ) : ℝ := B/(j:ℝ)^3

def width (j : ℕ) : ℝ := 60/((j:ℝ)+19)
def lower (j : ℕ) := level (j+20)

def Hit (j : ℕ) (h : ℝ) := lower j < h ∧ h ≤ level j
def Bin (j : ℕ) (h : ℝ) := level (j+1) < h ∧ h ≤ level j

def regular (r : Shape) : Prop := 0 < r.h ∧ r.h ≤ r.w
def usable (r : Shape) : Prop := 0 < r.w ∧ 0 < r.h

def big (r : Shape) := max r.w r.h
def small (r : Shape) := min r.w r.h

def rows (j : ℕ) (r : Shape) :=
  if lower j < r.h ∧ r.h ≤ level j then r.w else 0
def ends (j : ℕ) (r : Shape) := EndBound.potential (lower j) (big r) (small r)
def load (j : ℕ) (rs es : List Shape) :=
  (rs.map (rows j)).sum/width j + (es.map (ends j)).sum

theorem level_pos {j : ℕ} (h : 0 < j) : 0 < level j := by unfold level B; positivity
theorem level_nonneg (j : ℕ) : 0 ≤ level j := by unfold level B; positivity
theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
theorem level_down {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : level j ≤ level i := by
  unfold level B
  have h' : (i:ℝ) ≤ j := by exact_mod_cast h
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
theorem level_lt {i j : ℕ} (hi : 0 < i) (h : i < j) : level j < level i := by
  unfold level B
  have h' : (i:ℝ) < j := by exact_mod_cast h
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by gcongr)

theorem base_level : scale * level base = 1 := by norm_num [scale,level,B,base]
theorem base_pos {j : ℕ} (hj : base ≤ j) : 0 < j := by unfold base at hj; omega
theorem lower_pos (j : ℕ) : 0 < lower j := level_pos (by omega)
theorem lower_lt {j : ℕ} (hj : base ≤ j) : lower j < level j :=
  level_lt (base_pos hj) (by omega)

theorem level_near {j : ℕ} (hj : base ≤ j) :
    level j ≤ 101/100*lower j := by
  have hJ : (18500:ℝ) ≤ j := by exact_mod_cast hj
  have h : 0 < (j:ℝ) := by linarith
  have hstep : (j:ℝ)+20 ≤ 501/500*j := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hstep 3
  have hc := pow_pos h 3
  unfold lower level B
  push_cast
  field_simp
  linarith

theorem pay_height {j : ℕ} (hj : base ≤ j) :
    width j * level j ≤ 10023/10000 * (level j-lower j) := by
  have hJ : (18500:ℝ) ≤ j := by exact_mod_cast hj
  have h : 0 < (j:ℝ) := by linarith
  have h₁ : 60/((j:ℝ)+60) * level j ≤ level j-lower j := by
    unfold lower level B
    push_cast
    field_simp
    nlinarith [pow_pos h 2,pow_pos h 3]
  have h₂ : width j ≤ 10023/10000*(60/((j:ℝ)+60)) := by
    unfold width
    field_simp
    linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (level_nonneg j)
  linarith

theorem split_range {j : ℕ} (hj : base ≤ j) :
    level j - lower j ≤ 126/125*lower j*width j := by
  have hJ : (18500:ℝ) ≤ j := by exact_mod_cast hj
  have h : 0 < (j:ℝ) := by linarith
  have h₁ : ((j:ℝ)+20)^3 - (j:ℝ)^3 ≤ 60*((j:ℝ)+20)^2 := by nlinarith
  have h₂ : (j:ℝ)+20 ≤ 501/500*j := by linarith
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 3
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (j:ℝ)+20 by positivity)
  unfold lower level B width
  push_cast
  field_simp
  linarith [pow_pos h 3,show 0 < ((j:ℝ)+20)^3-(j:ℝ)^3 by nlinarith]

theorem tail_comparison {j : ℕ} (hj : first ≤ j) :
    1989/2000 * level j < level (j+30) := by
  have hJ : (18471:ℝ) ≤ j := by exact_mod_cast hj
  have h : 0 < (j:ℝ) := by linarith
  have hstep : (j:ℝ)+30 ≤ 601/600*j := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hstep 3
  unfold level B
  push_cast
  field_simp
  linarith [pow_pos h 3]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

theorem big_pos {r : Shape} (h : usable r) : 0 < big r := h.1.trans_le (le_max_left _ _)
theorem small_pos {r : Shape} (h : usable r) : 0 < small r := lt_min h.1 h.2
theorem small_le_big (r : Shape) : small r ≤ big r :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem sides_area (r : Shape) : big r * small r = r.area := by
  unfold big small Shape.area
  rcases le_total r.w r.h with h|h
  · rw [max_eq_right h,min_eq_left h,mul_comm]
  · rw [max_eq_left h,min_eq_right h]

/-- Endpieces close to the current height can be slightly higher
than the level where the outstanding area estimate starts. -/
def trace (t s : ℝ) := 7/10*min t s + max 0 (min t s - s/2)

def rowBalance (t : ℝ) (r : Shape) := if r.h ≤ t then r.area else 0
def endBalance (t : ℝ) (r : Shape) := big r * trace t (small r)

theorem trace_cap {s z : ℝ} (hs : 0 < s) (_hz : 0 ≤ z) :
    trace z s ≤ 17/10*z := by
  unfold trace
  have h := min_le_left z s
  rcases le_total 0 (min z s-s/2) with he|he
  · rw [max_eq_right he]; linarith
  · rw [max_eq_left he]; linarith

theorem trace_start {s z : ℝ} (hs : 0 < s) (he : s ≤ 111/100*z) :
    s ≤ trace z s := by
  unfold trace
  have h : 100/111*s ≤ min z s := le_min (by linarith) (by linarith)
  linarith [le_max_right (0:ℝ) (min z s - s/2)]

theorem trace_step {w s x z : ℝ} (hs : 0 < s) (hw : s ≤ w)
    (hx : 0 < x) (hxz : x ≤ z) (hz : z ≤ 101/100*x) :
    w*trace z s - w*trace x s ≤ (z-x)*EndBound.potential x w s := by
  have hw' := hs.trans_le hw
  have hdz := sub_nonneg.mpr hxz
  unfold EndBound.potential
  split
  · rename_i hsx
    simp only [trace,min_eq_right hsx.le,min_eq_right (hsx.le.trans hxz)]
    linarith
  · rename_i hsx
    have hx' := le_of_not_gt hsx
    have hws := sub_nonneg.mpr hw
    have hup : min z s ≤ z := min_le_left _ _
    have hlo : x ≤ min z s := le_min hxz hx'
    by_cases hz' : z ≤ s/2
    · have hp : 7/10 ≤ min (14/5) (EndBound.price (x/s)) := by
        apply le_min (by norm_num)
        unfold EndBound.price
        linarith [div_pos hx hs]
      have hq := mul_le_mul_of_nonneg_right hp hws
      have hb : 7/10*w ≤ min (14/5) (EndBound.price (x/s))*(w-s)+14/5*s := by
        linarith
      apply le_trans _ (mul_le_mul_of_nonneg_left hb hdz)
      unfold trace
      rw [min_eq_left hx',max_eq_left (show min z s-s/2 ≤ 0 by linarith),
        max_eq_left (show x-s/2 ≤ 0 by linarith)]
      linarith [mul_le_mul_of_nonneg_left hup hw'.le]
    · have hp : 17/10 ≤ min (14/5) (EndBound.price (x/s)) := by
        apply le_min (by norm_num)
        have hk : 5/11 ≤ x/s := by rw [le_div_iff₀ hs]; linarith
        unfold EndBound.price
        linarith
      have hb : 17/10*w ≤ min (14/5) (EndBound.price (x/s))*(w-s)+14/5*s := by
        linarith [mul_le_mul_of_nonneg_right hp hws]
      have ht : trace z s - trace x s ≤ 17/10*(z-x) := by
        unfold trace
        rw [min_eq_left hx']
        have h₀ := le_max_left (0:ℝ) (x-s/2)
        have h₁ := le_max_right (0:ℝ) (x-s/2)
        rcases le_total 0 (min z s-s/2) with he|he
        · rw [max_eq_right he]; linarith
        · rw [max_eq_left he]; linarith
      apply le_trans _ (mul_le_mul_of_nonneg_left hb hdz)
      linarith [mul_le_mul_of_nonneg_left ht hw'.le]

theorem row_step {j : ℕ} (hj : base ≤ j) {r : Shape} (hr : regular r) :
    rowBalance (level j) r - rowBalance (lower j) r ≤ level j * rows j r := by
  have hw := hr.1.trans_le hr.2
  have hz := lower_lt hj
  unfold rowBalance rows Shape.area
  by_cases hh : r.h ≤ level j
  · rw [ite_eq_left hh]
    by_cases he : r.h ≤ lower j
    · rw [ite_eq_left he,ite_eq_right (fun h => (not_lt.mpr he) h.1)]
      linarith
    · rw [ite_eq_right he,ite_eq_left ⟨lt_of_not_ge he,hh⟩]
      linarith [mul_le_mul_of_nonneg_left hh hw.le]
  · have he : ¬ r.h ≤ lower j := by linarith
    rw [ite_eq_right hh,ite_eq_right he,ite_eq_right (fun h => hh h.2)]
    linarith

theorem end_step {j : ℕ} (hj : base ≤ j) {r : Shape} (hr : usable r) :
    endBalance (level j) r - endBalance (lower j) r ≤ (level j-lower j) * ends j r :=
  trace_step (small_pos hr) (small_le_big r) (lower_pos j) (lower_lt hj).le (level_near hj)

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

theorem map_le {α : Type} {xs : List α} {f g : α → ℝ} {K : ℝ}
    (h : ∀ a ∈ xs, f a ≤ K * g a) :
    (xs.map f).sum ≤ K * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    exact add_le_add h.1 (ih h.2)

theorem diff_le {α : Type} {xs : List α} {f g w : α → ℝ} {K : ℝ}
    (h : ∀ a ∈ xs, f a - g a ≤ K * w a) :
    (xs.map f).sum - (xs.map g).sum ≤ K * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.map_cons,List.sum_cons,mul_add]
    linarith [h.1,ih h.2]

def remains (j : ℕ) (rs es : List Shape) :=
  (rs.map (rowBalance (level j))).sum + (es.map (endBalance (level j))).sum

theorem balance_start {j : ℕ} {rs es : List Shape}
    (hr : ∀ r ∈ rs, r.h ≤ level j)
    (he : ∀ r ∈ es, usable r ∧ small r ≤ 111/100*level j) :
    mass rs + mass es ≤ remains j rs es := by
  unfold remains mass
  apply add_le_add
  · apply le_of_eq
    exact congrArg List.sum (List.map_congr_left fun r h => (ite_eq_left (hr r h)).symm)
  · rw [← one_mul (es.map (endBalance (level j))).sum]
    apply map_le
    intro r h
    obtain ⟨a,b⟩ := he r h
    rw [one_mul,← sides_area]
    exact mul_le_mul_of_nonneg_left (trace_start (small_pos a) b) (big_pos a).le

theorem balance_cap {rs es : List Shape} (j : ℕ)
    (hr : ∀ r ∈ rs, regular r) (he : ∀ r ∈ es, usable r) :
    remains j rs es ≤ level j*((rs.map Shape.w).sum + 17/10*(es.map big).sum) := by
  have h₁ : (rs.map (rowBalance (level j))).sum ≤ level j * (rs.map Shape.w).sum := by
    apply map_le
    intro r h
    have hw := (hr r h).1.trans_le (hr r h).2
    unfold rowBalance Shape.area
    split
    · rename_i hh
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hh hw.le
    · exact mul_nonneg (level_nonneg j) hw.le
  have h₂ : (es.map (endBalance (level j))).sum ≤ 17/10*level j * (es.map big).sum := by
    apply map_le
    intro r h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (trace_cap (small_pos (he r h)) (level_nonneg j))
      (big_pos (he r h)).le
  unfold remains
  linarith

theorem balance_step {rs es : List Shape} {j : ℕ} (hj : base ≤ j)
    (hr : ∀ r ∈ rs, regular r) (he : ∀ r ∈ es, usable r)
    (hl : load j rs es ≤ 124/125) :
    remains j rs es - remains (j+20) rs es ≤ 1243/1250*(level j-lower j) := by
  have h₁ : (rs.map (rowBalance (level j))).sum - (rs.map (rowBalance (lower j))).sum ≤
      level j * (rs.map (rows j)).sum := diff_le fun r h => row_step hj (hr r h)
  have h₂ : (es.map (endBalance (level j))).sum - (es.map (endBalance (lower j))).sum ≤
      (level j-lower j) * (es.map (ends j)).sum := diff_le fun r h => end_step hj (he r h)
  have hw := width_pos j
  have hp : 0 ≤ (rs.map (rows j)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hz
    unfold rows
    split
    · exact (hr r h).1.le.trans (hr r h).2
    · exact le_rfl
  have hq : 0 ≤ (es.map (ends j)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hz
    have hh := small_pos (he r h)
    have hx := lower_pos j
    have hw' := sub_nonneg.mpr (small_le_big r)
    unfold ends EndBound.potential EndBound.price
    split
    · exact le_rfl
    · positivity
  have hl' : width j * level j * (rs.map (rows j)).sum / width j =
      level j * (rs.map (rows j)).sum := by field_simp
  have h₃ := mul_le_mul_of_nonneg_right (pay_height hj) (div_nonneg hp hw.le)
  rw [← mul_div_assoc,hl'] at h₃
  have hd := sub_pos.mpr (lower_lt hj)
  have h₄ := mul_le_mul_of_nonneg_left hl hd.le
  unfold load at h₄
  unfold remains
  unfold lower at *
  linarith [mul_nonneg hd.le hq]

theorem level_decay {j : ℕ} (hj : 0 < j) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, level (j+20*n)*K < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B*K/ε)
  refine ⟨n,?_⟩
  let k := j+20*n
  have hk : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have hkn : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show n ≤ k by unfold k; omega)
  have hp : 0 < (k:ℝ) := by linarith
  have hk3 : (k:ℝ) ≤ (k:ℝ)^3 := by
    have h₁ : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  have hh : B*K < (k:ℝ)^3 * ε := (div_lt_iff₀ he).mp (hn.trans_le (hkn.trans hk3))
  change B/(k:ℝ)^3 * K < ε
  rw [div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hp _),mul_comm ε]
  exact hh

theorem area_bound {rs es : List Shape} {u : ℕ} (hu : base ≤ u)
    (hr : ∀ r ∈ rs, regular r ∧ r.h ≤ level u)
    (he : ∀ r ∈ es, usable r ∧ small r ≤ 111/100*level u)
    (hl : ∀ k, u ≤ k → load k rs es ≤ 124/125) :
    mass rs + mass es ≤ 1243/1250*level u := by
  have h₁ := fun r h => (hr r h).1
  have h₂ := fun r h => (he r h).1
  have hseq (n : ℕ) :
      remains u rs es - remains (u+20*n) rs es ≤
      1243/1250*(level u-level (u+20*n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have h := balance_step (show base ≤ u+20*n by omega) h₁ h₂ (hl _ (by omega))
      unfold lower at h
      linarith
  have hs := balance_start (fun r h => (hr r h).2) he
  by_contra! hc
  obtain ⟨n,hn⟩ := level_decay (base_pos hu)
    ((rs.map Shape.w).sum + 17/10*(es.map big).sum) (sub_pos.mpr hc)
  linarith [hseq n,balance_cap (u+20*n) h₁ h₂,level_nonneg (u+20*n)]

/-- The outstanding area is too small for all labels from the first
untouched bin onward. Hence there is still at least one live column. -/
theorem columns_remain {rs es : List Shape} {j u : ℕ} (hj : first ≤ j)
    (hu : base ≤ u) (hju : j ≤ u)
    (hr : ∀ r ∈ rs, regular r ∧ r.h ≤ level u)
    (he : ∀ r ∈ es, usable r ∧ small r ≤ 111/100*level u)
    (hl : ∀ k, u ≤ k → load k rs es ≤ 124/125) :
    mass rs + mass es < level (j+30) := by
  have hp : 0 < j := by unfold first at hj; omega
  linarith [area_bound hu hr he hl,level_down hp hju,level_nonneg u,tail_comparison hj]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
noncomputable section

def Y (j : ℕ) := scale * lower j

theorem scale_pos : 0 < scale := by norm_num [scale]
theorem Y_down {i j : ℕ} (h : i ≤ j) : Y j ≤ Y i :=
  mul_le_mul_of_nonneg_left (level_down (by omega) (by omega)) scale_pos.le

def oldLimit (j : ℕ) :=
  if Y j ≤ 49/10000 then (8984:ℝ)/100000
  else if Y j ≤ 29/1000 then 9394/10000
  else if Y j ≤ 58/1000 then 9362/10000
  else if Y j ≤ 9/100 then 9314/10000
  else 9221/10000

def newLimit (j : ℕ) :=
  if Y j ≤ 49/10000 then (8585:ℝ)/10000 else 0

def activeScale (j : ℕ) := min (58/5/scale) (128*level j)
def direct (j : ℕ) := 389/75*((j:ℝ)+19)*activeScale j

theorem direct_eq (j : ℕ) : direct j = 20*(389/25)*activeScale j /width j := by
  unfold direct width
  field_simp
  ring

theorem active_pos {j : ℕ} (hj : base ≤ j) : 0 < activeScale j :=
  lt_min (by have := scale_pos; positivity) (by have := level_pos (base_pos hj); positivity)

theorem direct_late {j l : ℕ} (hl : 0 < l) (hj : l ≤ j) :
    direct j ≤ 389/75*((l:ℝ)+19)*(128*level l) := by
  have h₁ : (l:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (0:ℝ) < l := by exact_mod_cast hl
  have h₃ : (0:ℝ) < j := h₂.trans_le h₁
  have hq : ((j:ℝ)+19)*level j ≤ ((l:ℝ)+19)*level l := by
    have hs := pow_le_pow_left₀ h₂.le h₁ 2
    have hc := pow_le_pow_left₀ h₂.le h₁ 3
    have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ (j:ℝ)*l by positivity)
    unfold level B
    field_simp
    linarith
  have hh := mul_le_mul_of_nonneg_left (min_le_right (58/5/scale) (128*level j))
    (show 0 ≤ 389/75*((j:ℝ)+19) by positivity)
  unfold direct activeScale
  linarith

theorem late {j : ℕ} (h : Y j ≤ 49/10000) : 108900 ≤ j := by
  by_contra! hh
  have h₁ := (Y_down (show j ≤ 108899 by omega)).trans h
  norm_num [Y,scale,lower,level,B] at h₁

theorem old_small {j : ℕ} (h : Y j ≤ 49/10000) :
    level j < 1/(203*scale) :=
  (level_down (by decide) (late h)).trans_lt (by norm_num [level,B,scale])

theorem budget (j : ℕ) :
    oldLimit j + newLimit j + direct j +
    (352/100000 + 1683/100000 + 65/100000 + 192/10000) ≤ 124/125 := by
  unfold oldLimit newLimit
  by_cases ha : Y j ≤ 49/10000
  · rw [ite_eq_left ha,ite_eq_left ha]
    have hq := direct_late (by decide) (late ha)
    norm_num [level,B] at hq
    linarith
  rw [ite_eq_right ha,ite_eq_right ha]
  by_cases hb : Y j ≤ 29/1000
  · rw [ite_eq_left hb]
    have ht : 56008 ≤ j := by
      by_contra! hc
      have h := (Y_down (show j ≤ 56007 by omega)).trans hb
      norm_num [Y,scale,lower,level,B] at h
    have hq := direct_late (by decide) ht
    norm_num [level,B] at hq
    linarith
  rw [ite_eq_right hb]
  by_cases hc : Y j ≤ 58/1000
  · rw [ite_eq_left hc]
    have ht : 47773 ≤ j := by
      by_contra! hd
      have h := (Y_down (show j ≤ 47772 by omega)).trans hc
      norm_num [Y,scale,lower,level,B] at h
    have hq := direct_late (by decide) ht
    norm_num [level,B] at hq
    linarith
  rw [ite_eq_right hc]
  by_cases hd : Y j ≤ 9/100
  · rw [ite_eq_left hd]
    have ht : 41262 ≤ j := by
      by_contra! hf
      have h := (Y_down (show j ≤ 41261 by omega)).trans hd
      norm_num [Y,scale,lower,level,B] at h
    have hq := direct_late (by decide) ht
    norm_num [level,B] at hq
    linarith
  rw [ite_eq_right hd]
  have ht : (j:ℝ) ≤ 41261 := by
    suffices j ≤ 41261 by exact_mod_cast this
    by_contra! hf
    exact hd ((Y_down (show 41262 ≤ j by omega)).trans
      (by norm_num [Y,scale,lower,level,B]))
  have hq : direct j ≤ 389/75*((j:ℝ)+19)*(58/5/scale) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  norm_num [scale] at hq
  linarith

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

theorem bin_exists {h : ℝ} (hp : 0 < h) (ht : h ≤ level 1) :
    ∃ j : ℕ, Bin j h := by
  have hex : ∃ j : ℕ, level (j+1) < h := by
    obtain ⟨n,hn⟩ := level_decay (j:=1) (by decide) 1 hp
    rw [mul_one,add_comm] at hn
    exact ⟨20*n,hn⟩
  let j := Nat.find hex
  have hj : level (j+1) < h := Nat.find_spec hex
  have h0 : j ≠ 0 := by
    intro h0
    rw [h0] at hj
    exact (not_lt.mpr ht) hj
  refine ⟨j,hj,?_⟩
  have hi := Nat.find_min hex (show j-1 < Nat.find hex from
    (show j-1 < j by omega))
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hi
  exact le_of_not_gt hi

open scoped Classical in
def index (h : ℝ) : ℕ :=
  if he : ∃ j, Bin j h then Classical.choose he else 0

theorem bin_pos {j : ℕ} {h : ℝ} (hb : Bin j h) : 0 < j := by
  by_contra! h'
  have he := hb.1.trans_le hb.2
  rw [show j = 0 by omega] at he
  norm_num [level,B] at he

theorem bin_unique {i j : ℕ} {h : ℝ} (hi : Bin i h) (hj : Bin j h) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim ((not_le.mpr hi.1) (hj.2.trans (level_down (by omega) (by omega))))
  · exact h'
  · exact False.elim ((not_le.mpr hj.1) (hi.2.trans (level_down (by omega) (by omega))))

theorem index_of_bin {j : ℕ} {h : ℝ} (hb : Bin j h) : index h = j := by
  have he : ∃ j, Bin j h := ⟨j,hb⟩
  rw [index,dif_pos he]
  exact bin_unique (Classical.choose_spec he) hb

theorem index_spec {h : ℝ} (hp : 0 < h) (ht : h ≤ level 1) : Bin (index h) h := by
  obtain ⟨i,hi⟩ := bin_exists hp ht
  rwa [index_of_bin hi]

theorem index_bin {h : ℝ} (hp : 0 < h) (ht : h ≤ level base) : Bin (index h) h :=
  index_spec hp (ht.trans (level_down (by decide) (by decide)))

theorem bin_ge {j k : ℕ} {h : ℝ} (hb : Bin j h) (ht : h ≤ level k) : k ≤ j := by
  by_contra! hh
  exact (not_le.mpr hb.1) (ht.trans (level_down (by omega) (by omega)))

theorem index_ge {h : ℝ} (hp : 0 < h) (ht : h ≤ level base) : base ≤ index h :=
  bin_ge (index_bin hp ht) ht

theorem bin_hit {i j : ℕ} {h : ℝ} (hb : Bin j h) (hi : 0 < i) :
    Hit i h ↔ i ≤ j ∧ j < i+20 := by
  constructor
  · rintro ⟨hl,hu⟩
    refine ⟨bin_ge hb hu,?_⟩
    by_contra! hh
    exact (not_le.mpr hl) (hb.2.trans (level_down (by omega) hh))
  · rintro ⟨hl,hu⟩
    exact ⟨(level_down (show 0 < j+1 by omega) (show j+1 ≤ i+20 by omega)).trans_lt hb.1,
      hb.2.trans (level_down hi hl)⟩

def oldTip (k : ℕ) (r : Shape) :=
  if r.h < lower k then (0:ℝ) else
    14/5*r.h + min (14/5) (EndBound.price (lower k/r.h)) * (90/(index r.h:ℝ)*r.w)

def ordinaryCost (k : ℕ) (r : Shape) :=
  rows k r/width k + oldTip k r

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.EndBound
open Finset
noncomputable section

/-- All admissible child charges for a row chosen at the start of
a stage, allowing a range of nearby thresholds. -/
def costs (t v u : ℝ) : Set ℝ :=
  {r | ∃ y e m, t ≤ y ∧ y ≤ t+1/1000 ∧ FitsEnd v u e m ∧ r = cost y u e}

def plan (t v u : ℝ) := sSup (costs t v u)

variable {t v u e : ℝ} {n k : ℕ}

theorem feasible_end (hv : 0 ≤ v) (hu : 0 < u) :
    ∃ e m, FitsEnd v u e m := by
  let m := ⌊v/u⌋₊
  have h₁ : (m:ℝ)*u ≤ v := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hv hu.le))
  have h₂ : v < ((m:ℝ)+1)*u := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
  refine ⟨v-m*u,m,⟨h₁,h₂⟩,le_rfl,?_⟩
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hu.le]

theorem costs_nonempty (t : ℝ) (hv : 0 ≤ v) (hu : 0 < u) : (costs t v u).Nonempty := by
  obtain ⟨e,m,h⟩ := feasible_end hv hu
  exact ⟨_, t,e,m,le_rfl,by linarith,h,rfl⟩

theorem costs_cap (t : ℝ) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    ∀ r ∈ costs t v u, r ≤ 14/5*(u+v/200) := by
  rintro _ ⟨_,_,_,_,_,h,rfl⟩
  exact cost_cap hu hv h.cap

theorem plan_cap (t : ℝ) (hv : 0 ≤ v) (hu : 0 < u) : plan t v u ≤ 14/5*(u+v/200) :=
  csSup_le (costs_nonempty t hv hu) (costs_cap t hv hu.le)

theorem plan_ge (hv : 0 ≤ v) (hu : 0 ≤ u) {y : ℝ}
    (hy : t ≤ y) (hy' : y ≤ t+1/1000) {m : ℕ} (he : FitsEnd v u e m) :
    cost y u e ≤ plan t v u :=
  le_csSup (s:=costs t v u) ⟨_,fun _ hr => costs_cap t hv hu _ hr⟩
    ⟨y,e,m,hy,hy',he,rfl⟩

theorem plan_nonneg (t : ℝ) (hv : 0 ≤ v) (hu : 0 < u) : 0 ≤ plan t v u := by
  obtain ⟨e,m,he⟩ := feasible_end hv hu
  refine le_trans ?_ (plan_ge hv hu.le (le_refl t) (by linarith) he)
  have h₁ := (le_max_left u e).trans' hu.le
  have h₂ : 0 ≤ min u e := le_min hu.le ((sub_nonneg.mpr he.1.1).trans he.2.1)
  unfold cost
  dsimp
  split_ifs <;> linarith

theorem plan_vanish (hv : 0 ≤ v) (hu : 0 < u) (ht : u < t) : plan t v u ≤ 0 := by
  refine csSup_le (costs_nonempty t hv hu) ?_
  rintro _ ⟨y,e,m,hy,_,_,rfl⟩
  have h : min u e < y := (min_le_left _ _).trans_lt (ht.trans_le hy)
  simp only [cost,ite_eq_left h,le_refl]

theorem plan_loss {a : Box} (h : ∀ y : ℝ, t ≤ y → y ≤ t+1/1000 → a.holds v y)
    (hn : 0 < n) (ht : 0 ≤ t) (hv : 0 ≤ v) (k : ℕ) :
    (∑ i ∈ range 7, loss a n (i+1) k) ≤
      14/5*(splitPoint n k+v/200)-plan t v (splitPoint n k) := by
  rw [le_sub_comm]
  have hu : 0 < splitPoint n k := by unfold splitPoint; positivity
  refine csSup_le (costs_nonempty t hv hu) ?_
  rintro _ ⟨y,e,m,hy,hy',he,rfl⟩
  rw [le_sub_comm]
  exact loss_charge (h y hy hy') hn (ht.trans hy) hv he

theorem small_plan {v t : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 0 ≤ t)
    (ht' : t ≤ 9/10) (hn : 0 < n) :
    (∑ k ∈ choices n, plan t v (splitPoint n k)) ≤
      4000*n*(price t*(v-1)+14/5-63/25*t*v-3/200) := by
  obtain ⟨i,j,hi,hj,h⟩ := choose_interval hv hv' ht ht'
  have hc (k : ℕ) (_hk : k ∈ choices n) :=
    plan_loss h hn ht (zero_le_one.trans hv) k
  have hs := sum_le_sum hc
  have hh : ∑ k ∈ choices n, splitPoint n k = 4000*n := by
    unfold choices
    rw [split_sum hn _ _ (by decide)]
    norm_num
    ring
  have hcard : (choices n).card = 8000*n := by rw [choices, Nat.card_Ico]; omega
  rw [total_charge _ hn,sum_sub_distrib,← mul_sum,sum_add_distrib,hh,sum_const,
    hcard,nsmul_eq_mul] at hs
  push_cast at hs
  have hq := mul_le_mul_of_nonneg_left (test_real i j hi hj (h t le_rfl (by linarith))) (Nat.cast_nonneg (α:=ℝ) n)
  unfold Box.value at hq
  linarith only [hs,hq]


private theorem bracket (x : ℝ) (n : ℕ) (hn : 0 < n) (hx : 0 ≤ x) (hy : x ≤ n) :
    ∃ i : ℕ, i < n ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one] at hy
    by_cases h : (n:ℝ) ≤ x
    · exact ⟨n,Nat.lt_succ_self n,h,hy⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero (fun hn' => h (by simpa [hn'] using hx))
      obtain ⟨i,hi,hl,hr⟩ := ih hn' (le_of_not_ge h)
      exact ⟨i, Nat.lt_succ_of_lt hi,hl,hr⟩

private theorem sq_est {t : ℝ} {j : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 9/10)
    (hj : 10000*t ≤ j + (1:ℝ)) :
    (14/5)*((9000:ℝ)^2-j^2)/20000 ≤ 4000*(7/2*((9/10)^2-t^2)+1/1000) := by
  have h1 : 10000*t - 1 ≤ j := by linarith
  have h2 : 10000*t*(10000*t-1) ≤ 10000*t*j :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α:=ℝ) j)
  by_cases h : (j:ℝ) ≤ 9000
  · nlinarith
  · have h4 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 9000) (le_of_not_ge h)
    nlinarith [sq_nonneg t]

theorem broad_limit {t v : ℝ} {n : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 9/10)
    (hv : 2 ≤ v) (hn : 0 < n) :
    (∑ k ∈ choices n, plan t v (splitPoint n k)) ≤
      4000*n*(7/250*v+7/2*((9/10)^2-t^2)+1/1000) := by
  obtain ⟨j,hj,hj1,hj2⟩ := bracket (10000*t) 9000 (by decide)
    (by positivity) (by norm_num;linarith)
  let S := Ico (j*n) (9000*n)
  have hcap (k : ℕ) (hk : k ∈ choices n) :
      plan t v (splitPoint n k) ≤
        (14/5)*(if k ∈ S then splitPoint n k else 0) + 14/5*(v/200) := by
    have hu : 0 < splitPoint n k := by unfold splitPoint; positivity
    by_cases hs : k ∈ S
    · rw [ite_eq_left hs,← mul_add]
      exact plan_cap t (by linarith) hu
    · have hu' : splitPoint n k < t := by
        have hk' : k < j*n := lt_of_not_ge (fun hh => hs (mem_Ico.mpr ⟨hh,(mem_Ico.mp hk).2⟩))
        have hx := (split_mem hn (show k ∈ Ico (0*n) (j*n) from
          mem_Ico.mpr ⟨by simp,hk'⟩)).2
        linarith
      refine (plan_vanish (by linarith) hu hu').trans ?_
      rw [ite_eq_right hs]
      linarith
  have s_le :
      (∑ k ∈ choices n with k ∈ S, splitPoint n k) ≤ ∑ k ∈ S, splitPoint n k := by
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.mp hk).2)
      (fun k _ _ => by unfold splitPoint; positivity)
  have hsum := sum_le_sum hcap
  have hc : (choices n).card = 8000*n := by rw [choices,Nat.card_Ico];omega
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,hc,nsmul_eq_mul] at hsum
  push_cast at hsum
  dsimp only [S] at s_le hsum
  rw [split_sum hn _ _ hj.le] at s_le
  have hh := mul_le_mul_of_nonneg_left (sq_est ht ht' hj2) (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [hsum,s_le,hh]

theorem broad_plan {t v : ℝ} {n : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 9/10)
    (hv : 2 ≤ v) (hn : 0 < n) :
    let charge := ∑ k ∈ choices n, plan t v (splitPoint n k)
    charge ≤ 4000*n*(price t*(v-1)+14/5-63/25*t*v-31/1000) ∧
    (5 ≤ v → charge ≤ 4000*n*(price t*v-63/25*t*v-31/1000)) := by
  have hs := broad_limit ht ht' hv hn
  obtain ⟨b1,b2⟩ := broad ht ht' hv
  have hn' : (0:ℝ) < n := by positivity
  dsimp only
  constructor
  · have b := mul_le_mul_of_nonneg_left b1 hn'.le
    linarith only [hs,b,hn']
  · intro h5
    have b := mul_le_mul_of_nonneg_left (b2 h5) hn'.le
    linarith only [hs,b,hn']

/-- The cost coupled to an exact output window. Only the direct row
charge uses its exact height. The descendant allowance is grouped by
thresholds of width one thousandth of the parent short side. -/
def raw (T v t z L u : ℝ) := tag v t z L u + plan T v u

theorem raw_average {T t v z L : ℝ} {n : ℕ} (hn : 0 < n)
    (hv : 1 ≤ v) (hv' : v ≤ 10) (hT : 0 ≤ T) (_ht : T ≤ t)
    (ht' : t ≤ T+1/1000) (hT' : T ≤ 9/10)
    (hz : t ≤ z) (hL : 0 < L) (hw : z-t ≤ 126/125*t*L) (hnL : 1 ≤ n*L) :
    let f := fun k => raw T v t z L (splitPoint n k)
    let S := ∑ k ∈ choices n, (f k + f (partner n k))
    S ≤ 8000*n*(price T*(v-1)+14/5-1/400) ∧
    (5 ≤ v → S ≤ 8000*n*(price T*v-1/400)) := by
  let f := fun k => raw T v t z L (splitPoint n k)
  have hc : (∑ k ∈ choices n, f k) ≤
      4000*n*(63/25*t*v+1/400) + ∑ k ∈ choices n, plan T v (splitPoint n k) := by
    dsimp only [f,raw]
    rw [sum_add_distrib]
    exact add_le_add (tag_sum hn (zero_le_one.trans hv) (by linarith) hz hL hw hnL) le_rfl
  have heq : (∑ k ∈ choices n, (f k+f (partner n k))) = 2*∑ k ∈ choices n, f k := by
    rw [sum_add_distrib,partner_sum,two_mul]
  change (∑ k ∈ choices n, (f k+f (partner n k))) ≤ _ ∧
    (5 ≤ v → (∑ k ∈ choices n, (f k+f (partner n k))) ≤ _)
  rw [heq]
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have herr := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (n:ℝ)*v from
    mul_nonneg hn' (zero_le_one.trans hv))
  rcases lt_or_ge v 2 with h|h
  · have hs := small_plan hv h.le hT hT' hn
    have hvn := mul_le_mul_of_nonneg_left h.le hn'
    exact ⟨by linarith,fun h' => by linarith⟩
  · obtain ⟨hs,hs'⟩ := broad_plan hT hT' h hn
    have hvn := mul_le_mul_of_nonneg_left hv' hn'
    exact ⟨by linarith, fun h' => by linarith [hs' h']⟩

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.EndBound
open Finset
noncomputable section

/-- The contribution from the shorter side is spread across all parts
of an end that has been divided along its longer side. -/
def allowance (t v d : ℝ) := price t*(v-d)+14/5*d

theorem allowance_broad {t v d : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 9/10) (hd : d ≤ 1/2)
    (hv : 13/2*(1-d) ≤ v) :
    (63/25*t+7/250)*v + 7/2*((9/10)^2-t^2) + 7/100 ≤ allowance t v d := by
  have ha := mul_nonneg (show 0 ≤ 84/125-8/25*t by linarith) (sub_nonneg.mpr hv)
  have hb := mul_nonneg (show 0 ≤ 567/250+3/25*t by linarith) (sub_nonneg.mpr hd)
  unfold allowance price
  nlinarith [sq_nonneg (t-107/350)]

def Budgeted (v d : ℝ) : Prop :=
  1 ≤ v ∧ v ≤ 13/2 ∧ 0 < d ∧ (d = 1 ∨ d ≤ 1/2 ∧ 13/2*(1-d) ≤ v)

theorem weighted_average {T t v z L d : ℝ} {n : ℕ} (hn : 0 < n)
    (hb : Budgeted v d) (hT : 0 ≤ T) (ht : T ≤ t)
    (ht' : t ≤ T+1/1000) (hT' : T ≤ 9/10)
    (hz : t ≤ z) (hL : 0 < L) (hw : z-t ≤ 126/125*t*L) (hnL : 1 ≤ n*L) :
    let f := fun k => raw T v t z L (splitPoint n k)
    let S := ∑ k ∈ choices n, (f k + f (partner n k))
    S ≤ 8000*n*(allowance T v d-1/400) := by
  obtain ⟨hv,hv',_,hd⟩ := hb
  rcases hd with rfl|⟨hd,hw'⟩
  · simpa only [allowance,mul_one] using
      (raw_average hn hv (by linarith) hT ht ht' hT' hz hL hw hnL).1
  let f := fun k => raw T v t z L (splitPoint n k)
  have hc : (∑ k ∈ choices n, f k) ≤
      4000*n*(63/25*t*v+1/400) + ∑ k ∈ choices n, plan T v (splitPoint n k) := by
    dsimp only [f,raw]
    rw [sum_add_distrib]
    exact add_le_add (tag_sum hn (zero_le_one.trans hv) (by linarith) hz hL hw hnL) le_rfl
  have heq : (∑ k ∈ choices n, (f k+f (partner n k))) = 2*∑ k ∈ choices n, f k := by
    rw [sum_add_distrib,partner_sum,two_mul]
  change (∑ k ∈ choices n, (f k+f (partner n k))) ≤ _
  rw [heq]
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have herr := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (n:ℝ)*v from
    mul_nonneg hn' (zero_le_one.trans hv))
  have hs := broad_limit hT hT' (show 2 ≤ v by linarith) hn
  have hvn := mul_le_mul_of_nonneg_left hv' hn'
  have hl := mul_le_mul_of_nonneg_left (allowance_broad hT hT' hd hw') hn'
  linarith

/-- Equal subdivision keeps all normalized widths below 6.5. -/
theorem divide {w s : ℝ} (hs : 0 < s) (hw : s ≤ w) :
    ∃ p : ℕ, 0 < p ∧ Budgeted (w/p/s) (1/p) := by
  by_cases h : w ≤ 13/2*s
  · refine ⟨1,by decide,?_⟩
    rw [Nat.cast_one,div_one,div_one]
    exact ⟨(le_div_iff₀ hs).mpr (by linarith),(div_le_iff₀ hs).mpr h,
      zero_lt_one,.inl rfl⟩
  let p := ⌈w/(13/2*s)⌉₊
  have hP : 0 < 13/2*s := by positivity
  have hW : 0 < w := hs.trans_le hw
  have hp : w ≤ p*(13/2*s) := (div_le_iff₀ hP).mp (Nat.le_ceil _)
  have hp1 : 1 < (p:ℝ) := lt_of_not_ge fun h1 => h (hp.trans
    ((mul_le_mul_of_nonneg_right h1 hP.le).trans_eq (one_mul _)))
  have hp2 : 2 ≤ p := by exact_mod_cast hp1
  have hp2' : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : 0 < (p:ℝ) := by positivity
  have hh : (p:ℝ) < w/(13/2*s)+1 := Nat.ceil_lt_add_one (by positivity)
  have hq : (p:ℝ)-1 < w/(13/2*s) := by linarith
  have hq' := (lt_div_iff₀ hP).mp hq
  have hd : 1/(p:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hp0];linarith
  have hl : 13/2*(1-1/p) ≤ w/p/s := by
    rw [le_div_iff₀ hs]
    field_simp
    linarith
  refine ⟨p,by omega,by linarith,?_,by positivity,.inr ⟨hd,hl⟩⟩
  rw [div_le_iff₀ hs,div_le_iff₀ hp0]
  linarith

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.Panels
open Finset
noncomputable section

abbrev Threshold := Fin 1024
abbrev Block := Fin 32

abbrev Threshold.block (j : Threshold) : Block := ⟨j.val/32, by omega⟩

/-- A nonnegative cost with two contiguous ranges. -/
structure Steps where
  p : ℕ
  q : ℕ
  hp : p ≤ q
  hq : q ≤ 1024
  lo : ℝ
  hi : ℝ
  lo0 : 0 ≤ lo
  mono : lo ≤ hi

namespace Steps
variable (s : Steps)

def bill (j : Threshold) := if j.val < s.p then s.lo else if j.val < s.q then s.hi else 0

def coarse (b : Block) :=
  if 32*b.val+32 ≤ s.p then s.lo
  else if s.p ≤ 32*b.val ∧ 32*b.val+32 ≤ s.q then s.hi else 0

def fine (j : Threshold) := s.bill j - s.coarse (Threshold.block j)

theorem coarse_nonneg (b : Block) : 0 ≤ s.coarse b := by
  unfold coarse
  split_ifs <;> first | exact s.lo0 | exact s.lo0.trans s.mono | exact le_rfl

theorem coarse_le (b : Block) : s.coarse b ≤ s.hi := by
  unfold coarse
  split_ifs <;> first | exact s.mono | exact s.lo0.trans s.mono | exact le_rfl

theorem bill_le (j : Threshold) : s.bill j ≤ s.hi := by
  unfold bill
  split_ifs <;> first | exact s.mono | exact s.lo0.trans s.mono | exact le_rfl

theorem fine_nonneg (j : Threshold) : 0 ≤ s.fine j := by
  apply sub_nonneg.mpr
  unfold coarse bill
  have hh : (Threshold.block j).val = j.val/32 := rfl
  split_ifs <;> first | exact s.mono | exact s.lo0 | exact s.lo0.trans s.mono | exact le_rfl | omega

theorem fine_le (j : Threshold) : s.fine j ≤ s.hi :=
  (sub_le_self _ (s.coarse_nonneg _)).trans (s.bill_le j)

theorem total (j : Threshold) : s.coarse (Threshold.block j) + s.fine j = s.bill j := by
  unfold fine
  ring

theorem fine_zero (j : Threshold) (hp : j.val / 32 ≠ s.p / 32)
    (hq : j.val / 32 ≠ s.q / 32) : s.fine j = 0 := by
  unfold fine coarse bill
  have hh : (Threshold.block j).val = j.val/32 := rfl
  split_ifs <;> first | exact sub_self _ | omega

theorem coarse_sum : ∑ b, s.coarse b ≤ 32*s.hi := by
  refine (sum_le_sum (s:=univ) fun b _ => s.coarse_le b).trans ?_
  simp

def span (p : ℕ) := univ.filter (fun j : Threshold => j.val/32 = p/32)

theorem span_card (p : ℕ) : (span p).card ≤ 32 := by
  have h : (span p).card ≤ (Ico (32*(p/32)) (32*(p/32)+32)).card := by
    refine card_le_card_of_injOn Fin.val ?_ ?_
    · intro j hj
      have hh := (mem_filter.mp hj).2
      rw [mem_coe,mem_Ico]
      omega
    · intro i hi j hj h
      exact Fin.ext h
  rw [Nat.card_Ico] at h
  omega

theorem fine_sum : ∑ j, s.fine j ≤ 64*s.hi := by
  let v := span s.p ∪ span s.q
  have hc : v.card ≤ 64 := (card_union_le _ _).trans (Nat.add_le_add (span_card _) (span_card _))
  have he : ∑ j, s.fine j = ∑ j ∈ v, s.fine j := by
    symm
    refine sum_subset (subset_univ v) ?_
    intro j hj hj'
    apply s.fine_zero
    · exact fun hh => hj' (mem_union_left _ (mem_filter.mpr ⟨hj,hh⟩))
    · exact fun hh => hj' (mem_union_right _ (mem_filter.mpr ⟨hj,hh⟩))
  rw [he]
  refine (sum_le_sum (s:=v) fun j _ => s.fine_le j).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (s.lo0.trans s.mono)

end Steps
end
end ReciprocalStrips.Panels
end

section
namespace ReciprocalStrips.EndBound
noncomputable section

/-- Geometry available before making the eventual label assignments. -/
structure Extent where
  u : ℝ
  lo : ℝ
  hi : ℝ
  u0 : 0 ≤ u
  lo0 : 0 ≤ lo
  le : lo ≤ hi

namespace Extent

variable (d : Extent)

def small := min d.u d.hi
def large := max d.u d.hi
def pivot := if d.hi ≤ d.u then d.lo else d.u
def upper (t : ℝ) := min (t+1/1000) d.small

theorem small_nonneg : 0 ≤ d.small :=
  le_min d.u0 (d.lo0.trans d.le)

theorem small_le : d.small ≤ d.large :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem pivot_le : d.pivot ≤ d.small := by
  unfold pivot small
  split
  · rename_i h
    exact le_min (d.le.trans h) d.le
  · rename_i h
    exact le_min le_rfl (le_of_not_ge h)

def quote (t : ℝ) : ℝ :=
  if d.small < t then 0
  else if 2*d.upper t ≤ d.pivot then 9/5*d.large + d.small
  else 14/5*d.large

theorem quote_nonneg (t : ℝ) : 0 ≤ d.quote t := by
  have hs := d.small_nonneg
  have hl := d.small_le
  unfold quote
  split_ifs <;> linarith

theorem quote_bound (t : ℝ) : d.quote t ≤ 14/5*d.large := by
  have hs := d.small_nonneg
  have hl := d.small_le
  unfold quote
  split_ifs <;> linarith

theorem quote_ge {e t y : ℝ} (hy : t ≤ y) (hy' : y ≤ t+1/1000)
    (he : d.lo ≤ e) (he' : e ≤ d.hi) : cost y d.u e ≤ d.quote t := by
  have hs : min d.u e ≤ d.small := min_le_min le_rfl he'
  have hw : max d.u e ≤ d.large := max_le_max le_rfl he'
  have hl := d.small_le
  by_cases h : min d.u e < y
  · rw [cost,ite_eq_left h]
    exact d.quote_nonneg t
  have h₁ : y ≤ min d.u e := le_of_not_gt h
  have h₂ : t ≤ d.small := hy.trans (h₁.trans hs)
  have h₃ : y ≤ d.upper t := le_min hy' (h₁.trans hs)
  rw [quote,ite_eq_right (not_lt.mpr h₂)]
  unfold cost
  dsimp only
  rw [ite_eq_right h]
  by_cases ht : 2*d.upper t ≤ d.pivot
  · rw [ite_eq_left ht]
    split
    · linarith
    · rename_i hnot
      by_cases hu : d.hi ≤ d.u
      · unfold pivot at ht
        rw [ite_eq_left hu] at ht
        have h₄ : d.lo ≤ min d.u e := le_min (d.le.trans hu) he
        linarith
      · unfold pivot at ht
        rw [ite_eq_right hu] at ht
        have hu' : e < d.u := by
          by_contra he''
          rw [min_eq_left (le_of_not_gt he'')] at hnot
          linarith
        have hs' : d.small = d.u := min_eq_left (le_of_not_ge hu)
        rw [max_eq_left hu'.le]
        linarith
  · rw [ite_eq_right ht]
    split <;> linarith


theorem attained {t : ℝ} (ht : t ≤ d.small) :
    ∃ e, d.lo ≤ e ∧ e ≤ d.hi ∧ cost (d.upper t) d.u e = d.quote t := by
  have hs : d.upper t ≤ d.small := min_le_right _ _
  rw [quote,ite_eq_right (not_lt.mpr ht)]
  by_cases hu : d.hi ≤ d.u
  · have hp : d.pivot = d.lo := ite_eq_left hu
    have hhi : d.small = d.hi := min_eq_right hu
    have hlu : d.large = d.u := max_eq_left hu
    rw [hp,hhi,hlu]
    by_cases hd : 2*d.upper t ≤ d.lo
    · refine ⟨d.hi,d.le,le_rfl,?_⟩
      have h₁ : ¬ d.hi < d.upper t := not_lt.mpr (hs.trans_eq hhi)
      rw [ite_eq_left hd]
      simp only [cost,min_eq_right hu,max_eq_left hu,ite_eq_right h₁,
        ite_eq_left (hd.trans d.le)]
      ring
    · let e := max d.lo (d.upper t)
      have he := le_max_left d.lo (d.upper t)
      have hy : d.upper t ≤ e := le_max_right d.lo (d.upper t)
      have he' : e ≤ d.hi := max_le d.le (hs.trans_eq hhi)
      have he'' := he'.trans hu
      have hpos : 0 < d.upper t := by linarith [d.lo0]
      have hx : ¬ 2*d.upper t ≤ e := not_le.mpr (max_lt (lt_of_not_ge hd) (by linarith))
      refine ⟨e,he,he',?_⟩
      simp only [cost,min_eq_right he'',max_eq_left he'',ite_eq_right (not_lt.mpr hy),
        ite_eq_right hd,ite_eq_right hx]
  · have hp : d.pivot = d.u := ite_eq_right hu
    have hhi : d.small = d.u := min_eq_left (le_of_not_ge hu)
    have hlu : d.large = d.hi := max_eq_right (le_of_not_ge hu)
    refine ⟨d.hi,d.le,le_rfl,?_⟩
    simp only [cost,hp,hhi,hlu,min_eq_left (le_of_not_ge hu),max_eq_right (le_of_not_ge hu),
      ite_eq_right (not_lt.mpr (hs.trans_eq hhi))]
    split <;> ring

/-- This is a two-level step function on the active thresholds. -/
theorem quote_slices (t : ℝ) :
    d.quote t =
       (if t ≤ d.small ∧ 2*d.upper t ≤ d.pivot then 9/5*d.large+d.small else 0) +
       (if t ≤ d.small ∧ d.pivot < 2*d.upper t then 14/5*d.large else 0) := by
  by_cases h : t ≤ d.small
  · simp only [h,true_and,quote,ite_eq_right (not_lt.mpr h)]
    by_cases e : 2*d.upper t ≤ d.pivot
    · simp only [ite_eq_left e,ite_eq_right (not_lt.mpr e),add_zero]
    · simp only [ite_eq_right e,ite_eq_left (lt_of_not_ge e),zero_add]
  · simp only [h,false_and,quote,ite_eq_left (lt_of_not_ge h),ite_false,add_zero]

end Extent

def Member.extent {v u : ℝ} {m : ℕ} (h : Member m v u) (hu : 0 ≤ u) : Extent :=
  ⟨u,v-m*u,v-199/200*m*u,hu,sub_nonneg.mpr h.1,
    by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hu]⟩

theorem Member.formula {v u t : ℝ} {m : ℕ} (h : Member m v u) (hv : 0 ≤ v)
    (hu : 0 < u) : plan t v u = (h.extent hu.le).quote t := by
  let d := h.extent hu.le
  refine le_antisymm (csSup_le (costs_nonempty t hv hu) ?_) ?_
  · rintro _ ⟨y,e,j,hy,hy',he,rfl⟩
    have hh := Member_unique hu.le h he.1
    subst j
    exact d.quote_ge hy hy' he.2.1 he.2.2
  · by_cases ht : t ≤ d.small
    · obtain ⟨e,he,he',hcost⟩ := d.attained ht
      have h₁ : t ≤ d.upper t := le_min (by linarith) ht
      have h₂ : d.upper t ≤ t+1/1000 := min_le_left _ _
      change d.quote t ≤ _
      rw [← hcost]
      exact plan_ge hv hu.le h₁ h₂ (show FitsEnd v u e m from ⟨h,he,he'⟩)
    · change d.quote t ≤ _
      rw [Extent.quote,ite_eq_left (lt_of_not_ge ht)]
      exact plan_nonneg t hv hu

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.Panels
open EndBound Finset
open scoped Classical
noncomputable section

theorem cutoff (P : Threshold → Prop) (h : ∀ i j : Threshold, i ≤ j → P j → P i) :
    ∃ p : ℕ, p ≤ 1024 ∧ ∀ j : Threshold, j.val < p ↔ P j := by
  let S := univ.filter P
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm : P m := (mem_filter.mp (max'_mem _ _)).2
    refine ⟨m.val+1,m.isLt,?_⟩
    intro j
    constructor
    · intro hj
      exact h j m (show j.val ≤ m.val by omega) hm
    · intro hj
      have hle : j ≤ m := le_max' _ _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
      exact Nat.lt_succ_of_le hle
  · refine ⟨0,by decide,?_⟩
    intro j
    exact ⟨fun h => False.elim (by omega),fun hj =>
      False.elim (hS ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)⟩

theorem quote_steps (d : Extent) (f : Threshold → ℝ) (hf : Monotone f) :
    ∃ s : Steps, s.hi = 14/5*d.large ∧ ∀ j : Threshold, s.bill j = d.quote (f j) := by
  let P := fun i => f i ≤ d.small ∧ 2*d.upper (f i) ≤ d.pivot
  let T := fun i => f i ≤ d.small
  have hp (i j : Threshold) (h : i ≤ j) (hj : P j) : P i := by
    have hu : d.upper (f i) ≤ d.upper (f j) :=
      min_le_min (add_le_add_left (hf h) _) le_rfl
    exact ⟨(hf h).trans hj.1, by linarith [hj.2]⟩
  obtain ⟨p,p0,pp⟩ := cutoff P hp
  obtain ⟨q,q0,qq⟩ := cutoff T (fun _ _ h hj => (hf h).trans hj)
  have hpq : p ≤ q := by
    by_contra hpq
    let i : Threshold := ⟨q,by omega⟩
    have hi := (qq i).mpr ((pp i).mp (show q < p by omega)).1
    exact Nat.lt_irrefl q hi
  have hl := d.small_le
  have hs := d.small_nonneg
  refine ⟨⟨p,q,hpq,q0,9/5*d.large+d.small,14/5*d.large,by linarith,by linarith⟩,rfl,?_⟩
  intro j
  dsimp only [Steps.bill]
  rw [if_congr (pp j) rfl rfl,if_congr (qq j) rfl rfl]
  unfold P T Extent.quote
  by_cases h : f j ≤ d.small
  · simp only [h,true_and,ite_eq_right (not_lt.mpr h),ite_true]
  · simp only [h,false_and,ite_eq_left (lt_of_not_ge h),ite_false]

def Steps.scale (s : Steps) (α : ℝ) (h : 0 ≤ α) : Steps :=
  ⟨s.p,s.q,s.hp,s.hq,α*s.lo,α*s.hi,mul_nonneg h s.lo0,mul_le_mul_of_nonneg_left s.mono h⟩

theorem Steps.scale_bill (s : Steps) (α : ℝ) (h : 0 ≤ α) (j : Threshold) :
    (s.scale α h).bill j = α*s.bill j := by
  simp only [Steps.bill,Steps.scale,mul_ite,mul_zero]
  rfl

theorem extent_steps {u v α : ℝ} {m : ℕ} (hm : Member m v u) (hu : 0 < u)
    (hu' : u ≤ 9/10) (hv : 1 ≤ v) (hv' : v ≤ 10)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (f : Threshold → ℝ) (hf : Monotone f) :
    ∃ s : Steps, s.hi ≤ 133/50 ∧ ∀ j : Threshold, s.bill j = α*plan (f j) v u := by
  let d := hm.extent hu.le
  obtain ⟨s,he,hw⟩ := quote_steps d f hf
  have hd : d.large ≤ 19/20 := by
    apply max_le
    · change u ≤ _
      linarith
    · change v - 199/200*m*u ≤ _
      linarith [hm.1,hm.2]
  refine ⟨s.scale α hα,?_,?_⟩
  · change α*s.hi ≤ _
    exact (mul_le_of_le_one_left (s.lo0.trans s.mono) hα').trans (by linarith)
  · intro j
    rw [Steps.scale_bill,hw,hm.formula (zero_le_one.trans hv) hu]
end
end ReciprocalStrips.Panels
end

section
namespace ReciprocalStrips.Panels
open Allocation Finset
open scoped Classical
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

/-- Combining the assigned costs of the first and second row. -/
structure Pair where
  fst : Steps
  snd : Steps
  h₁ : fst.hi ≤ 133/50
  h₂ : snd.hi ≤ 133/50

namespace Pair
variable (a : Pair)
def bill (j : Threshold) := a.fst.bill j + a.snd.bill j

def charge : Block ⊕ Threshold → ℝ := Sum.elim
  (fun b => (a.fst.coarse b + a.snd.coarse b)/200)
  (fun j => (a.fst.fine j + a.snd.fine j)/200)

theorem charge_nonneg (k : Block ⊕ Threshold) : 0 ≤ a.charge k := by
  cases k with
  | inl b => exact div_nonneg (add_nonneg (a.fst.coarse_nonneg b) (a.snd.coarse_nonneg b)) (by norm_num)
  | inr b => exact div_nonneg (add_nonneg (a.fst.fine_nonneg b) (a.snd.fine_nonneg b)) (by norm_num)

theorem charge_total : ∑ k, a.charge k ≤ 64/25 := by
  rw [Fintype.sum_sum_type]
  simp only [charge,Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv,← sum_mul,sum_add_distrib]
  linarith [a.fst.coarse_sum,a.fst.fine_sum,a.snd.coarse_sum,a.snd.fine_sum,a.h₁,a.h₂]

theorem decode (j : Threshold) :
    a.bill j = 200*(a.charge (.inl (Threshold.block j)) + a.charge (.inr j)) := by
  simp only [bill,charge,Sum.elim_inl,Sum.elim_inr]
  linarith [a.fst.total j,a.snd.total j]

end Pair

omit [Fintype A] [Fintype B] in
theorem bill_eval (a : I → Pair) (j : Threshold) (x : I → ℝ) :
    eval (fun i => (a i).bill j) x =
      200*(eval (fun i => (a i).charge (.inl (Threshold.block j))) x +
           eval (fun i => (a i).charge (.inr j)) x) := by
  unfold eval
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Pair.decode, mul_assoc, add_mul]

/-- The direct loads are normalized by the stage height. Each candidate
has at most two rows of width at most 6.5 in those units. The continuation
costs use a coarse block and one residual coordinate at each threshold. -/
theorem realize (o : I → A) (w : B → I → ℝ) (a : I → Pair)
    (hw : ∀ b i, 0 ≤ w b i) (hW : ∀ i, ∑ b, w b i ≤ 13)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (ho : ∀ b, eval (ind o b) x = 1) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ b, eval (ind o b) y = 1) ∧
      (∀ b, eval (w b) y ≤ eval (w b) x + 389/25) ∧
      (∀ j, eval (fun i => (a i).bill j) y ≤ eval (fun i => (a i).bill j) x + 6224) ∧
      ∀ i, x i = 0 → y i = 0 := by
  let c : B ⊕ (Block ⊕ Threshold) → I → ℝ := Sum.elim w (fun b i => (a i).charge b)
  have hc (b : B ⊕ (Block ⊕ Threshold)) (i : I) : 0 ≤ c b i := by
    cases b with
    | inl b => exact hw b i
    | inr b => exact (a i).charge_nonneg b
  have hC (i : I) : ∑ b, c b i ≤ 389/25 := by
    rw [Fintype.sum_sum_type]
    change (∑ b, w b i) + ∑ k, (a i).charge k ≤ _
    linarith [hW i,(a i).charge_total]
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ := Allocation.round o c (389/25) (by norm_num) hc hC x hx ho
  refine ⟨y,h₁,h₂,fun b => h₃ (.inl b),?_,h₄⟩
  intro j
  rw [bill_eval,bill_eval]
  have h (b : Block ⊕ Threshold) :
      eval (fun i => (a i).charge b) y ≤ eval (fun i => (a i).charge b) x + 389/25 :=
    h₃ (.inr b)
  linarith [h (.inl (Threshold.block j)),h (.inr j)]
end
end ReciprocalStrips.Panels
end

section
namespace ReciprocalStrips.Tail
noncomputable section

/-- Stages have an independent planning and placement boundary. -/
def q : ℕ → ℕ
  | 0 => first
  | i+1 => 33*q i/32

def atPlace (i : ℕ) := q i - 19
def ceiling (i : ℕ) := level (atPlace i)

theorem q_bounds (i : ℕ) : 32*q (i+1) ≤ 33*q i ∧ 33*q i < 32*q (i+1)+32 := by
  rw [q]
  omega

theorem q_ge (i : ℕ) : first + 576*i ≤ q i := by
  induction i with
  | zero => simp [q]
  | succ n ih =>
    have := q_bounds n
    unfold first at *
    omega

theorem first_le_q (i : ℕ) : first ≤ q i := (Nat.le_add_right _ _).trans (q_ge i)
theorem q_step (i : ℕ) : q i+576 ≤ q (i+1) := by
  have := q_bounds i
  have h := first_le_q i
  unfold first at h
  omega

theorem q_strict : StrictMono q := strictMono_nat_of_lt_succ fun i => by
  have := q_step i
  omega

theorem atPlace_pos (i : ℕ) : 0 < atPlace i := by
  have h := first_le_q i
  unfold first at h
  unfold atPlace
  omega

theorem ceiling_pos (i : ℕ) : 0 < ceiling i := level_pos (atPlace_pos i)
theorem q_pos (i : ℕ) : 0 < q i := by
  have h := first_le_q i
  unfold first at h
  omega

theorem q_growth (i : ℕ) :
    103119/100000 * (q i:ℝ) ≤ q (i+1) ∧ (q (i+1):ℝ) ≤ 33/32 * q i := by
  have h₁ : (32:ℝ)*q (i+1) ≤ 33*q i := by exact_mod_cast (q_bounds i).1
  have h₂ : (33:ℝ)*q i < 32*q (i+1)+32 := by exact_mod_cast (q_bounds i).2
  have h₃ : (18471:ℝ) ≤ q i := by exact_mod_cast first_le_q i
  constructor <;> linarith

theorem atPlace_sub (i : ℕ) : (atPlace i:ℝ) = q i - (19:ℝ) := by
  have h := first_le_q i
  unfold first at h
  unfold atPlace
  rw [Nat.cast_sub (by omega)]
  norm_num

theorem step_near (i : ℕ) :
    (q (i+1):ℝ) ≤ 1033/1000 * atPlace i := by
  have h : (18471:ℝ) ≤ q i := by exact_mod_cast first_le_q i
  rw [atPlace_sub]
  linarith [(q_growth i).2]

theorem ceiling_slow (i : ℕ) :
    9/10*ceiling i < level (q (i+1)) := by
  have h₁ : 0 < (atPlace i:ℝ) := by exact_mod_cast atPlace_pos i
  have h₂ : 0 < (q (i+1):ℝ) := by exact_mod_cast q_pos (i+1)
  have h₃ := pow_le_pow_left₀ h₂.le (step_near i) 3
  unfold ceiling level B
  field_simp
  linarith [pow_pos h₁ 3]

theorem ceiling_start (i : ℕ) : 9/10*ceiling i < ceiling (i+1) :=
  (ceiling_slow i).trans_le (level_down (atPlace_pos _) (Nat.sub_le _ _))

theorem ceiling_down (i : ℕ) : ceiling (i+1) ≤ 913/1000*ceiling i := by
  have h₁ : 0 < (atPlace i:ℝ) := by exact_mod_cast atPlace_pos i
  have h₂ : 0 < (atPlace (i+1):ℝ) := by exact_mod_cast atPlace_pos (i+1)
  have h₃ : 103119/100000 * (atPlace i:ℝ) ≤ atPlace (i+1) := by
    rw [atPlace_sub,atPlace_sub]
    linarith [(q_growth i).1]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 3
  unfold ceiling level B
  field_simp
  linarith [pow_pos h₁ 3]

theorem ceiling_at_zero : ceiling 0 ≤ 126/125/scale := by
  norm_num [ceiling,atPlace,q,first,level,B,scale]

theorem ceiling_bound {u i : ℕ} (hu : base ≤ u) (hu' : u ≤ q (i+1)) :
    ceiling i ≤ 111/100*level u := by
  have h₁ : 0 < (atPlace i:ℝ) := by exact_mod_cast atPlace_pos i
  have h₂ : 0 < (q (i+1):ℝ) := by exact_mod_cast q_pos (i+1)
  have h₃ := pow_le_pow_left₀ h₂.le (step_near i) 3
  apply le_trans _ (mul_le_mul_of_nonneg_left (level_down (base_pos hu) hu')
    (show (0:ℝ) ≤ 111/100 by norm_num))
  unfold ceiling level B
  field_simp
  linarith [pow_pos h₁ 3]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
noncomputable section

theorem B_pos : 0 < B := by norm_num [B]

theorem cubic_slope {i j : ℝ} (hi : 0 < i) (hij : i ≤ j) :
    3*i^2*(j-i) ≤ j^3-i^3 ∧ j^3-i^3 ≤ 3*j^2*(j-i) := by
  have hp := mul_nonneg (sq_nonneg (j-i)) (show 0 ≤ j+2*i by linarith)
  have hq := mul_nonneg (sq_nonneg (j-i)) (show 0 ≤ i+2*j by linarith)
  constructor <;> linarith

theorem slope {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    3*B*((j:ℝ)-i)/(j:ℝ)^4 ≤ level i-level j ∧
    level i-level j ≤ 3*B*((j:ℝ)-i)/(i:ℝ)^4 := by
  have h : (0:ℝ) < i := by exact_mod_cast hi
  have hs : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h' := h.trans_le hs
  obtain ⟨hl,hu⟩ := cubic_slope h hs
  have h₁ := mul_le_mul_of_nonneg_left hl h'.le
  have h₂ := mul_le_mul_of_nonneg_left hu h.le
  have h₃ := mul_nonneg (sq_nonneg ((j:ℝ)-i)) (sq_nonneg (i:ℝ))
  have h₄ := mul_nonneg (sq_nonneg ((j:ℝ)-i)) (sq_nonneg (j:ℝ))
  unfold level B
  constructor <;> field_simp <;> linarith

theorem shrink {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    (1-3*((j:ℝ)-i)/i)*level i ≤ level j := by
  have h : (0:ℝ) < i := by exact_mod_cast hi
  have he : 3*((j:ℝ)-i)/i*level i = 3*B*((j:ℝ)-i)/(i:ℝ)^4 := by
    unfold level
    field_simp
  linarith [(slope hi hij).2]

theorem increment {i j : ℕ} {D : ℝ} (hi : 0 < i) (hij : i ≤ j)
    (h : (j:ℝ) ≤ D*i) :
    level i ≤ D^3*level j := by
  have h₁ : (0:ℝ) < i := by exact_mod_cast hi
  have h₂ : (0:ℝ) < j := by exact_mod_cast hi.trans_le hij
  have hs := pow_le_pow_left₀ h₂.le h 3
  unfold level B
  field_simp
  linarith

theorem step_low {i j : ℕ} {d : ℝ}
    (hi : 0 < i) (hij : i ≤ j) (hd : d ≤ (j:ℝ)-i) :
    d*3*B/(j:ℝ)^4 ≤ level i-level j := by
  apply le_trans _ (slope hi hij).1
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold B
  linarith

theorem step_high {i j : ℕ} {d : ℝ}
    (hi : 0 < i) (hij : i ≤ j) (hd : (j:ℝ)-i ≤ d) :
    level i-level j ≤ d*3*B/(i:ℝ)^4 := by
  apply le_trans (slope hi hij).2
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold B
  linarith

theorem regular_band {i j : ℕ} (hi : first ≤ i) (hij : i ≤ j) (hj : j ≤ i+30) :
    199/200*level i ≤ (1-90/(i:ℝ))*level i ∧ (1-90/(i:ℝ))*level i ≤ level j := by
  have h : (18471:ℝ) ≤ i := by exact_mod_cast hi
  have h₁ : 0 < (i:ℝ) := by linarith
  have h₂ : (j:ℝ) ≤ (i:ℝ)+30 := by exact_mod_cast hj
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (level_nonneg i)
    have hb : 90/(i:ℝ) ≤ 1/200 := by rw [div_le_iff₀ h₁]; linarith
    linarith
  · have hi' : 0 < i := by unfold first at hi; omega
    refine le_trans ?_ (shrink hi' hij)
    refine mul_le_mul_of_nonneg_right ?_ (level_nonneg i)
    have hb := div_le_div_of_nonneg_right (show 3*((j:ℝ)-i) ≤ 90 by linarith) h₁.le
    linarith

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

abbrev high (n : ℕ) : ℝ := (Shape.tile n).h
abbrev wide (n : ℕ) : ℝ := (Shape.tile n).w

def column (n : ℕ) := index (high n)
def Takes (j n : ℕ) := start ≤ n ∧ j+10 ≤ column n ∧ column n < j+30

theorem high_pos (n : ℕ) : 0 < high n := by
  simp only [high,Shape.tile]
  positivity
theorem label_pos {n : ℕ} (hn : start ≤ n) : 0 < n := by unfold start at hn; omega
theorem wide_pos {n : ℕ} (hn : start ≤ n) : 0 < wide n := by
  have := label_pos hn
  simp only [wide,Shape.tile]
  positivity

theorem high_le {n : ℕ} (hn : start ≤ n) : high n ≤ level base := by
  have h : (125000006:ℝ) ≤ n := by exact_mod_cast hn
  change 1/((n:ℝ)+1) ≤ _
  norm_num [level,B,base]
  field_simp
  linarith

theorem wide_high {n : ℕ} (hn : start ≤ n) : high n < wide n := by
  have h : (0:ℝ) < n := by exact_mod_cast label_pos hn
  exact one_div_lt_one_div_of_lt h (lt_add_one _)

theorem wide_close {n : ℕ} (hn : start ≤ n) :
    wide n ≤ 100000001/100000000*high n := by
  have h : (125000006:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0:ℝ) < n := by linarith
  simp only [wide,high,Shape.tile]
  field_simp
  linarith

theorem column_ge {n : ℕ} (hn : start ≤ n) : base ≤ column n :=
  index_ge (high_pos _) (high_le hn)

theorem column_bin {n : ℕ} (hn : start ≤ n) : Bin (column n) (high n) :=
  index_bin (high_pos _) (high_le hn)

theorem threshold_iff {i n : ℕ} (hi : 0 < i) :
    high n ≤ level i ↔ (i:ℝ)^3 ≤ B*((n:ℝ)+1) := by
  have h : (0:ℝ) < i := by exact_mod_cast hi
  change 1/((n:ℝ)+1) ≤ B/(i:ℝ)^3 ↔ _
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]

theorem column_iff {i n : ℕ} (hn : start ≤ n) (hi : 0 < i) :
    i ≤ column n ↔ (i:ℝ)^3 ≤ B*((n:ℝ)+1) := by
  rw [← threshold_iff hi]
  exact ⟨fun h => (column_bin hn).2.trans (level_down hi h),bin_ge (column_bin hn)⟩

theorem wide_below {i n : ℕ} (hn : start ≤ n) (hi : first ≤ i) (hk : i < column n) :
    wide n < level i := by
  have h₁ : (18471:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (0:ℝ) < i := by linarith
  have h₃ : (0:ℝ) < n := by exact_mod_cast label_pos hn
  have hh := (column_iff hn (Nat.succ_pos i)).mp hk
  rw [Nat.cast_succ] at hh
  unfold B at hh
  change 1/(n:ℝ) < B/(i:ℝ)^3
  rw [div_lt_div_iff₀ h₃ (by positivity)]
  unfold B
  nlinarith [sq_nonneg (i:ℝ)]

theorem stripe_bounds {j n : ℕ} (hj : first ≤ j) (hn : Takes j n)
    {h : ℝ} (hh : Bin j h) :
    199/200*h ≤ wide n ∧ (1-90/(j:ℝ))*h ≤ wide n ∧ wide n < h := by
  obtain ⟨hp,hl,hu⟩ := hn
  have hw := (wide_below hp (show first ≤ j+1 by omega)
    (show j+1 < column n by omega)).trans hh.1
  obtain ⟨h₁,h₂⟩ := regular_band hj (show j ≤ column n+1 by omega) (by omega)
  have hf := h₂.trans ((column_bin hp).1.trans (wide_high hp)).le
  have hs : (18471:ℝ) ≤ j := by exact_mod_cast hj
  have hk : 0 ≤ 1-90/(j:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < j)]
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left hh.2 (by norm_num)).trans (h₁.trans hf),
    (mul_le_mul_of_nonneg_left hh.2 hk).trans hf,hw⟩

theorem request_gap {j n : ℕ} (hj : first ≤ j) (hn : Takes j n)
    {h : ℝ} (hh : Bin j h) :
    27*B/(column n:ℝ)^4 ≤ h-high n ∧ h-high n ≤ 9057/100*B/(column n:ℝ)^4 := by
  obtain ⟨hp,hl,hu⟩ := hn
  have hi : 0 < j := bin_pos hh
  have h₁ : (18471:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (0:ℝ) < j := by linarith
  have h₃ : (j:ℝ)+10 ≤ column n := by exact_mod_cast hl
  have h₄ : (column n:ℝ) ≤ (j:ℝ)+29 := by exact_mod_cast (show column n ≤ j+29 by omega)
  have hk : 0 < (column n:ℝ) := by linarith
  constructor
  · have hlow := step_low (Nat.succ_pos j) (show j+1 ≤ column n by omega)
      (show (9:ℝ) ≤ column n-((j+1:ℕ):ℝ) by push_cast;linarith)
    linarith [hh.1,(column_bin hp).2]
  · have hhi := step_high hi (show j ≤ column n+1 by omega)
      (show ((column n+1:ℕ):ℝ)-j ≤ (30:ℝ) by push_cast;linarith)
    have hb : (30:ℝ)*3*B/(j:ℝ)^4 ≤ 9057/100*B/(column n:ℝ)^4 := by
      have hq : (column n:ℝ) ≤ 18500/18471*(j:ℝ) := by linarith
      have hm := pow_le_pow_left₀ hk.le hq 4
      unfold B
      field_simp
      linarith [pow_pos h₂ 4]
    linarith [hh.2,(column_bin hp).1]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section

def minLabel (q : ℕ) : ℝ := (q:ℝ)^3/B - 1
def jump (q l : ℕ) := 3*B*(minLabel q)^2 / ((l:ℝ)+40)^4
def changeWeight (q D l : ℕ) := min (20:ℝ) (1001/1000 + (D:ℝ)/jump q l)
def changePrice (q D l : ℕ) := level q * changeWeight q D l

theorem first_pos {q : ℕ} (hq : first ≤ q) : 0 < q := by unfold first at hq; omega
theorem minLabel_pos {q : ℕ} (hq : first ≤ q) : 0 < minLabel q := by
  have h : (18471:ℝ) ≤ q := by exact_mod_cast hq
  have h₁ := pow_le_pow_left₀ (by norm_num) h 3
  unfold minLabel B
  linarith
theorem jump_pos {q : ℕ} (hq : first ≤ q) (l : ℕ) : 0 < jump q l := by
  have := minLabel_pos hq
  have := B_pos
  unfold jump
  positivity
theorem weight_ge {q : ℕ} (hq : first ≤ q) (D l : ℕ) : 1 ≤ changeWeight q D l := by
  exact le_min (by norm_num) (by linarith [div_nonneg (Nat.cast_nonneg D) (jump_pos hq l).le])
theorem price_ge {q : ℕ} (hq : first ≤ q) (D l : ℕ) : level q ≤ changePrice q D l :=
  le_mul_of_one_le_right (level_nonneg q) (weight_ge hq D l)
theorem price_pos {q : ℕ} (hq : first ≤ q) (D l : ℕ) : 0 < changePrice q D l :=
  (level_pos (first_pos hq)).trans_le (price_ge hq D l)

theorem hit_pos {l : ℕ} {x : ℝ} (h : Hit l x) : 0 < l := by
  have hp := (lower_pos l).trans (h.1.trans_le h.2)
  by_contra! ht
  rw [show l = 0 by omega] at hp
  norm_num [level,B] at hp

theorem hit_close {l k : ℕ} {x : ℝ} (hl : Hit l x) (hk : Hit k x) : k < l+20 := by
  by_contra! h
  exact (not_le.mpr hl.1) (hk.2.trans (level_down (by omega) h))

theorem hit_span {s : Finset ℕ} {x : ℝ} (h : ∀ k ∈ s, Hit k x) (hs : s.Nonempty) :
    s.card ≤ s.max' hs - s.min' hs + 1 ∧ s.max' hs < s.min' hs + 20 := by
  have h₁ := h _ (s.min'_mem hs)
  have h₂ := h _ (s.max'_mem hs)
  have h₃ := s.min'_le _ (s.max'_mem hs)
  have hs' : s ⊆ Ico (s.min' hs) (s.max' hs+1) :=
    fun k hk => mem_Ico.mpr ⟨s.min'_le k hk,Nat.lt_succ_of_le (s.le_max' k hk)⟩
  have h₄ := card_le_card hs'
  rw [Nat.card_Ico] at h₄
  exact ⟨by omega,hit_close h₁ h₂⟩

theorem hit_card {s : Finset ℕ} {x : ℝ} (h : ∀ k ∈ s, Hit k x) : s.card ≤ 20 := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he]
  · obtain ⟨hl,hu⟩ := hit_span h hs
    omega

theorem change_span {s : Finset ℕ} {x : ℝ} {q D h l : ℕ}
    (hq : first ≤ q) (hx : ∀ k ∈ s, Hit k x) (hh : h ≤ 20)
    (hd : ∀ a ∈ s, ∀ b ∈ s, level (a+h)-level (b+h) ≤ (D:ℝ)/(minLabel q)^2)
    (hl : l ∈ s) :
    min 20 ((s.card:ℝ)+1/1000) ≤ changeWeight q D l := by
  let hs : s.Nonempty := ⟨l,hl⟩
  let a := s.min' hs
  let b := s.max' hs
  have ha : a ∈ s := s.min'_mem hs
  have hb : b ∈ s := s.max'_mem hs
  have h₁ : a ≤ l := s.min'_le _ hl
  have h₂ : a ≤ b := s.min'_le _ hb
  have h₃ : 0 < a := hit_pos (hx a ha)
  obtain ⟨h₄,h₅⟩ : s.card ≤ b-a+1 ∧ b < a+20 := hit_span hx hs
  have h₆ : (s.card:ℝ)+(a:ℝ) ≤ (b:ℝ)+1 :=
    by exact_mod_cast (show s.card + a ≤ b+1 by omega)
  have h₇ : (0:ℝ) ≤ s.card-1 := by
    have hx' : (1:ℝ) ≤ s.card := by exact_mod_cast (card_pos.mpr hs)
    linarith
  have h₈ := step_low (show 0 < a+h by omega) (show a+h ≤ b+h by omega)
    (show (s.card:ℝ)-1 ≤ ((b+h:ℕ):ℝ)-((a+h:ℕ):ℝ) by push_cast;linarith)
  have hd' : ((s.card:ℝ)-1)*3*B / ((l:ℝ)+40)^4 ≤ (D:ℝ)/(minLabel q)^2 := by
    apply le_trans _ (h₈.trans (hd a ha b hb))
    have ht : ((b+h:ℕ):ℝ) ≤ (l:ℝ)+40 := by exact_mod_cast (show b+h ≤ l+40 by omega)
    have hp : 0 < b+h := by omega
    have := B_pos
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) ht _)
  have he : (s.card:ℝ)-1 ≤ (D:ℝ)/jump q l := by
    rw [le_div_iff₀ (jump_pos hq l),jump]
    have hm := minLabel_pos hq
    field_simp at hd' ⊢
    linarith
  exact min_le_min le_rfl (by linarith)

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section

/-- First admissible label at or to the right of input column k. -/
def cut (k : ℕ) := (k^3-1)/50653
def beginAt (k : ℕ) := max start (cut k)
def labels (k : ℕ) := Ico (beginAt k) (beginAt (k+1))
def band (j : ℕ) := Ico (beginAt (j+10)) (beginAt (j+30))

theorem cut_iff {n k : ℕ} : cut k ≤ n ↔ (k:ℝ)^3 ≤ B*((n:ℝ)+1) := by
  unfold B
  have he : (k:ℝ)^3 ≤ 50653*((n:ℝ)+1) ↔ k^3 ≤ 50653*(n+1) := by norm_cast
  rw [he,cut]
  omega

theorem cut_bounds (k : ℕ) :
    (cut k:ℝ)*B ≤ (k:ℝ)^3 ∧ (k:ℝ)^3 ≤ ((cut k:ℝ)+1)*B := by
  unfold B
  have h₁ : cut k*50653 ≤ k^3 := by unfold cut; omega
  have h₂ : k^3 ≤ (cut k+1)*50653 := by unfold cut; omega
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem cut_mono : Monotone cut := by
  intro i j hij
  have h : i^3 ≤ j^3 := by gcongr
  unfold cut
  omega

theorem begin_mono : Monotone beginAt := fun _ _ h => max_le_max le_rfl (cut_mono h)

theorem beginAt_eq {k : ℕ} (h : base < k) : beginAt k = cut k := by
  have hs : start ≤ cut (base+1) := by decide
  exact max_eq_right (hs.trans (cut_mono h))

theorem begin_iff {n k : ℕ} (hk : 0 < k) :
    beginAt k ≤ n ↔ start ≤ n ∧ k ≤ column n := by
  rw [beginAt,max_le_iff,cut_iff]
  exact and_congr_right fun hn => (column_iff hn hk).symm

theorem mem_interval {n i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    n ∈ Ico (beginAt i) (beginAt j) ↔ start ≤ n ∧ i ≤ column n ∧ column n < j := by
  rw [mem_Ico,begin_iff hi,← not_le,begin_iff hj]
  omega

theorem mem_labels {k n : ℕ} (hk : 0 < k) :
    n ∈ labels k ↔ start ≤ n ∧ column n = k := by
  rw [labels,mem_interval hk (by omega)]
  omega

theorem mem_band {j n : ℕ} : n ∈ band j ↔ Takes j n :=
  mem_interval (by omega) (by omega)

theorem label_count (k : ℕ) :
    ((labels k).card:ℝ) = (beginAt (k+1):ℝ)-beginAt k := by
  rw [labels,Nat.card_Ico,Nat.cast_sub (begin_mono (by omega))]

theorem band_count {j : ℕ} (hj : base ≤ j) :
    ((band j).card:ℝ) = (cut (j+30):ℝ)-cut (j+10) := by
  rw [band,Nat.card_Ico,Nat.cast_sub (begin_mono (by omega)),beginAt_eq (by omega),
    beginAt_eq (by omega)]

theorem count_bounds {k : ℕ} (hk : base ≤ k) :
    20000 ≤ (labels k).card ∧ ((labels k).card:ℝ) ≤ 3001/1000*(k:ℝ)^2/B := by
  have h : (18500:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := cut_bounds k
  have h₂ := cut_bounds (k+1)
  have hb : (beginAt k:ℝ) ≤ (cut k:ℝ)+7 := by
    rcases hk.eq_or_lt with rfl|h
    · norm_num [beginAt,cut,base,start]
    · rw [beginAt_eq h];linarith
  have hl : (cut k:ℝ) ≤ beginAt k := by exact_mod_cast (le_max_right start (cut k))
  have hc := label_count k
  rw [beginAt_eq (show base < k+1 by omega)] at hc
  push_cast at h₂
  unfold B at *
  constructor
  · suffices (20000:ℝ) ≤ (labels k).card by exact_mod_cast this
    linarith [sq_nonneg ((k:ℝ)-18500)]
  · linarith [sq_nonneg ((k:ℝ)-18500)]

theorem band_size {j : ℕ} (hj : base ≤ j) :
    60*((j:ℝ)+1)^3 ≤ ((band j).card:ℝ)*B*j := by
  have h : (18500:ℝ) ≤ j := by exact_mod_cast hj
  have h₁ := (cut_bounds (j+10)).1
  have h₂ := (cut_bounds (j+30)).2
  push_cast at h₁ h₂
  have hs := band_count hj
  unfold B at *
  have hh : ((band j).card:ℝ)*50653 ≥ ((j:ℝ)+30)^3-((j:ℝ)+10)^3-50653 := by
    linarith
  have ht := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg j)
  linarith [sq_nonneg ((j:ℝ)-18500)]

theorem band_pos {j : ℕ} (hj : base ≤ j) : 0 < (band j).card := by
  by_contra! hc
  have h := band_size hj
  rw [Nat.eq_zero_of_le_zero hc,Nat.cast_zero,zero_mul,zero_mul] at h
  exact (not_lt.mpr h) (by positivity)

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

theorem extend_perm {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : xs ⊆ ys) :
    ∃ zs, ys.Perm (xs ++ zs) := by
  obtain ⟨l,hp,hl⟩ := hx.subperm hy
  obtain ⟨z,hz⟩ := hl.exists_perm_append
  exact ⟨z,hz.trans (hp.append_right _)⟩

theorem pack_drop {A B : List Shape} (h : Pack unitBoard (A ++ B)) :
    Pack unitBoard A := by
  obtain ⟨cells,h₁,h₂⟩ := h
  refine ⟨cells.take A.length,?_,h₂.sublist (List.take_sublist _ _)⟩
  simpa only [List.take_left] using List.forall₂_take A.length h₁

theorem prefixes (n : ℕ) {ns : List ℕ} {s : List Shape}
    (hp : Pack unitBoard (ns.map Shape.tile ++ s))
    (hall : ∀ a, 0 < a → a ≤ n → a ∈ ns) :
    Pack unitBoard ((List.range' 1 n).map Shape.tile) := by
  have h : List.range' 1 n ⊆ ns := by
    intro a ha
    obtain ⟨hl,hh⟩ := List.mem_range'_1.mp ha
    exact hall a hl (by omega)
  obtain ⟨z,hz⟩ := extend_perm (List.nodup_range' _) h
  apply pack_drop (B:=z.map Shape.tile)
  rw [← List.map_append]
  exact (pack_drop hp).perm (hz.map Shape.tile)

theorem cover_labels {x : ℝ} {ns : List ℕ} (hx : x ≤ 1)
    (hn : ∀ n ∈ ns, 0 < n ∧ x ≤ (Shape.tile n).h) :
    ∃ m : ℕ, ns ⊆ List.range' 1 m ∧ x ≤ 1/(1+(m:ℝ)) := by
  induction ns with
  | nil => exact ⟨0, List.nil_subset _, by simpa using hx⟩
  | cons a ns ih =>
    simp only [List.forall_mem_cons] at hn
    obtain ⟨m,hm,hh⟩ := ih hn.2
    have hx' : x ≤ 1/(1+(a:ℝ)) := by rw [add_comm]; exact hn.1.2
    have hc : x ≤ 1/(1+((max a m : ℕ):ℝ)) := by
      rcases le_total a m with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    refine ⟨max a m,?_,hc⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact List.mem_range'_1.mpr ⟨hn.1.1,by omega⟩
    · obtain ⟨h₁,h₂⟩ := List.mem_range'_1.mp (hm h)
      exact List.mem_range'_1.mpr ⟨h₁,by omega⟩

theorem label_area {x : ℝ} {ns : List ℕ} (hx : x ≤ 1) (hd : ns.Nodup)
    (hn : ∀ n ∈ ns, 0 < n ∧ x ≤ (Shape.tile n).h) :
    mass (ns.map Shape.tile) + x ≤ 1 := by
  obtain ⟨m,hm,hh⟩ := cover_labels hx hn
  obtain ⟨z,hz⟩ := extend_perm hd hm
  have h := mass_perm (hz.map Shape.tile)
  rw [mass_span (by decide),List.map_append,mass_append] at h
  simp only [Nat.cast_one,div_one] at h
  have hz' : 0 ≤ mass (z.map Shape.tile) := by
    unfold mass
    rw [List.map_map]
    apply List.sum_nonneg
    intro t ht
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ht
    simp only [Function.comp_apply,Shape.area,Shape.tile]
    positivity
  linarith

theorem survives {ns : List ℕ} {rs es cols : List Shape} {j u : ℕ} (hj : first ≤ j)
    (hu : base ≤ u) (hju : j ≤ u)
    (hr : ∀ r ∈ rs, regular r ∧ r.h ≤ level u)
    (he : ∀ r ∈ es, usable r ∧ small r ≤ 111/100*level u)
    (hl : ∀ k, u ≤ k → load k rs es ≤ 124/125)
    (hd : ns.Nodup)
    (hn : ∀ n ∈ ns, 0 < n ∧ level (j+30) ≤ (Shape.tile n).h)
    (hm : mass (ns.map Shape.tile) + mass rs + mass es + mass cols = 1) :
    0 < mass cols := by
  have hb : base ≤ j+30 := by unfold base first at *; omega
  have hx : level (j+30) ≤ 1 := (level_down (base_pos le_rfl) hb).trans
    (by norm_num [level,B,base])
  linarith [label_area hx hd hn,columns_remain hj hu hju hr he hl]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section

def active (i j : ℕ) : ℝ :=
  if 9/100*ceiling i ≤ level j then ceiling i else 0

def endError (i j : ℕ) : ℝ := 20*(389/25)*active i j/width j + 6224*ceiling i

def cap (i j : ℕ) := min (ceiling i) (100/9*level j)
def reserve (i j : ℕ) :=
  20*(389/25)*(1000/87*cap i j)/width j + 6224*(1000/87*ceiling i)

theorem reserve_nonnegative (i j : ℕ) : 0 ≤ reserve i j := by
  have h := width_pos j
  have h₁ := level_nonneg j
  have h₂ := ceiling_pos i
  unfold reserve cap
  positivity

theorem charge_step (i j : ℕ) :
    active i j ≤ 1000/87*cap i j - 1000/87*cap (i+1) j := by
  have h := ceiling_down i
  have h₁ := min_le_left (ceiling (i+1)) (100/9*level j)
  have h₂ := min_le_right (ceiling (i+1)) (100/9*level j)
  unfold active cap
  split
  · rename_i h₃
    rw [min_eq_left (show ceiling i ≤ 100/9*level j by linarith)]
    linarith
  · rename_i h₃
    rw [min_eq_right (show 100/9*level j ≤ ceiling i by linarith)]
    linarith

theorem endError_step (i j : ℕ) : endError i j ≤ reserve i j - reserve (i+1) j := by
  have h₁ : active i j/width j ≤
      (1000/87*cap i j)/width j - (1000/87*cap (i+1) j)/width j := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (charge_step i j) (width_pos j).le
  unfold endError reserve
  simp only [mul_div_assoc] at h₁ ⊢
  linarith [ceiling_down i]

theorem reserve_start (j : ℕ) : reserve 0 j ≤ direct j + 65/100000 := by
  have hc : 1000/87*cap 0 j ≤ activeScale j := by
    unfold activeScale cap
    apply le_min
    · have h := min_le_left (ceiling 0) (100/9*level j)
      have hs := ceiling_at_zero
      norm_num [scale] at hs ⊢
      linarith
    · linarith [min_le_right (ceiling 0) (100/9*level j),level_nonneg j]
  have h' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 20*(389/25) by norm_num)) (width_pos j).le
  have hs := ceiling_at_zero
  norm_num [scale] at hs
  unfold reserve
  rw [direct_eq]
  linarith

theorem endError_all (n j : ℕ) :
    ∑ i ∈ range n, endError i j ≤ direct j + 65/100000 := by
  have h := sum_le_sum (s:=range n) fun i _ => endError_step i j
  rw [ReciprocalSeed.range_tel n (fun i => reserve i j)] at h
  linarith [reserve_nonnegative n j,reserve_start j]

end
end ReciprocalStrips.Tail
end
end

section
section
namespace ReciprocalSeed.Reservoir
noncomputable section

/-- Refining the reserved part preserves both total area and every packing
in which the reserved rectangles coexist with an arbitrary background. -/
structure Cut (xs ys : List Shape) : Prop where
  rel : ∀ T, Pack unitBoard (T ++ xs) → Pack unitBoard (T ++ ys)
  mass_eq : mass xs = mass ys

namespace Cut

variable {xs ys zs as bs : List Shape}

theorem refl (xs : List Shape) : Cut xs xs := ⟨fun _ h => h, rfl⟩

theorem perm (hp : xs.Perm ys) : Cut xs ys :=
  ⟨fun T p => p.perm (hp.append_left T), mass_perm hp⟩

theorem trans (h : Cut xs ys) (k : Cut ys zs) : Cut xs zs :=
  ⟨fun T p => k.rel T (h.rel T p), h.mass_eq.trans k.mass_eq⟩

theorem reorder (h : Cut xs ys) (p : ys.Perm zs) : Cut xs zs := h.trans (perm p)

theorem single {d : Shape} (p : Pack d ys) (he : d.area = mass ys) : Cut [d] ys := by
  constructor
  · intro T hp
    simpa only [List.append_nil] using Pack.replace_at (us:=T) (vs:=[]) hp p
  · simpa only [mass,List.map_singleton,List.sum_singleton] using he

theorem left (h : Cut xs ys) (as : List Shape) : Cut (as ++ xs) (as ++ ys) := by
  refine ⟨fun T p => ?_, by rw [mass_append,mass_append,h.mass_eq]⟩
  rw [← List.append_assoc] at p ⊢
  exact h.rel _ p

theorem right (h : Cut xs ys) (as : List Shape) : Cut (xs ++ as) (ys ++ as) :=
  (perm List.perm_append_comm).trans ((h.left as).reorder List.perm_append_comm)

theorem append (h : Cut xs ys) (k : Cut as bs) : Cut (xs ++ as) (ys ++ bs) :=
  (h.right as).trans (k.left ys)

theorem vanish {d : Shape} (he : d.area = 0) : Cut [d] [] :=
  single ⟨[],.nil,.nil⟩ (by simpa [mass] using he)

theorem rows {v h H : ℝ} (hH : 0 ≤ H) (hh : H ≤ h) (hv : 0 ≤ v) :
    Cut [⟨v,h⟩] [⟨v,H⟩,⟨v,h-H⟩] :=
  single (Pack.rows hH hh hv) (by simp [mass,Shape.area]; ring)

theorem columns {v h x : ℝ} (hx : 0 ≤ x) (hv : x ≤ v) (hh : 0 ≤ h) :
    Cut [⟨v,h⟩] [⟨x,h⟩,⟨v-x,h⟩] :=
  single (Pack.columns hx hv hh) (by simp [mass,Shape.area]; ring)

theorem halves {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    Cut [⟨w,h⟩] [⟨w,h/2⟩,⟨w,h/2⟩] := by
  simpa only [show h - h/2 = h/2 by ring] using rows (show 0 ≤ h/2 by linarith) (half_le_self hh) hw

theorem strip {v H : ℝ} {xs : List Shape}
    (h : ∀ s ∈ xs, 0 ≤ s.w ∧ 0 ≤ s.h ∧ s.h ≤ H) (hw : long xs ≤ v) (hh : 0 ≤ H) :
    Cut [⟨v,H⟩] (xs ++ xs.map (over H) ++ [⟨v-long xs,H⟩]) :=
  single (pack_row ⟨v,H⟩ xs h hw hh) (by rw [List.append_assoc]; exact (row_mass _ xs).symm)

theorem initial {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) (n : ℕ) :
    Cut [⟨n*v,y⟩] (List.replicate n ⟨v,y⟩) := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, Nat.cast_zero,zero_mul]
    exact vanish (by simp [Shape.area])
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ)*v := mul_nonneg (Nat.cast_nonneg _) hv
    have p := columns hv (show v ≤ (↑(n+1:ℕ):ℝ)*v by push_cast; nlinarith) hy
    rw [show (↑(n+1:ℕ):ℝ)*v - v = n*v by push_cast; ring] at p
    rw [List.replicate_succ]
    exact p.trans (ih.left [⟨v,y⟩])

end Cut

def Columns (v : ℝ) (cols : List Shape) : Prop :=
  ∀ c ∈ cols, c.w = v ∧ 0 ≤ c.h

def rise (cols : List Shape) : ℝ := (cols.map Shape.h).sum

def narrow (c : Shape) : Shape := ⟨c.w/2,c.h⟩

theorem bisect {v : ℝ} {xs : List Shape} (hv : 0 ≤ v) (hx : Columns v xs) :
    Cut xs (xs.map narrow ++ xs.map narrow) ∧
    Columns (v/2) (xs.map narrow ++ xs.map narrow) ∧
    rise (xs.map narrow ++ xs.map narrow) = 2*rise xs := by
  refine ⟨?_,?_,?_⟩
  · induction xs with
    | nil => exact Cut.refl _
    | cons c cs ih =>
      obtain ⟨hw,hh⟩ := hx c List.mem_cons_self
      have wp : 0 ≤ c.w := hw.symm ▸ hv
      have hc : Cut [c] [narrow c,narrow c] := by
        have h := Cut.columns (show 0 ≤ c.w/2 by linarith)
          (show c.w/2 ≤ c.w by linarith) hh
        rw [show c.w - c.w/2 = c.w/2 by ring] at h
        exact h
      have ht := ih (fun a ha => hx a (List.mem_cons_of_mem c ha))
      apply (hc.append ht).reorder
      simp only [List.map_cons,List.cons_append,List.nil_append]
      exact List.Perm.cons _ List.perm_middle.symm
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((List.mem_append.mp hc).elim id id)
    exact ⟨by simp [narrow,(hx a ha).1],(hx a ha).2⟩
  · simp only [rise,List.map_append,List.sum_append,List.map_map,Function.comp_def,narrow,two_mul]


end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section


/-- Input for one batch of a common nominal height. -/
def Can (H : ℝ) (ns : List ℕ) : Prop :=
  ∀ n ∈ ns, 0 < n ∧ 199/200*H ≤ (Shape.tile n).w ∧ (Shape.tile n).w < H

def roof (H : ℝ) (n : ℕ) : Shape := over H (Shape.tile n)

def EndGaps (H : ℝ) (ends : List Shape) : Prop :=
  ∀ e ∈ ends, 0 < e.w ∧ e.w ≤ H ∧ e.h = H

def HalfRows (H v : ℝ) (half : List Shape) : Prop :=
  ∀ e ∈ half, H ≤ e.w ∧ e.w ≤ v ∧ e.h = H/2

structure Batch (H v : ℝ) (ns : List ℕ) (old : List Shape)
    (placed rest : List ℕ) (cols ends retired half : List Shape) : Prop where
  labels : ns = placed ++ rest
  cut : Cut old (placed.map Shape.tile ++ placed.map (roof H) ++ cols ++ ends ++ retired ++ half)
  columns : Columns v cols
  exhausted : rest ≠ [] → cols = []
  small : ∀ e ∈ retired, e.w = v ∧ 0 < e.h ∧ e.h < H
  count : retired.length + cols.length ≤ old.length
  tips : EndGaps H ends
  height : (ends.length : ℝ)*H ≤ rise old - rise cols
  halves : HalfRows H v half
  few : half.length ≤ 2
  clear : rest ≠ [] → half = []

structure Band (H v : ℝ) (ns placed rest : List ℕ) (ends half : List Shape) : Prop where
  labels : ns = placed ++ rest
  progress : placed ≠ []
  cut : Cut [⟨v,H⟩] (placed.map Shape.tile ++ placed.map (roof H) ++ ends ++ half)
  tips : EndGaps H ends
  one : ends.length ≤ 1
  halves : HalfRows H v half
  few : half.length ≤ 2
  clear : rest ≠ [] → half = []

variable {H v : ℝ} {ns : List ℕ}

theorem tile_bounds (hn : Can H ns) {n : ℕ} (h : n ∈ ns) :
    0 < (Shape.tile n).w ∧ 0 < (Shape.tile n).h ∧
    (Shape.tile n).h < H ∧ 0 < (roof H n).h ∧ (roof H n).h ≤ (roof H n).w := by
  obtain ⟨hp,hlo,hhi⟩ := hn n h
  have hp' : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have hl : 0 < (Shape.tile n).h := by simp only [Shape.tile]; positivity
  have hw : 0 < (Shape.tile n).w := by simp only [Shape.tile]; positivity
  have hu : (Shape.tile n).h ≤ (Shape.tile n).w :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hd : (Shape.tile n).w ≤ 2*(Shape.tile n).h := by
    simp only [Shape.tile]
    field_simp
    linarith
  refine ⟨hw,hl,hu.trans_lt hhi,sub_pos.mpr (hu.trans_lt hhi),?_⟩
  change H - (Shape.tile n).h ≤ (Shape.tile n).w
  linarith

theorem width_nonneg {p : List ℕ} (hn : Can H p) :
    0 ≤ long (p.map Shape.tile) := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  obtain ⟨n,h,rfl⟩ := List.mem_map.mp hc
  exact (tile_bounds hn h).1.le

/-- Stop just before the first tile which no longer fits. -/
theorem take_fit (hn : Can H ns) (hv : 0 ≤ v) :
    ∃ p q : List ℕ, ns = p ++ q ∧ long (p.map Shape.tile) ≤ v ∧
      (q ≠ [] → v - long (p.map Shape.tile) < H) := by
  induction ns generalizing v with
  | nil => exact ⟨[],[],rfl,by simpa [long] using hv,by simp⟩
  | cons n ns ih =>
    by_cases h : (Shape.tile n).w ≤ v
    · obtain ⟨p,q,he,hp,hq⟩ := ih
        (fun i hi => hn i (List.mem_cons_of_mem n hi)) (sub_nonneg.mpr h)
      have e : long ((n::p).map Shape.tile) =
          (Shape.tile n).w + long (p.map Shape.tile) := by simp [long]
      refine ⟨n::p,q,by rw [he]; rfl,by rw [e]; linarith,?_⟩
      intro hq'
      rw [e,← sub_sub]
      exact hq hq'
    · exact ⟨[],n::ns,rfl,by simpa [long] using hv,
        fun _ => by simpa [long] using (lt_of_not_ge h).trans (hn n List.mem_cons_self).2.2⟩

theorem slice_end {e : ℝ} {q : List ℕ} (hH : 0 < H) (he : 0 ≤ e)
    (hev : e ≤ v) (hq : q ≠ [] → e < H) :
    ∃ ends half : List Shape, Cut [⟨e,H⟩] (ends ++ half) ∧
      EndGaps H ends ∧ ends.length ≤ 1 ∧ HalfRows H v half ∧ half.length ≤ 2 ∧
      (q ≠ [] → half = []) := by
  rcases he.eq_or_lt with rfl|he'
  · exact ⟨[],[],Cut.vanish (by simp [Shape.area]),by simp [EndGaps],
      by simp,by simp [HalfRows],by simp,fun _ => rfl⟩
  rcases lt_or_ge e H with lt|ge
  · exact ⟨[⟨e,H⟩],[],Cut.refl _,by simp [EndGaps,he',lt.le],
      by simp,by simp [HalfRows],by simp,fun _ => rfl⟩
  · exact ⟨[],[⟨e,H/2⟩,⟨e,H/2⟩],Cut.halves he hH.le,by simp [EndGaps],
      by simp,by simp [HalfRows,ge,hev],by simp, fun h => ((hq h).not_ge ge).elim⟩

theorem band (hH : 0 < H) (hv : H ≤ v) (hn : Can H ns) (hne : ns ≠ []) :
    ∃ p q ends half, Band H v ns p q ends half := by
  obtain ⟨p,q,he,hp,hq⟩ := take_fit hn (hH.le.trans hv)
  have hpn : p ≠ [] := by
    rintro rfl
    simp only [List.nil_append] at he
    have hh := hq (he ▸ hne)
    simp [long] at hh
    exact hh.not_ge hv
  have hc : Can H p := fun n h => hn n (he.symm ▸ List.mem_append.mpr (Or.inl h))
  obtain ⟨es,hs,hcut,hends,hone,hhalf,hfew,hclear⟩ :=
    slice_end hH (sub_nonneg.mpr hp) (sub_le_self v (width_nonneg hc)) hq
  refine ⟨p,q,es,hs,he,hpn,?_,hends,hone,hhalf,hfew,hclear⟩
  have hr := Cut.strip (xs:=p.map Shape.tile) (v:=v) (H:=H) (by
    intro s hs
    obtain ⟨n,h,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hw,hh,hl,_⟩ := tile_bounds hc h
    exact ⟨hw.le,hh.le,hl.le⟩) hp hH.le
  have ht := hr.trans (hcut.left _)
  simp only [List.append_assoc,List.map_map,Function.comp_def] at ht ⊢
  exact ht


end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section


variable {H v y : ℝ} {ns p q rest placed : List ℕ}
    {old cols ends retired half es hs : List Shape}

namespace Batch

theorem stop (hc : Columns v old) : Batch H v [] old [] [] old [] [] [] := by
  refine ⟨rfl,?_,hc,by simp,by simp,by simp,by simp [EndGaps],by simp,
    by simp [HalfRows],by simp,by simp⟩
  simpa only [List.map_nil,List.nil_append,List.append_nil] using Cut.refl old

theorem dry (ns : List ℕ) : Batch H v ns [] [] ns [] [] [] [] := by
  exact ⟨rfl,Cut.refl _,by simp [Columns],fun _ => rfl,by simp,by simp,by simp [EndGaps],
    by simp, by simp [HalfRows],by simp,fun _ => rfl⟩

/-- A column too short even for one band leaves the reservoir for good. -/
theorem retire {c : Shape} (hw : c.w = v) (hh : 0 ≤ c.h) (hlt : c.h < H)
    (a : Batch H v ns old p q cols ends retired half) :
    ∃ rs, Batch H v ns (c::old) p q cols ends rs half := by
  have he : ∃ r : List Shape, Cut [c] r ∧ r.length ≤ 1 ∧
      ∀ d ∈ r, d.w = v ∧ 0 < d.h ∧ d.h < H := by
    rcases hh.eq_or_lt with h|h
    · exact ⟨[],Cut.vanish (by simp [Shape.area,← h]),by simp,by simp⟩
    · exact ⟨[c],Cut.refl _,by simp,by simpa using And.intro hw (And.intro h hlt)⟩
  obtain ⟨r,hr,hrl,hrp⟩ := he
  refine ⟨r ++ retired,a.labels,?_,a.columns,a.exhausted,?_,?_,a.tips,?_,a.halves,a.few,a.clear⟩
  · apply (hr.append a.cut).reorder
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    ac_rfl
  · intro d hd
    exact (List.mem_append.mp hd).elim (hrp d) (a.small d)
  · have := a.count
    rw [List.length_append,List.length_cons]
    omega
  · have h := a.height
    rw [show rise (c::old) = c.h + rise old by simp [rise]]
    linarith

/-- Insert one band and continue with the reduced height. The only double
half-row may occur when the remaining labels first become empty. -/
theorem prepend (hH : 0 < H) (hv : H ≤ v) (hy : H ≤ y)
    (b : Band H v ns p q es hs)
    (a : Batch H v q (⟨v,y-H⟩::old) placed rest cols ends retired half)
    (h0 : q = [] → half = []) :
    Batch H v ns (⟨v,y⟩::old) (p ++ placed) rest cols (es ++ ends) retired (hs ++ half) := by
  have he : q ≠ [] → hs = [] := b.clear
  refine ⟨by rw [b.labels,a.labels,List.append_assoc],?_,a.columns,a.exhausted,
    a.small,a.count,?_,?_,?_,?_,?_⟩
  · have h1 := (Cut.rows hH.le hy (hH.le.trans hv)).right old
    have h2 := b.cut.append a.cut
    apply (h1.trans h2).reorder
    apply Multiset.coe_eq_coe.mp
    simp only [List.map_append,← Multiset.coe_add]
    ac_rfl
  · intro d hd
    exact (List.mem_append.mp hd).elim (b.tips d) (a.tips d)
  · have hm : (es.length : ℝ)*H ≤ H :=
      mul_le_of_le_one_left hH.le (by exact_mod_cast b.one)
    have h := a.height
    simp only [rise,List.map_cons,List.sum_cons,List.length_append,Nat.cast_add] at h ⊢
    linarith
  · intro d hd
    exact (List.mem_append.mp hd).elim (b.halves d) (a.halves d)
  · by_cases hq : q = []
    · simpa [h0 hq] using b.few
    · simpa [he hq] using a.few
  · intro hrest
    have hq : q ≠ [] := by rw [a.labels]; simp [hrest]
    rw [he hq,a.clear hrest,List.nil_append]

end Batch

private theorem fillAux {H v : ℝ} {ns : List ℕ} {old : List Shape}
    (hH : 0 < H) (hv : H ≤ v) (hn : Can H ns) (hc : Columns v old) :
    ∃ placed rest cols ends retired half, Batch H v ns old placed rest cols ends retired half ∧
      (ns = [] → half = []) := by
  by_cases hns : ns = []
  · subst ns
    exact ⟨[],[],old,[],[],[],Batch.stop hc,fun _ => rfl⟩
  cases hold : old with
  | nil => exact ⟨[],ns,[],[],[],[],Batch.dry _,fun _ => rfl⟩
  | cons c cs =>
    rw [hold] at hc
    have ht : Columns v cs := fun d hd => hc d (List.mem_cons_of_mem c hd)
    obtain ⟨hw,hh⟩ := hc c List.mem_cons_self
    rcases lt_or_ge c.h H with hlt|hge
    · obtain ⟨p,q,xs,es,rs,hs,a,_⟩ := fillAux hH hv hn ht
      obtain ⟨rs',a'⟩ := Batch.retire hw hh hlt a
      exact ⟨p,q,xs,es,rs',hs,a',fun h => (hns h).elim⟩
    · obtain ⟨p,q,es,hs,b⟩ := band hH hv hn hns
      have hq : Can H q := fun i hi => hn i (by rw [b.labels]; exact List.mem_append_right _ hi)
      have hc' : Columns v (⟨v,c.h-H⟩::cs) := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl|ht'
        · exact ⟨rfl,sub_nonneg.mpr hge⟩
        · exact ht _ ht'
      obtain ⟨ps,r,cols,ends,rs,half,a,h0⟩ := fillAux hH hv hq hc'
      have hstep := Batch.prepend hH hv hge b a h0
      rw [show (⟨v,c.h⟩ : Shape) = c by rw [← hw]] at hstep
      exact ⟨p ++ ps,r,cols,es ++ ends,rs,hs ++ half,hstep,fun h => (hns h).elim⟩
termination_by ns.length + old.length
decreasing_by
  · simp [hold]
  · have hm := congrArg List.length b.labels
    have hp := List.length_pos_iff.mpr b.progress
    simp only [hold,List.length_append,List.length_cons] at hm ⊢
    omega

theorem fill {H v : ℝ} {ns : List ℕ} {old : List Shape}
    (hH : 0 < H) (hv : H ≤ v) (hn : Can H ns) (hc : Columns v old) :
    ∃ placed rest cols ends retired half, Batch H v ns old placed rest cols ends retired half := by
  obtain ⟨p,q,xs,es,rs,hs,h,_⟩ := fillAux hH hv hn hc
  exact ⟨p,q,xs,es,rs,hs,h⟩


end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips.Tail


def threshold (d : ℕ) : ℕ := 31450 * 2^d

def Stage (j d : ℕ) : Prop := threshold d ≤ 2*j ∧ j < threshold d

def blade (v : ℝ) (d : ℕ) : ℝ := v/2^d

def reserve (v : ℝ) (d : ℕ) : ℝ :=
  (201/200)/(scale*(17/10)^3*v)/4^d

def capital (v : ℝ) (d : ℕ) (xs : List Shape) : ℝ := rise xs + 4/3*reserve v d

theorem threshold_succ (d : ℕ) : threshold (d+1) = 2*threshold d := by
  unfold threshold
  rw [pow_succ]
  ring

theorem blade_succ (v : ℝ) (d : ℕ) : blade v (d+1) = blade v d/2 := by
  rw [blade,blade,pow_succ]
  ring

theorem blade_nonneg {v : ℝ} (hv : 0 ≤ v) (d : ℕ) : 0 ≤ blade v d := by
  unfold blade
  positivity

theorem blade_pos {v : ℝ} (hv : 0 < v) (d : ℕ) : 0 < blade v d := by
  unfold blade
  positivity

theorem stage_start : Stage first 0 := by norm_num [Stage,first,threshold]

theorem stage_next {j d : ℕ} (h : Stage j d) :
    Stage (j+1) d ∨ (j+1 = threshold d ∧ Stage (j+1) (d+1)) := by
  unfold Stage at *
  rw [threshold_succ]
  omega

theorem threshold_level (d : ℕ) :
    level (threshold d) = 1 / (scale*(17/10)^3*(2^d)^3) := by
  unfold level threshold scale B
  push_cast
  rw [mul_pow]
  ring

theorem threshold_price {v : ℝ} (hv : 0 < v) (d : ℕ) :
    (201/200)*level (threshold d) = blade v d * reserve v d := by
  rw [threshold_level]
  unfold reserve blade scale
  rw [show (4:ℝ)^d = (2^d)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  field_simp

theorem rise_nonneg {v : ℝ} {xs : List Shape} (h : Columns v xs) : 0 ≤ rise xs := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact (h c hc).2

theorem uniform_width {xs : List Shape} {v : ℝ} (h : ∀ c ∈ xs, c.w = v) :
    long xs = xs.length * v := by
  induction xs with
  | nil => simp [long]
  | cons c cs ih =>
    rw [show long (c::cs) = c.w + long cs by simp [long], h c List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem c ha)),List.length_cons]
    push_cast
    ring

theorem uniform_height {xs : List Shape} {H : ℝ} (h : ∀ c ∈ xs, c.h = H) :
    rise xs = xs.length * H := by
  induction xs with
  | nil => simp [rise]
  | cons c cs ih =>
    rw [show rise (c::cs) = c.h + rise cs by simp [rise], h c List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem c ha)),List.length_cons]
    push_cast
    ring

theorem columns_mass {xs : List Shape} {v : ℝ} (h : Columns v xs) :
    mass xs = v * rise xs := by
  induction xs with
  | nil => simp [mass,rise]
  | cons c cs ih =>
    rw [mass_cons,ih (fun a ha => h a (List.mem_cons_of_mem c ha)),
      show rise (c::cs) = c.h + rise cs by simp [rise],Shape.area,(h c List.mem_cons_self).1]
    ring

theorem Batch.account {H v : ℝ} {ns p q : List ℕ} {xs ys ends retired half : List Shape}
    (a : Batch H v ns xs p q ys ends retired half) (hv : 0 ≤ v) (hc : Columns v xs) :
    rise ends + rise ys ≤ rise xs ∧ long retired + long ys ≤ long xs := by
  constructor
  · rw [uniform_height (fun c h => (a.tips c h).2.2)]
    exact le_sub_iff_add_le.mp a.height
  · rw [uniform_width (fun c h => (a.small c h).1),
      uniform_width (fun c h => (a.columns c h).1),
      uniform_width (fun c h => (hc c h).1),← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.count) hv

/-- Splitting the remaining columns doubles their summed heights. The
geometric reserve pays precisely the extra height allowed at this split. -/
theorem split_account {v : ℝ} {d : ℕ} {xs : List Shape} (hv : 0 < v)
    (hc : Columns (blade v d) xs) (hm : mass xs ≤ 201/200*level (threshold d)) :
    ∃ ys, Cut xs ys ∧ Columns (blade v (d+1)) ys ∧ long ys = long xs ∧
      capital v (d+1) ys ≤ capital v d xs := by
  let ys := xs.map narrow ++ xs.map narrow
  obtain ⟨hcut,hcol,hr⟩ := bisect (blade_nonneg hv.le d) hc
  have hy : Columns (blade v (d+1)) ys := by rw [blade_succ]; exact hcol
  refine ⟨ys,hcut,hy,?_,?_⟩
  · rw [uniform_width (fun c h => (hy c h).1),uniform_width (fun c h => (hc c h).1)]
    simp only [ys,List.length_append,List.length_map,Nat.cast_add,blade_succ]
    ring
  · have h : rise xs ≤ reserve v d := by
      rw [columns_mass hc,threshold_price hv] at hm
      exact le_of_mul_le_mul_left hm (blade_pos hv d)
    have hs : reserve v (d+1) = reserve v d/4 := by
      unfold reserve
      rw [pow_succ (4:ℝ) d]
      ring
    change rise ys = _ at hr
    rw [capital,capital,hr,hs]
    linarith

theorem start_account {v y : ℝ} (hv : 0 < v) (hy : 0 ≤ y)
    (hm : (59*v)*y ≤ 352/1000/scale) :
    ∃ xs : List Shape, Cut [⟨59*v,y⟩] xs ∧ Columns (blade v 0) xs ∧ long xs = 59*v ∧
    capital v 0 xs ≤ (352/1000+201/200*4/(3*(17/10)^3))/(scale*v) := by
  let xs := List.replicate 59 (⟨v,y⟩ : Shape)
  have hc : Columns v xs := by
    intro c h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact ⟨rfl,hy⟩
  have hcut : Cut [⟨59*v,y⟩] xs := by
    simpa only [Nat.cast_ofNat] using Cut.initial hv.le hy 59
  refine ⟨xs,hcut,by simpa [blade] using hc,?_,?_⟩
  · rw [uniform_width (fun c h => (hc c h).1)]
    norm_num [xs]
  · have ha : v * rise xs ≤ 352/1000/scale := by
      rw [← columns_mass hc,← hcut.mass_eq]
      simpa [mass,Shape.area] using hm
    have hb : rise xs ≤ 352/1000/scale/v := (le_div_iff₀ hv).mpr (by rwa [mul_comm])
    unfold capital reserve scale
    unfold scale at hb
    refine (add_le_add hb le_rfl).trans_eq ?_
    ring

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips.Tail


/-- Upper bound for the total cost of the at most two new half-rows. -/
def pairPrice (v : ℝ) (j d : ℕ) : ℝ :=
  14/5 * (level j + 180*blade v d/j)

def heightTail (j : ℕ) : ℝ := B / (2*((j:ℝ)-1)^2)

def widthTail (v : ℝ) (j d : ℕ) : ℝ :=
  blade v d * (3 - 2*j/(threshold d:ℝ))

def allowance (v : ℝ) (j d : ℕ) : ℝ :=
  14/5 * (heightTail j + 180*widthTail v j d)

theorem Stage.mono {i j d e : ℕ} (hi : Stage i d) (hj : Stage j e) (hij : i ≤ j) :
    d ≤ e := by
  by_contra! h
  have hh : threshold (e+1) ≤ threshold d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  rw [threshold_succ] at hh
  unfold Stage at *
  omega

theorem Stage.unique {j d e : ℕ} (h : Stage j d) (k : Stage j e) : d = e :=
  le_antisymm (h.mono k le_rfl) (k.mono h le_rfl)

theorem Stage.exists {j : ℕ} (hj : first ≤ j) : ∃ d, Stage j d := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨0,stage_start⟩
  | succ i _ ih =>
    obtain ⟨d,hd⟩ := ih
    rcases stage_next hd with h|⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩

theorem threshold_pos (d : ℕ) : 0 < (threshold d : ℝ) := by
  unfold threshold
  positivity

theorem allowance_nonneg {v : ℝ} {j d : ℕ} (hv : 0 ≤ v) (hs : Stage j d) :
    0 ≤ allowance v j d := by
  have ha : 0 ≤ heightTail j := by unfold heightTail B; positivity
  have hb : 0 ≤ widthTail v j d := by
    apply mul_nonneg (blade_nonneg hv _)
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (threshold_pos d)).mpr
    have hk : (j:ℝ) < threshold d := by exact_mod_cast hs.2
    linarith [threshold_pos d]
  unfold allowance
  positivity

theorem heightTail_step {j : ℕ} (hj : first ≤ j) :
    level j + heightTail (j+1) ≤ heightTail j := by
  have hp : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by unfold first at hj; omega)
  have hq : 0 < (j:ℝ) := by linarith
  have hm : 0 < (j:ℝ)-1 := by linarith
  unfold heightTail level B
  rw [Nat.cast_succ,add_sub_cancel_right]
  field_simp
  linarith

theorem widthTail_step {v : ℝ} {j d : ℕ} (hv : 0 ≤ v) (hj : first ≤ j) (hs : Stage j d) :
    blade v d / j + widthTail v (j+1) d ≤ widthTail v j d := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by unfold first at hj; omega)
  have hq := threshold_pos d
  have hm : (threshold d:ℝ) ≤ 2*j := by exact_mod_cast hs.1
  have hn := blade_nonneg hv d
  unfold widthTail
  rw [Nat.cast_succ]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hm hn]

theorem widthTail_reset (v : ℝ) (d : ℕ) :
    widthTail v (threshold d) (d+1) = widthTail v (threshold d) d := by
  have h := threshold_pos d
  unfold widthTail
  rw [threshold_succ,blade_succ]
  push_cast
  field_simp
  ring

theorem allowance_step {v : ℝ} {j d e : ℕ} (hv : 0 ≤ v) (hj : first ≤ j)
    (hs : Stage j d) (ht : Stage (j+1) e) :
    pairPrice v j d + allowance v (j+1) e ≤ allowance v j d := by
  have he : widthTail v (j+1) e = widthTail v (j+1) d := by
    rcases stage_next hs with h|⟨hk,h⟩
    · rw [ht.unique h]
    · rw [ht.unique h,hk,widthTail_reset]
  unfold allowance pairPrice
  rw [he, mul_div_assoc]
  linarith only [heightTail_step hj,widthTail_step hv hj hs]

theorem allowance_start {v x : ℝ} (hv : v ≤ 902/1000000000) (hx : x ≤ 59*v) :
    14/5*x + allowance v first 0 ≤ 12/10000 := by
  norm_num [allowance,heightTail,widthTail,first,B,blade,threshold]
  linarith

theorem Batch.half_price {v : ℝ} {j d : ℕ} {ns p q : List ℕ}
    {xs ys ends retired half : List Shape}
    (a : Batch (level j) (blade v d) ns xs p q ys ends retired half)
    (hv : 0 ≤ v) :
    (half.map (fun r => (14:ℝ)/5*(r.h+90*r.w/j))).sum ≤ pairPrice v j d := by
  let c := (14:ℝ)/5 * (level j/2 + 90*blade v d/j)
  have hcn : 0 ≤ c := by
    have := level_nonneg j
    have := blade_nonneg hv d
    unfold c
    positivity
  calc
    _ ≤ (half.map (fun _ => c)).sum := by
      apply List.sum_le_sum
      intro r h
      obtain ⟨_,hw,hh⟩ := a.halves r h
      unfold c
      rw [hh]
      gcongr
    _ = half.length * c := by simp
    _ ≤ 2*c := mul_le_mul_of_nonneg_right (by exact_mod_cast a.few) hcn
    _ = pairPrice v j d := by unfold c pairPrice; ring


end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips.Tail


open Finset

theorem full_price {v x : ℝ} {d : ℕ → ℕ} (hv : 0 ≤ v)
    (hu : v ≤ 902/1000000000) (hx : x ≤ 59*v)
    (hd : ∀ j, first ≤ j → Stage j (d j)) (s : Finset ℕ) (hs : ∀ j ∈ s, first ≤ j) :
    14/5*x + ∑ j ∈ s, pairPrice v j (d j) ≤ 12/10000 := by
  have ht {n : ℕ} (hn : first ≤ n) :
      (∑ j ∈ Ico first n, pairPrice v j (d j)) + allowance v n (d n) ≤ allowance v first 0 := by
    induction n, hn using Nat.le_induction with
    | base => simp [(hd _ le_rfl).unique stage_start]
    | succ i hi ih =>
      rw [sum_Ico_succ_top hi,add_assoc]
      exact (add_le_add le_rfl (allowance_step hv hi (hd i hi)
        (hd (i+1) (Nat.le.step hi)))).trans ih
  let n := s.sup id + first + 1
  have hn : first ≤ n := by unfold n; omega
  have hsub : s ⊆ Ico first n := by
    intro j hj
    have t : j ≤ s.sup id := Finset.le_sup (f:=id) hj
    exact mem_Ico.mpr ⟨hs j hj,by unfold n; omega⟩
  have ha : ∑ j ∈ s, pairPrice v j (d j) ≤ ∑ j ∈ Ico first n, pairPrice v j (d j) := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro i hi _
    have := level_nonneg i
    have := blade_nonneg hv (d i)
    unfold pairPrice
    positivity
  linarith only [ha,ht hn,allowance_nonneg hv (hd n hn),allowance_start hu hx]

theorem half_hit {ℓ j : ℕ} (hl : base ≤ ℓ) (hj : first ≤ j)
    (h : Hit ℓ (level j/2)) : ℓ^3 ≤ 2*j^3 ∧ 2*j^3 < (ℓ+20)^3 := by
  have hℓ : 0 < (ℓ:ℝ) := by exact_mod_cast base_pos hl
  have hJ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by unfold first at hj; omega)
  obtain ⟨h1,h2⟩ := h
  unfold lower level B at h1
  unfold level B at h2
  push_cast at h1
  field_simp at h1 h2
  constructor
  · exact_mod_cast (show (ℓ:ℝ)^3 ≤ 2*j^3 by linarith)
  · exact_mod_cast (show 2*(j:ℝ)^3 < ((ℓ:ℝ)+20)^3 by linarith)

theorem compare_indices {ℓ j : ℕ} (h : ℓ^3 ≤ 2*j^3) : 100*ℓ ≤ 126*j := by
  by_contra! ht
  have hm := Nat.pow_lt_pow_left ht (by decide : 3 ≠ 0)
  rw [mul_pow,mul_pow] at hm
  omega

theorem index_lower {ℓ j : ℕ} (hl : base ≤ ℓ) (hj : first ≤ j)
    (h : Hit ℓ (level j/2)) : 793*ℓ ≤ 1000*j := by
  have := compare_indices (half_hit hl hj h).1
  omega

theorem window_span {ℓ j i : ℕ} (hl : base ≤ ℓ) (hj : first ≤ j) (hi : first ≤ i)
    (h : Hit ℓ (level j/2)) (g : Hit ℓ (level i/2)) : i < j+16 := by
  have hj' := (half_hit hl hj h).1
  have hi' := (half_hit hl hi g).2
  have h1 := compare_indices hj'
  have h2 := Nat.pow_le_pow_left h1 2
  rw [mul_pow,mul_pow] at h2
  by_contra! hv
  have hh := Nat.pow_le_pow_left hv 3
  have h3 : (ℓ+20)^3 = ℓ^3 + 60*ℓ^2 + 1200*ℓ + 8000 := by ring
  have h4 : (j+16)^3 = j^3 + 48*j^2 + 768*j + 4096 := by ring
  omega

theorem window_size {ℓ : ℕ} (hl : base ≤ ℓ) {s : Finset ℕ}
    (hs : ∀ j ∈ s, first ≤ j ∧ Hit ℓ (level j/2)) : s.card ≤ 16 := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  let m := s.min' hne
  have hm := hs m (s.min'_mem hne)
  have he : s ⊆ Ico m (m+16) := by
    intro j hj
    obtain ⟨h1,h2⟩ := hs j hj
    exact mem_Ico.mpr ⟨s.min'_le j hj,window_span hl hm.1 h1 hm.2 h2⟩
  simpa using card_le_card he

theorem stage_lower {ℓ j d D : ℕ} (hl : base ≤ ℓ) (hj : first ≤ j)
    (h : Hit ℓ (level j/2)) (hs : Stage j d)
    (hD : D = 0 ∨ 1000*threshold (D-1) ≤ 793*ℓ) : D ≤ d := by
  rcases hD with rfl|ha
  · exact Nat.zero_le _
  by_contra! hlt
  have hb : threshold d ≤ threshold (D-1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := index_lower hl hj h
  have he := hs.2
  omega

theorem half_rows_width {v : ℝ} {ℓ j d : ℕ} {hs : List Shape}
    (hv : 0 ≤ v) (h : HalfRows (level j) (blade v d) hs) (hl : hs.length ≤ 2) :
    (hs.map (ReciprocalStrips.Tail.rows ℓ)).sum ≤ 2 * blade v d ∧
    (¬Hit ℓ (level j/2) → (hs.map (ReciprocalStrips.Tail.rows ℓ)).sum = 0) := by
  have hb := blade_nonneg hv d
  constructor
  · calc
      _ ≤ (hs.map (fun _ => blade v d)).sum := by
        apply List.sum_le_sum
        intro r hr
        unfold ReciprocalStrips.Tail.rows
        split
        · exact (h r hr).2.1
        · exact hb
      _ = hs.length * blade v d := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hb
  · intro hn
    unfold Hit at hn
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    simp only [ReciprocalStrips.Tail.rows,(h r hr).2.2,ite_eq_right hn]

theorem half_window {v : ℝ} {ℓ D : ℕ} (hv : 0 ≤ v) (hl : base ≤ ℓ)
    (hD : D = 0 ∨ 1000*threshold (D-1) ≤ 793*ℓ)
    {s : Finset ℕ} (d : ℕ → ℕ) (w : ℕ → ℝ)
    (hs : ∀ j ∈ s, first ≤ j ∧ Stage j (d j) ∧ w j ≤ 2 * blade v (d j) ∧
      (¬Hit ℓ (level j/2) → w j = 0)) :
    (∑ j ∈ s, w j) / width ℓ ≤ 32*v*((ℓ:ℝ)+19)/(60*2^D) := by
  classical
  let t := s.filter (fun j => Hit ℓ (level j/2))
  have ht : ∀ j ∈ t, first ≤ j ∧ Hit ℓ (level j/2) := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact ⟨(hs j h1).1,h2⟩
  have hm : (∑ j ∈ s, w j) ≤ 32*blade v D := by
    calc
      _ = ∑ j ∈ t, w j := by
        apply (sum_subset (filter_subset _ _) ?_).symm
        intro j hj hn
        exact (hs j hj).2.2.2 (fun h => hn (mem_filter.mpr ⟨hj,h⟩))
      _ ≤ ∑ _j ∈ t, 2 * blade v D := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h1,h2⟩ := mem_filter.mp hj
        obtain ⟨hj',ha,hb,_⟩ := hs j h1
        have he := stage_lower hl hj' h2 ha hD
        exact hb.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hv (by positivity) (pow_le_pow_right₀ (by norm_num) he))
          (by norm_num))
      _ = t.card*(2*blade v D) := by simp
      _ ≤ 16*(2*blade v D) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast window_size hl ht) (mul_nonneg (by norm_num) (blade_nonneg hv _))
      _ = _ := by ring
  refine (div_le_div_of_nonneg_right hm (width_pos ℓ).le).trans_eq ?_
  unfold width blade
  field_simp


theorem half_budget {v : ℝ} {ℓ : ℕ} (hv : 0 ≤ v) (hu : v ≤ 902/1000000000)
    (hl : base ≤ ℓ) {s : Finset ℕ} (d : ℕ → ℕ) (w : ℕ → ℝ)
    (hs : ∀ j ∈ s, first ≤ j ∧ Stage j (d j) ∧ w j ≤ 2 * blade v (d j) ∧
      (¬Hit ℓ (level j/2) → w j = 0)) :
    (∑ j ∈ s, w j) / width ℓ ≤ 192/10000 := by
  obtain ⟨D,hD⟩ := Stage.exists (le_max_left first (793*ℓ/1000))
  have hd : D = 0 ∨ 1000*threshold (D-1) ≤ 793*ℓ := by
    cases D with
    | zero => exact Or.inl rfl
    | succ e =>
      right
      have h := hD.1
      rw [threshold_succ] at h
      simp only [Nat.succ_sub_one]
      have hg : 1 ≤ (2:ℕ)^e := Nat.one_le_pow e 2 (by decide)
      unfold threshold first at *
      omega
  have ha : (ℓ:ℝ)+19 ≤ 39900*2^D := by
    have h := hD.2
    have hg : 1 ≤ (2:ℕ)^D := Nat.one_le_pow D 2 (by decide)
    unfold threshold at h
    exact_mod_cast (show ℓ+19 ≤ 39900*2^D by omega)
  refine (half_window hv hl hd d w hs).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  have h0 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 32*v by positivity)
  have h1 := mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)^D by positivity)
  linarith [show 0 < (2:ℝ)^D by positivity]

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips.Tail


/-- Filled with the integer part of the aspect ratio, so that every
label fits, and the remaining strip is never degenerate. -/
structure Ordinary (r : Shape) (ns : List ℕ) : Prop where
  reg : regular r
  valid : Can r.h ns
  floor : (ns.length:ℝ)*r.h ≤ r.w
  next : r.w < ((ns.length:ℝ)+1)*r.h

def tip (r : Shape) (ns : List ℕ) : Shape := ⟨r.w-long (ns.map Shape.tile),r.h⟩

namespace Ordinary

variable {r : Shape} {ns : List ℕ}

theorem strict (a : Ordinary r ns) : long (ns.map Shape.tile) < r.w := by
  have hx : 0 < r.w := a.reg.1.trans_le a.reg.2
  have hh {xs : List ℕ} (h : Can r.h xs) :
      long (xs.map Shape.tile) ≤ (xs.length:ℝ)*r.h := by
    calc
      _ ≤ (xs.map (fun _ => r.h)).sum := by
        unfold long
        rw [List.map_map]
        apply List.sum_le_sum
        exact fun n hn => (h n hn).2.2.le
      _ = _ := by simp
  cases ns with
  | nil => simpa [long] using hx
  | cons n ns =>
    have h1 := a.floor
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at h1
    have h2 := hh (xs:=ns) (fun i hi => a.valid i (List.mem_cons_of_mem n hi))
    have h3 := (a.valid n List.mem_cons_self).2.2
    rw [show long ((n::ns).map Shape.tile) =
      (Shape.tile n).w + long (ns.map Shape.tile) by simp [long]]
    linarith

theorem cut (a : Ordinary r ns) :
    Cut [r] (ns.map Shape.tile ++ ns.map (roof r.h) ++ [tip r ns]) := by
  have h := Cut.strip (xs:=ns.map Shape.tile) (v:=r.w) (H:=r.h) (by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hw,hh,hl,_⟩ := tile_bounds a.valid hn
    exact ⟨hw.le,hh.le,hl.le⟩) a.strict.le a.reg.1.le
  rw [List.map_map] at h
  exact h

theorem tip_usable (a : Ordinary r ns) : usable (tip r ns) :=
  ⟨sub_pos.mpr a.strict,a.reg.1⟩

theorem bound (a : Ordinary r ns) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ n ∈ ns, (1-δ)*r.h ≤ (Shape.tile n).w) :
    (tip r ns).w < r.h + δ*r.w := by
  have hm : ns.length * ((1-δ)*r.h) ≤ long (ns.map Shape.tile) := by
    calc
      _ = (ns.map (fun _ => (1-δ)*r.h)).sum := by simp
      _ ≤ _ := by
        unfold long
        rw [List.map_map]
        apply List.sum_le_sum
        exact fun n hn => h n hn
  change r.w - long (ns.map Shape.tile) < _
  linarith only [hm,a.next,mul_le_mul_of_nonneg_left a.floor hd]

theorem tip_small (a : Ordinary r ns) : (tip r ns).w ≤ r.h + r.w/200 := by
  have h := a.bound (δ:=1/200) (by norm_num) (by
    intro n hn
    linarith only [(a.valid n hn).2.1])
  linarith

theorem tip_fine (a : Ordinary r ns) {j : ℕ}
    (h : ∀ n ∈ ns, (1-90/(j:ℝ))*r.h ≤ (Shape.tile n).w) :
    (tip r ns).w ≤ r.h + 90*r.w/j := by
  have hw := a.bound (δ:=90/(j:ℝ)) (by positivity) h
  rw [div_mul_eq_mul_div] at hw
  exact hw.le

theorem roof_regular (a : Ordinary r ns) {n : ℕ} (hn : n ∈ ns) :
    regular (roof r.h n) := (tile_bounds a.valid hn).2.2.2

end Ordinary

section Rows

variable {α : Type*} (rect : α → Shape) (labels : α → List ℕ)

def roofs (i : α) := (labels i).map (roof (rect i).h)
def spare (i : α) := tip (rect i) (labels i)

theorem ordinary_list (ids : List α) (a : ∀ i ∈ ids, Ordinary (rect i) (labels i)) :
    Cut (ids.map rect) ((ids.flatMap labels).map Shape.tile ++
      ids.flatMap (roofs rect labels) ++ ids.map (spare rect labels)) := by
  induction ids with
  | nil => exact Cut.refl _
  | cons i ids ih =>
    have ha := (a i List.mem_cons_self).cut
    have hb := ih (fun x hx => a x (List.mem_cons_of_mem i hx))
    apply (ha.append hb).reorder
    apply Multiset.coe_eq_coe.mp
    simp only [List.flatMap_cons,List.map_append,List.map_cons,roofs,spare,
      ← Multiset.coe_add,← Multiset.cons_coe,← Multiset.singleton_add,Multiset.coe_nil,add_zero]
    ac_rfl

theorem ordinary_valid (ids : List α) (a : ∀ i ∈ ids, Ordinary (rect i) (labels i)) :
    (∀ r ∈ ids.flatMap (roofs rect labels), regular r) ∧
    (∀ t ∈ ids.map (spare rect labels), usable t ∧ t.w ≤ t.h + 1/200*
      (ids.map (fun i => (rect i).w)).sum) := by
  constructor
  · intro r hr
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hr
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    exact (a i hi).roof_regular hn
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    refine ⟨(a i hi).tip_usable,?_⟩
    have hle : (rect i).w ≤ (ids.map (fun i => (rect i).w)).sum := by
      apply List.single_le_sum
      · intro w hw
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
        exact (a u hu).reg.1.le.trans (a u hu).reg.2
      · exact List.mem_map.mpr ⟨i,hi,rfl⟩
    exact (a i hi).tip_small.trans (by change (rect i).h + _ ≤ (rect i).h + _; linarith)

theorem ordinary_origins (ids : List α) (a : ∀ i ∈ ids, Ordinary (rect i) (labels i)) :
    ∀ t ∈ ids.map (spare rect labels), usable t ∧
      ∃ i ∈ ids, t.h = (rect i).h ∧ t.w ≤ (rect i).h + (rect i).w/200 := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact ⟨(a i hi).tip_usable,i,hi,rfl,(a i hi).tip_small⟩

theorem ordinary_total (ids : List α) (a : ∀ i ∈ ids, Ordinary (rect i) (labels i))
    (idx : α → ℕ)
    (h : ∀ i ∈ ids, ∀ n ∈ labels i, (1-90/(idx i:ℝ))*(rect i).h ≤ (Shape.tile n).w) :
    long (ids.map (spare rect labels)) ≤
      (ids.map (fun i => (rect i).h + 90*(rect i).w/idx i)).sum := by
  unfold long
  rw [List.map_map]
  apply List.sum_le_sum
  exact fun i hi => (a i hi).tip_fine (h i hi)

end Rows

end
end ReciprocalSeed.Reservoir
end
end
