import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base2
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory0
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory1
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Basic

section
namespace StairVolumes

def bits : Nat := 384
def field (k v : Nat) := v <<< (bits*k)
def plus (u v : Nat) := u+v

inductive Packed where
  | leaf (word : Nat)
  | branch (left right : Packed)

def Packed.zero := Packed.leaf 0

def Packed.raise (a : Packed) : Packed × Packed :=
  match a with
  | .leaf z => (.leaf z,.zero)
  | .branch l r => (l,r)

def Packed.core : Packed → Nat
  | .leaf v => v
  | .branch l _ => l.core

def insert (k v : Nat) (a : Packed) : Nat → Packed
  | 0 => .leaf (a.core + field k v)
  | d+1 =>
    let m := 64 <<< d
    let children := a.raise
    if k < m then
      .branch (insert k v children.1 d) children.2
    else .branch children.1 (insert (k-m) v children.2 d)

def flatten (a : Packed) : Nat → Nat
  | 0 => a.core
  | d+1 =>
    match a with
    | .leaf z => z
    | .branch l r => flatten l d + field (64 <<< d) (flatten r d)

theorem field_sum (i x y : Nat) : field i (x+y) = field i x + field i y := by
  simp only [field,Nat.shiftLeft_eq,Nat.add_mul]

theorem field_field (i j x : Nat) : field i (field j x) = field (j+i) x := by
  simp only [field,Nat.mul_add,Nat.shiftLeft_add]

theorem flatten_raise (a : Packed) (d : Nat) :
    flatten a (d+1) = flatten a.raise.1 d + field (64 <<< d) (flatten a.raise.2 d) := by
  cases a with
  | branch l r => rfl
  | leaf z =>
    cases d <;> simp [Packed.zero,Packed.raise,flatten,Packed.core,field]

theorem flatten_insert (k v : Nat) (a : Packed) (d : Nat) :
    flatten (insert k v a d) d = flatten a d + field k v := by
  induction d generalizing k a with
  | zero => simp only [insert,flatten,Packed.core]
  | succ d ih =>
    rw [flatten_raise a d,insert]
    split
    · rw [flatten,ih]
      omega
    · rename_i hn
      rw [flatten,ih,field_sum,field_field,Nat.sub_add_cancel (Nat.le_of_not_gt hn)]
      omega

end StairVolumes
end

section
namespace StairVolumes

def cellBase : Nat := 1 <<< 64

def digit (n q : Nat) := (n >>> (64*q)) % cellBase

theorem cell_value : cellBase = 2^64 := by decide

theorem cell_pos : 0 < cellBase := by decide

theorem digit_div (n q : Nat) : digit n q = (n / cellBase^q) % cellBase := by
  simp only [digit,Nat.shiftRight_eq_div_pow,cell_value,pow_mul]

theorem digit_bound (n q : Nat) : digit n q < cellBase :=
  Nat.mod_lt _ cell_pos

theorem low_half {x y i : Nat}
    (h : ∀ j < i, digit x j + digit y j < cellBase) :
    (x+y) / cellBase^i = x/cellBase^i + y/cellBase^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi := h i (Nat.lt_succ_self _)
    rw [digit_div,digit_div] at hi
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    generalize x/cellBase^i = a at *
    generalize y/cellBase^i = b at *
    have he : a+b = (a % cellBase+b % cellBase)+cellBase*(a/cellBase+b/cellBase) := by
      rw [Nat.mul_add]
      have ha := Nat.mod_add_div a cellBase
      have hb := Nat.mod_add_div b cellBase
      omega
    rw [he,Nat.add_mul_div_left _ _ cell_pos,Nat.div_eq_of_lt hi,Nat.zero_add]

theorem digit_sum {x y : Nat} (h : ∀ j, digit x j + digit y j < cellBase) (i : Nat) :
    digit (x+y) i = digit x i + digit y i := by
  have hi := h i
  rw [digit_div,digit_div] at hi
  rw [digit_div,digit_div,digit_div,low_half (fun j _ => h j),Nat.add_mod,Nat.mod_eq_of_lt hi]

theorem digit_shift (x k i : Nat) :
    digit (x <<< (64*k)) i = if i < k then 0 else digit x (i-k) := by
  rw [digit_div,Nat.shiftLeft_eq,pow_mul,← cell_value]
  split
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from h)
    rw [pow_add,pow_succ]
    have he : x * (cellBase^i * cellBase * cellBase^j) =
        x * cellBase^j * cellBase * cellBase^i := by ac_rfl
    rw [he,Nat.mul_div_cancel _ (by exact pow_pos cell_pos _),Nat.mul_mod_left]
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_sub_cancel_left,digit_div,pow_add,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by exact pow_pos cell_pos _)]

theorem digit_small {x : Nat} (hx : x < cellBase) (i : Nat) :
    digit x i = if i = 0 then x else 0 := by
  rw [digit_div]
  cases i with
  | zero => simp [Nat.mod_eq_of_lt hx]
  | succ i =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.div_eq_of_lt
      ((Nat.div_le_self _ _).trans_lt hx)]
    simp

theorem digit_zero (i : Nat) : digit 0 i = 0 := by simp [digit_div]

theorem digit_dot {x : Nat} (hx : x < cellBase) (k i : Nat) :
    digit (x <<< (64*k)) i = if i = k then x else 0 := by
  rw [digit_shift,digit_small hx]
  split_ifs <;> omega

theorem digit_field (k x i : Nat) :
    digit (field k x) i = if i < 6*k then 0 else digit x (i-6*k) := by
  rw [field,show bits*k=64*(6*k) by rw [← Nat.mul_assoc];rfl,digit_shift]

end StairVolumes
end

section
namespace StairVolumes

structure Hit where
  index : Nat
  slope : Nat
  moment : Nat
  intercept : Nat

namespace Hit

def price (a : Hit) := a.slope + a.moment + a.intercept

def value (a : Hit) := a.slope + (a.moment <<< (64*1)) + (a.intercept <<< (64*2))

def weight (a : Hit) := a.value <<< (192*a.index)

def atSlot (a : Hit) (j : Nat) : Nat :=
  if j = 3*a.index then a.slope else
  if j = 3*a.index+1 then a.moment else
  if j = 3*a.index+2 then a.intercept else 0

def place (a : Hit) (p : Packed) (depth : Nat) :=
  insert (a.index/2) (a.value <<< (192*(a.index % 2))) p depth

theorem place_spec (a : Hit) (p : Packed) (d : Nat) :
    flatten (a.place p d) d = flatten p d + a.weight := by
  rw [place,flatten_insert,field,← Nat.shiftLeft_add,weight]
  have h : 192*(a.index % 2)+bits*(a.index/2) = 192*a.index := by
    unfold bits
    omega
  rw [h]

theorem atSlot_le (a : Hit) (i : Nat) : a.atSlot i ≤ a.price := by
  unfold price atSlot
  split_ifs <;> omega

theorem three_digits {x y z w u v : Nat} (h : x+y+z < cellBase)
    (hw : ∀ i, digit w i = if i = 0 then x else 0)
    (hu : ∀ i, digit u i = if i = 1 then y else 0)
    (hv : ∀ i, digit v i = if i = 2 then z else 0) (i : Nat) :
    digit (w+u+v) i = if i = 0 then x else if i = 1 then y else if i = 2 then z else 0 := by
  have hxy (j : Nat) : digit w j + digit u j < cellBase := by
    rw [hw,hu]
    split_ifs <;> omega
  have hxyz (j : Nat) : digit (w+u) j + digit v j < cellBase := by
    rw [digit_sum hxy,hw,hu,hv]
    split_ifs <;> omega
  rw [digit_sum hxyz,digit_sum hxy,hw,hu,hv]
  split_ifs <;> omega

theorem value_at {a : Hit} (ha : a.price < cellBase) (i : Nat) :
    digit a.value i = if i = 0 then a.slope else if i = 1 then a.moment else
      if i = 2 then a.intercept else 0 := by
  unfold price at ha
  have hx : a.slope < cellBase := by omega
  have hy : a.moment < cellBase := by omega
  have hz : a.intercept < cellBase := by omega
  exact three_digits ha (digit_small hx) (digit_dot hy 1) (digit_dot hz 2) i

theorem weight_at {a : Hit} (ha : a.price < cellBase) (i : Nat) :
    digit a.weight i = a.atSlot i := by
  rw [weight,show 192*a.index=64*(3*a.index) by rw [← Nat.mul_assoc],digit_shift,
    value_at ha,atSlot]
  split_ifs <;> omega

end Hit

def cost (xs : List Hit) := (xs.map Hit.price).sum

def encoded (xs : List Hit) := (xs.map Hit.weight).sum

def atSlot (xs : List Hit) (k : Nat) := (xs.map fun v => v.atSlot k).sum

theorem atSlot_bound (xs : List Hit) (i : Nat) : atSlot xs i ≤ cost xs := by
  unfold atSlot cost
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (x.atSlot_le i) ih

theorem decode {xs : List Hit} (h : cost xs < cellBase) (i : Nat) :
    digit (encoded xs) i = atSlot xs i := by
  induction xs generalizing i with
  | nil => exact digit_zero i
  | cons x xs ih =>
    have hh : x.price + cost xs < cellBase := by simpa [cost] using h
    have hx : x.price < cellBase := by omega
    have hs : cost xs < cellBase := by omega
    have hb (j : Nat) : digit x.weight j + digit (encoded xs) j < cellBase := by
      rw [Hit.weight_at hx,ih hs]
      exact (Nat.add_le_add (x.atSlot_le _) (atSlot_bound _ _)).trans_lt hh
    change digit (x.weight + encoded xs) i = x.atSlot i + atSlot xs i
    rw [digit_sum hb,Hit.weight_at hx,ih hs]

def merge (a b : Nat × Nat) := (a.1+b.1,a.2+b.2)

def report (xs : List Hit) := (encoded xs,cost xs)

theorem merge_report (a b : List Hit) :
    merge (report a) (report b) = report (a ++ b) := by
  simp only [merge,report,encoded,cost,List.map_append,List.sum_append]

structure Processor where
  value : Packed
  total : Nat

def Processor.add (p : Processor) (h : Hit) (d : Nat) : Processor :=
  ⟨h.place p.value d,p.total+h.price⟩

def Processor.read (p : Processor) (d : Nat) := (flatten p.value d,p.total)

def scan (p : Processor) (d : Nat) : List Hit → Processor
  | [] => p
  | h::hs => scan (p.add h d) d hs

theorem scan_correct (p : Processor) (d : Nat) (hs : List Hit) :
    (scan p d hs).read d = merge (p.read d) (report hs) := by
  induction hs generalizing p with
  | nil => simp [report,scan,merge,encoded,cost]
  | cons h hs ih =>
    rw [scan,ih]
    simp only [Processor.read,Processor.add,Hit.place_spec,report,merge,encoded,cost,
      List.map_cons,List.sum_cons,Nat.add_assoc]

end StairVolumes
end

section
namespace StairVolumes

structure Span where
  lo : Nat
  hi : Nat
  slope : Nat
  width : Nat

namespace Span

def amount (a : Span) (x z : Nat) : Nat :=
  if a.lo ≤ z ∧ x < a.hi then
    a.width + a.slope*(min a.hi z - max a.lo x)
  else 0

def fee (a : Span) (U : Nat) : Nat := (a.width + U - 1) / U + 1

def incline (a : Span) (U t y : Nat) : Int :=
  if t ≤ y then ((a.slope*y : Nat) : Int) - ((U*(a.slope*t/U) : Nat) : Int) else 0

def mass (a : Span) (U y : Nat) : Int := a.incline U a.lo y - a.incline U a.hi y

def upper (a : Span) (U z : Nat) : Int :=
  a.mass U z + if a.lo ≤ z then ((U*a.fee U : Nat) : Int) else 0

def lower (a : Span) (U x : Nat) : Int :=
  a.mass U x + if a.hi ≤ x then ((U*a.fee U : Nat) : Int) else 0

theorem round_down (n : Nat) {U : Nat} (hU : 0 < U) :
    U*(n/U) ≤ n ∧ n < U*(n/U)+U := by
  have hm := Nat.mod_lt n hU
  have hd := Nat.mod_add_div n U
  omega

theorem round_up (a : Span) {U : Nat} (hU : 0 < U) :
    a.width + U ≤ U*a.fee U := by
  have h := round_down (a.width+U-1) hU
  rw [fee,Nat.mul_add,Nat.mul_one]
  omega

theorem amount_le (a : Span) {U x z : Nat}
    (hU : 0 < U) (ha : a.lo ≤ a.hi) (hx : x ≤ z) :
    (a.amount x z : Int) ≤ a.upper U z - a.lower U x := by
  unfold amount upper lower mass incline
  by_cases hz : a.lo ≤ z
  case neg =>
    have h₁ : ¬a.lo ≤ x := by omega
    have h₂ : ¬a.hi ≤ x := by omega
    have h₃ : ¬a.hi ≤ z := by omega
    simp [hz,h₁,h₂,h₃]
  by_cases hs : x < a.hi
  case neg =>
    have h₁ : a.lo ≤ x := by omega
    have h₂ : a.hi ≤ x := by omega
    have h₃ : a.hi ≤ z := by omega
    simp only [hz,h₁,h₂,h₃,hs,ite_true,and_false,ite_false]
    omega
  have ht : max a.lo x ≤ min a.hi z := by omega
  have hm := Nat.mul_le_mul_left a.slope ht
  have h₁ := round_down (a.slope*a.lo) hU
  have h₂ := round_down (a.slope*a.hi) hU
  have h₃ := a.round_up hU
  rw [ite_eq_left ⟨hz,hs⟩,Nat.mul_sub,ite_eq_left hz,ite_eq_right (Nat.not_le_of_lt hs)]
  by_cases hl : a.lo ≤ x
  · rw [max_eq_right hl] at hm ⊢
    by_cases hh : a.hi ≤ z
    · rw [min_eq_left hh] at hm ⊢
      simp only [hl,hh,hz,Nat.not_le_of_lt hs,ite_true,ite_false]
      omega
    · rw [min_eq_right (Nat.le_of_not_ge hh)] at hm ⊢
      simp only [hl,hh,hz,Nat.not_le_of_lt hs,ite_true,ite_false]
      omega
  · rw [max_eq_left (Nat.le_of_not_ge hl)] at hm ⊢
    by_cases hh : a.hi ≤ z
    · rw [min_eq_left hh] at hm ⊢
      simp only [hl,hh,hz,Nat.not_le_of_lt hs,ite_true,ite_false]
      omega
    · rw [min_eq_right (Nat.le_of_not_ge hh)] at hm ⊢
      simp only [hl,hh,hz,Nat.not_le_of_lt hs,ite_true,ite_false]
      omega

end Span

end StairVolumes
end

section
namespace StairVolumes

def clip (v m : Nat) := v % (1 <<< (bits*m))

def skip (v m : Nat) := v >>> (bits*m)

theorem digit_clip (v m i : Nat) :
    digit (clip v m) i = if i < 6*m then digit v i else 0 := by
  have e : 1 <<< (bits*m) = cellBase^(6*m) := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,cell_value,← pow_mul,← Nat.mul_assoc]
    rfl
  rw [clip,e,digit_div]
  split
  · rename_i hi
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ 6*m from hi)
    rw [hj,show i+1+j=i+(j+1) by omega,pow_add,Nat.mod_mul_right_div_self,
      pow_succ,Nat.mod_mul_left_mod,digit_div]
  · rename_i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [pow_add,← Nat.div_div_eq_div_mul,Nat.mod_div_self,Nat.zero_div,Nat.zero_mod]

theorem digit_skip (v m i : Nat) :
    digit (skip v m) i = digit v (6*m+i) := by
  rw [digit,skip,← Nat.shiftRight_add,digit,Nat.mul_add,← Nat.mul_assoc]
  rfl

def Slice (xs : List Hit) (j n v : Nat) : Prop :=
  ∀ i < 6*n, digit v i = atSlot xs (6*j+i)

theorem Slice.of_report {xs : List Hit} (hx : cost xs < cellBase) (n : Nat) :
    Slice xs 0 n (encoded xs) := by
  intro i _
  rw [decode hx,Nat.mul_zero,Nat.zero_add]

theorem Slice.split {xs : List Hit} {j m n v : Nat} (h : Slice xs j (m+n) v) :
    Slice xs j m (clip v m) ∧ Slice xs (j+m) n (skip v m) := by
  constructor
  · intro i hi
    rw [digit_clip,ite_eq_left hi,h i (by omega)]
  · intro i hi
    rw [digit_skip,h _ (by omega)]
    congr 1
    omega

def Hit.stock (a : Hit) (j d : Nat) :=
  if j ≤ a.index / 2 then a.atSlot (6*(a.index/2)+d) else 0

def stock (xs : List Hit) (j d : Nat) := (xs.map fun a => a.stock j d).sum

theorem stock_bound (xs : List Hit) (j d : Nat) : stock xs j d ≤ cost xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    change a.stock j d + stock xs j d ≤ a.price + cost xs
    refine Nat.add_le_add ?_ ih
    unfold Hit.stock
    split
    · exact a.atSlot_le _
    · exact Nat.zero_le _

theorem Hit.advance (a : Hit) (j d : Nat) (hd : d < 6) :
    a.atSlot (6*j+d) + a.stock (j+1) d = a.stock j d := by
  by_cases h : j = a.index/2
  · simp [h,stock]
  have hz : a.atSlot (6*j+d) = 0 := by
    unfold atSlot
    split_ifs <;> omega
  unfold stock
  rw [hz,Nat.zero_add]
  split_ifs <;> omega

theorem advance (xs : List Hit) (j d : Nat) (hd : d < 6) :
    atSlot xs (6*j+d) + stock xs (j+1) d = stock xs j d := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.atSlot (6*j+d) + atSlot xs (6*j+d) + (a.stock (j+1) d + stock xs (j+1) d) =
      a.stock j d + stock xs j d
    have ha := a.advance j d hd
    omega

def Totals (xs : List Hit) (j v : Nat) : Prop :=
  ∀ d < 6, digit v d = stock xs j d

theorem Totals.head {xs : List Hit} {j : Nat} (h : ∀ a ∈ xs, a.index / 2 < j) :
    Totals xs j 0 := by
  intro d _
  rw [digit_zero]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have hb := ih (fun b h' => h b (by simp [h']))
    change 0 = a.stock j d + stock xs j d
    rw [Hit.stock,ite_eq_right (Nat.not_le_of_lt ha),← hb]

theorem Totals.advance {xs : List Hit} {j v n : Nat}
    (hx : cost xs < cellBase) (h : Totals xs (j+1) v) (h₁ : Slice xs j 1 n) :
    Totals xs j (clip n 1 + v) := by
  have hv (d : Nat) : digit (clip n 1) d + digit v d < cellBase := by
    rw [digit_clip]
    split
    · rename_i hd
      rw [h₁ d hd,h d hd,StairVolumes.advance xs j d hd]
      exact (stock_bound xs _ _).trans_lt hx
    · rw [Nat.zero_add]
      exact digit_bound _ _
  intro d hd
  rw [digit_sum hv,digit_clip,ite_eq_left hd,h₁ d hd,h d hd,StairVolumes.advance xs j d hd]

end StairVolumes
end

section
namespace StairVolumes

def projection (q : Nat → Nat) (U z d : Nat) : Int :=
  ((q 0*z : Nat) : Int) - ((q 3*z : Nat) : Int) +
    ((U*q 4 : Nat) : Int) - ((U*q 1 : Nat) : Int) + ((U*q d : Nat) : Int)

theorem projection_add (q r : Nat → Nat) (U z d : Nat) :
    projection (fun k => q k + r k) U z d = projection q U z d + projection r U z d := by
  simp only [projection,Nat.add_mul,Nat.mul_add]
  omega

theorem projection_cons (h : Hit) (hs : List Hit) (j U z d : Nat) :
    projection (stock (h::hs) j) U z d =
      projection (h.stock j) U z d + projection (stock hs j) U z d :=
  projection_add _ _ _ _ _

theorem Totals.read {xs : List Hit} {j v : Nat} (h : Totals xs j v) (U z d : Nat)
    (hd : d < 6) :
    projection (digit v) U z d = projection (stock xs j) U z d := by
  simp only [projection,h 0 (by decide),h 1 (by decide),h 3 (by decide),h 4 (by decide),h d hd]

def Located (b : Nat → Nat) (x j : Nat) := x ≤ b j ∧ b (j+1) < x

def Falling (b : Nat → Nat) := ∀ i j, i ≤ j → b j ≤ b i

theorem Located.test {b : Nat → Nat} {x j : Nat} (h : Located b x j) (hb : Falling b)
    (i : Nat) : i ≤ j ↔ x ≤ b i := by
  constructor
  · exact fun hi => h.1.trans (hb _ _ hi)
  · intro hx
    by_contra hi
    exact (Nat.not_lt_of_le (hx.trans (hb (j+1) i (by omega)))) h.2

structure Trace where
  item : Span
  first : Nat
  last : Nat

namespace Trace

def valid (t : Trace) (b : Nat → Nat) (n : Nat) : Prop :=
  t.item.lo ≤ t.item.hi ∧ Located b t.item.lo t.first ∧ Located b t.item.hi t.last ∧
    t.first < n ∧ t.last < n

def enter (t : Trace) (U : Nat) : Hit :=
  ⟨2*t.first,t.item.slope,t.item.slope*t.item.lo/U,t.item.fee U⟩

def exit (t : Trace) (U : Nat) : Hit :=
  ⟨2*t.last+1,t.item.slope,t.item.slope*t.item.hi/U,t.item.fee U⟩

def hits (U : Nat) (t : Trace) : List Hit := [t.enter U,t.exit U]

theorem enter_stock (t : Trace) {b : Nat → Nat} {n : Nat}
    (h : t.valid b n) (hb : Falling b) (U i : Nat) :
    (t.enter U).stock i =
      fun d => if t.item.lo ≤ b i then
        if d = 0 then t.item.slope else if d = 1 then t.item.slope*t.item.lo/U
        else if d = 2 then t.item.fee U else 0
      else 0 := by
  funext d
  have hq := h.2.1.test hb i
  simp only [Hit.stock,Hit.atSlot,enter,show 2*t.first/2=t.first by omega,hq]
  split_ifs <;> omega

theorem exit_stock (t : Trace) {b : Nat → Nat} {n : Nat}
    (h : t.valid b n) (hb : Falling b) (U i : Nat) :
    (t.exit U).stock i =
      fun d => if t.item.hi ≤ b i then
        if d = 3 then t.item.slope else if d = 4 then t.item.slope*t.item.hi/U
        else if d = 5 then t.item.fee U else 0
      else 0 := by
  funext d
  have hq := h.2.2.1.test hb i
  simp only [Hit.stock,Hit.atSlot,exit,show (2*t.last+1)/2=t.last by omega,hq]
  split_ifs <;> omega

theorem enter_exit (t : Trace) {b : Nat → Nat} {n : Nat}
    (h : t.valid b n) (hb : Falling b) (U i : Nat) :
    projection ((t.enter U).stock i) U (b i) 2 + projection ((t.exit U).stock i) U (b i) 2 =
      t.item.upper U (b i) ∧
    projection ((t.enter U).stock i) U (b i) 5 + projection ((t.exit U).stock i) U (b i) 5 =
      t.item.lower U (b i) := by
  rw [t.enter_stock h hb,t.exit_stock h hb]
  by_cases hp : t.item.lo ≤ b i <;> by_cases hq : t.item.hi ≤ b i <;>
    simp [projection,Span.upper,Span.lower,Span.mass,Span.incline,hp,hq] <;> omega

end Trace

def spikes (U : Nat) (xs : List Trace) := xs.flatMap (Trace.hits U)

def totalCharge (xs : List Trace) (x z : Nat) : Nat :=
  (xs.map fun a => a.item.amount x z).sum

def Valid (xs : List Trace) (b : Nat → Nat) (n : Nat) :=
  ∀ a ∈ xs, a.valid b n

theorem Valid.bounded {xs : List Trace} {b : Nat → Nat} {n : Nat} (h : Valid xs b n)
    (U : Nat) : ∀ a ∈ spikes U xs, a.index / 2 < n := by
  intro a ha
  obtain ⟨t,ht,hmem⟩ := List.mem_flatMap.mp ha
  have hi := (h t ht).2.2.2
  simp only [Trace.hits,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with (rfl|rfl) <;> simp only [Trace.enter,Trace.exit] <;> omega

theorem charge_le_stock {xs : List Trace} {b : Nat → Nat} {U n : Nat}
    (h : Valid xs b n) (hb : Falling b) (hu : 0 < U) {j k : Nat} (hjk : j ≤ k) :
    (totalCharge xs (b k) (b j) : Int) ≤
      projection (stock (spikes U xs) j) U (b j) 2 -
      projection (stock (spikes U xs) k) U (b k) 5 := by
  induction xs with
  | nil => simp [totalCharge,projection,spikes,stock]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (fun t ht => h t (by simp [ht]))
    have hp := a.item.amount_le hu ha.1 (hb j k hjk)
    have hh := (a.enter_exit ha hb U j).1
    have hl := (a.enter_exit ha hb U k).2
    change ((a.item.amount (b k) (b j)+totalCharge xs (b k) (b j) : Nat) : Int) ≤
      projection (stock (a.enter U :: a.exit U :: spikes U xs) j) U (b j) 2 -
      projection (stock (a.enter U :: a.exit U :: spikes U xs) k) U (b k) 5
    rw [projection_cons,projection_cons,projection_cons,projection_cons]
    omega

theorem charge_le_prefix {xs : List Trace} {b : Nat → Nat} {U n j k v w : Nat}
    (h : Valid xs b n) (hb : Falling b) (hu : 0 < U) (hjk : j ≤ k)
    (hv : Totals (spikes U xs) j v) (hw : Totals (spikes U xs) k w) :
    (totalCharge xs (b k) (b j) : Int) ≤
      projection (digit v) U (b j) 2 - projection (digit w) U (b k) 5 := by
  rw [hv.read _ _ _ (by decide),hw.read _ _ _ (by decide)]
  exact charge_le_stock h hb hu hjk

end StairVolumes
end

section
namespace StairVolumes

def bill (v w U x z : Nat) : Nat :=
  (digit v 0*z + U*(digit v 4 + digit v 2 + digit w 1) + digit w 3*x) -
    (digit v 3*z + U*(digit w 4 + digit w 5 + digit v 1) + digit w 0*x)

theorem bill_ge (v w U x z : Nat) :
    projection (digit v) U z 2 - projection (digit w) U x 5 ≤ (bill v w U x z : Int) := by
  simp only [projection,bill,Nat.mul_add]
  omega

structure Gauge where
  b : Nat → Nat
  unit : Nat
  width : Nat
  base : Nat
  limit : Nat → Nat

structure Meter where
  left : Nat
  right : Nat
  ok : Bool

namespace Gauge

def trace (g : Gauge) (xs : List Trace) := spikes g.unit xs

def Safe (g : Gauge) (xs : List Trace) (n : Nat) : Prop :=
  Falling g.b ∧ 0 < g.unit ∧ Valid xs g.b n ∧ cost (g.trace xs) < cellBase

def Good (g : Gauge) (xs : List Trace) (i : Nat) : Prop :=
  totalCharge xs (g.b (i+g.width)) (g.b i) * (i+g.base) ≤ g.limit i

def Ready (g : Gauge) (xs : List Trace) (j : Nat) (p : Meter) : Prop :=
  Totals (g.trace xs) j p.left ∧ Totals (g.trace xs) (j+g.width) p.right

def gate (g : Gauge) (i v w : Nat) : Bool :=
  decide (bill v w g.unit (g.b (i+g.width)) (g.b i) * (i+g.base) ≤ g.limit i)

theorem gate_spec {g : Gauge} {xs : List Trace} {n i : Nat} {p : Meter}
    (hs : g.Safe xs n) (hr : g.Ready xs i p) (h : g.gate i p.left p.right = true) :
    g.Good xs i := by
  have hv := charge_le_prefix hs.2.2.1 hs.1 hs.2.1 (Nat.le_add_right _ _) hr.1 hr.2
  have hh := hv.trans (bill_ge _ _ _ _ _)
  exact (Nat.mul_le_mul_right _ (Int.ofNat_le.mp hh)).trans (of_decide_eq_true h)

def one (g : Gauge) (i x y : Nat) (p : Meter) : Meter :=
  let v := clip x 1 + p.left
  let w := clip y 1 + p.right
  ⟨v,w,p.ok && g.gate i v w⟩

theorem one_spec {g : Gauge} {xs : List Trace} {n j x y : Nat} {p : Meter}
    (hs : g.Safe xs n) (hr : g.Ready xs (j+1) p)
    (hx : Slice (g.trace xs) j 1 x) (hy : Slice (g.trace xs) (j+g.width) 1 y) :
    g.Ready xs j (g.one j x y p) ∧
    ((g.one j x y p).ok = true → p.ok = true ∧ g.Good xs j) := by
  have hv := hr.1.advance hs.2.2.2 hx
  have hm := hr.2
  rw [show j+1+g.width=j+g.width+1 by omega] at hm
  have hw := hm.advance hs.2.2.2 hy
  have h : g.Ready xs j (g.one j x y p) := ⟨hv,hw⟩
  refine ⟨h,fun a => ?_⟩
  exact ⟨(Bool.and_eq_true_iff.mp a).1,gate_spec hs h (Bool.and_eq_true_iff.mp a).2⟩

def depthLength (d : Nat) := 1 <<< d

theorem depth_double (d : Nat) : depthLength (d+1) = depthLength d + depthLength d := by
  rw [depthLength,depthLength,Nat.shiftLeft_add,Nat.shiftLeft_eq,pow_one,Nat.mul_two]

def run (g : Gauge) (j x y : Nat) (p : Meter) : Nat → Meter
  | 0 => g.one j x y p
  | d+1 =>
    let m := depthLength d
    let u := run g (j+m) (skip x m) (skip y m) p d
    run g j (clip x m) (clip y m) u d

theorem run_spec {g : Gauge} {xs : List Trace} {n j x y : Nat} {p : Meter}
    (hs : g.Safe xs n) (d : Nat)
    (hr : g.Ready xs (j+depthLength d) p)
    (hx : Slice (g.trace xs) j (depthLength d) x)
    (hy : Slice (g.trace xs) (j+g.width) (depthLength d) y) :
    g.Ready xs j (g.run j x y p d) ∧
    ((g.run j x y p d).ok = true → p.ok = true ∧
      ∀ i, j ≤ i → i < j+depthLength d → g.Good xs i) := by
  induction d generalizing j x y p with
  | zero =>
    have h := one_spec hs hr hx hy
    refine ⟨h.1,fun he => ⟨(h.2 he).1,fun i h₁ h₂ => ?_⟩⟩
    change i < j+1 at h₂
    exact (show i = j by omega).symm ▸ (h.2 he).2
  | succ d ih =>
    rw [depth_double] at hr hx hy ⊢
    rw [← Nat.add_assoc] at hr
    have hv := hx.split
    have hw := hy.split
    have hm := hw.2
    rw [show j+g.width+depthLength d=j+depthLength d+g.width by omega] at hm
    have hh := ih hr hv.2 hm
    have hl := ih hh.1 hv.1 hw.1
    rw [run]
    refine ⟨hl.1,fun he => ?_⟩
    have h₁ := hl.2 he
    have h₂ := hh.2 h₁.1
    refine ⟨h₂.1,fun i hi hi' => ?_⟩
    by_cases h : i < j+depthLength d
    · exact h₁.2 i hi h
    · exact h₂.2 i (by omega) (by omega)

def fresh : Meter := ⟨0,0,true⟩

def passes (g : Gauge) (v d : Nat) := (g.run 0 v (skip v g.width) fresh d).ok

theorem passes_spec {g : Gauge} {xs : List Trace} {d : Nat}
    (hs : g.Safe xs (depthLength d))
    (hc : g.passes (encoded (g.trace xs)) d = true) :
    ∀ i, g.Good xs i := by
  have hv := hs.2.2.1.bounded g.unit
  have hr : g.Ready xs (0+depthLength d) fresh := by
    simp only [Nat.zero_add]
    exact ⟨Totals.head hv,Totals.head (fun a ha => (hv a ha).trans_le (Nat.le_add_right _ _))⟩
  have hx := Slice.of_report hs.2.2.2 (depthLength d)
  have hy := (Slice.of_report hs.2.2.2 (g.width+depthLength d)).split.2
  have hh := (run_spec hs d hr hx hy).2 hc
  intro i
  by_cases hi : i < depthLength d
  · exact hh.2 i (Nat.zero_le _) (by omega)
  · have hz : totalCharge xs (g.b (i+g.width)) (g.b i) = 0 := by
      have hp := hs.2.2.1
      have hf := hs.1
      clear hr hx hy hh hs hv hc
      induction xs with
      | nil => rfl
      | cons t xs ih =>
        have hm := hp t (by simp)
        have hnot : ¬t.item.lo ≤ g.b i := by
          intro h
          have he := (hm.2.1.test hf i).mpr h
          have hlt := hm.2.2.2.1
          omega
        change t.item.amount _ _ + totalCharge xs _ _ = 0
        rw [ih (fun a ha => hp a (by simp [ha])),Span.amount,ite_eq_right (fun h => hnot h.1)]
    rw [Good,hz,Nat.zero_mul]
    exact Nat.zero_le _

end Gauge

end StairVolumes
end

section
namespace StairVolumes.Cubic

def input := 1 <<< 88
def resolution : Nat := 1 <<< 46
def corner := input*18500^3/125000000
def cut (i : Nat) := corner / (i+18500)^3
def factor (j : Nat) :=
  if j < 48000 then 870 else if j < 60000 then 868 else if j < 69000 then 864 else 850
def limit (i : Nat) := input*factor (i+18500)*3*20/1000
def window : Gauge := ⟨cut,resolution,20,18519,limit⟩
def size := Gauge.depthLength 17

theorem cut_formula (i : Nat) : cut i = input*18500^3/(125000000*(i+18500)^3) := by
  exact Nat.div_div_eq_div_mul (input*18500^3) 125000000 ((i+18500)^3)

theorem cut_falling : Falling cut := by
  intro i j h
  exact Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.add_le_add_right h 18500) 3)
    (pow_pos (by omega) _)

theorem cut_ge {x : Nat} (hx : 0 < x) (i : Nat) :
    x ≤ cut i ↔ (i+18500)^3 ≤ corner / x := by
  rw [cut,Nat.le_div_iff_mul_le (pow_pos (by omega) _),Nat.le_div_iff_mul_le hx,Nat.mul_comm x]

/-- The guesses are not trusted. Every result is checked against two consecutive cubes. -/
def guesses : Nat :=
  0x7ff57fe07fcb7fb57fa07f8a7f757f5f7f4a7f347f1e7f097ef37edd7ec87eb27e9c7e867e707e5b7e457e2f7e197e037ded7dd77dc17dab7d947d7e7d687d527d3b7d257d0f7cf87ce27ccc7cb57c9f7c887c727c5b7c447c2e7c177c007bea7bd37bbc7ba57b8e7b777b607b497b327b1b7b047aed7ad67abf7aa87a907a797a627a4a7a337a1c7a0479ed79d579be79a6798e7977795f7947792f7918790078e878d078b878a078887870785878407827780f77f777df77c677ae7795777d7764774c7733771b770276e976d176b8769f7686766d7654763b7622760975f075d775be75a5758b75727559753f7526750c74f374d974c074a6748c74727459743f7425740b73f173d773bd73a37389736e7354733a731f730572eb72d072b6729b72807266724b7230721571fa71e071c571aa718e71737158713d7122710670eb70cf70b47098707d70617045702a700e6ff26fd66fba6f9e6f826f666f4a6f2d6f116ef56ed86ebc6e9f6e836e666e496e2d6e106df36dd66db96d9c6d7f6d626d446d276d0a6cec6ccf6cb16c946c766c586c3a6c1d6bff6be16bc36ba46b866b686b4a6b2b6b0d6aee6ad06ab16a926a736a546a366a1769f769d869b9699a697a695b693b691c68fc68dc68bd689d687d685d683c681c67fc67dc67bb679b677a67596739671866f766d666b5669466726651662f660e65ec65cb65a9658765656543652164ff64dc64ba649764756452642f640d63ea63c763a36380635d6339631662f262ce62ab62876262623e621a61f661d161ad61886163613e611960f460cf60a96084605e603960135fed5fc75fa15f7b5f545f2e5f075ee05eb95e925e6b5e445e1c5df55dcd5da55d7e5d565d2d5d055cdd5cb45c8b5c625c395c105be75bbd5b945b6a5b405b165aec5ac15a975a6c5a415a1659eb59c059955969593d591158e558b9588c58605833580657d857ab577d5750572256f456c5569756685639560a55db55ab557b554c551b54eb54ba548a5459542753f653c453925360532e52fb52c852955262522e51fa51c65192515d512850f350bd50885052501b4fe54fae4f774f3f4f074ecf4e974e5e4e254deb4db24d784d3d4d024cc74c8c4c504c144bd74b9a4b5d4b1f4ae14aa34a644a2449e449a44964492248e1489f485c481947d64792474d470846c3467d463645ef45a7455f451644cc4482443743ec43a04353430642b74269421941c84177412540d3407f402b

def improve (y r : Nat) :=
  Nat.div (Nat.add (Nat.mul 2 r) (Nat.div y (Nat.mul r r))) 3

def rough (y : Nat) : Nat :=
  let d := bif Nat.ble 281474976710656 y then 2 else bif Nat.ble 35184372088832 y then 1 else 0
  let j := Nat.shiftRight y (Nat.add 36 (Nat.mul 3 d))
  let a := Nat.shiftLeft (Nat.mod (Nat.shiftRight guesses (Nat.mul 16 (Nat.sub j 64))) 65536) d
  let b := improve y a
  bif Nat.ble (Nat.mul b (Nat.mul b b)) y then b else Nat.sub b 1

def locate (x : Nat) : Nat :=
  let y := Nat.div corner x
  let r := rough y
  bif Nat.ble 18500 r &&
      (Nat.ble (Nat.pow r 3) y && Nat.ble (Nat.add y 1) (Nat.pow (Nat.add r 1) 3)) then
    Nat.sub r 18500 else size

theorem locate_valid {x : Nat} (hx : 0 < x) (h : locate x < size) :
    Located cut x (locate x) := by
  simp only [locate,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq] at h ⊢
  generalize rough (Nat.div corner x) = r at *
  split at h
  · rename_i ht
    rw [ite_eq_left ht]
    change 18500 ≤ r ∧ r^3 ≤ corner/x ∧ corner/x < (r+1)^3 at ht
    change x ≤ cut (r-18500) ∧ cut (r-18500+1) < x
    constructor
    · rw [cut_ge hx,Nat.sub_add_cancel ht.1]
      exact ht.2.1
    · by_contra hle
      have hf := (cut_ge hx (r-18500+1)).mp (Nat.le_of_not_gt hle)
      rw [show r-18500+1+18500=r+1 by omega] at hf
      exact Nat.not_lt_of_le hf ht.2.2
  · omega

def encode (a : Span) : Trace := ⟨a,locate a.lo,locate a.hi⟩

def good (a : Span) : Bool :=
  Nat.ble 1 a.lo && (Nat.ble a.lo a.hi &&
    (Nat.ble (Nat.add (encode a).first 1) size && Nat.ble (Nat.add (encode a).last 1) size))

theorem encode_valid {a : Span} (h : good a = true) : (encode a).valid cut size := by
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨h.2.1,locate_valid h.1 h.2.2.1,locate_valid (h.1.trans h.2.1) h.2.2.2,h.2.2⟩

def spikesOf (xs : List Span) := spikes resolution (xs.map encode)

def due (xs : List Span) (j : Nat) := (xs.map fun a => a.amount (cut (j+20)) (cut j)).sum

theorem verified {xs : List Span} (hx : ∀ a ∈ xs, good a = true)
    (hcost : cost (spikesOf xs) < cellBase)
    (h : window.passes (encoded (spikesOf xs)) 17 = true) (j : Nat) :
    due xs j * (j+18519) ≤ limit j := by
  have hv : Valid (xs.map encode) cut size := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact encode_valid (hx u hu)
  have hs : window.Safe (xs.map encode) (Gauge.depthLength 17) :=
    ⟨cut_falling,by decide,hv,hcost⟩
  have hp := Gauge.passes_spec hs h j
  simpa only [Gauge.Good,window,totalCharge, List.map_map,Function.comp_def,encode,due] using hp

end StairVolumes.Cubic
end

section
namespace StairVolumes

deriving instance DecidableEq for Meter

def slab (v j d : Nat) := clip (skip v j) (Gauge.depthLength d)

theorem slab_spec {xs : List Hit} (hc : cost xs < cellBase) (j d : Nat) :
    Slice xs j (Gauge.depthLength d) (slab (encoded xs) j d) := by
  have h := (Slice.of_report hc (j + Gauge.depthLength d)).split.2
  rw [Nat.zero_add] at h
  intro i hi
  rw [slab,digit_clip,ite_eq_left hi]
  exact h i hi

namespace Gauge

def part (g : Gauge) (v j d : Nat) (p : Meter) :=
  g.run j (slab v j d) (slab v (j+g.width) d) p d

def Tracks (g : Gauge) (v n i : Nat) (p : Meter) : Prop :=
  ∀ xs, g.Safe xs n → encoded (g.trace xs) = v →
    g.Ready xs i p ∧ ∀ j, i ≤ j → g.Good xs j

theorem above {g : Gauge} {xs : List Trace} {n i : Nat}
    (hs : g.Safe xs n) (hi : n ≤ i) : g.Good xs i := by
  have hz : totalCharge xs (g.b (i+g.width)) (g.b i) = 0 := by
    have hp := hs.2.2.1
    have hf := hs.1
    clear hs
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      have hm := hp t (by simp)
      have hnot : ¬t.item.lo ≤ g.b i := by
        intro h
        have he := (hm.2.1.test hf i).mpr h
        have hlt := hm.2.2.2.1
        omega
      change t.item.amount _ _ + totalCharge xs _ _ = 0
      rw [ih (fun a ha => hp a (by simp [ha])),Span.amount,ite_eq_right (fun h => hnot h.1)]
  rw [Good,hz,Nat.zero_mul]
  exact Nat.zero_le _

theorem beginAt (g : Gauge) (v n : Nat) : g.Tracks v n n fresh := by
  intro xs hs _
  have hv := hs.2.2.1.bounded g.unit
  exact ⟨⟨Totals.head hv,Totals.head (fun a ha => (hv a ha).trans_le (Nat.le_add_right _ _))⟩,
    fun _ h => above hs h⟩

theorem track {g : Gauge} {v n i d a b : Nat} {p : Meter}
    (ht : g.Tracks v n (i+depthLength d) p)
    (he : g.part v i d p = ⟨a,b,true⟩) :
    g.Tracks v n i ⟨a,b,true⟩ := by
  intro xs hs hv
  have hr := ht xs hs hv
  have h := run_spec hs d hr.1 (slab_spec hs.2.2.2 i d) (slab_spec hs.2.2.2 (i+g.width) d)
  rw [hv] at h
  unfold part at he
  rw [he] at h
  refine ⟨h.1,fun j hj => ?_⟩
  by_cases hn : j < i+depthLength d
  · exact (h.2 rfl).2 j hj hn
  · exact hr.2 j (Nat.le_of_not_gt hn)

end Gauge

namespace Cubic

theorem checked {xs : List Span} {v : Nat} {p : Meter} (hx : ∀ a ∈ xs, good a = true)
    (hcost : cost (spikesOf xs) < cellBase) (he : encoded (spikesOf xs) = v)
    (h : window.Tracks v size 0 p) (j : Nat) :
    due xs j * (j+18519) ≤ limit j := by
  have hv : Valid (xs.map encode) cut size := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact encode_valid (hx u hu)
  have hs : window.Safe (xs.map encode) size := ⟨cut_falling,by decide,hv,hcost⟩
  have hp := (h _ hs he).2 j (Nat.zero_le _)
  simpa only [Gauge.Good,window,totalCharge,List.map_map,Function.comp_def,encode,due] using hp

end Cubic

end StairVolumes
end

section
namespace ReciprocalSeed.Bridge

open Finset ReciprocalStrips.Spacing

structure Panel where
  a : Nat
  c : Nat
  r : Nat
  H : Interval

namespace Panel

def ticket (p : Panel) : Ticket := .panel p.a p.c p.r p.H

def A (p : Panel) := p.a+p.r-1
def B (p : Panel) := p.a+p.c*p.r

def low (p : Panel) := (cap p.a p.r p.H).h.lo
def high (p : Panel) := (cap (p.a+(p.c-1)*p.r) p.r p.H).h.hi
def startHigh (p : Panel) := (cap p.a p.r p.H).h.hi
def allowance (p : Panel) := (enclose 1 p.A).hi
def slope (p : Panel) := (p.B*p.B-1)/(p.A*p.r*p.r)+1
def event (p : Panel) : StairVolumes.Span :=
  ⟨p.low-1,p.high,p.slope,p.allowance+p.slope⟩

def valid (p : Panel) := 0 < p.a ∧ 0 < p.c ∧ 0 < p.r ∧ 0 < p.low

noncomputable section

def tall (p : Panel) (Y : ℝ) (i : Nat) := Y-stack p.a p.r i

def wide (p : Panel) (i : Nat) := (Shape.tile (p.a+i*p.r+p.r-1)).w

variable {p : Panel} {Y : ℝ}

theorem tall_gap (p : Panel) (Y : ℝ) (i : Nat) :
    p.tall Y i = gap (fun _ => Y) (p.a+1) p.r p.r i := by
  unfold tall gap stack
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [Shape.tile,Nat.cast_add,Nat.cast_mul]
  ring

theorem tall_mono (p : Panel) (Y : ℝ) : Monotone (p.tall Y) := by
  intro i j hij
  apply sub_le_sub_left
  apply sum_le_sum
  intro k _
  exact tile_h_anti (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _) _)

theorem valid.A_pos (hp : p.valid) : 0 < p.A := by
  unfold Panel.valid at hp
  unfold A
  omega

theorem valid.B_pos (hp : p.valid) : 0 < p.B := Nat.add_pos_left hp.1 _

theorem stack_fits (hp : p.valid) (hy : p.H.holds Y) (i : Nat) : stack p.a p.r i ≤ Y := by
  have hm := stack_holds (a:=p.a) hp.2.2.1 0
  simp only [Nat.zero_mul,Nat.add_zero] at hm
  have hk := hp.2.2.2
  change 0 < p.H.lo-(harmonic (p.a+1) p.r 1).hi at hk
  have hf := scaled_bound hm.2 (show (harmonic (p.a+1) p.r 1).hi < p.H.lo by omega) hy.1
  have ht := p.tall_mono Y (Nat.zero_le i)
  exact (sub_nonneg.mp ((sub_nonneg.mpr hf).trans ht))

theorem holds (hp : p.valid) (hy : p.H.holds Y) (i : Nat) :
    (cap (p.a+i*p.r) p.r p.H).h.holds (p.tall Y i) :=
  hy.sub_le (stack_holds hp.2.2.1 i) (stack_fits hp hy i)

theorem within (hp : p.valid) (hy : p.H.holds Y) {i : Nat} (hi : i < p.c) :
    (p.low : ℝ) ≤ quantum * p.tall Y i ∧ quantum * p.tall Y i ≤ (p.high : ℝ) := by
  have ha := (holds hp hy 0).1
  simp only [Nat.zero_mul,Nat.add_zero] at ha
  refine ⟨ha.trans (mul_le_mul_of_nonneg_left (p.tall_mono Y (Nat.zero_le i)) quantum_pos.le),?_⟩
  exact (mul_le_mul_of_nonneg_left (p.tall_mono Y (show i ≤ p.c-1 by omega))
    quantum_pos.le).trans (holds hp hy (p.c-1)).2

theorem width_bound (hp : p.valid) (i : Nat) :
    p.wide i ≤ 1/(p.A : ℝ) := by
  exact tile_w_anti hp.A_pos (by unfold A; omega)

theorem bottom_bound (_hp : p.valid) {i : Nat} (hi : i < p.c) {k : Nat} (hk : k < p.r) :
    1/(p.B : ℝ) ≤ 1/((p.a:ℝ)+1+p.r*i+k) := by
  apply one_div_le_one_div_of_le (by positivity)
  have h := Nat.mul_le_mul_right p.r (show i+1 ≤ p.c from hi)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm i] at h
  have hw : p.a+1+p.r*i+k ≤ p.B := by unfold B; omega
  exact_mod_cast hw

theorem slope_ge (hp : p.valid) :
    (p.B:ℝ)^2/((p.A:ℝ)*p.r*p.r) ≤ p.slope := by
  have hd : 0 < p.A*p.r*p.r := Nat.mul_pos (Nat.mul_pos hp.A_pos hp.2.2.1) hp.2.2.1
  have hm := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((p.B*p.B-1)/(p.A*p.r*p.r)))
  have he : p.B*p.B ≤ p.slope*(p.A*p.r*p.r) := by
    unfold slope
    rw [Nat.succ_eq_add_one] at hm
    omega
  have hv : (0:ℝ) < (p.A:ℝ)*p.r*p.r := by exact_mod_cast hd
  rw [div_le_iff₀ hv,sq]
  exact_mod_cast he

theorem allowance_ge (hp : p.valid) : (quantum:ℝ)*(1/(p.A : ℝ)) ≤ p.allowance := by
  simpa only [Nat.cast_one,allowance] using (enclose_holds 1 hp.A_pos).2

end
end Panel
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open Finset ReciprocalStrips.Spacing

def ceilRatio (n d : Nat) := (n+d-1)/d

theorem ceilRatio_bound (n : Nat) {d : Nat} (hd : 0 < d) :
    n ≤ ceilRatio n d*d := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n+d-1)/d))
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at h
  unfold ceilRatio
  omega

theorem ceilRatio_ge (n : Nat) {d : Nat} (hd : 0 < d) : (n:ℝ)/d ≤ ceilRatio n d := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast ceilRatio_bound n hd

namespace Panel

def meanNumerator (p : Panel) :=
  p.c*((p.startHigh+p.high)*p.a + (p.high-p.startHigh)*p.r*p.c)

def mean (p : Panel) :=
  if p.r*p.c ≤ p.a then min (p.c*p.high) (ceilRatio p.meanNumerator (2*p.a))
  else p.c*p.high

noncomputable section

variable {p : Panel} {Y : ℝ}

theorem rough_total (hp : p.valid) (hy : p.H.holds Y) :
    (quantum:ℝ)*(∑ i ∈ range p.c, p.tall Y i) ≤ ((p.c*p.high : Nat):ℝ) := by
  have h := sum_le_sum (s:=range p.c) (fun i hi => (within hp hy (mem_range.mp hi)).2)
  rw [← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul,← Nat.cast_mul] at h
  exact h

theorem mean_raw (hp : p.valid) (hy : p.H.holds Y) (he : p.r*p.c ≤ p.a) :
    (quantum:ℝ)*(∑ i ∈ range p.c, p.tall Y i) ≤
      ((p.meanNumerator : Nat):ℝ)/((2*p.a:Nat):ℝ) := by
  have hq := quantum_pos
  have ha : (0:ℝ)<p.a := Nat.cast_pos.mpr hp.1
  have hc : (0:ℝ)<p.c := Nat.cast_pos.mpr hp.2.1
  have hr : (0:ℝ)<p.r := Nat.cast_pos.mpr hp.2.2.1
  let E : ℝ := (p.r:ℝ)*p.c/p.a
  have hE : (p.r:ℝ)*((p.c:ℝ)-1) ≤ E*((p.a:ℝ)+1) := by
    unfold E
    field_simp
    nlinarith only [mul_nonneg hr.le hc.le,mul_nonneg hr.le ha.le]
  have hE' : E ≤ 1 := by
    unfold E
    rw [div_le_iff₀ ha,one_mul]
    exact_mod_cast he
  have h₀ : gap (fun _ => Y) ((p.a:ℝ)+1) p.r p.r 0 ≤ p.startHigh/(quantum:ℝ) := by
    rw [← tall_gap,le_div_iff₀ hq,mul_comm]
    simpa only [startHigh,Nat.zero_mul,Nat.add_zero] using (holds hp hy 0).2
  have h₁ : gap (fun _ => Y) ((p.a:ℝ)+1) p.r p.r (p.c-1) ≤ p.high/(quantum:ℝ) := by
    rw [← tall_gap,le_div_iff₀ hq,mul_comm]
    exact (holds hp hy (p.c-1)).2
  have hx := gap_mean (by positivity) hr.le hp.2.1 hE hE' h₀ h₁ (p.tall Y)
    (fun i _ => (p.tall_gap Y i).le)
  refine (mul_le_mul_of_nonneg_left hx hq.le).trans ?_
  calc
    _ = (p.c:ℝ)*(((p.startHigh:ℝ)+p.high)*p.a +
          ((p.high:ℝ)-p.startHigh)*p.r*p.c)/(2*p.a) := by
        unfold E
        field_simp
    _ ≤ _ := by
      simp only [meanNumerator,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      have hu : (p.high:ℝ)-p.startHigh ≤ ((p.high-p.startHigh:Nat):ℝ) := by
        rcases le_total p.startHigh p.high with h|h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
          exact sub_nonpos.mpr (Nat.cast_le.mpr h)
      gcongr

theorem mean_total (hp : p.valid) (hy : p.H.holds Y) :
    (quantum:ℝ)*(∑ i ∈ range p.c, p.tall Y i) ≤ (p.mean:ℝ) := by
  unfold mean
  split
  · rename_i he
    rw [Nat.cast_min]
    exact le_min (rough_total hp hy)
      ((mean_raw hp hy he).trans (ceilRatio_ge _ (Nat.mul_pos (by decide) hp.1)))
  · exact rough_total hp hy

end
end Panel
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge.Panel

open Finset ReciprocalStrips.Spacing
noncomputable section

variable {p : Panel} {Y : ℝ} {s : Finset Nat}

theorem scaled_window (hp : p.valid) (hs : ∀ i ∈ s, i < p.c)
    {m n : Nat} (hm : m ≤ n)
    (hw : ∀ i ∈ s, (m:ℝ) ≤ quantum*p.tall Y i ∧ quantum*p.tall Y i ≤ (n:ℝ)+1) :
    (quantum:ℝ)*(∑ i ∈ s, p.wide i) ≤ p.allowance+(p.slope:ℝ)*((n:ℝ)+1-m) := by
  have hq := quantum_pos
  have ht : (m:ℝ) ≤ n := Nat.cast_le.mpr hm
  have hv : (m:ℝ) / quantum ≤ ((n:ℝ)+1)/quantum :=
    div_le_div_of_nonneg_right (by linarith only [ht]) hq.le
  have hr : (0:ℝ) < p.r := Nat.cast_pos.mpr hp.2.2.1
  have hA : (0:ℝ) < p.A := Nat.cast_pos.mpr hp.A_pos
  have hB : (0:ℝ) < p.B := Nat.cast_pos.mpr hp.B_pos
  have h := gap_window s (fun _ => Y) p.wide (W:=1/(p.A:ℝ)) (a:=(p.a:ℝ)+1)
    (d:=p.r) (r:=p.r) (b:=1/(p.B:ℝ)) hv (by positivity) (by positivity) hr (by positivity)
    hp.2.2.1 (fun _ _ _ _ _ => le_rfl)
    (fun i hi k hk => bottom_bound hp (hs i hi) (mem_range.mp hk))
    (fun i hi => by
      rw [← tall_gap,div_le_iff₀ hq,le_div_iff₀ hq,mul_comm (p.tall _ _)]
      exact hw i hi) (fun i _ => width_bound hp i)
  apply (mul_le_mul_of_nonneg_left h hq.le).trans
  calc
    _ = (quantum:ℝ)*(1/(p.A:ℝ)) +
          (p.B:ℝ)^2/((p.A:ℝ)*p.r*p.r)*((n:ℝ)+1-m) := by
        field_simp
    _ ≤ _ := add_le_add (allowance_ge hp) (mul_le_mul_of_nonneg_right (slope_ge hp)
      (by linarith only [ht]))

theorem price (hp : p.valid) (hy : p.H.holds Y) (hs : ∀ i ∈ s, i < p.c)
    {x z : Nat} (hx : x ≤ z)
    (hw : ∀ i ∈ s, (x:ℝ) < quantum*p.tall Y i ∧ quantum*p.tall Y i ≤ (z:ℝ)+1) :
    (quantum:ℝ)*(∑ i ∈ s, p.wide i) ≤ (p.event.amount x z : ℝ) := by
  rcases s.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty,mul_zero]
    exact Nat.cast_nonneg _
  have hwj := hw j hj
  have hb := within hp hy (hs j hj)
  have ha : p.low ≤ z+1 := by exact_mod_cast hb.1.trans hwj.2
  have hf : x < p.high := Nat.cast_lt.mp (hwj.1.trans_le hb.2)
  have hh : p.low ≤ p.high := Nat.cast_le.mp (hb.1.trans hb.2)
  have hm : max (p.low-1) x ≤ min p.high z := by omega
  have hg : ∀ i ∈ s, ((max (p.low-1) x:Nat):ℝ) ≤ quantum*p.tall Y i ∧
      quantum*p.tall Y i ≤ ((min p.high z:Nat):ℝ)+1 := by
    intro i hi
    have h := within hp hy (hs i hi)
    have hy' := hw i hi
    rw [Nat.cast_max,Nat.cast_min]
    refine ⟨max_le ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans h.1) hy'.1.le,?_⟩
    rw [← min_add_add_right]
    exact le_min (h.2.trans (le_add_of_nonneg_right zero_le_one)) hy'.2
  have h := scaled_window hp hs hm hg
  rw [StairVolumes.Span.amount,ite_eq_left (show p.event.lo ≤ z ∧ x < p.event.hi from
    ⟨show p.low-1 ≤ z by omega,hf⟩)]
  simp only [event,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm]
  apply h.trans
  exact le_of_eq (by ring)

end
end ReciprocalSeed.Bridge.Panel
end

section
namespace StairVolumes

open ReciprocalSeed.Bridge

structure Levy where
  lo : Nat
  hi : Nat
  base : Nat
  extra : Nat

namespace Levy

def tick := 1 <<< 38
def den := 1 <<< 42
def scale : Nat := 125000000

def full (a : Levy) := ceilRatio (28*(a.base+a.extra)) tick
def part (a : Levy) := ceilRatio (28*a.base+7*a.extra) tick
def slope (a : Levy) := ceilRatio (22*a.extra*den) (scale*a.lo)

theorem tick_pos : (0:ℝ) < tick := Nat.cast_pos.mpr (by decide)
theorem den_pos : (0:ℝ) < den := Nat.cast_pos.mpr (by decide)
theorem scale_pos : (0:ℝ) < scale := Nat.cast_pos.mpr (by decide)

theorem part_le (a : Levy) : a.part ≤ a.full := by
  unfold part full ceilRatio
  exact Nat.div_le_div_right (by omega)

noncomputable section

def rate (l : Nat) (x : ℝ) : ℝ := if l=0 then 28 else min 28 (7+22*x/l)

def charge (a : Levy) (x : ℝ) : ℝ :=
  if x ≤ a.hi then 28*a.base + rate a.lo x * a.extra else 0

theorem rate_cap (l : Nat) (x : ℝ) : rate l x ≤ 28 := by
  unfold rate
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem full_ge (a : Levy) (x : ℝ) : a.charge x ≤ (tick:ℝ)*a.full := by
  unfold charge
  split
  · have hm := mul_le_mul_of_nonneg_right (rate_cap a.lo x) (Nat.cast_nonneg a.extra)
    have h : 28*((a.base:ℝ)+a.extra) ≤ a.full*(tick:ℝ) := by
      exact_mod_cast ceilRatio_bound (28*(a.base+a.extra)) (show 0 < tick by decide)
    linarith only [hm,h]
  · positivity

theorem slope_ge {a : Levy} (hl : 0 < a.lo) {x : ℝ} {u : Nat} (hx : x ≤ u) :
    22*x/a.lo*a.extra ≤ (a.slope:ℝ)*scale*u/den := by
  have hd := den_pos
  have hh : (0:ℝ) < a.lo := Nat.cast_pos.mpr hl
  have hm : 22*(a.extra:ℝ)*den ≤ (a.slope:ℝ)*((scale:ℝ)*a.lo) := by
    exact_mod_cast ceilRatio_bound (22*a.extra*den)
      (show 0 < scale*a.lo by exact Nat.mul_pos (by decide) hl)
  calc
    _ ≤ 22*(u:ℝ)/a.lo*a.extra := by gcongr
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg u)
      field_simp
      linarith only [hp]

theorem part_ge {a : Levy} (hl : 0 < a.lo) {x : ℝ} {u : Nat} (hx : x ≤ u) :
    a.charge x ≤ (tick:ℝ)*a.part + (a.slope:ℝ)*scale*u/den := by
  have hd := den_pos
  unfold charge
  split
  · have h : 28*(a.base:ℝ)+7*a.extra ≤ (a.part:ℝ)*tick := by
      exact_mod_cast ceilRatio_bound (28*a.base+7*a.extra) (show 0 < tick by decide)
    have hs := slope_ge hl hx
    have ht : rate a.lo x ≤ 7+22*x/a.lo := by
      rw [rate,ite_eq_right (Nat.ne_of_gt hl)]
      exact min_le_right _ _
    have hv := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg a.extra)
    linarith only [h,hs,hv]
  · positivity

end
end Levy

end StairVolumes
end

section
namespace StairVolumes

structure Notice where
  fee : Levy
  on : Nat
  change : Nat

namespace Notice

def valid (a : Notice) (U : Nat → Nat) (n : Nat) :=
  a.on ≤ n ∧ a.change ≤ a.on ∧ (a.on = n ∨ a.fee.hi < U a.on) ∧
    (a.change = 0 ∨ 0 < a.fee.lo)

def receive (a : Notice) : Hit := ⟨2*a.on,a.fee.full,0,0⟩

def lower (a : Notice) : Hit :=
  if a.change=0 then ⟨0,0,0,0⟩
  else ⟨2*a.change,0,a.fee.full-a.fee.part,a.fee.slope⟩

def hits (a : Notice) := [a.receive,a.lower]

end Notice

def receipt (xs : List Notice) := xs.flatMap Notice.hits

def estimate (q : Nat → Nat) (u : Nat) :=
  (q 0-q 1)*Levy.tick + ReciprocalSeed.Bridge.ceilRatio (q 2*Levy.scale*u) Levy.den

noncomputable section

def levyValue (q : Nat → Nat) (u : Nat) : ℝ :=
  (Levy.tick:ℝ)*((q 0:ℝ)-q 1)+(q 2:ℝ)*Levy.scale*u/Levy.den

theorem levyValue_add (q r : Nat → Nat) (u : Nat) :
    levyValue (fun i => q i + r i) u = levyValue q u + levyValue r u := by
  simp only [levyValue,Nat.cast_add]
  ring

theorem levyValue_cons (a : Hit) (hs : List Hit) (j u : Nat) :
    levyValue (stock (a::hs) j) u = levyValue (a.stock j) u + levyValue (stock hs j) u :=
  levyValue_add _ _ _

theorem levyValue_bound (q : Nat → Nat) (u : Nat) :
    levyValue q u ≤ (estimate q u : ℝ) := by
  have hm : (q 0:ℝ)-q 1 ≤ ((q 0-q 1:Nat):ℝ) := by
    rcases le_total (q 1) (q 0) with h|h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      exact sub_nonpos.mpr (Nat.cast_le.mpr h)
  rw [levyValue,estimate,Nat.cast_add,Nat.cast_mul,mul_comm _ (Levy.tick:ℝ)]
  apply add_le_add (mul_le_mul_of_nonneg_left hm Levy.tick_pos.le)
  simpa only [Nat.cast_mul] using ReciprocalSeed.Bridge.ceilRatio_ge (q 2*Levy.scale*u)
    (show 0 < Levy.den by decide)

theorem receipt_single (i j x y z u : Nat) :
    levyValue ((Hit.mk (2*i) x y z).stock j) u =
    if j ≤ i then (Levy.tick:ℝ)*((x:ℝ)-y)+(z:ℝ)*Levy.scale*u/Levy.den else 0 := by
  have h (d : Nat) : (Hit.mk (2*i) x y z).stock j d =
      if j ≤ i then (if d=0 then x else if d=1 then y else if d=2 then z else 0)
      else 0 := by
    simp only [Hit.stock,Hit.atSlot,show 2*i/2=i by omega]
    split_ifs <;> omega
  by_cases hj : j ≤ i <;> simp [levyValue,h,hj]

namespace Notice

theorem receive_value (a : Notice) (j u : Nat) :
    levyValue (a.receive.stock j) u = if j ≤ a.on then (Levy.tick:ℝ)*a.fee.full else 0 := by
  simp [receive,receipt_single]

theorem lower_value (a : Notice) {j : Nat} (hj : 0 < j) (u : Nat) :
    levyValue (a.lower.stock j) u =
    if j ≤ a.change then (Levy.tick:ℝ)*((a.fee.part:ℝ)-a.fee.full)+
      (a.fee.slope:ℝ)*Levy.scale*u/Levy.den else 0 := by
  unfold lower
  split
  · rename_i h
    rw [ite_eq_right (show ¬j ≤ a.change by omega)]
    exact (receipt_single 0 j 0 0 0 u).trans (ite_eq_right (by omega))
  · rw [receipt_single,Nat.cast_zero,Nat.cast_sub a.fee.part_le]
    split
    · ring
    · rfl

theorem bounded {a : Notice} {j n : Nat} {x : ℝ} {U : Nat → Nat}
    (h : a.valid U n) (hm : Monotone U) (hj : 0 < j) (hn : j ≤ n)
    (hl : (U (j-1):ℝ) ≤ x) (hu : x ≤ U j) :
    a.fee.charge x ≤ levyValue (a.receive.stock j) (U j) + levyValue (a.lower.stock j) (U j) := by
  rw [receive_value,lower_value _ hj]
  by_cases he : j ≤ a.change
  · have h₁ : 0 < a.fee.lo := h.2.2.2.resolve_left (by omega)
    rw [ite_eq_left (he.trans h.2.1),ite_eq_left he]
    apply (Levy.part_ge h₁ hu).trans
    exact le_of_eq (by ring)
  · rw [ite_eq_right he,add_zero]
    split
    · exact a.fee.full_ge _
    · rename_i hz
      have hi := h.2.2.1.resolve_left (by omega)
      have hf : (a.fee.hi : ℝ) < x :=
        (Nat.cast_lt.mpr (hi.trans_le (hm (show a.on ≤ j-1 by omega)))).trans_le hl
      rw [Levy.charge,ite_eq_right (not_le.mpr hf)]

end Notice

def paid (xs : List Notice) (x : ℝ) := (xs.map fun a => a.fee.charge x).sum

def Compliant (xs : List Notice) (U : Nat → Nat) (n : Nat) :=
  ∀ a ∈ xs, a.valid U n

theorem paid_le {xs : List Notice} {j n : Nat} {x : ℝ} {U : Nat → Nat}
    (h : Compliant xs U n) (hm : Monotone U) (hj : 0 < j) (hn : j ≤ n)
    (hl : (U (j-1):ℝ) ≤ x) (hu : x ≤ U j) :
    paid xs x ≤ levyValue (stock (receipt xs) j) (U j) := by
  induction xs with
  | nil => simp [paid,stock,receipt,levyValue]
  | cons a xs ih =>
    have ht := ih (fun t ht => h t (by simp [ht]))
    have ha := Notice.bounded (h a (by simp)) hm hj hn hl hu
    change a.fee.charge x + paid xs x ≤ levyValue (stock (a.receive::a.lower::receipt xs) j) (U j)
    rw [levyValue_cons,levyValue_cons,← add_assoc]
    exact add_le_add ha ht

theorem paid_le_decoded {xs : List Notice} {j n v : Nat} {x : ℝ} {U : Nat → Nat}
    (h : Compliant xs U n) (hm : Monotone U) (hj : 0 < j) (hn : j ≤ n)
    (hl : (U (j-1):ℝ) ≤ x) (hu : x ≤ U j)
    (tv : Totals (receipt xs) j v) :
    paid xs x ≤ (estimate (digit v) (U j) : ℝ) := by
  apply (paid_le h hm hj hn hl hu).trans
  have he : levyValue (stock (receipt xs) j) (U j) = levyValue (digit v) (U j) := by
    simp only [levyValue,tv 0 (by decide),tv 1 (by decide),tv 2 (by decide)]
  exact he.le.trans (levyValue_bound _ _)

end
end StairVolumes
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail ReciprocalStrips.EndBound StairVolumes.Cubic

def lockIndex (h : Nat) := locate h + 18500

def tip (l h w c s : Nat) : StairVolumes.Levy :=
  ⟨l,h,s,ceilRatio (90*w*c) (lockIndex h)⟩

theorem cut_bounds (i : Nat) :
    ((StairVolumes.Cubic.cut i):ℝ) ≤ quantum*level (i+18500) ∧
    (quantum:ℝ)*level (i+18500) < (StairVolumes.Cubic.cut i:ℝ)+1 := by
  have he : corner = quantum*50653 := by decide
  have hd : 0 < (i+18500)^3 := pow_pos (by omega) _
  have hd' : (0:ℝ) < (((i+18500:Nat):ℝ))^3 := by positivity
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((quantum*50653)/((i+18500)^3)))
  rw [StairVolumes.Cubic.cut,he,level,B,← mul_div_assoc,le_div_iff₀ hd',div_lt_iff₀ hd']
  constructor
  · exact_mod_cast Nat.div_mul_le_self (quantum*50653) ((i+18500)^3)
  · exact_mod_cast hh

theorem lockIndex_pos (h : Nat) : 0 < lockIndex h := by unfold lockIndex; omega

theorem height_index {t : ℝ} {h : Nat} (ht : 0 < t) (hh : 0 < h)
    (hhi : quantum * t ≤ (h:ℝ)) (hl : locate h < StairVolumes.Cubic.size) :
    t ≤ level base ∧ lockIndex h ≤ index t := by
  have he := (locate_valid hh hl).1
  have hm := (Nat.cast_le.mpr he).trans (cut_bounds (locate h)).1
  have ht' : t ≤ level (lockIndex h) :=
    le_of_mul_le_mul_left (hhi.trans hm) quantum_pos
  have hb : t ≤ level base :=
    ht'.trans (level_down (by decide) (by unfold lockIndex base; omega))
  exact ⟨hb,bin_ge (index_bin ht hb) ht'⟩

noncomputable section

def metric (k : Nat) := (quantum:ℝ)*lower k

theorem metric_pos (k : Nat) : 0 < metric k := mul_pos quantum_pos (lower_pos k)

theorem rate_nonneg (l k : Nat) : 0 ≤ StairVolumes.Levy.rate l (metric k) := by
  unfold StairVolumes.Levy.rate
  have := metric_pos k
  split
  · norm_num
  · exact le_min (by norm_num) (by positivity)

theorem tip_rate {l : Nat} {t : ℝ} (ht : 0 < t) (hl : (l:ℝ) ≤ quantum*t) (k : Nat) :
    10 * min (14/5:ℝ) (price (lower k/t)) ≤ StairVolumes.Levy.rate l (metric k) := by
  have h₁ := min_le_left (14/5:ℝ) (price (lower k/t))
  have h₂ := min_le_right (14/5:ℝ) (price (lower k/t))
  unfold StairVolumes.Levy.rate
  split
  · linarith only [h₁]
  · rename_i h
    have hp : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hq := quantum_pos
    have hc : lower k/t ≤ metric k/l := by
      have hz := mul_le_mul_of_nonneg_left hl (lower_pos k).le
      rw [metric,div_le_div_iff₀ ht hp]
      linarith only [hz]
    apply le_min
    · linarith only [h₁]
    · unfold price at h₂ ⊢
      rw [mul_div_assoc]
      linarith only [h₂,hc]

theorem tip_cost {l h w : Nat} {d : Shape} (hr : regular d)
    (hl : (l:ℝ) ≤ quantum*d.h) (hu : quantum*d.h ≤ (h:ℝ)) (hw : quantum*d.w ≤ (w:ℝ))
    (hg : locate h < StairVolumes.Cubic.size) (k : Nat) :
    10*(quantum:ℝ) * oldTip k d ≤ 28*(quantum*d.h) +
      StairVolumes.Levy.rate l (metric k) * (90*(w:ℝ)/lockIndex h) := by
  have hq := quantum_pos
  have hh : 0 < h := Nat.cast_pos.mp ((mul_pos hq hr.1).trans_le hu)
  have he := (height_index hr.1 hh hu hg).2
  have hL : (0:ℝ) < lockIndex h := Nat.cast_pos.mpr (lockIndex_pos h)
  have hi : (0:ℝ) < index d.h := hL.trans_le (Nat.cast_le.mpr he)
  have hw' : 0 < d.w := hr.1.trans_le hr.2
  have hh' := hr.1
  have ht := rate_nonneg l k
  rw [oldTip]
  split
  · rw [mul_zero]
    positivity
  · have h₁ : (quantum:ℝ)*(90/(index d.h:ℝ)*d.w) ≤ 90*(w:ℝ)/lockIndex h := by
      rw [show (quantum:ℝ)*(90/(index d.h:ℝ)*d.w) = 90*(quantum*d.w)/(index d.h:ℝ) by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw (by norm_num))
        hL (Nat.cast_le.mpr he)
    have h₂ := mul_le_mul (tip_rate hr.1 hl k) h₁ (by positivity) ht
    linarith only [h₂]

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail StairVolumes.Cubic

noncomputable section

def RegularList (ds : List Shape) :=
  ∀ d ∈ ds, regular d ∧ d.h ≤ level base

def Ordinary (ds : List Shape) (a : StairVolumes.Span) (b : StairVolumes.Levy) :=
  RegularList ds ∧
  ∀ i, (quantum:ℝ)*(ds.map (ReciprocalStrips.Tail.rows (i+18500))).sum ≤
      (a.amount (StairVolumes.Cubic.cut (i+20)) (StairVolumes.Cubic.cut i):ℝ) ∧
    10*(quantum:ℝ)*(ds.map (oldTip (i+18500))).sum ≤ b.charge (metric (i+18500))

def Controlled (l h w : Nat) (d : Shape) :=
  regular d ∧ (l:ℝ) ≤ quantum*d.h ∧ quantum*d.h ≤ (h:ℝ) ∧ quantum*d.w ≤ (w:ℝ)

variable {l h w c T : Nat} {ds : List Shape}

theorem Controlled.regularList (hd : ∀ d ∈ ds, Controlled l h w d)
    (hg : locate h < StairVolumes.Cubic.size) : RegularList ds := by
  intro d ha
  have hv := hd d ha
  have hh : 0 < h := Nat.cast_pos.mp ((mul_pos quantum_pos hv.1.1).trans_le hv.2.2.1)
  exact ⟨hv.1,(height_index hv.1.1 hh hv.2.2.1 hg).1⟩

theorem tips_all (hd : ∀ d ∈ ds, Controlled l h w d)
    (hg : locate h < StairVolumes.Cubic.size) (k : Nat) :
    10*(quantum:ℝ)*(ds.map (oldTip k)).sum ≤ 28*(quantum*(ds.map Shape.h).sum) +
      StairVolumes.Levy.rate l (metric k) * (90*(w:ℝ)*ds.length/lockIndex h) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hw := hd d (by simp)
    have hx := tip_cost hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hg k
    have ht := ih (fun a ha => hd a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show 90*(w:ℝ)*((ds.length:ℝ)+1)/lockIndex h =
      90*w*ds.length/lockIndex h + 90*w/lockIndex h by ring]
    linarith only [hx,ht]

theorem tips_none (hd : ∀ d ∈ ds, Controlled l h w d) (k : Nat)
    (hk : (h:ℝ) < metric k) : (ds.map (oldTip k)).sum = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hh := (hd d (by simp)).2.2.1
    have hu : d.h < lower k := lt_of_mul_lt_mul_left (hh.trans_lt hk) quantum_pos.le
    have ht := ih (fun a ha => hd a (by simp [ha]))
    rw [List.map_cons,List.sum_cons,ht,add_zero,oldTip,ite_eq_left hu]

theorem tips_bound (hd : ∀ d ∈ ds, Controlled l h w d)
    (hg : locate h < StairVolumes.Cubic.size)
    (hc : ds.length = c) (ht : quantum*(ds.map Shape.h).sum ≤ (T:ℝ)) (k : Nat) :
    10*(quantum:ℝ)*(ds.map (oldTip k)).sum ≤ (tip l h w c T).charge (metric k) := by
  unfold StairVolumes.Levy.charge
  by_cases he : metric k ≤ ((tip l h w c T).hi:ℝ)
  · rw [ite_eq_left he]
    simp only [tip]
    have hu := tips_all hd hg k
    rw [hc] at hu
    refine hu.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num))
      (mul_le_mul_of_nonneg_left ?_ (rate_nonneg l k)))
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ceilRatio_ge (90*w*c) (lockIndex_pos h)
  · rw [ite_eq_right he,tips_none hd k (lt_of_not_ge he),mul_zero]

theorem row_slice {d : Shape} {j : Nat} (h : Hit (j+18500) d.h) :
    (StairVolumes.Cubic.cut (j+20):ℝ) < quantum*d.h ∧
    quantum*d.h ≤ (StairVolumes.Cubic.cut j:ℝ)+1 := by
  have h₁ := (cut_bounds (j+20)).1
  rw [show j+20+18500=j+18500+20 by omega] at h₁
  exact ⟨h₁.trans_lt (mul_lt_mul_of_pos_left h.1 quantum_pos),
    (mul_le_mul_of_nonneg_left h.2 quantum_pos.le).trans (cut_bounds j).2.le⟩

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open Finset ReciprocalStrips.Tail StairVolumes.Cubic
noncomputable section

theorem map_range_real (f : Nat → ℝ) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

namespace Panel

def regularCap (p : Panel) := p.high ≤ (enclose 1 (p.B-1)).lo

def receipt (p : Panel) := tip p.low p.high p.allowance p.c p.mean

variable {p : Panel} {Y : ℝ}

theorem covered (hp : p.valid) (hy : p.H.holds Y) (hl : p.regularCap)
    {i : Nat} (hi : i < p.c) :
    Controlled p.low p.high p.allowance (cover p.a p.r Y i) := by
  have hb := within hp hy hi
  have hm := Nat.mul_le_mul_right p.r (show i+1 ≤ p.c from hi)
  rw [Nat.add_mul,Nat.one_mul] at hm
  have hk : p.a+i*p.r+p.r-1 ≤ p.B-1 := by unfold B; omega
  have hv : 0 < p.a+i*p.r+p.r-1 := by
    have := hp.A_pos
    unfold A at this
    omega
  have hq : 0 < p.B-1 := hv.trans_le hk
  have hw := (interval_w hq).1
  have hhi : quantum * p.tall Y i ≤ quantum*p.wide i :=
    hb.2.trans ((Nat.cast_le.mpr hl).trans (hw.trans
      (mul_le_mul_of_nonneg_left (tile_w_anti hv hk) quantum_pos.le)))
  have hpos : 0 < p.tall Y i :=
    pos_of_mul_pos_right ((Nat.cast_pos.mpr hp.2.2.2).trans_le hb.1) quantum_pos.le
  exact ⟨⟨hpos,le_of_mul_le_mul_left hhi quantum_pos⟩,hb.1,hb.2,
    (mul_le_mul_of_nonneg_left (width_bound hp i) quantum_pos.le).trans (allowance_ge hp)⟩

theorem all_covered (hp : p.valid) (hy : p.H.holds Y) (hl : p.regularCap) :
    ∀ d ∈ roofline p.a p.c p.r Y, Controlled p.low p.high p.allowance d := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  exact covered hp hy hl (List.mem_range.mp hi)

theorem roof_cost (hp : p.valid) (hy : p.H.holds Y) (j : Nat) :
    quantum * ((roofline p.a p.c p.r Y).map (ReciprocalStrips.Tail.rows (j+18500))).sum ≤
      (p.event.amount (StairVolumes.Cubic.cut (j+20)) (StairVolumes.Cubic.cut j):ℝ) := by
  classical
  let test := fun i => lower (j+18500) < p.tall Y i ∧ p.tall Y i ≤ level (j+18500)
  let s := (range p.c).filter test
  have hs (i : Nat) (h : i ∈ s) := mem_range.mp (mem_filter.mp h).1
  have hw (i : Nat) (h : i ∈ s) :=
    row_slice (j:=j) (d:=cover p.a p.r Y i) (mem_filter.mp h).2
  have hu := price hp hy hs (cut_falling j (j+20) (by omega)) hw
  rw [roofline,List.map_map,map_range_real]
  unfold s at hu
  rw [Finset.sum_filter] at hu
  exact hu

theorem ordinary (hp : p.valid) (hy : p.H.holds Y) (hl : p.regularCap)
    (hg : locate p.high < StairVolumes.Cubic.size) :
    Ordinary (roofline p.a p.c p.r Y) p.event p.receipt := by
  have hd := all_covered hp hy hl
  refine ⟨Controlled.regularList hd hg,fun j => ⟨roof_cost hp hy j,?_⟩⟩
  apply tips_bound hd hg
  · simp [roofline]
  · rw [roofline,List.map_map,map_range_real]
    exact mean_total hp hy

end Panel

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail StairVolumes.Cubic

namespace Site

def stamp (u : Site) : StairVolumes.Span := ⟨u.h.lo-1,u.h.hi,0,u.w.hi⟩

def receipt (u : Site) := tip u.h.lo u.h.hi u.w.hi 1 u.h.hi

def direct (u : Site) := 0 < u.h.lo ∧ u.h.hi ≤ u.w.lo

noncomputable section

variable {u : Site} {d : Shape}

theorem controlled (hb : u.bounds d) (h : u.direct) : Controlled u.h.lo u.h.hi u.w.hi d := by
  have hp := pos_of_mul_pos_right
    ((Nat.cast_pos.mpr h.1).trans_le hb.2.1) quantum_pos.le
  have ht := hb.2.2.trans ((Nat.cast_le.mpr h.2).trans hb.1.1)
  exact ⟨⟨hp,le_of_mul_le_mul_left ht quantum_pos⟩,hb.2.1,hb.2.2,hb.1.2⟩

theorem row_charge (hb : u.bounds d) (j : Nat) :
    (quantum:ℝ)*ReciprocalStrips.Tail.rows (j+18500) d ≤
      (u.stamp.amount (StairVolumes.Cubic.cut (j+20)) (StairVolumes.Cubic.cut j):ℝ) := by
  rw [ReciprocalStrips.Tail.rows]
  split
  · rename_i h
    have hs := row_slice (j:=j) (d:=d) h
    have h₀ : u.h.lo ≤ StairVolumes.Cubic.cut j+1 := by
      exact_mod_cast hb.2.1.trans hs.2
    have h₁ : StairVolumes.Cubic.cut (j+20) < u.h.hi := Nat.cast_lt.mp (hs.1.trans_le hb.2.2)
    have hcond : u.stamp.lo ≤ StairVolumes.Cubic.cut j ∧ StairVolumes.Cubic.cut (j+20) < u.stamp.hi :=
      ⟨show u.h.lo-1 ≤ _ by omega,h₁⟩
    rw [StairVolumes.Span.amount,ite_eq_left hcond]
    simpa only [stamp,Nat.zero_mul,Nat.add_zero] using hb.1.2
  · rw [mul_zero]
    exact Nat.cast_nonneg _

theorem ordinary (hb : u.bounds d) (h : u.direct)
    (hg : locate u.h.hi < StairVolumes.Cubic.size) :
    Ordinary [d] u.stamp u.receipt := by
  have hd : ∀ x ∈ [d], Controlled u.h.lo u.h.hi u.w.hi x := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact controlled hb h
  refine ⟨Controlled.regularList hd hg,fun i => ⟨?_,?_⟩⟩
  · simpa only [List.map_singleton,List.sum_singleton] using row_charge hb i
  · exact tips_bound hd hg rfl (by simpa only [List.map_singleton,List.sum_singleton] using hb.2.2) _

def rotated (d : Shape) : Shape := ⟨max d.w d.h,min d.w d.h⟩

def floorH (u : Site) := min u.w.lo u.h.lo

def ceilH (u : Site) := min u.w.hi u.h.hi

def ceilW (u : Site) := max u.w.hi u.h.hi

theorem rotated_cost (hb : u.bounds d) (hl : 0 < u.floorH) :
    Controlled u.floorH u.ceilH u.ceilW (rotated d) := by
  have hw := hb.1
  have hh := hb.2
  have hs : (u.floorH:ℝ) ≤ quantum*(rotated d).h := by
    simp only [floorH,rotated,Nat.cast_min,mul_min_of_nonneg _ _ quantum_pos.le]
    exact min_le_min hw.1 hh.1
  refine ⟨⟨pos_of_mul_pos_right ((Nat.cast_pos.mpr hl).trans_le hs) quantum_pos.le,
    (min_le_left _ _).trans (le_max_left _ _)⟩,hs,?_,?_⟩
  · simp only [ceilH,rotated,Nat.cast_min,mul_min_of_nonneg _ _ quantum_pos.le]
    exact min_le_min hw.2 hh.2
  · simp only [ceilW,rotated,Nat.cast_max,mul_max_of_nonneg _ _ quantum_pos.le]
    exact max_le_max hw.2 hh.2

theorem rotated_pack (hd : regular (rotated d)) : Pack d [rotated d] ∧
    (rotated d).area = d.area := by
  have h := Pack.self (rotated d) (hd.1.le.trans hd.2) hd.1.le
  rcases le_total d.h d.w with hx|hx
  · have he : rotated d = d := by simp [rotated,max_eq_left hx,min_eq_right hx]
    rw [he] at h ⊢
    exact ⟨h,rfl⟩
  · have he : rotated d = d.flip := by simp [rotated,Shape.flip,max_eq_right hx,min_eq_left hx]
    rw [he] at h ⊢
    exact ⟨h.turn,mul_comm _ _⟩

end
end Site
end ReciprocalSeed.Bridge
end
