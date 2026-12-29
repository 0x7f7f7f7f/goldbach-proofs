import Conjectures.Collatz.InverseUniformGrowth.G014
import Conjectures.Collatz.InverseUniformGrowth.G028
section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision MathFind.Raw Finset Real
open MathFind.Prefix (onGrid Row totalTime totalCount run leftEntry window grid_unique)
open scoped Classical

variable {m d t r : ℕ} {v w : Ring3 m} {c : Counts}

theorem on_grid (t r : ℕ) (v : Ring3 m) :
    onGrid t r (centre (MathFind.Prefix.advance t r v)) (centre v) := by
  let w := MathFind.Prefix.advance t r v
  have hh : ((3^m:ℕ):ℤ) ∣ 3^r*v.valMinAbs - 2^t*w.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (after_eq t r v).symm
  obtain ⟨k,hk⟩ := hh
  have he : (3:ℝ)^r * (v.valMinAbs:ℝ) - 2^t*(w.valMinAbs:ℝ) = 3^m*(k:ℝ) := by
    exact_mod_cast hk
  exact ⟨k,by
    change (3:ℝ)^r * ((v.valMinAbs:ℝ)/3^m) - 2^t*((w.valMinAbs:ℝ)/3^m) = k
    field_simp
    exact he⟩

theorem post_grid (d : ℕ) (c : Counts) (v : Ring3 m) :
    onGrid (width d c) c.sum (centre (post d c v)) (centre v) := on_grid ..

theorem all_branches (V : Finset (Ring3 m)) (hw : ∀ v ∈ V, post d c v = w) :
    (V.card:ℝ) ≤ 1+3^c.sum := by
  apply mesh_card V (x:=(2:ℝ)^width d c*centre w) (by positivity)
  intro v hv
  obtain ⟨k,hk⟩ := post_grid d c v
  rw [hw v hv] at hk
  exact ⟨k,by linarith only [hk]⟩

def line (d : ℕ) (c : Counts) (v : Ring3 m) (offset : ℝ) : Prop :=
  centre (post d c v) = 3^c.sum / 2^width d c * centre v + offset

def matchRow (m d : ℕ) (a : Row) : Class m := fun c v z =>
  fits d c ∧ width d c = a.time ∧ c.sum = a.count ∧ line d c v a.offset ∧ z=0

def shape (m d : ℕ) : List Row → Class m
  | [] => emptyClass m
  | a::s => cat d (matchRow m d a) (shape m d s)

theorem shape_data {s : List Row} {z : ℝ} (h : shape m d s c v z) :
    width d c = totalTime s ∧ c.sum = totalCount s ∧
    centre (post d c v) = run s (centre v) := by
  induction s generalizing c v z with
  | nil =>
    obtain ⟨rfl,_⟩ := h
    simp [totalTime,totalCount,run]
  | cons a s ih =>
    obtain ⟨u,w,x,y,rfl,rfl,⟨_,ht,hr,hg,_⟩,hk⟩ := h
    obtain ⟨ht',hr',he⟩ := ih hk
    unfold line at hg
    simp only [width_add,List.sum_append,ht,hr,ht',hr',post_add,he,hg,run]
    simp [totalTime,totalCount]

theorem match_unique {a : Row} {e : Counts} {z y : ℝ} {u : Ring3 m}
    (hv : matchRow m d a c v z) (hu : matchRow m d a e u y)
    (he : post d c v = post d e u) : v=u := by
  obtain ⟨_,ht,hr,hg,_⟩ := hv
  obtain ⟨_,ht',hr',hg',_⟩ := hu
  unfold line at hg hg'
  rw [he,hg',ht,ht',hr,hr'] at hg
  exact centre_injective _ (mul_left_cancel₀ (by positivity : (3:ℝ)^a.count/2^a.time ≠ 0)
    (add_right_cancel hg.symm))

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision MathFind.Raw Finset Real
open MathFind.Prefix (Row)
open scoped Classical

variable {m d n B k : ℕ} {P : Class m}

def fixedEntry (d n : ℕ) (w : Ring3 m) : Class m := fun c v z =>
  fits d c ∧ width d c = n ∧ v=w ∧ z=0

theorem unit_width (hd : 0 < d) (n : ℕ)
    (hp : ∀ c v z, P c v z → fits d c ∧ width d c = n ∧ z=0)
    (hu : ∀ c v z w y, P c v z → P c w y → post d c v = post d c w → v=w) :
    Bound d 0 P 1 := by
  refine Bound.byCount (book d (n/d)) (pay d) (fun _ _ => pay_nonneg ..)
    (pay_total ..).le (fun c v z h => width_book hd (hp _ _ _ h).1 (hp _ _ _ h).2.1) ?_
  intro c _ V z w hw hv
  by_cases hs : V.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]; exact pay_nonneg ..
  obtain ⟨v,h⟩ := hs
  have he (u : Ring3 m) (hh : u ∈ V) : u=v :=
    hu _ _ _ _ _ (hv u hh) (hv v h) ((hw u hh).trans (hw v h).symm)
  rw [sum_eq_single_of_mem v h (fun u hh hn => (hn (he u hh)).elim)]
  rw [cost_zero,(hp _ _ _ (hv v h)).2.2,neg_zero,exp_zero,mul_one]

theorem fixed_bound (hd : 0 < d) (n : ℕ) (w : Ring3 m) :
    Bound d 0 (fixedEntry d n w) 1 :=
  unit_width hd n (fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.2⟩)
    (fun _ _ _ _ _ h g _ => h.2.2.1.trans g.2.2.1.symm)

theorem match_bound (hd : 0 < d) (m : ℕ) (a : Row) :
    Bound d 0 (matchRow m d a) 1 :=
  unit_width hd a.time (fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.2.2⟩)
    (fun _ _ _ _ _ hv hu he => match_unique hv hu he)

theorem shape_bound (hd : 0 < d) (m : ℕ) (s : List Row) : Bound d 0 (shape m d s) 1 := by
  induction s with
  | nil => exact Bound.unit ..
  | cons a s ih => exact ((match_bound hd m a).append ih).weaken (by norm_num)

def shortHead (m d B : ℕ) : Class m := fun c _ z =>
  fits d c ∧ width d c ≤ B ∧ z=0

def first (m d B k : ℕ) : Class m := fun c v z =>
  shortHead m d B c v z ∨ longRow m d k c v z

def opening (B : ℕ) : ℝ := ((B+1:ℕ):ℝ)*(1+3^B:ℝ)+1

theorem opening_pos (B : ℕ) : 0 < opening B := by unfold opening; positivity

theorem short_bound (hd : 0 < d) (m B : ℕ) :
    Bound d 0 (shortHead m d B) (((B+1:ℕ):ℝ)*(1+3^B)) := by
  refine Bound.finiteLengths (B+1) (M:=1+3^B) (by positivity) le_rfl
    (fun c _ _ h => Nat.lt_succ_of_le ((width_ge hd c).trans h.2.1)) ?_
  intro n _
  refine Bound.byCount (book d n) (fun c => pay d c * (1+3^B))
    (fun _ _ => mul_nonneg (pay_nonneg ..) (by positivity))
    (by rw [← sum_mul,pay_total,one_mul])
    (fun _ _ _ h => book_mem.mpr ⟨h.2,h.1.1⟩) ?_
  intro c hc V z w hw hv
  by_cases hs : V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact mul_nonneg (pay_nonneg ..) (by positivity)
  have ht := (hv _ hs.choose_spec).1.2.1
  have he := (all_branches V hw).trans (add_le_add le_rfl
    (pow_le_pow_right₀ (by norm_num) ((book_fits hc).bound.trans ht)))
  exact (fibre_cost V z he (fun v hh => (hv v hh).1.2.2.ge)).trans_eq (by simp)

theorem first_bound (hd : 0 < d) (h4 : 4 ∣ d) (hk : d ≤ 2^(2^k)) (m B : ℕ) :
    Bound d 0 (first m d B k) (opening B) :=
  ((short_bound hd m B).union (longRow_bound hd h4 hk m) (R:=first m d B k)
    (fun _ _ _ h => h)).weaken (add_le_add le_rfl (by norm_num))

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw Finset Real
open MathFind.Prefix (Row onGrid run totalTime totalCount window grid_unique)
open scoped Classical

variable {m d n r B k : ℕ} {p : ℝ} {s : List Row} {v w u : Ring3 m}
  {c a b e : Counts} {z : ℝ}

def room (t r : ℕ) := 2*3^r ≤ 2^t

def across (m d B k : ℕ) (p : ℝ) (s : List Row) (n r : ℕ) : Class m := fun c v z =>
  ∃ a b e, c=(a++b)++e ∧ first m d B k a v z ∧ line d a v p ∧
    shape m d s b (post d a v) 0 ∧ fits d e ∧ width d e=n ∧ e.sum=r ∧
    room (width d (a++b)) ((a++b).sum+r)

theorem near (ha : line d a v p) (hb : shape m d s b (post d a v) 0)
    (hr : room (width d (a++b)) ((a++b).sum+r)) :
    |(3:ℝ)^r*(centre (post d (a++b) v)-run s p)| < 3/8 := by
  obtain ⟨ht,hn,he⟩ := shape_data hb
  rw [post_add,he,ha]
  rw [width_add,List.sum_append,ht,hn] at hr
  exact window _ _ _ _ _ _ (lt_of_le_of_lt (centre_bound _) (by norm_num)) hr

def touch (n r : ℕ) (p : ℝ) (s : List Row) (w u : Ring3 m) :=
  onGrid n r (centre w) (centre u) ∧ |(3:ℝ)^r*(centre u-run s p)| < 3/8

theorem touch_unique (h : touch n r p s w u) (g : touch n r p s w v) : u=v :=
  centre_injective _ (grid_unique h.1 g.1 h.2 g.2)

theorem across_witness (h : across m d B k p s n r c v z) (hw : post d c v = w) :
    ∃ u, touch n r p s w u ∧
      cat d (cat d (first m d B k) (shape m d s)) (fixedEntry d n u) c v z := by
  obtain ⟨a,b,e,rfl,hf,ha,hb,he,ht,hr,hh⟩ := h
  let u := post d (a++b) v
  have hg := post_grid d e u
  rw [ht,hr,show post d e u = w from (post_add d (a++b) e v).symm.trans hw] at hg
  exact ⟨u,⟨hg,near ha hb hh⟩,a++b,e,z,0,rfl,(add_zero _).symm,
    ⟨a,b,z,0,rfl,(add_zero _).symm,hf,hb⟩,he,ht,rfl,rfl⟩

theorem across_bound (hd : 0 < d) (h4 : 4 ∣ d) (hk : d ≤ 2^(2^k))
    (m B : ℕ) (p : ℝ) (s : List Row) (n r : ℕ) :
    Bound d 0 (across m d B k p s n r) (opening B) := by
  refine ⟨(opening_pos _).le,?_⟩
  intro ι S c v z w hi hw hh
  by_cases hs : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact (opening_pos _).le
  obtain ⟨j,hj⟩ := hs
  obtain ⟨u,hu,_⟩ := across_witness (hh j hj) (hw j hj)
  have hb := (((first_bound hd h4 hk m B).append (shape_bound hd m s)).append
    (fixed_bound hd n u)).weaken (show opening B*1*1 ≤ opening B by simp)
  refine hb.test S c v z w hi hw ?_
  intro i he
  obtain ⟨x,hx,hg⟩ := across_witness (hh i he) (hw i he)
  rw [← touch_unique hx hu]
  exact hg

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full MathFind.Bridge Finset Real
open MathFind.Prefix (Row)
open scoped Classical

abbrev Stamp := Step × Bool
abbrev Stub := ℤ × List Stamp × ℕ × ℕ

def stampFee (b : Stamp) : ℝ := 4 + describe b.1

def stubFee (q : Stub) :=
  label q.1.natAbs + (mass stampFee q.2.1 + (label q.2.2.1 + label q.2.2.2))

def origin (B : ℕ) (q : ℤ) : ℝ := (q:ℝ)/2^B

def stencil (d : ℕ) (b : Stamp) : Row :=
  ⟨b.1.t,b.1.r,origin (if b.2 then d else b.1.t) (-b.1.c)⟩

theorem integer_tokens : Tokens (fun q : ℤ => label q.natAbs) 4 := by
  let f := fun q : ℤ => (q.natAbs,decide (0 ≤ q))
  have hi : Function.Injective f := by
    intro x y he
    simp only [f,Prod.mk.injEq,decide_eq_decide] at he
    omega
  exact ((label_tokens.pair bit_tokens).map hi (by intro q; simp [f])).weaken (by norm_num)

theorem stamp_tokens : Tokens stampFee (1/2) := by
  have h := ((clock_tokens.pair bit_tokens).raise 4).weaken
    (by linarith only [head_cost] : exp (-4)*(1/2*2) ≤ 1/2)
  unfold stampFee
  simpa only [add_zero] using h

theorem stub_tokens : Tokens stubFee 32 :=
  (integer_tokens.pair (stamp_tokens.lists.pair
    (label_tokens.pair label_tokens))).weaken (by norm_num)

def splice (m d B k : ℕ) : Class m := fun c v z =>
  ∃ q : Stub, shift (stubFee q)
    (across m d B k (origin B q.1) (q.2.1.map (stencil d)) q.2.2.1 q.2.2.2) c v z

theorem splice_bound {d k : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) (hk : d ≤ 2^(2^k))
    (m B : ℕ) :
    Bound d 0 (splice m d B k) (opening B * 32) := by
  refine Bound.byPieces (mul_nonneg (opening_pos _).le (by norm_num))
    (fun q : Stub => (across_bound hd h4 hk m B (origin B q.1)
      (q.2.1.map (stencil d)) q.2.2.1 q.2.2.2).shifted le_rfl (stubFee q)) ?_
        (fun _ _ _ h => h)
  intro S
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (stub_tokens.test S) (opening_pos _).le

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full Real
open scoped Classical

structure Frame (m : ℕ) where
  c : Counts
  v : Ring3 m
  long : Bool
  fee : ℝ

abbrev Table (m : ℕ) := List (Frame m)

variable {m d k B H E : ℕ} {a : Frame m} {s u : Table m} {v w : Ring3 m}

def span (d : ℕ) (a : Frame m) := width d a.c
def next (d : ℕ) (a : Frame m) := post d a.c a.v
def bundle (s : Table m) := s.flatMap Frame.c
def dur (d : ℕ) (s : Table m) := width d (bundle s)
def rank (s : Table m) := (bundle s).sum

structure Large (d k : ℕ) (a : Frame m) : Prop where
  canon : Canonical d (span d a) a.v
  wide : 8*(d+4) ≤ span d a
  lower : span d a ≤ 8*a.c.sum
  upper : 2*a.c.sum ≤ span d a
  offer : longRow m d k a.c a.v (a.fee - age (span d a)/256)

structure Proper (d B k : ℕ) (a : Frame m) : Prop where
  fit : fits d a.c
  pos : 0 < span d a
  nonneg : 0 ≤ a.fee
  small : a.long = false → span d a ≤ B
  large : a.long = true → Large d k a

inductive Linked (d B k : ℕ) {m : ℕ} : Ring3 m → Table m → Ring3 m → Prop
  | nil (v : Ring3 m) : Linked d B k v [] v
  | cons {a : Frame m} {s : Table m} {w : Ring3 m} :
      Proper d B k a → Linked d B k (next d a) s w → Linked d B k a.v (a::s) w

def extreme (d E : ℕ) (a : Frame m) : Prop := a.long = true ∧ E < span d a

def light (d E : ℕ) (a : Frame m) := if extreme d E a then 0 else age (span d a)

def aux (d : ℕ) (a : Frame m) : ℝ :=
  if a.long then age (span d a) else (span d a:ℝ)

def bump (d H : ℕ) (a : Frame m) : ℝ :=
  if a.long then 0 else penalty H (span d a) a.c.sum

def tariff (d H : ℕ) : ℝ := 30+d+H
def base (d H E : ℕ) (a : Frame m) := a.fee + tariff d H * light d E a

def scale (d : ℕ) : ℝ := 100+10*d

@[simp] theorem bundle_nil (m : ℕ) : bundle ([] : Table m) = [] := rfl
@[simp] theorem bundle_cons (a : Frame m) (s : Table m) : bundle (a::s) = a.c ++ bundle s := rfl
@[simp] theorem bundle_add (s u : Table m) : bundle (s++u) = bundle s ++ bundle u :=
  List.flatMap_append
@[simp] theorem dur_nil (d m : ℕ) : dur d ([] : Table m) = 0 := width_nil d
@[simp] theorem dur_cons (d : ℕ) (a : Frame m) (s : Table m) :
    dur d (a::s) = span d a + dur d s := width_add ..
@[simp] theorem dur_add (d : ℕ) (s u : Table m) : dur d (s++u) = dur d s + dur d u := by
  simp only [dur,bundle_add,width_add]
@[simp] theorem rank_nil (m : ℕ) : rank ([] : Table m) = 0 := rfl
@[simp] theorem rank_cons (a : Frame m) (s : Table m) : rank (a::s) = a.c.sum + rank s :=
  List.sum_append
@[simp] theorem rank_add (s u : Table m) : rank (s++u) = rank s + rank u := by
  simp only [rank,bundle_add,List.sum_append]

theorem Linked.exit (h : Linked d B k v s w) : post d (bundle s) v = w := by
  induction h with
  | nil => simp
  | cons _ _ ih => rw [bundle_cons,post_add]; exact ih

theorem Linked.all (h : Linked d B k v s w) : ∀ a ∈ s, Proper d B k a := by
  induction h with
  | nil => simp
  | cons ha _ ih => simpa using And.intro ha ih

theorem Linked.fit (h : Linked d B k v s w) : fits d (bundle s) := by
  induction h with
  | nil => exact fits_nil d
  | cons ha _ ih => exact fits_add.mpr ⟨ha.fit,ih⟩

theorem Linked.append {x : Ring3 m} (h : Linked d B k v s w) (g : Linked d B k w u x) :
    Linked d B k v (s++u) x := by
  induction h with
  | nil => exact g
  | cons ha _ ih => exact .cons ha (ih g)

theorem Linked.cut (h : Linked d B k v (s++u) w) :
    ∃ x, Linked d B k v s x ∧ Linked d B k x u w := by
  induction s generalizing v with
  | nil => exact ⟨v,.nil _,h⟩
  | cons a s ih =>
    cases h with
    | cons ha ht =>
      obtain ⟨x,hx,hy⟩ := ih ht
      exact ⟨x,.cons ha hx,hy⟩

theorem Linked.nonempty (h : Linked d B k v (a::s) w) :
    v = a.v ∧ Proper d B k a ∧ Linked d B k (next d a) s w := by
  cases h with
  | cons ha ht => exact ⟨rfl,ha,ht⟩

theorem scale_ge (d : ℕ) : 100 ≤ scale d := by unfold scale; simp
theorem scale_pos (d : ℕ) : 0 < scale d := lt_of_lt_of_le (by norm_num) (scale_ge d)
theorem tariff_ge (d H : ℕ) : 30 ≤ tariff d H := by
  unfold tariff; linarith only [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) H]

theorem light_nonneg (d E : ℕ) (a : Frame m) : 0 ≤ light d E a := by
  unfold light; split
  · exact le_rfl
  exact (age_pos _).le

theorem aux_nonneg (d : ℕ) (a : Frame m) : 0 ≤ aux d a := by
  unfold aux; split
  · exact (age_pos _).le
  exact Nat.cast_nonneg _

theorem bump_nonneg (d H : ℕ) (a : Frame m) : 0 ≤ bump d H a := by
  unfold bump; split
  · exact le_rfl
  exact penalty_nonneg ..

theorem Proper.base_nonneg (h : Proper d B k a) (H E : ℕ) : 0 ≤ base d H E a := by
  exact add_nonneg h.nonneg (mul_nonneg (le_trans (by norm_num) (tariff_ge d H)) (light_nonneg ..))

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full Real
open scoped Classical

variable {m d k B : ℕ} {a : Frame m} {b : Step}

def levelOf (d : ℕ) (b : Stamp) := if b.2 then d else b.1.t

structure Stamped (d B : ℕ) (a : Frame m) (b : Stamp) : Prop where
  match' : matchRow m d (stencil d b) a.c a.v 0
  cost : stampFee b ≤ scale d * aux d a
  depth : levelOf d b ≤ B
  mag : |(b.1.c:ℝ)| ≤ 2^(2*B+1)

theorem affine {j : ℕ} (a : Frame m)
    (h : (3:ℝ)^a.c.sum * scaled j a.v =
      2^(span d a)*(scaled j (next d a)+(b.c:ℝ))) :
    line d a.c a.v (origin j (-b.c)) := by
  unfold scaled next span at h
  unfold line origin
  rw [Int.cast_neg]
  field_simp
  linear_combination -h

theorem Proper.short_stamp (h : Proper d B k a) (hl : a.long = false) :
    ∃ b : Stamp, Stamped d B a b := by
  obtain ⟨c,hc⟩ := post_grid d a.c a.v
  let t := span d a
  let b : Step := ⟨t,a.c.sum,c⟩
  have he : (3:ℝ)^b.r * scaled t a.v = 2^b.t*(scaled t (next d a)+(b.c:ℝ)) := by
    change (3:ℝ)^a.c.sum * (2^t*centre a.v) =
      2^t*(2^t*centre (post d a.c a.v)+(c:ℝ))
    rw [← hc]
    change (3:ℝ)^a.c.sum * (2^t*centre a.v) = 2^t*(2^t*_+(_-2^t*_))
    ring
  have ht : b.t ≤ B := h.small hl
  have hr : b.r ≤ b.t := h.fit.bound
  have hx := scaled_bound t (next d a)
  have hy := scaled_bound t a.v
  refine ⟨(b,false),⟨h.fit,rfl,rfl,affine (b:=b) (j:=t) a he,rfl⟩,?_,ht,?_⟩
  · rw [stampFee,aux,ite_eq_right (by simp [hl])]
    have hp : (1:ℝ) ≤ b.t := by exact_mod_cast (show 1 ≤ b.t from h.pos)
    have hh := describe_linear hr hx hy he
    change 4+describe b ≤ scale d * b.t
    change describe b ≤ 16*age b.t + 4*(b.t:ℝ)+4*b.t at hh
    linarith only [hh,hp,age_le b.t,mul_le_mul_of_nonneg_right
      (scale_ge d) (Nat.cast_nonneg b.t)]
  · have hu : (3:ℝ)^b.r*2^t ≤ 2^b.t*2^(2*B) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((three_pow_le _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
    exact carry_estimate hu
      (hx.trans (pow_le_pow_right₀ (by norm_num) (by change b.t ≤ 2*B; omega))) hy he

theorem Proper.long_stamp (h : Proper d B k a) (hl : a.long = true) (hd : d ≤ B) :
    ∃ b : Stamp, Stamped d B a b := by
  have hg := h.large hl
  obtain ⟨c,hc⟩ := hg.canon.motion h.fit.bound
  let b : Step := ⟨span d a,a.c.sum,c⟩
  have hm : Motion d (scaled d (next d a)) b (scaled d a.v) := hc
  have hr : regular b := ⟨hg.lower,hg.upper⟩
  have hx := scaled_bound d (next d a)
  refine ⟨(b,true),⟨h.fit,rfl,rfl,affine (b:=b) (j:=d) a hm.link,rfl⟩,?_,hd,?_⟩
  · rw [stampFee,aux,ite_eq_left hl]
    change 4+describe b ≤ scale d * age b.t
    have hu := mul_le_mul_of_nonneg_left (age_one b.t) (Nat.cast_nonneg d)
    unfold scale
    linarith only [describe_regular hm hx hr,age_one b.t,hu,Nat.cast_nonneg (α:=ℝ) d]
  · have he : (3:ℝ)^b.r ≤ 2^b.t :=
      (three_pow_le _).trans (pow_le_pow_right₀ (by norm_num) hr.2)
    exact (carry_estimate (mul_le_mul_of_nonneg_right he (by positivity)) hx hm.small
      hm.link).trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem Proper.stamp (h : Proper d B k a) (hd : d ≤ B) :
    ∃ b : Stamp, Stamped d B a b := by
  cases he : a.long with
  | false => exact h.short_stamp he
  | true => exact h.long_stamp he hd

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full Real
open scoped Classical

variable {m d k B H E : ℕ} {a : Frame m} {s : Table m} {v w : Ring3 m}

def anchor (B : ℕ) := label (2^(3*B+1))

theorem anchor_nonneg (B : ℕ) : 0 ≤ anchor B := by
  unfold anchor label
  exact mul_nonneg (by norm_num) (log_nonneg (by simp))

theorem Proper.reference (h : Proper d B k a) (hd : d ≤ B) :
    ∃ q, line d a.c a.v (origin B q) ∧ label q.natAbs ≤ anchor B := by
  obtain ⟨b,hb⟩ := h.stamp hd
  let n := levelOf d b
  let q : ℤ := 2^(B-n)*(-b.1.c)
  have hn : n ≤ B := hb.depth
  have he : origin B q = origin n (-b.1.c) := by
    unfold origin q
    push_cast
    rw [show (2:ℝ)^B = 2^(B-n)*2^n by rw [← pow_add,Nat.sub_add_cancel hn]]
    field_simp
  refine ⟨q,by rw [he]; exact hb.match'.2.2.2.1,?_⟩
  have ht : |(q:ℝ)| ≤ 2^(3*B+1) := by
    unfold q
    push_cast
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(B-n)),abs_neg]
    exact (mul_le_mul_of_nonneg_left hb.mag (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  apply label_mono
  have ht' : (q.natAbs:ℝ) ≤ 2^(3*B+1) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]; exact ht
  exact_mod_cast ht'

theorem Proper.firstRow (h : Proper d B k a) (H E : ℕ) :
    ∃ y, first m d B k a.c a.v y ∧ y ≤ base d H E a := by
  cases he : a.long with
  | false => exact ⟨0,Or.inl ⟨h.fit,h.small he,rfl⟩,h.base_nonneg H E⟩
  | true =>
    have hh := (h.large he).offer
    refine ⟨_,Or.inr hh,?_⟩
    exact (sub_le_self _ (div_nonneg (age_pos _).le (by norm_num))).trans
      (le_add_of_nonneg_right (mul_nonneg (le_trans (by norm_num) (tariff_ge d H))
        (light_nonneg ..)))

theorem Linked.stamps (h : Linked d B k v s w) (hd : d ≤ B) :
    ∃ l, shape m d (l.map (stencil d)) (bundle s) v 0 ∧
      mass stampFee l ≤ scale d * mass (aux d) s := by
  induction h with
  | nil => exact ⟨[],⟨rfl,rfl⟩,by simp⟩
  | @cons a s w ha _ ih =>
    obtain ⟨b,hb⟩ := ha.stamp hd
    obtain ⟨l,hl,he⟩ := ih
    refine ⟨b::l,⟨a.c,bundle s,0,0,rfl,(add_zero _).symm,hb.match',hl⟩,?_⟩
    rw [mass_cons,mass_cons,mul_add]
    exact add_le_add hb.cost he

theorem Linked.rank_le (h : Linked d B k v s w) : rank s ≤ dur d s := h.fit.bound

theorem Linked.base_nonneg (h : Linked d B k v s w) (H E : ℕ) :
    0 ≤ mass (base d H E) s := mass_nonneg fun a ha => (h.all a ha).base_nonneg H E

def rateD (t : ℕ) := 2*log (1+2*(t:ℝ))

theorem rateD_nonneg (t : ℕ) : 0 ≤ rateD t := mul_nonneg (by norm_num)
  (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) t]))

theorem rateD_mono : Monotone rateD := by
  intro i j he
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num)))) (by norm_num)

theorem rateD_le {r t : ℕ} (hr : r ≤ t) (d : ℕ) : label t + label r ≤ scale d * rateD t := by
  have he := log_le_log (by positivity : (0:ℝ)<1+t)
    (show 1+(t:ℝ) ≤ 1+2*t by linarith only [Nat.cast_nonneg (α:=ℝ) t])
  have hm := label_mono hr
  have hh := mul_le_mul_of_nonneg_right (scale_ge d) (rateD_nonneg t)
  have hn := rateD_nonneg t
  unfold rateD label at *
  linarith only [he,hm,hh,hn]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full MathFind.Bridge Real
open scoped Classical

structure Rules (d B k : ℕ) (K J : ℝ) : Prop where
  hd : 0 < d
  wide : d+4 ≤ B
  four : 4 ∣ d
  powerOf : d ≤ 2^(2^k)
  price : 1 ≤ K
  strips : ∀ m H, Bound d power (strip m d H B) K
  start : 0 ≤ J
  slack : (opening B*32 + 1/8) * exp (-J) * K ≤ 1/2

def joint (B : ℕ) (J : ℝ) := anchor B + J

def enough (J : ℝ) (E : ℕ) := ∀ t > E, J ≤ age t/256

def separator (m d B k : ℕ) (J : ℝ) : Class m := fun c v z =>
  shift J (fun c v y => splice m d B k c v y ∨ longRow m d k c v y) c v z

def grammar (m d H B k : ℕ) (J : ℝ) : Class m :=
  cat d (strip m d H B)
    (star d (cat d (separator m d B k J) (strip m d H B)))

variable {d B k k₀ m H : ℕ} {J K : ℝ}

theorem rules_exist (hd : Settings d k₀) (hb : d+4 ≤ B) (hk : k₀ ≤ k) :
    ∃ K J, Rules d B k K J := by
  obtain ⟨K,hp,hs⟩ := strip_bound hd.pos hd.entropy hb
  have ht : d ≤ 2^(2^k) := hd.fitsScale.trans
    (pow_le_pow_right₀ (by decide) (pow_le_pow_right₀ (by decide) hk))
  let M := opening B*32 + 1/8
  have hM : 1 ≤ M := by
    unfold M opening
    linarith only [show 0 ≤ ((B+1:ℕ):ℝ)*(1+3^B) by positivity]
  have hn := one_le_mul_of_one_le_of_one_le hM hp
  let J := 4 + log (M*K)
  refine ⟨K,J,hd.pos,hb,hd.exactFour,ht,hp,hs,add_nonneg (by norm_num) (log_nonneg hn),?_⟩
  change M * exp (-(4+log (M*K))) * K ≤ 1/2
  rw [neg_add,exp_add,exp_neg (log _),exp_log (zero_lt_one.trans_le hn)]
  have hi : M*K ≠ 0 := (zero_lt_one.trans_le hn).ne'
  exact le_trans (le_of_eq (show M*(exp (-4)*(M*K)⁻¹)*K = exp (-4) by
    rw [show M*(exp (-4)*(M*K)⁻¹)*K = exp (-4)*(M*K)*(M*K)⁻¹ by ring,
      mul_assoc,mul_inv_cancel₀ hi,mul_one])) (head_cost.trans (by norm_num))

theorem Rules.joint_nonneg (h : Rules d B k K J) : 0 ≤ joint B J := by
  exact add_nonneg (anchor_nonneg _) h.start

theorem enough_of {G : ℕ} (hg : 512*J ≤ G) : enough J (2^G) := by
  intro t ht
  have ht' : (2:ℝ)^G ≤ 1+t := by
    exact_mod_cast (show (2:ℕ)^G ≤ 1+t by omega)
  have he := log_le_log (by positivity) ht'
  rw [log_pow] at he
  unfold age
  linarith only [he,hg,mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg G)]

theorem Rules.grammar_bound (h : Rules d B k K J) (m H : ℕ) :
    Bound d power (grammar m d H B k J) (K*2) := by
  let Q : Class m := fun c v y => splice m d B k c v y ∨ longRow m d k c v y
  have hq := (splice_bound h.hd h.four h.powerOf m B).union
    (longRow_bound h.hd h.four h.powerOf m) (R:=Q) (fun _ _ _ h => h)
  have hs : Bound d power (separator m d B k J) ((opening B*32 + 1/8)*exp (-J)) :=
    hq.transport le_rfl power_pos.le (fun _ _ _ ⟨y,hy,hz⟩ => ⟨y,hy,hz.ge⟩)
  exact (h.strips m H).append ((hs.append (h.strips m H)).weaken h.slack).starBound

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full Real
open scoped Classical

variable {m d H B k E : ℕ} {J : ℝ} {v : Ring3 m} {c e : Counts}
  {x y : ℝ} {a : Frame m}

theorem grammar_nil (m d H B k : ℕ) (J : ℝ) (v : Ring3 m) :
    grammar m d H B k J [] v 0 :=
  ⟨[],[],0,0,rfl,(add_zero _).symm,⟨star_nil ..,Nat.zero_le _⟩,star_nil ..⟩

theorem grammar_plain (hs : (c++e).sum ≤ m) (hc : tile m d H B c v x)
    (he : grammar m d H B k J e (post d c v) y) :
    grammar m d H B k J (c++e) v (x+y) := by
  obtain ⟨f,g,z,t,rfl,rfl,⟨hf,_⟩,hg⟩ := he
  refine ⟨c++f,g,x+z,t,(List.append_assoc ..).symm,(add_assoc ..).symm,
    ⟨star_step hc hf,?_⟩,by rw [post_add]; exact hg⟩
  rw [← List.append_assoc,List.sum_append] at hs
  omega

theorem grammar_barrier (hc : separator m d B k J c v x)
    (he : grammar m d H B k J e (post d c v) y) :
    grammar m d H B k J (c++e) v (x+y) := by
  obtain ⟨f,g,z,t,rfl,rfl,hf,hg⟩ := he
  refine ⟨[],c++(f++g),0,x+(z+t),rfl,(zero_add _).symm,
    ⟨star_nil ..,Nat.zero_le _⟩,?_⟩
  rw [post_nil,← List.append_assoc,← add_assoc]
  exact star_step ⟨c,f,x,z,rfl,rfl,hc,hf⟩ (by rw [post_add]; exact hg)

theorem small_le (d H B t : ℕ) : smallFee d H B t ≤ tariff d H * age t := by
  have hp := mul_le_mul_of_nonneg_left (age_one t)
    (show 0 ≤ (d:ℝ)+H by positivity)
  have hh := age_one t
  unfold age at hp hh
  unfold smallFee tariff overhead age label
  split <;> linarith only [hh,hp]

theorem medium_le (d H t : ℕ) : mediumFee t ≤ tariff d H * age t := by
  have hp := mul_le_mul_of_nonneg_right (tariff_ge d H) (age_pos t).le
  have hh := age_one t
  unfold mediumFee media label
  unfold age at *
  linarith only [hh,hp]

theorem Proper.tile_offer (h : Proper d B k a) (H : ℕ) (he : ¬extreme d E a) :
    ∃ z, tile m d H B a.c a.v z ∧ z ≤ base d H E a + scale d*bump d H a := by
  rw [base,light,ite_eq_right he]
  cases hl : a.long with
  | false =>
    let t := span d a
    let P := penalty H t a.c.sum
    have hf : free m d H B t a.c a.v P := ⟨h.fit,rfl,h.pos,h.small hl,rfl⟩
    refine ⟨P+smallFee d H B t,Or.inl ⟨t,P,hf,rfl⟩,?_⟩
    rw [bump,ite_eq_right (by simp [hl])]
    have hh := mul_le_mul_of_nonneg_right (scale_ge d) (penalty_nonneg H t a.c.sum)
    change P+_ ≤ a.fee+_+_ * P
    unfold P
    linarith only [hh,small_le d H B t,h.nonneg,penalty_nonneg H t a.c.sum]
  | true =>
    have hg := h.large hl
    have ht : covered m d (span d a) a.c a.v 0 :=
      ⟨h.fit,rfl,hg.canon.toOpenRun,hg.wide,hg.lower,hg.upper,rfl⟩
    refine ⟨_,Or.inr ⟨_,0,ht,rfl⟩,?_⟩
    rw [bump,ite_eq_left hl,mul_zero,add_zero,zero_add]
    exact (medium_le ..).trans (le_add_of_nonneg_left h.nonneg)

theorem Proper.extreme_offer (h : Proper d B k a) (H : ℕ)
    (he : extreme d E a) (hj : enough J E) :
    ∃ z, separator m d B k J a.c a.v z ∧ z ≤ base d H E a + scale d*bump d H a := by
  have hh := (h.large he.1).offer
  refine ⟨_,⟨_,Or.inr hh,rfl⟩,?_⟩
  rw [base,light,ite_eq_left he,bump,ite_eq_left he.1]
  linarith only [hj _ he.2]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full Real
open scoped Classical

variable {m d H B k E : ℕ} {J K κ : ℝ} {v w : Ring3 m}
  {a : Frame m} {s t : Table m}

def crossCost (d : ℕ) (κ : ℝ) (s t : Table m) := κ + mass (aux d) s + rateD (dur d t)

def available (d : ℕ) (a : Frame m) (s t : Table m) :=
  room (dur d (a::s)) (rank (a::s) + rank t)

theorem crossCost_nonneg (h : 0 ≤ κ) (d : ℕ) (s t : Table m) :
    0 ≤ crossCost d κ s t := by
  exact add_nonneg (add_nonneg h (mass_nonneg (fun _ _ => aux_nonneg ..))) (rateD_nonneg _)

theorem Linked.splice_offer (h : Linked d B k v ((a::s)++t) w) (hd : d ≤ B)
    (hc : available d a s t) (H E : ℕ) :
    ∃ z, splice m d B k (bundle ((a::s)++t)) v z ∧
      z ≤ mass (base d H E) ((a::s)++t) + anchor B +
        scale d*mass (aux d) s + scale d*rateD (dur d t) := by
  obtain ⟨x,hx,ht⟩ := h.cut
  obtain ⟨rfl,ha,hs⟩ := hx.nonempty
  obtain ⟨q,hq,hq'⟩ := ha.reference hd
  obtain ⟨y,hy,hy'⟩ := ha.firstRow H E
  obtain ⟨l,hl,hl'⟩ := hs.stamps hd
  let u : Stub := (q,l,dur d t,rank t)
  refine ⟨y+stubFee u,⟨u,y,?_,rfl⟩,?_⟩
  · refine ⟨a.c,bundle s,bundle t,?_,hy,hq,hl,ht.fit,rfl,rfl,hc⟩
    rw [bundle_add,bundle_cons]
  · have hh := rateD_le ht.rank_le d
    have h₁ := hs.base_nonneg H E
    have h₂ := ht.base_nonneg H E
    rw [mass_add,mass_cons]
    simp only [stubFee,u]
    linarith only [hq',hy',hl',hh,h₁,h₂]

theorem Linked.pair_offer (h : Linked d B k v ((a::s)++t) w) (hr : Rules d B k K J)
    (hc : available d a s t) (H E : ℕ) :
    ∃ z, separator m d B k J (bundle ((a::s)++t)) v z ∧
      z ≤ mass (base d H E) ((a::s)++t) + scale d*crossCost d (joint B J) s t := by
  obtain ⟨z,hz,he⟩ := h.splice_offer (by have := hr.wide; omega) hc H E
  refine ⟨z+J,⟨z,Or.inl hz,rfl⟩,?_⟩
  have hs := mul_le_mul_of_nonneg_right (scale_ge d) hr.joint_nonneg
  have hn := hr.joint_nonneg
  unfold crossCost joint at *
  linarith only [he,hs,hn]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Collision (Ring3)
open MathFind.Raw MathFind.Full Real
open scoped Classical

inductive Route (d H : ℕ) (κ : ℝ) {m : ℕ} : Table m → ℝ → Prop
  | nil : Route d H κ (m:=m) [] 0
  | one {s : Table m} {x : ℝ} (a : Frame m) :
      Route d H κ s x → Route d H κ (a::s) (bump d H a+x)
  | pair {a : Frame m} {s t u : Table m} {x : ℝ} :
      available d a s t → Route d H κ u x →
        Route d H κ (((a::s)++t)++u) (crossCost d κ s t+x)

variable {m d H B k E : ℕ} {J K κ x y : ℝ} {v w : Ring3 m}
  {a : Frame m} {s t u : Table m}

theorem Route.nonneg (h : Route d H κ s x) (hk : 0 ≤ κ) : 0 ≤ x := by
  induction h with
  | nil => exact le_rfl
  | one _ _ ih => exact add_nonneg (bump_nonneg ..) ih
  | pair _ _ ih => exact add_nonneg (crossCost_nonneg hk ..) ih

theorem Route.append (h : Route d H κ s x) (g : Route d H κ t y) :
    Route d H κ (s++t) (x+y) := by
  induction h with
  | nil => simpa using g
  | one a _ ih => rw [List.cons_append,add_assoc]; exact .one a ih
  | pair h _ ih => rw [List.append_assoc,add_assoc]; exact .pair h ih

theorem Route.plain (d H : ℕ) (κ : ℝ) (s : Table m) :
    Route d H κ s (mass (bump d H) s) := by
  induction s with
  | nil => exact .nil
  | cons a s ih => exact .one a ih

theorem Route.single (d H : ℕ) (κ : ℝ) (a : Frame m) :
    Route d H κ [a] (bump d H a) := by simpa using Route.one (d:=d) (H:=H) (κ:=κ) a .nil

theorem Route.link (h : available d a s t) (H : ℕ) (κ : ℝ) :
    Route d H κ ((a::s)++t) (crossCost d κ s t) := by
  simpa using Route.pair (H:=H) (κ:=κ) h .nil

theorem Route.recover (h : Route d H (joint B J) s x)
    (hr : Rules d B k K J) (he : enough J E)
    (hs : Linked d B k v s w) (hm : rank s ≤ m) :
    ∃ z, grammar m d H B k J (bundle s) v z ∧
      z ≤ mass (base d H E) s + scale d*x := by
  induction h generalizing v with
  | nil => exact ⟨0,grammar_nil ..,by simp⟩
  | @one s x a _ ih =>
    obtain ⟨rfl,ha,ht⟩ := hs.nonempty
    obtain ⟨z,hz,hz'⟩ := ih ht ((Nat.le_add_left ..).trans (rank_cons a s ▸ hm))
    by_cases hh : extreme d E a
    · obtain ⟨y,hy,hy'⟩ := ha.extreme_offer H hh he
      exact ⟨_,grammar_barrier hy hz,by rw [mass_cons]; linarith only [hy',hz']⟩
    · obtain ⟨y,hy,hy'⟩ := ha.tile_offer H hh
      exact ⟨_,grammar_plain hm hy hz,by rw [mass_cons]; linarith only [hy',hz']⟩
  | @pair a s t u x h _ ih =>
    obtain ⟨p,hp,hu⟩ := hs.cut
    have hn : rank u ≤ m := (Nat.le_add_left ..).trans ((rank_add _ _).symm.trans_le hm)
    obtain ⟨z,hz,hz'⟩ := ih hu hn
    obtain ⟨y,hy,hy'⟩ := hp.pair_offer hr h H E
    rw [← hp.exit] at hz
    rw [bundle_add,mass_add]
    exact ⟨_,grammar_barrier hy hz,by linarith only [hy',hz']⟩

end MathFind.Scan
end
end
