import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkPairs

section FileWalkRoutes

namespace AdjacentPair.Walk
open Finset
noncomputable section

/-- A vertex in a path records the sign and the signed integer offset. -/
abbrev Slot := Bool × ℤ

structure Route where
  d : ℤ
  nodes : List Slot

namespace Route
def one (a b : ℤ) : Route := ⟨b-a,[(true,-a)]⟩

def join (p q : Route) : Route :=
  ⟨p.d + q.d, p.nodes ++ (false,p.d) ::
    q.nodes.map (fun t => (t.1,p.d + t.2))⟩

def mid (p : Route) : List ℤ := p.nodes.map Prod.snd
def front (p : Route) : List ℤ := 0 :: p.mid
def back (p : Route) : List ℤ := p.mid ++ [p.d]
def all (p : Route) : List ℤ := 0 :: p.back

@[simp] theorem join_d (p q : Route) : (p.join q).d = p.d + q.d := rfl

theorem mid_join (p q : Route) :
    (p.join q).mid = p.back ++ q.mid.map (p.d + ·) := by
  simp [join,mid,back,List.map_map,Function.comp_def]

theorem mid_join' (p q : Route) :
    (p.join q).mid = p.mid ++ q.front.map (p.d + ·) := by
  rw [mid_join]
  simp [back,front]

theorem front_join (p q : Route) :
    (p.join q).front = p.front ++ q.front.map (p.d + ·) := by
  simp [front, mid_join, back]

theorem back_join (p q : Route) :
    (p.join q).back = p.back ++ q.back.map (p.d + ·) := by
  simp [back,mid_join]

theorem all_join (p q : Route) :
    (p.join q).all = p.all ++ q.back.map (p.d + ·) := by
  rw [all,back_join]
  rfl

theorem size_back (p : Route) : p.back.length = p.nodes.length + 1 := by
  simp [back,mid]
theorem size_front (p : Route) : p.front.length = p.nodes.length + 1 := by
  simp [front,mid]
theorem size_all (p : Route) : p.all.length = p.nodes.length + 1 + 1 := by
  rw [all,List.length_cons,size_back]

end Route

/-- The sample space is retained, even if different samples give the same route. -/
structure Family where
  ι : Type
  S : Finset ι
  ne : S.Nonempty
  path : ι → Route

namespace Family

def first {U : Finset ℤ} (hu : U.Nonempty) : Family where
  ι := ℤ × ℤ
  S := U ×ˢ U
  ne := hu.product hu
  path w := Route.one w.1 w.2

def double (F : Family) : Family where
  ι := F.ι × F.ι
  S := F.S ×ˢ F.S
  ne := F.ne.product F.ne
  path w := (F.path w.1).join (F.path w.2)

def level {U : Finset ℤ} (hu : U.Nonempty) : ℕ → Family
  | 0 => first hu
  | j+1 => (level hu j).double

def delta (F : Family) (i : F.ι) : ℤ := (F.path i).d
def law (F : Family) := Law.ofMap F.ne F.delta

theorem double_delta (F : Family) (a b : F.ι) :
    F.double.delta (a,b) = F.delta a + F.delta b := rfl

theorem double_avg (F : Family) (f : F.double.ι → ℝ) :
    av F.double.S f = av F.S (fun i => av F.S (fun j => f (i,j))) :=
  av_product F.S F.S f

theorem first_avg {U : Finset ℤ} (hu : U.Nonempty) (f : (first hu).ι → ℝ) :
    av (first hu).S f = av U (fun i => av U (fun j => f (i,j))) :=
  av_product U U f

theorem length {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) (i : (level hu j).ι) :
    ((level hu j).path i).nodes.length + 1 = 2 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let F := level hu j
    change F.ι × F.ι at i
    obtain ⟨i₁,i₂⟩ := i
    change ((F.path i₁).join (F.path i₂)).nodes.length + 1 = _
    simp only [Route.join,List.length_append,List.length_cons,List.length_map,pow_succ]
    have h := ih i₁
    have h' := ih i₂
    unfold F
    omega

theorem odd {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) (i : (level hu j).ι) :
    ∃ z, (true,z) ∈ ((level hu j).path i).nodes := by
  induction j with
  | zero =>
    change ℤ × ℤ at i
    exact ⟨-i.1,List.mem_cons_self⟩
  | succ j ih =>
    let F := level hu j
    change F.ι × F.ι at i
    obtain ⟨z,hz⟩ := ih i.1
    exact ⟨z,List.mem_append_left _ hz⟩

theorem push (F : Family) (f : ℤ → ℝ) :
    F.law.mean f = av F.S (fun i => f (F.delta i)) :=
  Law.push _ _ _

theorem double_law (F : Family) (f : ℤ → ℝ) :
    F.double.law.mean f = F.law.mean (fun x => F.law.mean (fun y => f (x+y))) := by
  rw [push,double_avg,push]
  apply av_congr
  intro i _
  rw [push]
  rfl

theorem double_support (F : Family) (x : ℤ) :
    x ∈ F.double.law.support ↔ ∃ d ∈ F.law.support, ∃ e ∈ F.law.support, d + e = x := by
  change x ∈ (F.S ×ˢ F.S).image F.double.delta ↔ _
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hi,hx⟩ := mem_image.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    exact ⟨_,mem_image_of_mem F.delta hi,_,mem_image_of_mem F.delta hj,hx⟩
  · rintro ⟨d,hd,e,he,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

theorem law_exists (F : Family) {x : ℤ} (h : x ∈ F.law.support) :
    ∃ i ∈ F.S, F.delta i = x := mem_image.mp h

end Family

open scoped Classical
def event (P : Prop) : ℝ := if P then 1 else 0

theorem event_nonneg (P : Prop) : 0 ≤ event P := by unfold event; split <;> norm_num
theorem event_le_one (P : Prop) : event P ≤ 1 := by unfold event; split <;> norm_num
@[simp] theorem event_true {P : Prop} (h : P) : event P = 1 := ite_eq_left h
@[simp] theorem event_false {P : Prop} (h : ¬P) : event P = 0 := ite_eq_right h
theorem event_le {P Q : Prop} (h : P → Q) : event P ≤ event Q := by
  by_cases hp : P
  · rw [event_true hp,event_true (h hp)]
  · rw [event_false hp]; exact event_nonneg _
theorem event_union {P Q R : Prop} (h : P → Q ∨ R) :
    event P ≤ event Q + event R := by
  by_cases hp : P
  · rw [event_true hp]
    rcases h hp with h|h
    · rw [event_true h]; exact le_add_of_nonneg_right (event_nonneg _)
    · rw [event_true h]; exact le_add_of_nonneg_left (event_nonneg _)
  · rw [event_false hp]; exact add_nonneg (event_nonneg _) (event_nonneg _)

variable {ι : Type*}
theorem av_eq_event (S : Finset ι) (f : ι → ℤ) (a : ℤ) :
    av S (fun i => event (f i = a)) = ((Law.fibre S f a).card:ℝ) / S.card := by
  classical
  rw [av_apply]
  congr 1
  rw [show ((Law.fibre S f a).card:ℝ) = ∑ _i ∈ Law.fibre S f a, (1:ℝ) by simp]
  unfold Law.fibre
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = a <;> simp [event,h]

theorem av_point (U : Finset ℤ) (a : ℤ) :
    av U (fun i => event (i = a)) ≤ 1 / (U.card:ℝ) := by
  rw [av_eq_event]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : Law.fibre U id a ⊆ {a} := by
    intro i hi
    exact mem_singleton.mpr (Law.mem_fibre.mp hi).2
  exact_mod_cast show (Law.fibre U id a).card ≤ 1 by simpa using card_le_card h

theorem av_list {S : Finset ι} (L : List ℤ) (P : ℤ → ι → Prop) {B : ℝ}
    (h : ∀ x, av S (fun i => event (P x i)) ≤ B) :
    av S (fun i => event (∃ x ∈ L, P x i)) ≤ L.length * B := by
  induction L with
  | nil => simp [av_apply,event]
  | cons x xs ih =>
    refine le_trans (av_mono (g := fun i => event (P x i) +
      event (∃ y ∈ xs, P y i)) (fun i _ => event_union ?_)) ?_
    · rintro ⟨y,hy,hp⟩
      rcases List.mem_cons.mp hy with h|h
      · subst y; exact Or.inl hp
      · exact Or.inr ⟨y,h,hp⟩
    · rw [av_add,List.length_cons,Nat.cast_succ]
      linarith only [h x,ih]

theorem av_fibre_event (S : Finset ι) (f : ι → ℤ) (a : ℤ) (P : ι → Prop)
    (hs : S.Nonempty) :
    av (Law.fibre S f a) (fun i => event (P i)) * (Law.ofMap hs f).w a =
    av S (fun i => event (f i = a ∧ P i)) := by
  let R := Law.fibre S f a
  have he : ∑ i ∈ S, event (f i = a ∧ P i) = ∑ i ∈ R, event (P i) := by
    unfold R Law.fibre
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : f i = a <;> simp [event,h]
  rw [av_apply,av_apply,he]
  change (∑ i ∈ R, event (P i)) / R.card * ((R.card:ℝ)/S.card) = _
  by_cases h : R.Nonempty
  · have h1 := h.card_pos
    have h2 := hs.card_pos
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

namespace Family

def hit (F : Family) (a : ℤ) (i : F.ι) := a ∈ (F.path i).back
def rhit (F : Family) (a : ℤ) (i : F.ι) := a + F.delta i ∈ (F.path i).front
def bad (F : Family) (i : F.ι) := ¬(F.path i).all.Nodup
def meet (F : Family) (i j : F.ι) := ∃ x ∈ (F.path i).mid, x ∈ (F.path j).mid

theorem forward {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) (a : ℤ) :
    av (level hu j).S (fun i => event ((level hu j).hit a i)) ≤
      (2 * 2 ^ j : ℝ) / U.card := by
  induction j generalizing a with
  | zero =>
    rw [level,first_avg]
    have ht := av_const hu (1 / (U.card:ℝ))
    have h1 := av_point U (-a)
    have h2 (x : ℤ) := av_point U (a+x)
    refine le_trans (av_mono (g := fun x => event (x = -a) + 1/U.card) ?_) ?_
    · intro x _
      rw [← av_const hu (event (x = -a))]
      apply le_trans _ (add_le_add_right (h2 x) _)
      rw [← av_add]
      apply av_mono
      intro y _
      apply event_union
      change a ∈ ([-x,y-x] : List ℤ) → _
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · rw [av_add,ht]
      refine (add_le_add_left h1 _).trans_eq ?_
      norm_num
      ring
  | succ j ih =>
    let F := level hu j
    rw [level,double_avg]
    let b := (2 * 2 ^ j : ℝ) / U.card
    refine le_trans (av_mono (g := fun x => event (F.hit a x) + b) ?_) ?_
    · intro x _
      have h2 := ih (a - F.delta x)
      rw [← av_const F.ne (event (F.hit a x))]
      apply le_trans _ (add_le_add_right h2 _)
      rw [← av_add]
      apply av_mono
      intro y _
      apply event_union
      change a ∈ ((F.path x).join (F.path y)).back → _
      rw [Route.back_join,List.mem_append]
      rintro (h|h)
      · exact Or.inl h
      · obtain ⟨z,hz,he⟩ := List.mem_map.mp h
        right
        change a - (F.path x).d ∈ _
        rw [← he,add_sub_cancel_left]
        exact hz
    · rw [av_add,av_const F.ne]
      have hx : av F.S (fun i => event (F.hit a i)) ≤ b := ih a
      refine (add_le_add_left hx _).trans_eq ?_
      unfold b
      rw [pow_succ]
      ring

theorem backward {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) (a : ℤ) :
    av (level hu j).S (fun i => event ((level hu j).rhit a i)) ≤
      (2 * 2 ^ j : ℝ) / U.card := by
  induction j generalizing a with
  | zero =>
    rw [level,first_avg,av_comm]
    have h1 := av_point U (-a)
    have h2 (y : ℤ) := av_point U (a+y)
    refine le_trans (av_mono (g := fun y => event (y = -a) + 1/U.card) ?_) ?_
    · intro y _
      rw [← av_const hu (event (y = -a))]
      apply le_trans _ (add_le_add_right (h2 y) _)
      rw [← av_add]
      apply av_mono
      intro x _
      apply event_union
      change a + (y-x) ∈ ([0,-x] : List ℤ) → _
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · rw [av_add,av_const hu]
      refine (add_le_add_left h1 _).trans_eq ?_
      norm_num
      ring
  | succ j ih =>
    let F := level hu j
    rw [level,double_avg,av_comm]
    let b := (2 * 2 ^ j : ℝ) / U.card
    refine le_trans (av_mono (g := fun y => event (F.rhit a y) + b) ?_) ?_
    · intro y _
      have h2 := ih (a + F.delta y)
      rw [← av_const F.ne (event (F.rhit a y))]
      apply le_trans _ (add_le_add_right h2 _)
      rw [← av_add]
      apply av_mono
      intro x _
      apply event_union
      change a + ((F.path x).d + (F.path y).d) ∈ ((F.path x).join (F.path y)).front → _
      rw [Route.front_join,List.mem_append]
      rintro (h|h)
      · right
        change a + (F.path y).d + (F.path x).d ∈ _
        rw [show a + (F.path y).d + (F.path x).d = a + ((F.path x).d + (F.path y).d) by ring]
        exact h
      · obtain ⟨z,hz,he⟩ := List.mem_map.mp h
        left
        change a + (F.path y).d ∈ _
        rw [show a + (F.path y).d = z by omega]
        exact hz
    · rw [av_add,av_const F.ne]
      have hx : av F.S (fun i => event (F.rhit a i)) ≤ b := ih a
      refine (add_le_add_left hx _).trans_eq ?_
      unfold b
      rw [pow_succ]
      ring

theorem bad_double (F : Family) (x y : F.ι) :
    event (F.double.bad (x,y)) ≤ event (F.bad x) + event (F.bad y) +
      event (∃ z ∈ (F.path x).all, F.hit (z - F.delta x) y) := by
  have h : F.double.bad (x,y) → (F.bad x ∨ F.bad y) ∨
      (∃ z ∈ (F.path x).all, F.hit (z - F.delta x) y) := by
    intro hb
    by_contra! he
    obtain ⟨⟨h1,h2⟩,h3⟩ := he
    apply hb
    change ((F.path x).join (F.path y)).all.Nodup
    rw [Route.all_join,List.nodup_append]
    have hy : (F.path y).all.Nodup := not_not.mp h2
    refine ⟨not_not.mp h1, hy.of_cons.map (add_right_injective (F.path x).d), ?_⟩
    intro z hz z' hz' heq
    subst z'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz'
    apply h3 _ hz
    unfold hit delta
    rw [add_sub_cancel_left]
    exact hw
  exact (event_union h).trans (add_le_add_left (event_union id) _)

def badCost : ℕ → ℝ
  | 0 => 1
  | j+1 => badCost j + badCost j + (2*2^j+1)*(2*2^j)

theorem bad_prob {U : Finset ℤ} (hu : U.Nonempty) (hz : ∀ x ∈ U, x ≠ 0) (j : ℕ) :
    av (level hu j).S (fun i => event ((level hu j).bad i)) ≤ badCost j / U.card := by
  induction j with
  | zero =>
    rw [level, first_avg, badCost]
    apply le_trans _ (av_const hu (1 / (U.card:ℝ))).le
    apply av_mono
    intro x hx
    apply le_trans _ (av_point U x)
    apply av_mono
    intro y hy
    apply event_le
    intro h
    by_contra hne
    apply h
    change ([0,-x,y-x] : List ℤ).Nodup
    have h1 := hz x hx
    have h2 := hz y hy
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    simp
    omega
  | succ j ih =>
    let F := level hu j
    rw [level,double_avg,badCost]
    let b := (badCost j) / U.card
    let q := (2*2^j+1:ℝ) * (2*2^j/U.card)
    refine le_trans (av_mono (g := fun i => event (F.bad i) + b + q) ?_) ?_
    · intro i _
      refine le_trans (av_mono (fun y _ => F.bad_double i y)) ?_
      rw [av_add,av_add,av_const F.ne]
      refine add_le_add (add_le_add_right ih _) ?_
      refine (av_list (F.path i).all (fun z y => F.hit (z-F.delta i) y)
         (fun z => forward hu j (z-F.delta i))).trans_eq ?_
      rw [Route.size_all]
      have hx : (F.path i).nodes.length + 1 = 2 * 2^j := length hu j i
      rw [hx]
      unfold q
      push_cast
      rfl
    · rw [av_add,av_add,av_const F.ne,av_const F.ne]
      refine (add_le_add_left (add_le_add_left ih b) q).trans_eq ?_
      unfold b q
      ring

theorem atom (F : Family) (a : ℤ) :
    av F.S (fun i => event (F.delta i = a)) = F.law.w a := av_eq_event _ _ _

theorem cross_bound {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) {B : ℝ}
    (hb : ∀ a, (level hu j).law.w a ≤ B) (x z : ℤ) :
    let F := level hu j
    av F.double.S (fun i => event (F.double.delta i = z ∧ x ∈ (F.double.path i).mid)) ≤
      2 * (B * (2 * 2 ^ j / (U.card:ℝ))) := by
  let F := level hu j
  have hB : 0 ≤ B := (F.law.nonneg 0).trans (hb 0)
  let b := 2 * 2 ^ j / (U.card:ℝ)
  let L := fun i k => event (F.hit x i) * event (F.delta k = z - F.delta i)
  let R := fun i k => event (F.rhit (x-z) k) * event (F.delta i = z - F.delta k)
  have hl : av F.S (fun i => av F.S (L i)) ≤ B*b := by
    refine le_trans (av_mono (g := fun i => B * event (F.hit x i)) ?_) ?_
    · intro i _
      unfold L
      rw [av_mul,atom,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb _) (event_nonneg _)
    · rw [av_mul]
      exact mul_le_mul_of_nonneg_left (forward hu j x) hB
  have hr : av F.S (fun i => av F.S (R i)) ≤ B*b := by
    rw [av_comm]
    refine le_trans (av_mono (g := fun k => B * event (F.rhit (x-z) k)) ?_) ?_
    · intro k _
      unfold R
      rw [av_mul,atom,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb _) (event_nonneg _)
    · rw [av_mul]
      exact mul_le_mul_of_nonneg_left (backward hu j (x-z)) hB
  dsimp only
  rw [double_avg,two_mul]
  apply le_trans _ (add_le_add hl hr)
  rw [← av_add]
  apply av_mono
  intro i _
  rw [← av_add]
  apply av_mono
  intro k _
  have h1 : 0 ≤ L i k := mul_nonneg (event_nonneg _) (event_nonneg _)
  have h2 : 0 ≤ R i k := mul_nonneg (event_nonneg _) (event_nonneg _)
  change event (F.double.delta (i,k) = z ∧ x ∈ (F.double.path (i,k)).mid) ≤ L i k + R i k
  by_cases h : F.double.delta (i,k) = z ∧ x ∈ (F.double.path (i,k)).mid
  · rw [event_true h]
    obtain ⟨he,hx⟩ := h
    rw [F.double_delta] at he
    change x ∈ ((F.path i).join (F.path k)).mid at hx
    rw [Route.mid_join,List.mem_append] at hx
    rcases hx with hx|hx
    · apply le_add_of_le_of_nonneg _ h2
      unfold L
      rw [event_true (show F.hit x i from hx),event_true (show F.delta k = z - F.delta i by omega)]
      norm_num
    · obtain ⟨w,hw,he'⟩ := List.mem_map.mp hx
      apply le_add_of_nonneg_of_le h1
      have hh : F.rhit (x-z) k := by
        change x - z + F.delta k ∈ (F.path k).front
        change F.delta i + w = x at he'
        rw [show x-z+F.delta k = w by omega]
        exact List.mem_cons_of_mem _ hw
      unfold R
      rw [event_true hh,event_true (show F.delta i = z - F.delta k by omega)]
      norm_num
  · rw [event_false h]
    exact add_nonneg h1 h2

theorem meet_bound {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) {B : ℝ}
    (hb : ∀ a, (level hu j).law.w a ≤ B) :
    let F := level hu (j+1)
    ∀ i ∈ F.S, av (Law.fibre F.S F.delta (F.delta i)) (fun k => event (F.meet i k)) *
       F.law.w (F.delta i) ≤ (2 * 2^(j+1)) * (2 * (B * (2 * 2 ^ j / (U.card:ℝ)))) := by
  let F := level hu (j+1)
  intro G i _
  change av _ (fun k => event (F.meet i k)) * (Law.ofMap F.ne F.delta).w _ ≤ _
  rw [av_fibre_event]
  have h := av_list (F.path i).mid
    (fun x k => F.delta k = F.delta i ∧ x ∈ (F.path k).mid)
    (fun x => cross_bound hu j hb x (F.delta i))
  apply le_trans _ (h.trans ?_)
  · apply av_mono
    intro k _
    apply event_le
    rintro ⟨he,x,hx,hk⟩
    exact ⟨x,hx,he,hk⟩
  · apply mul_le_mul_of_nonneg_right
    · have hl := length hu (j+1) i
      rw [Route.mid,List.length_map]
      norm_cast
      unfold F
      omega
    · have hB := ((level hu j).law.nonneg 0).trans (hb 0)
      positivity


/-- Each pair of reflections moves the base coordinate by at most R. -/
def Short (p : Route) (h₀ R W : ℤ) : Prop :=
  (|p.d| ≤ R ∧ W ∣ p.d) ∧
  ∀ t ∈ p.nodes, |t.2 + (if t.1 then h₀ else 0)| ≤ R ∧ W ∣ t.2 + (if t.1 then h₀ else 0)

theorem short_double {p q : Route} {h₀ R W : ℤ}
    (hp : Short p h₀ R W) (hq : Short q h₀ R W) : Short (p.join q) h₀ (R+R) W := by
  have hr := (abs_nonneg _).trans hp.1.1
  refine ⟨⟨(abs_add_le _ _).trans (add_le_add hp.1.1 hq.1.1), dvd_add hp.1.2 hq.1.2⟩,?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ht|ht
  · exact ⟨(hp.2 t ht).1.trans (le_add_of_nonneg_right hr),(hp.2 t ht).2⟩
  rcases List.mem_cons.mp ht with rfl|ht
  · simpa using And.intro (hp.1.1.trans (le_add_of_nonneg_right hr)) hp.1.2
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  obtain ⟨h₁,h₂⟩ := hq.2 z hz
  dsimp only
  rw [add_assoc]
  exact ⟨(abs_add_le _ _).trans (add_le_add hp.1.1 h₁),dvd_add hp.1.2 h₂⟩

theorem short_level {U : Finset ℤ} (hu : U.Nonempty) {h₀ R W : ℤ} (h0 : h₀ ∈ U)
    (hd : ∀ x ∈ U, ∀ y ∈ U, |x-y| ≤ R ∧ W ∣ x-y) (j : ℕ) :
    ∀ i ∈ (level hu j).S, Short ((level hu j).path i) h₀ (2^j*R) W := by
  induction j with
  | zero =>
    rw [level,pow_zero,one_mul]
    intro i hi
    change ℤ × ℤ at i
    obtain ⟨x,y⟩ := i
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    refine ⟨hd y hy x hx,?_⟩
    intro t ht
    change t ∈ [(true,-x)] at ht
    rw [List.mem_singleton] at ht
    subst t
    simpa [sub_eq_neg_add] using hd h₀ h0 x hx
  | succ j ih =>
    rw [level,pow_succ,mul_assoc,mul_comm 2 R,← mul_assoc,mul_two]
    intro i hi
    change (level hu j).ι × (level hu j).ι at i
    obtain ⟨x,y⟩ := i
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact short_double (ih x hx) (ih y hy)

theorem symmetric {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) :
    ∀ z ∈ (level hu j).law.support, -z ∈ (level hu j).law.support := by
  induction j with
  | zero =>
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (level hu 0).law_exists hz
    change ℤ × ℤ at i
    obtain ⟨x,y⟩ := i
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,?_⟩
    change x-y = -(y-x)
    ring
  | succ j ih =>
    rw [level]
    intro z hz
    obtain ⟨d,hd,e,he,rfl⟩ := (double_support _ _).mp hz
    exact (double_support _ _).mpr ⟨-d,ih d hd,-e,ih e he,by ring⟩

theorem sub_support {U : Finset ℤ} (hu : U.Nonempty) (j : ℕ) :
    ∀ a ∈ (level hu j).law.support, ∀ b ∈ (level hu j).law.support,
      a-b ∈ (level hu (j+1)).law.support := by
  intro a ha b hb
  rw [level,double_support]
  exact ⟨a,ha,-b,symmetric hu j b hb,(sub_eq_add_neg _ _).symm⟩

end Family

end
end AdjacentPair.Walk

end FileWalkRoutes

section FileWalkReflect

namespace AdjacentPair.Walk
open Finset
noncomputable section

namespace Reflect

def cut (I : Finset ℤ) (x : ℤ) : ℝ := if x ∈ I then 1 else 0

def edge (I U : Finset ℤ) : Module.End ℝ (ℤ → ℝ) where
  toFun f x := av U fun h => cut I (h-x) * f (h-x)
  map_add' f g := by
    ext x
    simp only [Pi.add_apply,mul_add,av_add]
  map_smul' r f := by
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (cut _ _) r,av_mul]

theorem edge_apply (I U : Finset ℤ) (f : ℤ → ℝ) (x : ℤ) :
    edge I U f x = av U fun h => cut I (h-x) * f (h-x) := rfl

theorem cut_box (I : Finset ℤ) : box (cut I) := by
  constructor <;> intro x <;> simp [cut] <;> split <;> norm_num

theorem involution (I : Finset ℤ) (h : ℤ) (f g : ℤ → ℝ) :
    av I (fun x => f x * (cut I (h-x) * g (h-x))) =
    av I (fun x => cut I (h-x) * f (h-x) * g x) := by
  classical
  rw [av_apply,av_apply]
  congr 1
  have he (u : ℤ → ℝ) : ∑ x ∈ I, cut I (h-x) * u x =
      ∑ x ∈ I with h-x ∈ I, u x := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : h-x ∈ I <;> simp [cut,hx]
  simp_rw [mul_left_comm (f _) (cut _ _),mul_assoc (cut _ _),he]
  let J := I.filter (fun x => h-x ∈ I)
  have hm : ∀ x ∈ J, h-x ∈ J := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,by rwa [sub_sub_cancel]⟩
  apply sum_nbij' (h - ·) (h - ·) hm hm
  · intro x _; exact sub_sub_cancel h x
  · intro x _; exact sub_sub_cancel h x
  · intro x _
    rw [sub_sub_cancel]

variable {I U : Finset ℤ} (hi : I.Nonempty) (hu : U.Nonempty)

def kernel : Kernel ℤ where
  E := av I
  T := edge I U
  positive f hf := av_pos fun i _ => hf i
  normalized := av_const hi 1
  preserve f hf x := av_pos fun h _ => mul_nonneg ((cut_box _).1 _) (hf _)
  subunit x := by
    rw [edge_apply]
    apply le_trans _ (av_const hu 1).le
    exact av_mono fun h _ => by simpa using (cut_box I).2 (h-x)
  symm f g := by
    change av I (fun x => f x * edge I U g x) = av I (fun x => edge I U f x * g x)
    simp_rw [edge_apply,← av_mul,← av_mul']
    rw [av_comm,av_comm I U]
    exact av_congr fun h _ => involution I h f g

theorem T_apply (f : ℤ → ℝ) (x : ℤ) :
    (kernel hi hu).T f x = av U fun h => cut I (h-x) * f (h-x) := rfl

theorem avg_apply (f : ℤ → ℝ) : (kernel hi hu).E f = av I f := rfl

theorem forbidden {P : ℤ → ℝ} (h : ∀ x y, P x ≠ 0 → P y ≠ 0 → x+y ∉ U) :
    ∀ x, P x ≠ 0 → (kernel hi hu).T P x = 0 := by
  intro x hx
  rw [T_apply]
  apply le_antisymm
  · apply le_trans _ (av_const hu 0).le
    apply av_mono
    intro a ha
    have hp : P (a-x) = 0 := by
      by_contra hy
      exact h _ _ hx hy (by rwa [add_sub_cancel])
    rw [hp,mul_zero]
  · apply av_pos
    intro a ha
    have hp : P (a-x) = 0 := by
      by_contra hy
      exact h _ _ hx hy (by rwa [add_sub_cancel])
    rw [hp,mul_zero]

theorem realizes_one : (kernel hi hu).Realizes (Family.first hu).law 1 := by
  intro f hf x
  change ((kernel hi hu).T ^ (1+1:ℕ)) f x ≤
    (Family.first hu).law.mean (fun a => f (x+a))
  rw [pow_add,pow_one,mul_apply_eq_comp,T_apply,Family.push,Family.first_avg]
  apply av_mono
  intro a _
  rw [T_apply, ← av_mul]
  apply av_mono
  intro b _
  change cut I (a-x) * (cut I (b-(a-x)) * f (b-(a-x))) ≤ f (x+(b-a))
  rw [show b-(a-x)=x+(b-a) by ring]
  exact (mul_le_of_le_one_left (mul_nonneg ((cut_box I).1 _) (hf _)) ((cut_box I).2 _)).trans
    (mul_le_of_le_one_left (hf _) ((cut_box I).2 _))

theorem realizes (j : ℕ) : (kernel hi hu).Realizes (Family.level hu j).law (2^j) := by
  induction j with
  | zero => exact realizes_one hi hu
  | succ j ih =>
    let A := kernel hi hu
    let F := Family.level hu j
    let m := 2^j + 2^j
    have hp (g : ℤ → ℝ) (hg : 0 ≤ g) (n : ℕ) : 0 ≤ (A.T^n) g := by
      induction n with
      | zero => exact hg
      | succ n hn => rw [pow_succ']; exact A.preserve _ hn
    intro f hf x
    change (A.T ^ (2^(j+1)+2^(j+1))) f x ≤ F.double.law.mean (fun a => f (x+a))
    rw [show 2^(j+1)+2^(j+1) = m + m by unfold m; ring, pow_add,mul_apply_eq_comp,
      Family.double_law]
    apply le_trans (ih _ (hp f hf m) x)
    apply F.law.mean_mono
    intro a _
    change (A.T^m) f (x+a) ≤ F.law.mean (fun b => f (x+(a+b)))
    simp_rw [← add_assoc]
    exact ih f hf (x+a)

def slotAt (x : ℤ) (t : Slot) : ℤ :=
  if t.1 then -(x+t.2) else x+t.2

def factor (I : Finset ℤ) (ν : ℤ → ℝ) (x : ℤ) (t : Slot) : ℝ :=
  cut I (slotAt x t) * (ν (slotAt x t) - if t.1 then 1 else 0)

def amp (I : Finset ℤ) (ν : ℤ → ℝ) (p : Route) (x : ℤ) : ℝ :=
  (p.nodes.map (factor I ν x)).prod * cut I (x+p.d)

theorem amp_join (ν : ℤ → ℝ) (p q : Route) (x : ℤ) :
    amp I ν (p.join q) x = amp I ν p x * ν (x+p.d) * amp I ν q (x+p.d) := by
  have he : (factor I ν x) ∘ (fun t : Slot => (t.1,p.d + t.2)) = factor I ν (x+p.d) := by
    ext t
    simp [factor,slotAt,add_assoc]
  rw [amp,Route.join]
  simp only [List.map_append,List.map_cons,List.map_map,List.prod_append,List.prod_cons,
    he,amp,show factor I ν x (false,p.d) = cut I (x+p.d) * ν (x+p.d) by simp [factor,slotAt]]
  rw [add_assoc x]
  ring

theorem amp_one (ν f : ℤ → ℝ) (x : ℤ) :
    (kernel hi hu).sand ν f x =
      av (Family.first hu).S (fun i =>
        amp I ν ((Family.first hu).path i) x *
         (ν (x + (Family.first hu).delta i) * f (x + (Family.first hu).delta i))) := by
  rw [Family.first_avg,Kernel.sand_apply,T_apply]
  apply av_congr
  intro a _
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,T_apply]
  rw [← av_mul,← av_mul]
  apply av_congr
  intro b _
  change _ = amp I ν (Route.one a b) x * (ν (x + (b-a)) * f (x + (b-a)))
  simp only [amp,Route.one,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    factor,slotAt,ite_true]
  rw [show -(x + -a) = a-x by ring, show b-(a-x)=x+(b-a) by ring]
  ring

theorem amp_power (ν : ℤ → ℝ) (j : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    (((kernel hi hu).sand ν) ^ (2^j)) f x =
      av (Family.level hu j).S (fun i =>
        amp I ν ((Family.level hu j).path i) x *
         (ν (x + (Family.level hu j).delta i) * f (x + (Family.level hu j).delta i))) := by
  induction j generalizing f x with
  | zero => rw [pow_zero,pow_one,Family.level]; exact amp_one hi hu ν f x
  | succ j ih =>
    let F := Family.level hu j
    rw [pow_succ,Nat.mul_two,pow_add,mul_apply_eq_comp,ih,Family.level,Family.double_avg]
    apply av_congr
    intro a _
    rw [ih,← av_mul,← av_mul]
    apply av_congr
    intro b _
    change _ = amp I ν ((F.path a).join (F.path b)) x *
      (ν (x + (F.delta a + F.delta b)) * f (x + (F.delta a + F.delta b)))
    rw [amp_join,← add_assoc x]
    change amp I ν (F.path a) x * (ν (x+F.delta a) *
      (amp I ν (F.path b) (x+F.delta a) *
        (ν (x+F.delta a+F.delta b) * f (x+F.delta a+F.delta b)))) =
      amp I ν (F.path a) x * ν (x+F.delta a) * amp I ν (F.path b) (x+F.delta a) *
        (ν (x+F.delta a+F.delta b) * f (x+F.delta a+F.delta b))
    ring

theorem trace (ν : ℤ → ℝ) (j : ℕ) (f : ℤ → ℝ) :
    let A := kernel hi hu
    let F := Family.level hu j
    A.weight ν (f * ((A.sand ν)^(2^j)) f) =
      av F.S (fun i => A.E (Kernel.ends ν (F.delta i) * (f * Law.slide f (F.delta i)) *
        amp I ν (F.path i))) := by
  let F := Family.level hu j
  dsimp only
  rw [Kernel.weight_apply, ← av_exchange]
  congr 1
  ext x
  simp only [Pi.mul_apply,Kernel.ends,Law.slide,amp_power hi hu]
  rw [← av_mul,← av_mul]
  apply av_congr
  intro i _
  ring

/-- Distinct positions in the two paths, counting the two ends just once. -/
def nice (p q : Route) : Prop :=
  p.all.Nodup ∧ q.all.Nodup ∧ ¬∃ a ∈ p.mid, a ∈ q.mid

def pair (I : Finset ℤ) (ν : ℤ → ℝ) (p q : Route) : ℝ :=
  av I (Kernel.ends ν p.d * amp I ν p * amp I ν q)

def cost (hu : U.Nonempty) (j : ℕ) (B : ℝ) : ℝ :=
  Family.badCost (j+1) / U.card + Family.badCost (j+1) / U.card +
  (Family.level hu (j+1)).law.support.card *
    ((2 * 2^(j+1)) * (2 * (B * (2 * 2 ^ j / (U.card:ℝ)))))

theorem quadratic {ν : ℤ → ℝ} {H ε L η B : ℝ}
    (hH : 0 < H) (he : 0 < ε)
    (hν : ∀ x, 1 ≤ 2 * ν x) (hm : av I ν ≤ 2) (j : ℕ)
    (hz : ∀ x ∈ U, x ≠ 0) (hB : ∀ d, (Family.level hu j).law.w d ≤ B)
    (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hends : ∀ i ∈ (Family.level hu (j+1)).S,
      av I (Kernel.ends ν ((Family.level hu (j+1)).delta i)) ≤
        2 + L * event ((Family.level hu (j+1)).bad i))
    (hpair : ∀ i ∈ (Family.level hu (j+1)).S, ∀ l ∈ (Family.level hu (j+1)).S,
      let p := (Family.level hu (j+1)).path i
      let q := (Family.level hu (j+1)).path l
      p.d = q.d → pair I ν p q ≤ L ∧ (nice p q → pair I ν p q ≤ η))
    (hcost : (2 + L * (Family.badCost (j+1) / U.card)) * (η + L * cost hu j B) ≤
       ((ε / (2*H)^2)^(2^(j+1)))^2) :
    (kernel hi hu).Quadratic ν H ε := by
  let F := Family.level hu (j+1)
  have hs := Family.bad_prob hu hz (j+1)
  have hb : 0 ≤ Family.badCost (j+1) / (U.card:ℝ) :=
    (av_pos fun _ _ => event_nonneg _).trans hs
  refine (kernel hi hu).by_twins F.ne F.delta (fun i => amp I ν (F.path i))
    (fun i => event (F.bad i)) (fun i l => event (F.meet i l)) hH he hν hm
    (j+1) (trace hi hu ν (j+1)) (add_nonneg (by norm_num) (mul_nonneg hL hb))
    hL ?_ hs (Family.meet_bound hu j hB) ?_ hcost
  · refine le_trans (av_mono hends) ?_
    rw [av_add,av_const F.ne,av_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hs hL) _
  · intro i h1 l h2 hd
    obtain ⟨hm',hn'⟩ := hpair i h1 l h2 hd
    by_cases hn : nice (F.path i) (F.path l)
    · exact (hn' hn).trans (le_add_of_nonneg_right (mul_nonneg hL
        (add_nonneg (add_nonneg (event_nonneg _) (event_nonneg _)) (event_nonneg _))))
    · have hge : 1 ≤ event (F.bad i) + event (F.bad l) + event (F.meet i l) := by
        by_cases h : F.bad i
        · rw [event_true h]
          linarith only [event_nonneg (F.bad l),event_nonneg (F.meet i l)]
        by_cases h' : F.bad l
        · rw [event_true h']
          linarith only [event_nonneg (F.bad i),event_nonneg (F.meet i l)]
        have hx : F.meet i l := by
          by_contra hx
          exact hn ⟨not_not.mp h,not_not.mp h',hx⟩
        rw [event_true hx]
        exact le_add_of_nonneg_left (add_nonneg (event_nonneg _) (event_nonneg _))
      exact hm'.trans (le_add_of_nonneg_of_le hη (le_mul_of_one_le_right hL hge))


end Reflect
end
end AdjacentPair.Walk

end FileWalkReflect

section FileWalkCenter

namespace AdjacentPair.Walk
open Finset
noncomputable section

namespace Reflect

/-- The cancellation used on a pair of paths: a marked slot contributes u-1.
The bound only uses moments of sublists of the original tuple. -/
theorem centered {α ι : Type*} (E : (α → ℝ) →ₗ[ℝ] ℝ) (u : ι → α → ℝ)
    (mark : ι → Bool) (ts : List ι) (f : α → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ s : List ι, s.Sublist ts → |E (f * (s.map u).prod) - 1| ≤ ε) :
    |E (f * (ts.map fun t => u t - (if mark t then 1 else 0)).prod) -
      (ts.map fun t => (if mark t then (0:ℝ) else 1)).prod| ≤ 2 ^ ts.length * ε := by
  induction ts generalizing f with
  | nil => simpa using h [] (.refl _)
  | cons t ts ih =>
    have h1 := ih (f * u t) (by
      intro s hs
      have hh := h (t::s) (hs.cons_cons t)
      simpa [mul_assoc] using hh)
    have h2 := ih f (by intro s hs; exact h s (hs.cons _))
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,pow_succ']
    cases ht : mark t with
    | false =>
      have hp : 0 ≤ (2:ℝ)^ts.length * ε := by positivity
      simp only [Bool.false_eq_true,ite_false,sub_zero,one_mul,← mul_assoc]
      exact h1.trans (by linarith only [hp])
    | true =>
      simp only [ite_true,zero_mul,sub_zero,← mul_assoc,mul_sub,mul_one,sub_mul,map_sub]
      rw [two_mul,add_mul]
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2],
        by linarith only [(abs_le.mp h1).2,(abs_le.mp h2).1]⟩

def valAt (ν : ℤ → ℝ) (t : Slot) (x : ℤ) := ν (slotAt x t)
def masks (I : Finset ℤ) (ts : List Slot) (x : ℤ) :=
  (ts.map fun t => cut I (slotAt x t)).prod
def raw (ν : ℤ → ℝ) (ts : List Slot) : ℤ → ℝ := (ts.map (valAt ν)).prod
def atom (ν : ℤ → ℝ) (t : Slot) : ℤ → ℝ :=
  valAt ν t - if t.1 then 1 else 0

theorem masks_append (I : Finset ℤ) (ts us : List Slot) (x : ℤ) :
    masks I (ts ++ us) x = masks I ts x * masks I us x := by simp [masks]

theorem mask_box (I : Finset ℤ) (ts : List Slot) : box (masks I ts) := by
  induction ts with
  | nil => exact box.one
  | cons t ts ih =>
    have h : box (fun x => cut I (slotAt x t)) :=
      ⟨fun x => (cut_box I).1 _,fun x => (cut_box I).2 _⟩
    exact h.mul ih

theorem factors (I : Finset ℤ) (ν : ℤ → ℝ) (ts : List Slot) (x : ℤ) :
    (ts.map (factor I ν x)).prod = masks I ts x * (ts.map (atom ν)).prod x := by
  induction ts with
  | nil => simp [masks]
  | cons t ts ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,
        show masks I (t::ts) x = cut I (slotAt x t) * masks I ts x by rfl]
    have ha : atom ν t x = ν (slotAt x t) - if t.1 then 1 else 0 := by
      cases ht : t.1 <;> simp [atom,valAt,ht]
    rw [Pi.mul_apply,ha,factor]
    ring

variable {I : Finset ℤ} {ν : ℤ → ℝ} {M ε : ℝ}

theorem raw_box (h : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (ts : List Slot) (x : ℤ) :
    0 ≤ raw ν ts x ∧ raw ν ts x ≤ M^ts.length := by
  induction ts with
  | nil => simp [raw]
  | cons t ts ih =>
    rw [List.length_cons,pow_succ',show raw ν (t::ts) x = ν (slotAt x t) * raw ν ts x by rfl]
    have hu := h (slotAt x t)
    exact ⟨mul_nonneg hu.1 ih.1, mul_le_mul hu.2 ih.2 ih.1 (hu.1.trans hu.2)⟩

def Both (p q : Route) : List Slot := (false,0) :: (false,p.d) :: (p.nodes ++ q.nodes)

theorem nice_both {p q : Route} (hd : p.d = q.d) (h : nice p q) : ((Both p q).map Prod.snd).Nodup := by
  obtain ⟨hp,hq,hx⟩ := h
  have hb : (q.mid ++ [q.d]).Nodup := hq.of_cons
  have hp' : (p.mid ++ [p.d]).Nodup := hp.of_cons
  change (0 :: (p.mid ++ [p.d])).Nodup at hp
  change (0 :: (q.mid ++ [q.d])).Nodup at hq
  have hpo := (List.nodup_cons.mp hp).1
  have hqo := (List.nodup_cons.mp hq).1
  simp only [Both,List.map_cons,List.map_append]
  change (0 :: p.d :: (p.mid ++ q.mid)).Nodup
  rw [List.nodup_cons,List.nodup_cons,List.nodup_append]
  simp only [List.mem_append,List.mem_singleton,not_or] at hpo hqo
  obtain ⟨hp1,_,hp2⟩ := List.nodup_append.mp hp'
  obtain ⟨hq1,_,hq2⟩ := List.nodup_append.mp hb
  refine ⟨?_,?_,hp1,hq1,?_⟩
  · simp [hpo.1,hpo.2,hqo.1]
  · intro hmem
    rcases List.mem_append.mp hmem with hm|hm
    · exact hp2 _ hm p.d (by simp) rfl
    · exact hq2 _ hm q.d (by simp) hd
  · intro a ha b hb he
    subst b
    exact hx ⟨a,ha,hb⟩

theorem pair_eq (p q : Route) (hd : p.d = q.d) :
    pair I ν p q =
      av I (masks I (Both p q) * ((Both p q).map (atom ν)).prod) := by
  apply av_congr
  intro x hx
  have ht (a : ℤ) : atom ν (false,a) x = ν (x+a) := by simp [atom,valAt,slotAt]
  have hcut : cut I (x+p.d) * cut I (x+p.d) = cut I (x+p.d) := by
    unfold cut; split <;> norm_num
  have hx0 : cut I x = 1 := by simp [cut,hx]
  simp only [Pi.mul_apply,Kernel.ends,amp,factors,← hd,Both,List.map_cons,List.map_append,
    List.prod_cons,List.prod_append,ht,add_zero]
  have hM : masks I ((false,0)::(false,p.d)::(p.nodes++q.nodes)) x =
      cut I (x+p.d) * (masks I p.nodes x * masks I q.nodes x) := by
    simp [masks,slotAt,hx0]
  rw [hM]
  generalize cut I (x+p.d) = c at *
  linear_combination masks I p.nodes x * masks I q.nodes x * ν x * ν (x+p.d) *
      (p.nodes.map (atom ν)).prod x * (q.nodes.map (atom ν)).prod x * hcut

theorem pair_small (p q : Route) (hd : p.d = q.d)
    (ho : ∃ a, (true,a) ∈ p.nodes) (he : 0 ≤ ε)
    (h : ∀ ts : List Slot, ts.Sublist (Both p q) →
      |av I (masks I (Both p q) * raw ν ts) - 1| ≤ ε) :
    |pair I ν p q| ≤ 2 ^ (Both p q).length * ε := by
  obtain ⟨a,ha⟩ := ho
  have hz : (List.map (fun t : Slot => if t.1 then (0:ℝ) else 1) (Both p q)).prod = 0 := by
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨(true,a),by simp [Both,ha],rfl⟩
  rw [pair_eq p q hd]
  have hh := centered (av I) (valAt ν) Prod.fst (Both p q) (masks I (Both p q)) he h
  rw [hz,sub_zero] at hh
  exact hh

def Valid (I : Finset ℤ) (ts : List Slot) (x : ℤ) : Prop :=
  ∀ t ∈ ts, slotAt x t ∈ I

theorem mask_one {ts : List Slot} {x : ℤ} (h : Valid I ts x) :
    masks I ts x = 1 := by
  unfold masks
  apply List.prod_eq_one
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  simp [cut,h t ht]

theorem mask_transfer {ts us : List Slot} {b : ℝ}
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (hu : us.Sublist ts) (hb : av I (fun x => event (¬Valid I ts x)) ≤ b)
    (h : |av I (raw ν us) - 1| ≤ ε) :
    |av I (masks I ts * raw ν us) - 1| ≤ ε + M^ts.length * b := by
  have hn : 0 ≤ M := zero_le_one.trans hM
  have hh : |av I (masks I ts * raw ν us) - av I (raw ν us)| ≤ M^ts.length * b := by
    rw [← map_sub]
    apply le_trans av_abs_le
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (pow_nonneg hn _))
    rw [← av_mul]
    apply av_mono
    intro x _
    simp only [Pi.mul_apply,Pi.sub_apply]
    by_cases hv : Valid I ts x
    · rw [mask_one hv,one_mul,sub_self,abs_zero,event_false (not_not.mpr hv),mul_zero]
    · rw [event_true hv,mul_one]
      obtain ⟨h0,h1⟩ := raw_box hν us x
      have h2 := (mask_box I ts).1 x
      have h3 := (mask_box I ts).2 x
      have h4 := mul_le_of_le_one_left h0 h3
      rw [abs_of_nonpos (sub_nonpos.mpr h4)]
      exact (neg_sub _ _).trans_le ((sub_le_self _ (mul_nonneg h2 h0)).trans
        (h1.trans (pow_le_pow_right₀ hM hu.length_le)))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,(abs_le.mp h).1],
    by linarith only [(abs_le.mp hh).2,(abs_le.mp h).2]⟩

theorem amp_size (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (p : Route) (x : ℤ) :
    |amp I ν p x| ≤ M^p.nodes.length := by
  have hn := zero_le_one.trans hM
  have hb (t : Slot) : |factor I ν x t| ≤ M := by
    rw [factor,abs_mul,abs_of_nonneg ((cut_box I).1 _)]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ((cut_box I).2 _)) ?_
    obtain ⟨h1,h2⟩ := hν (slotAt x t)
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [amp,abs_mul,abs_of_nonneg ((cut_box I).1 _)]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) ((cut_box I).2 _))
  generalize p.nodes = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,abs_mul,pow_succ']
    exact mul_le_mul (hb t) ih (abs_nonneg _) hn

theorem pair_bound (hi : I.Nonempty)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (p q : Route) :
    pair I ν p q ≤ M ^ (Both p q).length := by
  apply le_trans _ (av_const hi _).le
  apply av_mono
  intro x _
  simp only [Pi.mul_apply,Kernel.ends]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (hν x).1,abs_of_nonneg (hν _).1]
  have hn := zero_le_one.trans hM
  have h1 := mul_le_mul (hν x).2 (hν (x+p.d)).2 (hν _).1 hn
  refine (mul_le_mul (mul_le_mul h1 (amp_size (I := I) hν hM p x)
      (abs_nonneg _) (by positivity)) (amp_size (I := I) hν hM q x)
        (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [Both,List.length_cons,List.length_append,pow_succ,pow_add]
  ring

def Local (h R W : ℤ) (t : Slot) : Prop :=
  |t.2 + (if t.1 then h else 0)| ≤ R ∧ W ∣ t.2 + (if t.1 then h else 0)

def Interior (I : Finset ℤ) (h R W : ℤ) (x : ℤ) : Prop :=
  ∀ t, Local h R W t → slotAt x t ∈ I

def Thin (I : Finset ℤ) (h R W : ℤ) (b : ℝ) : Prop :=
  av I (fun x => event (¬Interior I h R W x)) ≤ b

def Moments (I : Finset ℤ) (h R W : ℤ) (ν : ℤ → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ ts : List Slot, ts.length ≤ n → (∀ t ∈ ts, Local h R W t) →
    (ts.map Prod.snd).Nodup → |av I (raw ν ts) - 1| ≤ ε

variable {h R W : ℤ} {b : ℝ} {n : ℕ}

theorem local_zero (h W : ℤ) (hr : 0 ≤ R) : Local h R W (false,0) := by
  simp [Local,hr]

theorem Thin.bound {ts : List Slot} (hb : Thin I h R W b)
    (hl : ∀ t ∈ ts, Local h R W t) :
    av I (fun x => event (¬Valid I ts x)) ≤ b := by
  apply le_trans _ hb
  apply av_mono
  intro x _
  exact event_le (fun hx h' => hx (fun t ht => h' _ (hl t ht)))

theorem Moments.mask {ts : List Slot} (hm : Moments I h R W ν n ε)
    (hb : Thin I h R W b) (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (hlen : ts.length ≤ n) (hl : ∀ t ∈ ts, Local h R W t)
    (hd : (ts.map Prod.snd).Nodup) :
    |av I (masks I ts * raw ν ts) - 1| ≤ ε + M^ts.length * b :=
  mask_transfer hν hM (.refl _) (hb.bound hl) (hm ts hlen hl hd)

theorem mean_bound (hm : Moments I h R W ν n ε) (hn : 1 ≤ n) (hr : 0 ≤ R) :
    |av I ν - 1| ≤ ε := by
  have hx := hm [(false,0)] hn (by simpa using local_zero h W hr) (by simp)
  have he : raw ν [(false,0)] = ν := by
    ext x
    simp [raw,valAt,slotAt]
  rwa [he] at hx

theorem pair_good {p q : Route} (h₁ : Family.Short p h R W)
    (h₂ : Family.Short q h R W) (hlen : (Both p q).length ≤ n)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hβ : 0 ≤ b) (hm : Moments I h R W ν n ε)
    (hb : Thin I h R W b) (hd : p.d = q.d)
    (ho : ∃ z, (true,z) ∈ p.nodes)
    (hn : nice p q) :
    pair I ν p q ≤ 2 ^ (Both p q).length * (ε + M^(Both p q).length * b) := by
  have ht : ∀ t ∈ Both p q, Local h R W t := by
    intro t ht
    simp only [Both,List.mem_cons,List.mem_append] at ht
    rcases ht with rfl|rfl|ht|ht
    · exact local_zero _ _ ((abs_nonneg _).trans h₁.1.1)
    · simpa [Local] using h₁.1
    · exact h₁.2 t ht
    · exact h₂.2 t ht
  have hx := nice_both hd hn
  have hu (us : List Slot) (hus : us.Sublist (Both p q)) :=
    hm us (hus.length_le.trans hlen) (fun _ h' => ht _ (hus.subset h'))
      (hx.sublist (hus.map Prod.snd))
  have hpos : 0 ≤ M := zero_le_one.trans hM
  exact (le_abs_self _).trans (pair_small p q hd ho (by positivity)
    fun us h' => mask_transfer hν hM h' (hb.bound ht) (hu us h'))

theorem ends_good {p : Route} (hp : Family.Short p h R W)
    (hm : Moments I h R W ν n ε) (hn : 2 ≤ n) (he : ε ≤ 1) (hd : p.all.Nodup) :
    av I (Kernel.ends ν p.d) ≤ 2 := by
  have h0 : 0 ≠ p.d := fun h => (List.nodup_cons.mp hd).1 (by simp [Route.back,h])
  have hx := hm [(false,0),(false,p.d)] hn (by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · exact local_zero _ _ ((abs_nonneg _).trans hp.1.1)
    · simpa [Local] using hp.1) (by simp [h0])
  have h : raw ν [(false,0),(false,p.d)] = Kernel.ends ν p.d := by
    ext x
    simp [raw,valAt,slotAt,Kernel.ends]
  rw [h] at hx
  linarith only [(abs_le.mp hx).2,he]

theorem ends_all {p : Route} (hi : I.Nonempty) (hp : Family.Short p h R W)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (hm : Moments I h R W ν n ε) (hn : 2 ≤ n) (he : ε ≤ 1) :
    av I (Kernel.ends ν p.d) ≤ 2 + M^n * event (¬p.all.Nodup) := by
  by_cases hg : p.all.Nodup
  · rw [event_false (not_not.mpr hg),mul_zero,add_zero]
    exact ends_good hp hm hn he hg
  rw [event_true hg,mul_one]
  apply le_add_of_nonneg_of_le (by norm_num)
  apply le_trans _ (av_const hi _).le
  apply av_mono
  intro x _
  exact (mul_le_mul (hν x).2 (hν (x+p.d)).2 (hν _).1 (zero_le_one.trans hM)).trans
    (by simpa [sq] using pow_le_pow_right₀ hM hn)

variable {U : Finset ℤ}

theorem lifted_pair {a : ℤ} (ha : a ≠ 0) (hr : 0 ≤ R)
    (hl : Local h R W (true,-a))
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (hm : Moments I h R W ν n ε) (hn : 2 ≤ n) (hb : Thin I h R W b) :
    1 - (ε + M^2*b) ≤ av I (fun x => ν x * (cut I (a-x) * ν (a-x))) := by
  have hx := hm.mask (ts := [(false,0),(true,-a)]) hb hν hM hn (by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · exact local_zero _ _ hr
    · exact hl) (by simp [ha])
  apply le_trans _ (show av I (masks I [(false,0),(true,-a)] * raw ν [(false,0),(true,-a)]) ≤ _
      from ?_)
  · norm_num only [List.length_cons,List.length_nil] at hx
    linarith only [(abs_le.mp hx).1]
  · apply av_mono
    intro x h'
    simp [raw,masks,valAt,slotAt,show cut I x = 1 by simp [cut,h'],
      show -(x + -a) = a-x by ring]
    rw [← sub_eq_add_neg]
    exact le_of_eq (by ring)

theorem lifted_triple (hi : I.Nonempty) {a d : ℤ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hr : 0 ≤ R) (hl : Local h R W (true,-a)) (hl' : Local h R W (true,-d))
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (_hM : 1 ≤ M)
    (hm : Moments I h R W ν n ε) (hn : 3 ≤ n) (hε : 0 ≤ ε) :
    av I (fun x => ν x * ((cut I (a-x) * ν (a-x)) * (cut I (d-x) * ν (d-x)))) ≤
      1 + ε + M^3 * event (d=a) := by
  let ts : List Slot := [(false,0),(true,-a),(true,-d)]
  have hx : av I (fun x => ν x * ((cut I (a-x) * ν (a-x)) * (cut I (d-x) * ν (d-x)))) ≤
      av I (raw ν ts) := by
    apply av_mono
    intro x _
    have h1 := hν (a-x)
    have h2 := hν (d-x)
    have h3 := (hν x).1
    simp [raw,ts,valAt,slotAt,show -(x + -a) = a-x by ring,show -(x + -d) = d-x by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_of_le_one_left h1.1 ((cut_box I).2 _))
      (mul_le_of_le_one_left h2.1 ((cut_box I).2 _))
      (mul_nonneg ((cut_box I).1 _) h2.1) h1.1) h3
  apply hx.trans
  by_cases he : d = a
  · rw [event_true he,mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    exact (av_mono (fun x _ => (raw_box hν ts x).2)).trans_eq (av_const hi _)
  rw [event_false he,mul_zero,add_zero]
  have h := hm ts hn (by
    intro t ht
    simp [ts] at ht
    rcases ht with rfl|rfl|rfl
    · exact local_zero _ _ hr
    · exact hl
    · exact hl') (by simp [ts,ha,hd,Ne.symm he])
  linarith only [(abs_le.mp h).2]

theorem flat (hi : I.Nonempty) (hu : U.Nonempty) (hz : ∀ a ∈ U, a ≠ 0)
    (hr : 0 ≤ R) (hl : ∀ a ∈ U, Local h R W (true,-a))
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hM : 1 ≤ M)
    (hm : Moments I h R W ν n ε) (hn : 3 ≤ n) (hε : 0 ≤ ε)
    (hb : Thin I h R W b) :
    av I (ν * ((kernel hi hu).T ν - 1)^2) ≤
      4 * ε + 2 * M^2 * b + M^3 * (1 / U.card) := by
  let A := kernel hi hu
  have h1 := mean_bound hm (by omega) hr
  have h2 : 1 - (ε + M^2*b) ≤ av I (ν * A.T ν) := by
    refine (av_const hu _).symm.le.trans ?_
    rw [show ν * A.T ν = fun x =>
      av U (fun a => ν x * (cut I (a-x) * ν (a-x))) by
        ext x; rw [av_mul];rfl, av_comm]
    exact av_mono fun a ha => lifted_pair (hz a ha) hr (hl a ha) hν hM hm (by omega) hb
  have h3 : av I (ν * A.T ν ^ 2) ≤ 1 + ε + M^3 * (1 / U.card) := by
    let f (a x : ℤ) := cut I (a-x) * ν (a-x)
    rw [show ν * A.T ν ^ 2 = fun x =>
      av U fun a => av U fun d => ν x * (f a x * f d x) by
        ext x
        simp_rw [av_mul,av_mul']
        rw [Pi.mul_apply,Pi.pow_apply,sq];rfl,
      av_comm]
    apply le_trans _ (av_const hu _).le
    apply av_mono
    intro a ha
    rw [av_comm]
    refine le_trans (av_mono (fun d hd => lifted_triple hi (hz a ha) (hz d hd)
        hr (hl a ha) (hl d hd) hν hM hm hn hε)) ?_
    rw [av_add,av_const hu,av_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (av_point U a)
      (pow_nonneg (zero_le_one.trans hM) _)) _
  change av I (ν * (A.T ν - 1) ^ 2) ≤ _
  rw [show ν * (A.T ν - 1)^2 = ν * A.T ν ^ 2 - (ν * A.T ν + ν * A.T ν) + ν by ring,
    map_add,map_sub,map_add]
  linarith only [h3,h2,(abs_le.mp h1).2]

theorem mass (hi : I.Nonempty) (hu : U.Nonempty)
    (hl : ∀ a ∈ U, Local h R W (true,-a)) (hb : Thin I h R W b) :
    1 - b ≤ (kernel hi hu).E ((kernel hi hu).T 1) := by
  have hx : av I (1 - edge I U 1) ≤ b := by
    apply le_trans _ hb
    apply av_mono
    intro x _
    change 1 - edge I U 1 x ≤ _
    by_cases hv : Interior I h R W x
    · have he : edge I U 1 x = 1 := by
        rw [edge_apply]
        apply Eq.trans _ (av_const hu 1)
        apply av_congr
        intro a ha
        have hm : a - x ∈ I := by
          simpa [slotAt,show -(x + -a) = a-x by ring] using hv _ (hl a ha)
        simp [cut,hm]
      rw [he,sub_self]
      exact event_nonneg _
    · rw [event_true hv]
      exact sub_le_self _ ((kernel hi hu).preserve _ zero_le_one x)
  rw [map_sub,show av I 1 = 1 from av_const hi 1] at hx
  change _ ≤ av I (edge I U 1)
  linarith only [hx]

def degree (j : ℕ) : ℕ := 4 * 2^(j+1)

theorem degree_ge (j : ℕ) : 3 ≤ degree j := by
  unfold degree
  have h : 0 < (2:ℕ)^(j+1) := by positivity
  omega

theorem quad_moments (hi : I.Nonempty) (hu : U.Nonempty)
    (hz : ∀ a ∈ U, a ≠ 0) (h0 : h ∈ U)
    (hl : ∀ a ∈ U, ∀ d ∈ U, |a-d| ≤ R ∧ W ∣ a-d)
    {B H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ)
    (j : ℕ) (hB : ∀ a, (Family.level hu j).law.w a ≤ B)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ M) (hv : ∀ x, 1 ≤ 2 * ν x) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hβ : 0 ≤ b)
    (hm : Moments I h (2^(j+1)*R) W ν (degree j) ε)
    (hb : Thin I h (2^(j+1)*R) W b)
    (hc : let L := M^degree j
          (2 + L * (Family.badCost (j+1) / U.card)) *
          (2^degree j * (ε + L*b) + L * cost hu j B) ≤
          ((δ / (2*H)^2)^(2^(j+1)))^2) :
    (kernel hi hu).Quadratic ν H δ := by
  have hr : 0 ≤ R := (abs_nonneg _).trans (hl h h0 h h0).1
  have hd := degree_ge j
  have hm' := mean_bound hm (by omega) (by positivity)
  have hu' : av I ν ≤ 2 := by linarith only [(abs_le.mp hm').2,hε']
  have hp := Family.short_level hu h0 hl (j+1)
  have hn := zero_le_one.trans hM
  refine quadratic hi hu hH hδ hv hu' j hz hB (pow_nonneg hn (degree j))
    (show 0 ≤ 2^degree j * (ε + M^degree j*b) by positivity)
    (fun i h' => ends_all hi (hp i h') hν hM hm (by omega) hε') ?_ hc
  intro i hi' l hl'
  let F := Family.level hu (j+1)
  let p := F.path i
  let q := F.path l
  intro p' q' he
  have hs : (Both p q).length = degree j := by
    simp only [Both,List.length_cons,List.length_append,degree]
    have h1 : p.nodes.length + 1 = 2*2^(j+1) := Family.length hu (j+1) i
    have h2 : q.nodes.length + 1 = 2*2^(j+1) := Family.length hu (j+1) l
    omega
  refine ⟨(pair_bound hi hν hM p q).trans_eq (by rw [hs]),fun hnice => ?_⟩
  exact (pair_good (hp i hi') (hp l hl') hs.le hν hM hε hβ hm hb he
    (Family.odd hu (j+1) i) hnice).trans_eq (by
        change 2^(Both p q).length * (ε+M^(Both p q).length*b) = _
        rw [hs])

end Reflect
end
end AdjacentPair.Walk

end FileWalkCenter

section FileWalkTransfer

namespace AdjacentPair.Walk
open Finset
noncomputable section

namespace Reflect

variable {I U : Finset ℤ} {h R W d : ℤ} {b B C : ℝ} {V f : ℤ → ℝ}

theorem cut_shift (I : Finset ℤ) (V f : ℤ → ℝ) (d : ℤ) :
    av I (fun x => cut I (x+d) * (V x * f (x+d))) =
    av I (fun y => cut I (y-d) * (V (y-d) * f y)) := by
  rw [av_apply,av_apply]
  congr 1
  have hx (u : ℤ → ℝ) (v : ℤ → ℤ) :
      (∑ x ∈ I, cut I (v x) * u x) = ∑ x ∈ I with v x ∈ I, u x := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : v i ∈ I <;> simp [cut,hi]
  rw [hx (fun x => V x * f (x+d)) (· + d), hx (fun y => V (y-d) * f y) (· - d)]
  apply sum_nbij' (· + d) (· - d)
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,by rwa [add_sub_cancel_right]⟩
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h,by rwa [sub_add_cancel]⟩
  · intro x _; exact add_sub_cancel_right _ _
  · intro x _; exact sub_add_cancel _ _
  · intro x _; rw [add_sub_cancel_right]

theorem cut_cost (hb : Thin I h R W b) (g : ℤ → ℤ) (hg : ∀ x, Interior I h R W x → g x ∈ I)
    (hf : Small f B) (hB : 0 ≤ B) :
    |av I f - av I (fun x => cut I (g x) * f x)| ≤ B*b := by
  rw [← map_sub]
  apply le_trans av_abs_le
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hB)
  rw [← av_mul]
  apply av_mono
  intro x _
  rw [Pi.sub_apply]
  by_cases hx : g x ∈ I
  · rw [show cut I (g x) = 1 by simp [cut,hx],one_mul,sub_self,abs_zero]
    exact mul_nonneg hB (event_nonneg _)
  · have hn : ¬Interior I h R W x := fun h' => hx (hg x h')
    simp [cut,hx,event_true hn,hf x]

theorem move (hb : Thin I h R W b) (hd : |d| ≤ R) (hw : W ∣ d)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : Small f B) (hv : Small V C) :
    av I (V * Law.slide f d) ≤ av I (fun y => V (y-d) * f y) + B * (2*C*b) := by
  have h1 := cut_cost hb (· + d) (fun x hx =>
    show x+d ∈ I from hx (false,d) (by simp [Local,hd,hw]))
      (show Small (fun x => V x * f (x+d)) (C*B) from hv.mul (fun x => hf (x+d)))
      (mul_nonneg hC hB)
  have h2 := cut_cost hb (· - d) (by
    intro x hx
    rw [sub_eq_add_neg]
    exact hx (false,-d) (by simp [Local,hd,hw]))
      (show Small (fun x => V (x-d) * f x) (C*B) from
        Small.mul (f := fun x => V (x-d)) (g := f) (fun x => hv (x-d)) hf)
      (mul_nonneg hC hB)
  rw [cut_shift] at h1
  change av I (fun x => V x * f (x+d)) ≤ _
  linarith only [(abs_le.mp h1).2,(abs_le.mp h2).1]

def Uniform (I : Finset ℤ) (V : ℤ → ℝ) (R W : ℤ) (K ε : ℝ) : Prop :=
  ∀ S : Finset ℤ, (∀ d ∈ S, |d| ≤ R ∧ W ∣ d) → K ≤ (S.card:ℝ) →
    av I (fun x => |av S (fun d => V (x-d))|) ≤ ε

theorem column (hi : I.Nonempty) (hu : U.Nonempty) {K ε : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hv : Small V C)
    (hb : Thin I h R W b) (ht : Uniform I V R W K ε)
    (S : Finset ℤ) (hs : ∀ d ∈ S, |d| ≤ R ∧ W ∣ d) :
    (kernel hi hu).Column V S (ε + 2*C*b) K := by
  intro f B hB hf D hD hc
  have hn : D.Nonempty := card_pos.mp (by exact_mod_cast hK.trans_le hc)
  have hd := fun i hi => hs i (hD hi)
  have hx : av D (fun d => av I (fun x => V (x-d) * f x)) ≤ B * ε := by
    rw [av_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ht D hd hc) hB)
    rw [← av_mul]
    apply av_mono
    intro x _
    rw [av_mul',mul_comm B]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
  have h' : av D (fun d => av I (V * Law.slide f d)) ≤ B * (ε + 2*C*b) := by
    refine le_trans (av_mono fun d h => move hb (hd d h).1 (hd d h).2 hB hC hf hv) ?_
    rw [av_add,av_const hn,mul_add]
    exact add_le_add_left hx _
  rw [av_apply,div_le_iff₀' (by have := hn.card_pos; positivity)] at h'
  exact h'

theorem shifts {h R W : ℤ} (hu : U.Nonempty) (h0 : h ∈ U)
    (hl : ∀ a ∈ U, ∀ d ∈ U, |a-d| ≤ R ∧ W ∣ a-d) (j : ℕ) :
    ∀ a ∈ (Family.level hu j).law.support, |a| ≤ 2^(j+1)*R ∧ W ∣ a := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := (Family.level hu j).law_exists ha
  obtain ⟨h1,h2⟩ := (Family.short_level hu h0 hl j i hi).1
  have h3 := (abs_nonneg _).trans h1
  exact ⟨h1.trans (by rw [pow_succ',mul_assoc,two_mul];linarith),h2⟩

theorem label_shift (_hu : U.Nonempty) (h0 : h ∈ U)
    (hl : ∀ a ∈ U, ∀ d ∈ U, |a-d| ≤ R ∧ W ∣ a-d) (j : ℕ) :
    ∀ a ∈ U, Local h (2^(j+1)*R) W (true,-a) := by
  intro a ha
  have hr := (abs_nonneg _).trans (hl h h0 h h0).1
  have hx : R ≤ 2^(j+1)*R := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
  have hl' := hl h h0 a ha
  simpa [Local,sub_eq_neg_add] using And.intro (hl'.1.trans hx) hl'.2

def longCost (j l : ℕ) (H ε C b K B D : ℝ) :=
  H^(l+1) * (ε + 2*C*b + K*C*B*(D*B)^l) +
    C * (((l+1:ℕ):ℝ)*H^(l+1)) * ((2^j+2^j:ℝ)*b)

theorem long (hi : I.Nonempty) (hu : U.Nonempty)
    (h0 : h ∈ U) (hl : ∀ a ∈ U, ∀ d ∈ U, |a-d| ≤ R ∧ W ∣ a-d)
    {n : ℕ} {H K ε δ : ℝ}
    (j : ℕ) (hB : ∀ a, (Family.level hu j).law.w a ≤ B)
    (hH : 0 ≤ H) (hε : 0 ≤ ε) (hK : 0 < K) (hC : 0 ≤ C) (hv : Small V C)
    (hb : Thin I h (2^(j+1)*R) W b) (hβ : 0 ≤ b)
    (ht : Uniform I V (2^(j+1)*R) W K ε) (hmean : |av I V| ≤ δ)
    (hc : ∀ l : ℕ, l+1 ≤ n → longCost j l H ε C b K B
      (Family.level hu (j+1)).law.support.card ≤ δ) :
    (kernel hi hu).LongTest V (2^j) n H δ := by
  let A := kernel hi hu
  let F := Family.level hu j
  have hcol := column hi hu hK hC hv hb ht F.law.support (shifts hu h0 hl j)
  have hh : A.E (fun x => |V x|) ≤ C := A.upper _ hv
  have hp := A.column_pair (by positivity : 0 ≤ ε + 2*C*b) hK.le hC hh hcol
  have hbp : 0 ≤ B := (F.law.nonneg 0).trans (hB 0)
  apply A.transfer_long F.law (Family.sub_support hu j)
    hbp hB hH hp (realizes hi hu j) hC hv hmean
  intro l hh'
  have h1 : 1 - A.E (A.T 1) ≤ b := by
    have h2 : 1 - b ≤ A.E (A.T 1) := mass hi hu (label_shift hu h0 hl j) hb
    linarith only [h2]
  apply le_trans _ (hc l hh')
  unfold longCost
  push_cast
  gcongr

/-- The path length used for the sieve is fixed before the approximation
degree. A second length, chosen later, is used for the ordinary column. -/
structure Bill (hu : U.Nonempty) (i j n : ℕ) (H δ ε b L M K A B : ℝ) : Prop where
  small : ε ≤ δ
  fringe : b ≤ δ
  flat : 4 * ε + 2 * M^2 * b + M^3 * (1 / U.card) ≤ δ
  long : ∀ l : ℕ, l+1 ≤ n → longCost j l H ε L b K B
      (Family.level hu (j+1)).law.support.card ≤ δ
  pair : let J := M^degree i
         (2 + J * (Family.badCost (i+1) / U.card)) *
          (2^degree i * (ε + J*b) + J * cost hu i A) ≤
          ((δ / (2*H)^2)^(2^(i+1)))^2

structure Sieve (I : Finset ℤ) (h R W : ℤ) (i : ℕ) (M ε : ℝ) (ν : ℤ → ℝ) : Prop where
  bound : ∀ x, 0 ≤ ν x ∧ ν x ≤ M
  lower : ∀ x, 1 ≤ 2 * ν x
  cap : 1 ≤ M
  joint : Moments I h (2^(i+1)*R) W ν (degree i) ε

structure Data (I : Finset ℤ) (h R W : ℤ) (j : ℕ) (C η γ ε K L : ℝ)
    (ν V P : ℤ → ℝ) : Prop where
  positive : 0 ≤ P
  prime : Dom ν P C
  col : Dom ν (V - fun _ => γ) C
  size : Small (V - fun _ => γ) L
  meanP : |av I P - 1| ≤ ε
  meanV : |av I V - γ| ≤ ε
  error : av I (fun x => |V x - P x|) ≤ 1 - η
  uni : Uniform I (V - fun _ => γ) (2^(j+1)*R) W K ε

/-- Finite obstruction. Only two atom bounds and an independent-slot sieve
remain in addition to the ordinary column estimates. -/
theorem gate {C γ η : ℝ} (hc : 2 ≤ C) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ n : ℕ, ∀ j : ℕ, ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
      ∀ {I U : Finset ℤ} (_hi : I.Nonempty) (hu : U.Nonempty)
      {i : ℕ} {h R W : ℤ} {ε b L M K A B : ℝ} {ν V P : ℤ → ℝ},
      h ∈ U → (∀ a ∈ U, a ≠ 0) →
      (∀ a ∈ U, ∀ d ∈ U, |a-d| ≤ R ∧ W ∣ a-d) →
      (∀ x, (Family.level hu i).law.w x ≤ A) →
      (∀ x, (Family.level hu j).law.w x ≤ B) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ b → 0 < K → 0 ≤ L →
      Thin I h (2^(i+1)*R) W b → Thin I h (2^(j+1)*R) W b →
      Sieve I h R W i M ε ν → Data I h R W j C η γ ε K L ν V P →
      (∀ x y, P x ≠ 0 → P y ≠ 0 → x+y ∉ U) →
      Bill hu i j n H δ ε b L M K A B → False := by
  obtain ⟨n,hn⟩ := Kernel.obstruction (α := ℤ) hc (by linarith : 0 < C) hγ hη
  refine ⟨n,fun j => ?_⟩
  obtain ⟨H,δ,hH,hδ,h⟩ := hn j
  refine ⟨H,δ,hH,hδ,?_⟩
  intro I U hi hu i a R W ε b L M K A B ν V P ha hz hl hA hB he he' hb hK hL
    hi' hj' hs hd hmiss ht
  have hr : 0 ≤ R := (abs_nonneg _).trans (hl a ha a ha).1
  have hr' : 0 ≤ 2^(i+1)*R := by positivity
  have h1 := mean_bound hs.joint (by have := degree_ge i;omega) hr'
  have h2 := quad_moments hi hu hz ha hl hH hδ i hA hs.bound hs.lower hs.cap he he' hb
    hs.joint hi' ht.pair
  have h3 := (flat hi hu hz hr' (label_shift hu ha hl i) hs.bound hs.cap
    hs.joint (degree_ge i) he hi').trans ht.flat
  have h4 : |av I (V - fun _ => γ)| ≤ δ := by
    rw [map_sub,av_const hi]
    exact hd.meanV.trans ht.small
  have h5 := long hi hu ha hl j hB hH.le he hK hL hd.size hj' hb hd.uni h4 ht.long
  have h6 := mass hi hu (label_shift hu ha hl i) hi'
  refine h (kernel hi hu) ν V P
    (fun x => (hs.bound x).1) hs.lower ?_ h2 h3 hd.col h5 hd.positive hd.prime
    (forbidden hi hu hmiss) ?_ ?_ ?_ ?_
  · change av I ν ≤ 2
    linarith only [he',(abs_le.mp h1).2]
  · exact (sub_le_sub_left ht.fringe _).trans h6
  · rw [avg_apply]
    linarith only [ht.small,(abs_le.mp hd.meanP).1]
  · rw [avg_apply]
    linarith only [ht.small,(abs_le.mp hd.meanV).1]
  · rw [avg_apply]
    exact hd.error

end Reflect
end
end AdjacentPair.Walk

end FileWalkTransfer
