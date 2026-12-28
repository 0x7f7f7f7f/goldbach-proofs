import Mathlib.Tactic

namespace PartitionCuts.Triangle

open Finset

variable {X V : Type}

structure Round (g : X → X → Bool) : Prop where
  symm : ∀ x y, g x y = g y x
  loop : ∀ x, g x x = false
  tri : ∀ x y z, g x y → g x z → g y z = false

def nbr (s : Finset X) (g : X → X → Bool) (x : X) : Finset X := s.filter fun y => g x y = true
def deg (s : Finset X) (g : X → X → Bool) (x : X) : ℕ := (nbr s g x).card
def total (s : Finset X) (g : X → X → Bool) : ℕ := ∑ x ∈ s, deg s g x

variable {s : Finset X} {g : X → X → Bool}

lemma nbr_sub (s : Finset X) (g : X → X → Bool) (x : X) : nbr s g x ⊆ s :=
  filter_subset _ _

lemma deg_sum (s : Finset X) (g : X → X → Bool) (x : X) :
    deg s g x = ∑ y ∈ s, if g x y then 1 else 0 := by
  simp [deg, nbr]

lemma Round.disjoint (h : Round g) {x y : X} (he : g x y) :
    Disjoint (nbr s g x) (nbr s g y) := by
  refine disjoint_left.mpr fun z hi hj => ?_
  have hz := h.tri x y z he (mem_filter.mp hi).2
  exact Bool.false_ne_true (hz.symm.trans (mem_filter.mp hj).2)

lemma Round.edge_bound (h : Round g) (s : Finset X) {x y : X} (he : g x y) :
    deg s g x + deg s g y ≤ s.card := by
  classical
  rw [deg, deg, ← card_union_of_disjoint (h.disjoint he)]
  exact card_le_card (union_subset (nbr_sub _ _ _) (nbr_sub _ _ _))

lemma Round.swap (h : Round g) (s t : Finset X) (f : X → X → ℕ) :
    (∑ x ∈ s, ∑ y ∈ nbr t g x, f x y) = ∑ y ∈ t, ∑ x ∈ nbr s g y, f x y := by
  simp only [nbr, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [h.symm y x]

lemma Round.count (h : Round g) (s t : Finset X) :
    (∑ x ∈ s, deg t g x) = ∑ y ∈ t, deg s g y := by
  simpa [deg] using h.swap s t (fun _ _ => 1)

lemma eq_each {f p : X → ℕ} {s : Finset X} (le : ∀ x ∈ s, f x ≤ p x)
    (eq : (∑ x ∈ s, f x) = ∑ x ∈ s, p x) (x : X) (hx : x ∈ s) : f x = p x := by
  exact (sum_eq_sum_iff_of_le le).mp eq x hx

lemma Round.square_sum (h : Round g) (s : Finset X) :
    (∑ x ∈ s, ∑ y ∈ nbr s g x, (deg s g x + deg s g y)) =
       2 * ∑ x ∈ s, deg s g x ^ 2 := by
  simp only [sum_add_distrib]
  rw [h.swap s s (fun _ y => deg s g y)]
  simp only [sum_const, smul_eq_mul, deg, sq, two_mul]

lemma Round.square_bound (h : Round g) (s : Finset X) :
    2 * (∑ x ∈ s, deg s g x ^ 2) ≤ s.card * total s g := by
  rw [← h.square_sum]
  calc
    _ ≤ ∑ x ∈ s, ∑ _y ∈ nbr s g x, s.card := by
      exact sum_le_sum fun x _ => sum_le_sum fun y hy => h.edge_bound s (mem_filter.mp hy).2
    _ = _ := by simp [total, deg, mul_sum, mul_comm]

theorem Round.five_bound (h : Round g) (hs : s.card = 5) :
    total s g ≤ 12 ∧ (total s g = 12 → 2 * (∑ x ∈ s, deg s g x ^ 2) = 60) := by
  have lower : 5 * total s g ≤ (∑ x ∈ s, deg s g x ^ 2) + 30 := by
    calc
      _ ≤ ∑ x ∈ s, (deg s g x ^ 2 + 6) := by
        unfold total
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        by_cases hx : deg s g x ≤ 2
        · nlinarith
        have he : 3 ≤ deg s g x := by omega
        nlinarith
      _ = _ := by simp [sum_add_distrib, hs]
  have upper := h.square_bound s
  rw [hs] at upper
  omega

lemma Round.edge_eq (h : Round g) (hs : s.card = 5) (ht : total s g = 12)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (he : g x y) : deg s g x + deg s g y = 5 := by
  have a : ∀ u ∈ s, ∀ v ∈ nbr s g u, deg s g u + deg s g v ≤ 5 := by
    intro u _ v hv
    exact (h.edge_bound s (mem_filter.mp hv).2).trans_eq hs
  have b : (∑ u ∈ s, ∑ v ∈ nbr s g u, (deg s g u + deg s g v)) =
      ∑ u ∈ s, ∑ _v ∈ nbr s g u, 5 := by
    rw [h.square_sum, (h.five_bound hs).2 ht]
    simp only [sum_const, smul_eq_mul, ← sum_mul]
    change 60 = total s g * 5
    rw [ht]
  exact eq_each (a x hx)
    (eq_each (fun u hu => sum_le_sum (a u hu)) b x hx) y (mem_filter.mpr ⟨hy,he⟩)

theorem Round.five_parity (h : Round g) (hs : s.card = 5) (ht : total s g = 12)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (deg s g x + deg s g y) % 2 = if g x y then 1 else 0 := by
  classical
  by_cases he : g x y
  · rw [h.edge_eq hs ht hx hy he, ite_eq_left he]
  have aux (a b : X) (ha : a ∈ s) (hb : b ∈ s) (hn : ¬g a b) (pos : 0 < deg s g a) :
      deg s g a = deg s g b := by
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (nbr s g a).card from pos)
    obtain ⟨cs,ac⟩ := mem_filter.mp hc
    have eq := h.edge_eq hs ht ha cs ac
    have sub := union_subset (nbr_sub s g a) (nbr_sub s g c)
    have fill : nbr s g a ∪ nbr s g c = s := by
      apply eq_of_subset_of_card_le sub
      rw [card_union_of_disjoint (h.disjoint ac), hs]
      exact eq.ge
    have cb : g c b := (mem_filter.mp ((mem_union.mp
      (show b ∈ nbr s g a ∪ nbr s g c by rw [fill]; exact hb)).resolve_left
      (fun z => hn (mem_filter.mp z).2))).2
    have eq' := h.edge_eq hs ht cs hb cb
    omega
  rw [ite_eq_right he]
  by_cases hp : 0 < deg s g x
  · have e := aux x y hx hy he hp
    omega
  by_cases hq : 0 < deg s g y
  · have e := aux y x hy hx (by rw [h.symm]; exact he) hq
    omega
  omega

end PartitionCuts.Triangle

namespace PartitionCuts.Triangle

open Finset

variable {X V : Type}

def score (t : Finset V) (g : V → X → X → Bool) (x y : X) : ℕ :=
  (t.filter fun v => g v x y = true).card

structure Tests (s : Finset X) (t : Finset V) (g : V → X → X → Bool) (d : ℕ) : Prop where
  valid : ∀ v ∈ t, Round (g v)
  far : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ score t g x y

variable {s : Finset X} {t : Finset V} {g : V → X → X → Bool} {d : ℕ}

lemma Tests.sub (h : Tests s t g d) {u : Finset X} (hu : u ⊆ s) : Tests u t g d :=
  ⟨h.valid, fun x hx y hy => h.far x (hu hx) y (hu hy)⟩

lemma score_sum (t : Finset V) (g : V → X → X → Bool) (x y : X) :
    score t g x y = ∑ v ∈ t, if g v x y then 1 else 0 := by simp [score]

lemma Tests.incidence [DecidableEq X] (h : Tests s t g d) {x : X} (hx : x ∈ s) :
    (∑ v ∈ t, deg s (g v) x) = ∑ y ∈ s.erase x, score t g x y := by
  have loop : score t g x x = 0 := by
    rw [score_sum]
    exact sum_eq_zero fun v hv => by simp [(h.valid v hv).loop]
  have a : (∑ v ∈ t, deg s (g v) x) = ∑ y ∈ s, score t g x y := by
    simp only [deg_sum, score_sum]
    exact sum_comm
  rw [a, ← add_sum_erase _ _ hx, loop, zero_add]

lemma Tests.degree_lower (h : Tests s t g d) {x : X} (hx : x ∈ s) :
    (s.card-1)*d ≤ ∑ v ∈ t, deg s (g v) x := by
  classical
  rw [h.incidence hx, ← card_erase_of_mem hx]
  simpa using sum_le_sum (s := s.erase x) (fun y hy =>
    h.far x hx y (mem_erase.mp hy).2 (Ne.symm (mem_erase.mp hy).1))

lemma Tests.lower (h : Tests s t g d) :
    s.card * ((s.card-1)*d) ≤ ∑ v ∈ t, total s (g v) := by
  unfold total
  rw [sum_comm]
  simpa using sum_le_sum (s := s) (fun _ hx => h.degree_lower hx)

lemma Tests.tight (h : Tests s t g d)
    (eq : (∑ v ∈ t, total s (g v)) = s.card * ((s.card-1)*d)) :
    ∀ x ∈ s, (∑ v ∈ t, deg s (g v) x) = (s.card-1)*d ∧
      ∀ y ∈ s, x ≠ y → score t g x y = d := by
  classical
  unfold total at eq
  rw [sum_comm] at eq
  intro x hx
  have he : (s.card-1)*d = ∑ v ∈ t, deg s (g v) x :=
    eq_each (s := s) (fun _ ha => h.degree_lower ha) (by simpa using eq.symm) x hx
  refine ⟨he.symm,?_⟩
  intro y hy ne
  rw [h.incidence hx] at he
  symm
  apply eq_each (s := s.erase x) (f := fun _ => d) (p := score t g x)
    (fun _ ha => h.far x hx _ (mem_erase.mp ha).2 (Ne.symm (mem_erase.mp ha).1))
    _ y (mem_erase.mpr ⟨Ne.symm ne,hy⟩)
  simpa [card_erase_of_mem hx] using he

lemma parity_sum (t : Finset V) (a b : V → ℕ) (h : ∀ v ∈ t, a v % 2 = b v % 2) :
    (∑ v ∈ t, a v) % 2 = (∑ v ∈ t, b v) % 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [sum_insert hv, sum_insert hv, Nat.add_mod, Nat.add_mod (b v),
        h v (mem_insert_self _ _), ih (fun w hw => h w (mem_insert_of_mem hw))]

theorem five_impossible (h : Tests s t g 3) (hs : s.card = 5) (ht : t.card = 5) : False := by
  classical
  have each (v) (hv : v ∈ t) : total s (g v) ≤ 12 := ((h.valid v hv).five_bound hs).1
  have eq : (∑ v ∈ t, total s (g v)) = s.card * ((s.card-1)*3) := by
    apply le_antisymm _ h.lower
    simpa [ht,hs] using sum_le_sum each
  have sat (v) (hv : v ∈ t) : total s (g v) = 12 :=
    eq_each each (by simpa [ht,hs] using eq) v hv
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < s.card by omega)
  have a := parity_sum t (fun v => deg s (g v) x + deg s (g v) y)
    (fun v => if g v x y then 1 else 0)
    (fun v hv => by
      rw [(h.valid v hv).five_parity hs (sat v hv) hx hy]
      split <;> decide)
  have ti := h.tight eq
  rw [sum_add_distrib, (ti x hx).1, (ti y hy).1, ← score_sum, (ti x hx).2 y hy ne, hs] at a
  norm_num at a

theorem five_rounds (h : Tests s t g 3) (ht : t.card = 5) : s.card ≤ 4 := by
  by_contra! hn
  obtain ⟨u,hu,hs⟩ := exists_subset_card_eq (show 5 ≤ s.card by omega)
  exact five_impossible (h.sub hu) hs ht

theorem Tests.shorten [DecidableEq V] (h : Tests s t g d) {v : V} (hv : v ∈ t) (x : X) :
    Tests (nbr s (g v) x) (t.erase v) g d := by
  refine ⟨fun w hw => h.valid _ (mem_erase.mp hw).2, ?_⟩
  intro y hy z hz ne
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  obtain ⟨zs,xz⟩ := mem_filter.mp hz
  have hf := h.far y ys z zs ne
  rw [score_sum, ← add_sum_erase _ _ hv, (h.valid v hv).tri x y z xy xz] at hf
  simpa [score_sum] using hf

theorem Tests.recurrence [DecidableEq V] (h : Tests s t g d) (hs : s.Nonempty) (a : ℕ)
    (cap : ∀ v ∈ t, ∀ u ⊆ s, Tests u (t.erase v) g d → u.card ≤ a) :
    (s.card-1)*d ≤ t.card*a := by
  obtain ⟨x,hx⟩ := hs
  refine (h.degree_lower hx).trans ?_
  have each (v) (hv : v ∈ t) : deg s (g v) x ≤ a :=
    cap v hv _ (nbr_sub _ _ _) (h.shorten hv x)
  simpa using sum_le_sum each

end PartitionCuts.Triangle

namespace PartitionCuts.Triangle

open Finset

variable {X V : Type}
variable {s : Finset X} {t : Finset V} {g : X → X → Bool}

lemma deg_split [DecidableEq X] {u : Finset X} (hu : u ⊆ s) (g : X → X → Bool) (x : X) :
    deg (s \ u) g x + deg u g x = deg s g x := by
  simp only [deg_sum]
  exact sum_sdiff hu

lemma Round.internal (h : Round g) {y z : X} (hy : y ∈ s) (hz : z ∈ s) (ne : y ≠ z) :
    2 * (deg s g y + deg s g z) ≤ total s g + 2 := by
  classical
  let f : X → ℕ := fun x => deg s g x
  let a : Finset X := {y,z}
  have sub : a ⊆ s := insert_subset hy (singleton_subset_iff.mpr hz)
  have split : total s g = (∑ x ∈ s \ a, deg s g x) + (deg s g y + deg s g z) := by
    have eq := sum_sdiff (f := f) sub
    simpa [total, f, a, ne] using eq.symm
  have count : deg s g y + deg s g z = (∑ x ∈ s \ a, deg a g x) + (deg a g y + deg a g z) := by
    have eq := sum_sdiff (f := deg a g) sub
    rw [h.count s a] at eq
    have hz' : (∑ x ∈ a, deg a g x) = deg a g y + deg a g z := by simp [a,ne]
    have ht : (∑ x ∈ a, deg s g x) = deg s g y + deg s g z := by simp [a,ne]
    rw [hz', ht] at eq
    exact eq.symm
  have half : (∑ x ∈ s \ a, deg a g x) ≤ ∑ x ∈ s \ a, deg s g x := by
    exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ sub)
  have ha : deg a g y + deg a g z ≤ 2 := by
    simp only [deg_sum, a, sum_insert (show y ∉ ({z} : Finset X) by simp [ne]),
      sum_singleton, h.loop, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  omega

theorem Round.odd_regular (h : Round g) {a : ℕ} (hs : s.card = 2*a+1)
    (regular : ∀ x ∈ s, deg s g x = a) : a ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  let A := nbr s g x
  let B := s \ A
  have sub : A ⊆ s := nbr_sub _ _ _
  have bs : B ⊆ s := sdiff_subset
  have ca : A.card = a := regular x hx
  have cb : B.card = a+1 := by
    unfold B
    rw [card_sdiff_of_subset sub, hs, ca]
    omega
  have allA (y) (hy : y ∈ A) : deg B g y = a := by
    have q : deg A g y = 0 := by
      rw [deg_sum]
      exact sum_eq_zero fun z hz => by
        simp [h.tri x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2]
    have split := deg_split sub g y
    rw [q, add_zero, regular y (sub hy)] at split
    exact split
  have sumA : (∑ y ∈ B, deg A g y) = a*a := by
    rw [h.count, sum_congr rfl allA]
    simp [ca]
  have inside : total B g = a := by
    have eq : (∑ y ∈ B, (deg B g y + deg A g y)) = ∑ _y ∈ B, a :=
      sum_congr rfl fun y hy => (deg_split sub g y).trans (regular y (bs hy))
    rw [sum_add_distrib, sumA, sum_const, smul_eq_mul, cb, add_mul, one_mul] at eq
    unfold total
    omega
  obtain ⟨y,hy,ypos⟩ : ∃ y ∈ B, 0 < deg B g y := by
    by_contra! hn
    have eq : total B g = 0 := sum_eq_zero fun y hy => Nat.eq_zero_of_le_zero (hn y hy)
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nbr B g y).card from ypos)
  obtain ⟨zb,yz⟩ := mem_filter.mp hz
  have ne : y ≠ z := by
    rintro rfl
    simp [h.loop] at yz
  have low := h.edge_bound A yz
  have hi := h.internal hy zb ne
  have sy : deg B g y + deg A g y = a := (deg_split sub g y).trans (regular y (bs hy))
  have sz : deg B g z + deg A g z = a := (deg_split sub g z).trans (regular z (bs zb))
  omega

variable {w : V → X → X → Bool} {d : ℕ}

theorem Tests.half [DecidableEq V] (h : Tests s t w d) (ht : t.card = 2*d) (hd : 0 < d)
    {a : ℕ} (ha : 3 ≤ a)
    (cap : ∀ v ∈ t, ∀ u ⊆ s, Tests u (t.erase v) w d → u.card ≤ a) :
    s.card ≤ 2*a := by
  by_contra! hn
  obtain ⟨u,hu,cu⟩ := exists_subset_card_eq (show 2*a+1 ≤ s.card by omega)
  have H := h.sub hu
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < t.card by omega)
  apply (not_le_of_gt (show 2 < a from ha))
  apply (h.valid v hv).odd_regular cu
  intro x hx
  have le (i) (hi : i ∈ t) : deg u (w i) x ≤ a :=
    cap i hi _ ((nbr_sub _ _ _).trans hu) (H.shorten hi x)
  have bound := H.degree_lower hx
  rw [cu, Nat.add_sub_cancel] at bound
  apply eq_each le _ v hv
  apply le_antisymm (sum_le_sum le)
  rw [sum_const, smul_eq_mul, ht]
  convert bound using 1
  ring

theorem six_rounds (h : Tests s t w 3) (ht : t.card = 6) : s.card ≤ 8 := by
  classical
  apply h.half ht (by decide) (a := 4) (by decide)
  intro v hv u _ hu
  exact five_rounds hu (by rw [card_erase_of_mem hv, ht])

end PartitionCuts.Triangle

namespace PartitionCuts.Triangle

open Finset

variable {X V : Type}

def turn (g : X → X → Bool) (x y z : X) : ℕ :=
  if g x y then (if g x z then 0 else 1) else 0

lemma Round.local_turn {g : X → X → Bool} (h : Round g) (x y z : X) :
    (if g x y then 1 else 0) + (if g y z then 1 else 0) + (if g z x then 1 else 0) ≤
      2 * (turn g x y z + turn g y z x + turn g z x y) := by
  have no := h.tri x y z
  unfold turn
  rw [h.symm x z, h.symm y x, h.symm z y]
  rw [h.symm x z] at no
  cases f : g x y <;> cases b : g y z <;> cases c : g z x <;> simp_all

def turns (t : Finset V) (g : V → X → X → Bool) (x y z : X) : ℕ :=
  ∑ v ∈ t, turn (g v) x y z

theorem local_rounding {t : Finset V} {g : V → X → X → Bool} (h : ∀ v ∈ t, Round (g v))
    {x y z : X} {a b c : ℕ} (ab : a ≤ score t g x y)
    (bc : b ≤ score t g y z) (ca : c ≤ score t g z x) :
    a + b + c + (a+b+c) % 2 ≤ 2 * (turns t g x y z + turns t g y z x + turns t g z x y) := by
  have step := sum_le_sum (fun v hv => (h v hv).local_turn x y z)
  rw [sum_add_distrib, sum_add_distrib, ← score_sum, ← score_sum, ← score_sum,
    ← mul_sum, sum_add_distrib, sum_add_distrib] at step
  unfold turns
  omega

def tripleSum (s : Finset X) (f : X → X → X → ℕ) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z

lemma rotate (s : Finset X) (f : X → X → X → ℕ) :
    tripleSum s (fun x y z => f y z x) = tripleSum s f := by
  unfold tripleSum
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma three_copies (s : Finset X) (f : X → X → X → ℕ) :
    tripleSum s (fun x y z => f x y z + f y z x + f z x y) = 3 * tripleSum s f := by
  have h1 := rotate s f
  have h2 := rotate s (fun x y z => f y z x)
  unfold tripleSum at *
  simp only [sum_add_distrib] at h1 h2 ⊢
  rw [h2,h1]
  ring

lemma turn_sum (s : Finset X) (g : X → X → Bool) (x : X) :
    ∑ y ∈ s, ∑ z ∈ s, turn g x y z = deg s g x * (s.card - deg s g x) := by
  have h : ∑ z ∈ s, (if g x z then 0 else 1) = s.card - deg s g x := by
    have eq : (∑ z ∈ s, if g x z then 0 else 1) + deg s g x = s.card := by
      rw [deg_sum, ← sum_add_distrib]
      exact (sum_congr rfl (fun z _ => by
        show (if g x z then 0 else 1) + (if g x z then 1 else 0) = (1 : ℕ)
        split <;> rfl)).trans (by simp)
    omega
  calc
    _ = ∑ y ∈ s, (if g x y then 1 else 0) * (s.card - deg s g x) := by
      refine sum_congr rfl fun y _ => ?_
      cases h' : g x y <;> simp [turn,h',h]
    _ = _ := by rw [← sum_mul, ← deg_sum]

lemma turn_total (s : Finset X) (t : Finset V) (g : V → X → X → Bool) :
    tripleSum s (turns t g) = ∑ v ∈ t, ∑ x ∈ s, deg s (g v) x * (s.card - deg s (g v) x) := by
  unfold tripleSum turns
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [← turn_sum]
  rw [sum_comm (s := t)]
  exact sum_congr rfl fun y _ => sum_comm

variable {s : Finset X} {t : Finset V} {g : V → X → X → Bool} {d : ℕ}

theorem turn_budget (hv : ∀ v ∈ t, Round (g v)) (a : X → X → ℕ)
    (lo : ∀ x ∈ s, ∀ y ∈ s, a x y ≤ score t g x y) :
    tripleSum s (fun x y z => a x y + a y z + a z x + (a x y + a y z + a z x) % 2) ≤
      6 * ∑ v ∈ t, ∑ x ∈ s, deg s (g v) x * (s.card - deg s (g v) x) := by
  rw [← turn_total]
  have step := sum_le_sum (s := s) (fun x hx => sum_le_sum (s := s) (fun y hy =>
    sum_le_sum (s := s) (fun z hz => local_rounding hv (lo x hx y hy)
      (lo y hy z hz) (lo z hz x hx))))
  simp only [← mul_sum] at step
  have rot := three_copies s (turns t g)
  unfold tripleSum at rot ⊢
  dsimp only at rot ⊢
  rw [rot] at step
  exact step.trans_eq (by ring)

def request [DecidableEq X] (d : ℕ) (x y : X) : ℕ := if x = y then 0 else d

lemma demand_sum [DecidableEq X] (s : Finset X) (d : ℕ) :
    tripleSum s (fun x y _ => request d x y) = s.card * ((s.card-1)*(s.card*d)) := by
  unfold tripleSum
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [← add_sum_erase _ _ hx]
  simp only [request, sum_const, smul_eq_mul, ↓reduceIte, mul_zero, zero_add]
  rw [← card_erase_of_mem hx, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  simp [Ne.symm (mem_erase.mp hy).1]

lemma odd_sum [DecidableEq X] (s : Finset X) {d : ℕ} (hd : d % 2 = 1) :
    tripleSum s (fun x y z => (request d x y + request d y z + request d z x) % 2) =
      s.card * ((s.card-1)*(s.card-2)) := by
  unfold tripleSum
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [← add_sum_erase _ _ hx]
  have same : (∑ z ∈ s, (request d x x + request d x z + request d z x) % 2) = 0 := by
    refine sum_eq_zero fun z _ => ?_
    unfold request
    split_ifs <;> grind
  rw [same, zero_add, ← card_erase_of_mem hx, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  have hxy := Ne.symm (mem_erase.mp hy).1
  have size : (s.card-2) = ((s.erase x).erase y).card := by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]
    omega
  rw [← add_sum_erase _ _ hx, ← add_sum_erase (s.erase x) _ hy]
  have ex : (request d x y + request d y x + request d x x) % 2 = 0 := by
    simp only [request, hxy, Ne.symm hxy, ↓reduceIte]
    omega
  have ey : (request d x y + request d y y + request d y x) % 2 = 0 := by
    simp only [request, hxy, Ne.symm hxy, ↓reduceIte]
    omega
  dsimp only
  rw [ex,ey,zero_add,zero_add,size]
  conv_rhs => rw [← mul_one ((s.erase x).erase y).card, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨zy,zx⟩ := mem_erase.mp hz
  simp only [request, hxy, Ne.symm zy, (mem_erase.mp zx).1, ↓reduceIte]
  omega

theorem Tests.odd_turns (h : Tests s t g d) (hd : d % 2 = 1) :
    s.card * (s.card-1) * (3*d*s.card + (s.card-2)) ≤
      6 * ∑ v ∈ t, ∑ x ∈ s, deg s (g v) x * (s.card-deg s (g v) x) := by
  classical
  have lo (x) (hx : x ∈ s) (y) (hy : y ∈ s) : request d x y ≤ score t g x y := by
    unfold request
    split
    · exact Nat.zero_le _
    · exact h.far x hx y hy ‹x ≠ y›
  have b := turn_budget h.valid _ lo
  have rot := three_copies s (fun x y _ => request d x y)
  rw [demand_sum] at rot
  have par := odd_sum s hd
  unfold tripleSum at rot par b
  dsimp only at rot par b
  simp only [sum_add_distrib] at b rot
  rw [rot,par] at b
  exact le_trans (le_of_eq (by ring)) b

def distinctTurn [DecidableEq X] (g : X → X → Bool) (x y z : X) : ℕ :=
  if x = z then 0 else turn g x y z

lemma Round.distinct_sum [DecidableEq X] {v : X → X → Bool} (hv : Round v)
    (s : Finset X) (x : X) (hx : x ∈ s) :
    ∑ y ∈ s, ∑ z ∈ s, distinctTurn v x y z = deg s v x * (s.card-1-deg s v x) := by
  have a : deg (s.erase x) v x = deg s v x := by
    rw [deg_sum, deg_sum, sum_erase _ (by simp [hv.loop])]
  have eq : ∀ y, ∑ z ∈ s, distinctTurn v x y z = ∑ z ∈ s.erase x, turn v x y z := by
    intro y
    rw [← add_sum_erase _ _ hx]
    simp only [distinctTurn, ↓reduceIte, zero_add]
    exact sum_congr rfl fun z hz => ite_eq_right (Ne.symm (mem_erase.mp hz).1)
  simp_rw [eq]
  rw [← add_sum_erase _ _ hx]
  simp only [turn, hv.loop, Bool.false_eq_true, ↓reduceIte, sum_const_zero, zero_add]
  simpa only [a,card_erase_of_mem hx,turn] using turn_sum (s.erase x) v x

theorem Tests.odd_distinct (h : Tests s t g d) (hd : d % 2 = 1) :
    (3*d+1) * (s.card * ((s.card-1)*(s.card-2))) ≤
      6 * ∑ v ∈ t, ∑ x ∈ s, deg s (g v) x * (s.card-1-deg s (g v) x) := by
  classical
  let f := fun x y z => ∑ v ∈ t, distinctTurn (g v) x y z
  have step (x) (hx : x ∈ s) (y) (hy : y ∈ s) (z) (hz : z ∈ s) :
      (3*d+1) * ((request d x y+request d y z+request d z x) % 2) ≤
        2 * (f x y z + f y z x + f z x y) := by
    by_cases rep : x = y ∨ y = z ∨ z = x
    · have par : (request d x y+request d y z+request d z x) % 2 = 0 := by
        unfold request
        split_ifs <;> grind
      rw [par,mul_zero]
      exact Nat.zero_le _
    push Not at rep
    obtain ⟨xy,yz,zx⟩ := rep
    have eq := local_rounding h.valid (h.far x hx y hy xy) (h.far y hy z hz yz) (h.far z hz x hx zx)
    have h3 : (d+d+d) % 2 = 1 := by omega
    simp only [request,xy,yz,zx,↓reduceIte,h3,mul_one,f,distinctTurn,
      Ne.symm xy,Ne.symm yz,Ne.symm zx]
    unfold turns at eq
    omega
  have b := sum_le_sum (s := s) (fun x hx => sum_le_sum (s := s) (fun y hy =>
    sum_le_sum (s := s) (fun z hz => step x hx y hy z hz)))
  have rot := three_copies s f
  have par := odd_sum s hd
  simp only [← mul_sum] at b
  unfold tripleSum at rot par
  dsimp only at rot par
  rw [par,rot,← mul_assoc 2 3] at b
  refine b.trans_eq ?_
  congr 1
  unfold f
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun x hx => ?_
  calc
    _ = ∑ v ∈ t, ∑ y ∈ s, ∑ z ∈ s, distinctTurn (g v) x y z := by
      rw [sum_comm (s := t)]
      exact sum_congr rfl fun y _ => sum_comm
    _ = _ := sum_congr rfl fun v hv => (h.valid v hv).distinct_sum s x hx

lemma integral_cap {a n : ℕ} (ha : a ≤ n) : 4 * (a*(n-a)) + n % 2 ≤ n^2 := by
  let b := n-a
  have e : a+b = n := by omega
  change 4 * (a*b) + n % 2 ≤ n^2
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    rw [← e, hk]
    nlinarith [show (a+(a+1+k)) % 2 ≤ 1 by omega]
  · rw [← e,h,show (b+b) % 2 = 0 by omega]
    exact le_of_eq (by ring)
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ a by omega)
    rw [← e, hk]
    nlinarith [show (b+1+k+b) % 2 ≤ 1 by omega]

lemma sum_cap (s : Finset X) (t : Finset V) (g : V → X → X → Bool) {n : ℕ}
    (le : ∀ v ∈ t, ∀ x ∈ s, deg s (g v) x ≤ n) :
    4 * (∑ v ∈ t, ∑ x ∈ s, deg s (g v) x * (n-deg s (g v) x)) +
      t.card * (s.card * (n % 2)) ≤ t.card * (s.card * n^2) := by
  have h := sum_le_sum (s := t) (fun v hv => sum_le_sum (s := s)
    (fun x hx => integral_cap (le v hv x hx)))
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] using h

lemma Round.degree_lt {v : X → X → Bool} (hv : Round v) {x : X} (hx : x ∈ s) :
    deg s v x ≤ s.card-1 := by
  classical
  have sub : nbr s v x ⊆ s.erase x :=
    subset_erase.mpr ⟨nbr_sub _ _ _, by simp [nbr,hv.loop]⟩
  simpa [deg,card_erase_of_mem hx] using card_le_card sub

theorem Tests.odd_even_size (h : Tests s t g d) (hd : d % 2 = 1)
    (even : s.card % 2 = 0) (large : 2 < s.card) :
    (6*d+2)*s.card ≤ 3*t.card*s.card + (6*d+2) := by
  have b := sum_cap s t g (fun v hv _ hx => (h.valid v hv).degree_lt hx)
  rw [show (s.card-1) % 2 = 1 by omega] at b
  have p : 0 < s.card * (s.card-2) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ p
  have e := h.odd_distinct hd
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s.card by omega)
  simp only [ha, show 2+a-1 = 1+a by omega, show 2+a-2 = a by omega] at b e ⊢
  linarith only [b,e]

theorem Tests.odd_odd_size (h : Tests s t g d) (hd : d % 2 = 1)
    (odd : s.card % 2 = 1) (large : 2 ≤ s.card) :
    (6*d+2)*s.card ≤ 3*t.card*s.card + (3*t.card+4) := by
  have b := sum_cap s t g (n := s.card)
    (fun v _ _ _ => card_le_card (nbr_sub s (g v) _))
  rw [odd] at b
  have p : 0 < s.card * (s.card-1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ p
  have e := h.odd_turns hd
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le large
  simp only [ha, show 2+a-1 = 1+a by omega, show 2+a-2 = a by omega] at e ⊢
  rw [ha] at b
  linarith only [b,e]

theorem Tests.odd_short (h : Tests s t g d) (hd : d % 2 = 1)
    (lo : d < t.card) (len : t.card < 2*d) :
    (6*d+2)*s.card ≤ 3*t.card*s.card + (6*d+2) := by
  by_cases tiny : s.card ≤ 1
  · have := Nat.mul_le_mul_left (6*d+2) tiny
    omega
  by_cases odd : s.card % 2 = 1
  · have := h.odd_odd_size hd odd (by omega)
    omega
  by_cases two : s.card = 2
  · rw [two]
    omega
  exact h.odd_even_size hd (by omega) (by omega)

theorem Tests.odd_half (h : Tests s t g d) (hd : d % 2 = 1) (big : 3 ≤ d)
    (len : t.card = 2*d) : s.card ≤ 2 * ((6*d+2)/5) := by
  classical
  refine h.half len (by omega) (by omega) ?_
  intro v hv u _ test
  have eq : (t.erase v).card + 1 = 2*d := by rw [card_erase_of_mem hv,len]; omega
  have bound := test.odd_short hd (by omega) (by omega)
  have a : 5 * u.card ≤ 6*d+2 := by
    have hh := congrArg (fun n => n*u.card) eq
    linarith only [hh,bound]
  omega

theorem odd_ramsey (s : Finset X) (t : Finset V) (labels : X → X → Finset V)
    (sym : ∀ x y, labels x y = labels y x)
    (palette : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → labels x y ⊆ t)
    (each : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ (labels x y).card)
    (hd : d % 2 = 1) (big : 3 ≤ d) (len : t.card = 2*d)
    (many : 2 * ((6*d+2)/5) < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ v ∈ t, v ∈ labels x y ∧ v ∈ labels x z ∧ v ∈ labels y z := by
  classical
  by_contra miss
  let w := fun (v : V) x y => decide (x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ v ∈ labels x y)
  have valid (v) (hv : v ∈ t) : Round (w v) := by
    constructor
    · intro x y
      simp only [w,sym x y,decide_eq_decide]
      grind
    · intro x
      simp [w]
    · intro x y z xy xz
      simp only [w,decide_eq_true_eq] at xy xz
      simp only [w,decide_eq_false_iff_not]
      exact fun yz => miss ⟨x,xy.1,y,xy.2.1,z,xz.2.1,xy.2.2.1,xz.2.2.1,yz.2.2.1,
        v,hv,xy.2.2.2,xz.2.2.2,yz.2.2.2⟩
  have test : Tests s t w d := by
    refine ⟨valid, ?_⟩
    intro x hx y hy ne
    apply le_trans (each x hx y hy ne)
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨palette x hx y hy ne hv,decide_eq_true ⟨hx,hy,ne,hv⟩⟩
  exact (not_lt_of_ge (test.odd_half hd big len)) many

end PartitionCuts.Triangle

namespace PartitionCuts.Triangle

open Finset

variable {X V : Type} {s : Finset X} {t : Finset V} {g : X → X → Bool}

lemma Round.pentagon_sum (h : Round g) (s : Finset X) {a b c d e : X}
    (ab : g a b) (bc : g b c) (cd : g c d) (de : g d e) (ea : g e a) :
    deg s g a + deg s g b + deg s g c + deg s g d + deg s g e ≤ 2*s.card := by
  have block (x y z : X) (xy : g x y) :
      (if g x z then 1 else 0) + (if g y z then 1 else 0) ≤ 1 := by
    by_cases t : g x z
    · simp [t,h.tri x y z xy t]
    simp [t]
    split <;> decide
  simp only [deg_sum, ← sum_add_distrib]
  refine le_trans (sum_le_sum (g := fun _ => 2) (fun z _ => ?_)) (by simp [mul_comm])
  have p := block _ _ z ab
  have q := block _ _ z bc
  have r := block _ _ z cd
  have u := block _ _ z de
  have v := block _ _ z ea
  omega

noncomputable def side (s : Finset X) (g : X → X → Bool) (x y : X) : Bool := by
  classical
  exact decide (∃ z ∈ s, g x z ∧ g y z)

lemma Round.separate (h : Round g) {x y z : X} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (high : ∀ a ∈ s, 2*s.card < 5 * deg s g a) (yz : g y z) :
    side s g x y ≠ side s g x z := by
  classical
  have ax := high x hx
  have ay := high y hy
  have az := high z hz
  by_cases q : ∃ a ∈ s, g x a ∧ g y a
  · obtain ⟨a,ha,xa,ya⟩ := q
    have no : ¬ ∃ b ∈ s, g x b ∧ g z b := by
      rintro ⟨b,hb,xb,zb⟩
      have le := h.pentagon_sum s xa (show g a y by rwa [h.symm]) yz zb
        (show g b x by rwa [h.symm])
      have aa := high a ha
      have bb := high b hb
      omega
    simp [side, no, show ∃ a ∈ s, g x a ∧ g y a from ⟨a,ha,xa,ya⟩]
  · have yes : ∃ b ∈ s, g x b ∧ g z b := by
      by_contra no
      have dis : Disjoint (nbr s g x) (nbr s g y ∪ nbr s g z) := by
        refine disjoint_left.mpr fun u hu ht => ?_
        obtain ⟨us,xu⟩ := mem_filter.mp hu
        rcases mem_union.mp ht with yu|zu
        · exact q ⟨u,us,xu,(mem_filter.mp yu).2⟩
        · exact no ⟨u,us,xu,(mem_filter.mp zu).2⟩
      have le := card_le_card (union_subset (nbr_sub s g x)
        (union_subset (nbr_sub s g y) (nbr_sub s g z)))
      rw [card_union_of_disjoint dis,card_union_of_disjoint (h.disjoint yz)] at le
      unfold deg at ax ay az
      omega
    simp [side, q, yes]

lemma cut_sum (s : Finset X) (b : X → Bool) :
    2 * (∑ x ∈ s, ∑ y ∈ s, if b x ≠ b y then 1 else 0) ≤ s.card^2 := by
  have pair (x y : X) :
      2 * (if b x ≠ b y then (1:ℤ) else 0) =
        1 - (if b x then 1 else -1) * (if b y then 1 else -1) := by
    cases b x <;> cases b y <;> decide
  have eq := sum_congr (s₁ := s) rfl (fun x _ => sum_congr (s₁ := s) rfl (fun y _ => pair x y))
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one] at eq
  let a : ℤ := ∑ x ∈ s, if b x then 1 else -1
  have hh : 2 * (∑ x ∈ s, ∑ y ∈ s, if b x ≠ b y then (1:ℤ) else 0) ≤ (s.card:ℤ)^2 := by
    rw [eq, sq]
    exact sub_le_self _ (mul_self_nonneg a)
  exact_mod_cast hh

def bit (b : V → X → Bool) (v : V) (x : X) : ℕ := if b v x then 1 else 0

def dist (t : Finset V) (b : V → X → Bool) (x y : X) :=
  ∑ v ∈ t, if b v x ≠ b v y then 1 else 0

def parity (t : Finset V) (b : V → X → Bool) (x : X) : Bool :=
  decide ((∑ v ∈ t, bit b v x) % 2 = 1)

lemma dist_parity (t : Finset V) (b : V → X → Bool) (x y : X) :
    parity t b x ≠ parity t b y ↔ dist t b x y % 2 = 1 := by
  have h := parity_sum t (fun v => bit b v x + bit b v y)
    (fun v => if b v x ≠ b v y then 1 else 0) (fun v _ => by
      unfold bit
      cases b v x <;> cases b v y <;> decide)
  rw [sum_add_distrib] at h
  unfold parity
  simp only [ne_eq, decide_eq_decide]
  unfold dist
  omega

theorem binary_plotkin (s : Finset X) (t : Finset V) (b : V → X → Bool) {d : ℕ}
    (hd : d % 2 = 1) (far : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ dist t b x y) :
    2 * (d+1) * s.card ≤ (t.card+1) * s.card + 2*(d+1) := by
  classical
  by_cases s0 : s.card = 0
  · simp [s0]
  let c (x y : X) := if parity t b x ≠ parity t b y then 1 else 0
  have each (x) (hx : x ∈ s) : (s.card-1)*(d+1) ≤
      ∑ y ∈ s, (dist t b x y + c x y) := by
    have step (y) (hy : y ∈ s.erase x) : d+1 ≤ dist t b x y + c x y := by
      have e := far x hx y (mem_erase.mp hy).2 (Ne.symm (mem_erase.mp hy).1)
      unfold c
      simp only [dist_parity]
      split <;> omega
    have h := sum_le_sum step
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx] at h
    exact h.trans (sum_le_sum_of_subset (erase_subset x s))
  have lo := sum_le_sum each
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at lo
  have cap : 2 * (∑ x ∈ s, ∑ y ∈ s, dist t b x y) ≤ t.card * s.card^2 := by
    unfold dist
    have eq : (∑ x ∈ s, ∑ y ∈ s, ∑ v ∈ t, if b v x ≠ b v y then 1 else 0) =
        ∑ v ∈ t, ∑ x ∈ s, ∑ y ∈ s, if b v x ≠ b v y then 1 else 0 := by
      rw [sum_comm (s := t)]
      exact sum_congr rfl fun x _ => sum_comm
    rw [eq,mul_sum]
    simpa using sum_le_sum (s := t) (fun v _ => cut_sum s (b v))
  have top : 2 * (∑ x ∈ s, ∑ y ∈ s, c x y) ≤ s.card^2 := cut_sum s (parity t b)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero s0)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s.card by omega)
  simp only [hk, show 1+k-1 = k by omega] at cap lo top ⊢
  linarith only [cap,lo,top]

variable {w : V → X → X → Bool} {d : ℕ}

theorem Tests.dense (h : Tests s t w d) (hd : d % 2 = 1)
    (high : ∀ v ∈ t, ∀ x ∈ s, 2*s.card < 5 * deg s (w v) x) :
    2 * (d+1) * s.card ≤ (t.card+1) * s.card + 2*(d+1) := by
  rcases s.eq_empty_or_nonempty with eq|⟨a,ha⟩
  · simp [eq]
  apply binary_plotkin s t (fun v => side s (w v) a) hd
  intro x hx y hy ne
  have le := h.far x hx y hy ne
  rw [score_sum] at le
  apply le.trans
  unfold dist
  apply sum_le_sum
  intro v hv
  by_cases xy : w v x y
  · simp [xy,(h.valid v hv).separate ha hx hy (high v hv) xy]
  simp [xy]

lemma tight_degree {a n : ℕ} (ha : a ≤ n)
    (eq : 4 * (a*(n-a)) + n % 2 = n^2) : n ≤ 2*a+1 := by
  have e := Nat.mod_lt n (show 0 < 2 by decide)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left] at eq
  have h : b ≤ a+1 := by
    by_contra! t
    have : a+2 ≤ b := by omega
    have hl := Nat.mul_self_le_mul_self (show 2 ≤ b-a by omega)
    nlinarith [show (a+b)^2 = 4*a*b+(b-a)^2 by
      obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
      rw [hc,Nat.add_sub_cancel_left]
      ring]
  omega

lemma all_attained (s : Finset X) (t : Finset V) (w : V → X → X → Bool) (n : ℕ)
    (cap : ∀ v ∈ t, ∀ x ∈ s, deg s (w v) x ≤ n)
    (eq : t.card*(s.card*n^2) ≤
      4*(∑ v ∈ t, ∑ x ∈ s, deg s (w v) x * (n-deg s (w v) x)) + t.card*(s.card*(n % 2))) :
    ∀ v ∈ t, ∀ x ∈ s,
      4 * (deg s (w v) x * (n-deg s (w v) x)) + n % 2 = n^2 := by
  let f (v : V) (x : X) := 4 * (deg s (w v) x * (n-deg s (w v) x)) + n % 2
  have h (v) (hv : v ∈ t) (x) (hx : x ∈ s) : f v x ≤ n^2 := integral_cap (cap v hv x hx)
  have a (v) (hv : v ∈ t) : ∑ x ∈ s, f v x ≤ ∑ _x ∈ s, n^2 := sum_le_sum (h v hv)
  have b : ∑ v ∈ t, ∑ x ∈ s, f v x = ∑ _v ∈ t, ∑ _x ∈ s, n^2 := by
    apply le_antisymm (sum_le_sum a)
    simpa only [f,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] using eq
  intro v hv
  exact eq_each (h v hv) (eq_each a b v hv)

theorem Tests.exclusion (h : Tests s t w d) (hd : d % 2 = 1) (big : 9 ≤ d)
    (len : t.card + 1 = 2*d) (boundary : 5*s.card = 6*d+1 ∨ 5*s.card = 6*d+2) :
    False := by
  have size : 11 ≤ s.card := by omega
  have high : ∀ v ∈ t, ∀ x ∈ s, 2*s.card < 5 * deg s (w v) x := by
    intro v hv x hx
    by_cases hodd : s.card % 2 = 1
    · have e : 5*s.card = 6*d+1 := by omega
      have cap (i) (_hi : i ∈ t) (a) (_ha : a ∈ s) : deg s (w i) a ≤ s.card :=
        card_le_card (nbr_sub _ _ _)
      have q : s.card ≤ 2 * deg s (w v) x + 1 := by
        apply tight_degree (cap v hv x hx)
        refine all_attained s t w _ cap ?_ v hv x hx
        rw [hodd]
        have low := h.odd_turns hd
        have b := congrArg (fun k => k * s.card * (s.card-1)) e
        have c := congrArg (fun k => k * s.card * (s.card-1)*(s.card+1)) len
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s.card by omega)
        simp only [ha, show 2+a-1 = 1+a by omega,show 2+a-2 = a by omega] at b c low ⊢
        linarith only [b,c,low]
      omega
    · have e : 5*s.card = 6*d+2 := by omega
      have cap (i) (hi : i ∈ t) (a) (ha : a ∈ s) : deg s (w i) a ≤ s.card-1 :=
        (h.valid i hi).degree_lt ha
      have q : s.card-1 ≤ 2 * deg s (w v) x + 1 := by
        apply tight_degree (cap v hv x hx)
        refine all_attained s t w _ cap ?_ v hv x hx
        rw [show (s.card-1) % 2=1 by omega]
        have low := h.odd_distinct hd
        have b := congrArg (fun k => k * s.card * (s.card-2)) e
        have c := congrArg (fun k => k * s.card * s.card * (s.card-2)) len
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s.card by omega)
        simp only [ha, show 2+a-1 = 1+a by omega,show 2+a-2 = a by omega] at b c low ⊢
        linarith only [b,c,low]
      omega
  have q := h.dense hd high
  rw [len] at q
  have bound : s.card ≤ d+1 := by linarith only [q]
  omega

theorem Tests.refined (h : Tests s t w d) (hd : d % 2 = 1) (big : 9 ≤ d)
    (len : t.card = 2*d) : s.card ≤ 2 * (6*d/5) := by
  classical
  refine h.half len (by omega) (by omega) ?_
  intro v hv u _ test
  have eq : (t.erase v).card + 1 = 2*d := by rw [card_erase_of_mem hv,len]; omega
  have bound := test.odd_short hd (by omega) (by omega)
  have a : 5 * u.card ≤ 6*d+2 := by
    have hh := congrArg (fun n => n*u.card) eq
    linarith only [hh,bound]
  by_contra! large
  exact test.exclusion hd big eq (by omega)

end PartitionCuts.Triangle

namespace PartitionCuts.Triangle

open Finset

def Admits (n d m : ℕ) : Prop :=
  ∃ c : Fin m → Fin m → Finset (Fin n),
    (∀ x y, c x y = c y x) ∧ (∀ x y, x ≠ y → (c x y).card = d) ∧
    ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∀ i, i ∈ c x y → i ∈ c x z → i ∉ c y z

variable {m n d : ℕ}

theorem Admits.tests (h : Admits n d m) :
    ∃ w : Fin n → Fin m → Fin m → Bool, Tests univ univ w d := by
  obtain ⟨c,sym,card,no⟩ := h
  let w := fun (i : Fin n) x y => decide (x ≠ y ∧ i ∈ c x y)
  refine ⟨w,?_,?_⟩
  · intro i _
    constructor
    · intro x y
      simp [w,sym x y,eq_comm (a := x) (b := y)]
    · intro x
      simp [w]
    · intro x y z hx hy
      simp only [w,decide_eq_true_eq] at hx hy
      exact decide_eq_false fun hz => no x y z hx.1 hy.1 hz.1 i hx.2 hy.2 hz.2
  · intro x _ y _ ne
    simpa [score,w,ne] using (card x y ne).ge

theorem Admits.odd_bound (h : Admits (2*d) d m) (hd : d % 2 = 1) (big : 3 ≤ d) :
    m ≤ 2 * ((6*d + if d < 9 then 2 else 0)/5) := by
  obtain ⟨w,hw⟩ := h.tests
  by_cases small : d < 9
  · simpa [small] using hw.odd_half hd big (by simp)
  simpa [small] using hw.refined hd (by omega) (by simp)

noncomputable def thin (d : ℕ) (s : Finset (Fin n)) :=
  if h : d ≤ s.card then (exists_subset_card_eq h).choose else ∅

lemma thin_spec {s : Finset (Fin n)} (h : d ≤ s.card) :
    thin d s ⊆ s ∧ (thin d s).card = d := by
  rw [thin,dite_eq_left h]
  exact (exists_subset_card_eq h).choose_spec

def colors (n : ℕ) (x y : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => x.testBit i.val ≠ y.testBit i.val)

theorem realizes (a : Fin m → ℕ) (far : ∀ x y, x ≠ y → d ≤ (colors n (a x) (a y)).card) :
    Admits n d m := by
  refine ⟨fun x y => thin d (colors n (a x) (a y)),?_,?_,?_⟩
  · intro x y
    simp [colors,ne_comm]
  · intro x y ne
    exact (thin_spec (far x y ne)).2
  · intro x y z xy xz yz i hu hv hw
    have p := (mem_filter.mp ((thin_spec (far x y xy)).1 hu)).2
    have q := (mem_filter.mp ((thin_spec (far x z xz)).1 hv)).2
    have r := (mem_filter.mp ((thin_spec (far y z yz)).1 hw)).2
    revert p q r
    cases (a x).testBit i.val <;> cases (a y).testBit i.val <;>
      cases (a z).testBit i.val <;> decide

set_option maxRecDepth 32768 in
theorem rows_3 : Admits 6 3 8 := by
  apply realizes ![0, 52, 41, 19, 39, 14, 29, 58]
  decide +kernel

set_option maxRecDepth 32768 in
theorem rows_5 : Admits 10 5 12 := by
  apply realizes ![0, 738, 453, 907, 790, 557, 91, 183,
    366, 732, 440, 881]
  decide +kernel

set_option maxRecDepth 32768 in
theorem rows_7 : Admits 14 7 16 := by
  apply realizes ![0, 10922, 13107, 6553, 15420, 5782, 3855, 9637,
    16320, 5482, 3315, 9817, 1020, 10582, 12495, 6757]
  decide +kernel

set_option maxRecDepth 32768 in
theorem rows_9 : Admits 18 9 20 := by
  apply realizes ![0, 162438, 62733, 125467, 250934, 239724, 217305, 172467,
    82791, 165583, 69022, 138045, 13946, 27893, 55786, 111572,
    223144, 184144, 106145, 212291]
  decide +kernel

theorem four_exact (k : ℕ) (hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9) :
    IsGreatest {m | Admits (2*k) k m} (2*k+2) := by
  constructor
  · rcases hk with rfl|rfl|rfl|rfl
    · exact rows_3
    · exact rows_5
    · exact rows_7
    · exact rows_9
  · intro x h
    change Admits (2*k) k x at h
    have upper := h.odd_bound (by omega) (by omega)
    split_ifs at upper <;> omega

end PartitionCuts.Triangle

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

def splitTerm (e r t l : ℚ) : ℚ :=
  2*l*(1-e) + e*((1-r)/2) + (1-2*e+e^2/2)*t

def rootTerm (a m r t l : ℚ) : ℚ :=
  (r+m)/2 - a*(1-a) + a*((1-r)/2) - a*r +
    ((1-r)/2-t-2*l)^2/4 + (r-a)*t

def bonus (a r l : ℚ) : ℚ := l*(1-4*a-r)

def firstTerm (a r l : ℚ) : ℚ := a*(1-a+r) + bonus a r l

def secondTerm (a r l : ℚ) : ℚ := r^2 + a*(1-a) + 2*bonus a r l

def smallGap (a r t l : ℚ) : ℚ :=
  2*secondTerm a r l - splitTerm (2*a) r t l

def largeGap (a r t l : ℚ) : ℚ :=
  6*a*secondTerm a r l - 2*a*splitTerm (1/3) r t l -
    rootTerm a (firstTerm a r l) r t l

variable {a r t l : ℚ}

lemma parabola (x A B C : ℚ) (ha : 0 < A) (hd : 0 ≤ 4*A*C-B^2) :
    0 ≤ A*x^2+B*x+C := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
  linarith only [sq_nonneg (2*A*x+B),hd]

lemma concave_step {b c x y z g : ℚ}
    (hx : 0 ≤ x) (hy : x ≤ y) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (eq : y*z = (y-x)*b + x*c + g*y*x*(y-x))
    (hg : 0 ≤ g) (hz : y = 0 → z = b) : 0 ≤ z := by
  by_cases h0 : y = 0
  · exact (hz h0).symm ▸ hb
  have p : 0 < y := lt_of_le_of_ne (hx.trans hy) (Ne.symm h0)
  apply nonneg_of_mul_nonneg_right _ p
  rw [eq]
  have : 0 ≤ y-x := sub_nonneg.mpr hy
  positivity

lemma corners (F : ℚ → ℚ → ℚ) {g : ℚ} (hg : 0 ≤ g)
    (ht : 0 ≤ t) (ht' : t ≤ a) (hl : 0 ≤ l) (hl' : 2*l ≤ (1-r)/2 - t)
    (eq : ∀ v, ((1-r)/2-v)/2 * F v l =
      (((1-r)/2-v)/2-l)*F v 0 + l*F v (((1-r)/2-v)/2) + g*(((1-r)/2-v)/2)*l*(((1-r)/2-v)/2-l))
    (left : a * F t 0 = (a-t)*F 0 0 + t*F a 0 + g/4*a*t*(a-t))
    (right : a * F t (((1-r)/2-t)/2) = (a-t)*F 0 (((1-r)/2-0)/2) +
      t*F a (((1-r)/2-a)/2))
    (h00 : 0 ≤ F 0 0) (ha0 : 0 ≤ F a 0)
    (h0d : 0 ≤ F 0 (((1-r)/2-0)/2)) (had : 0 ≤ F a (((1-r)/2-a)/2)) : 0 ≤ F t l := by
  have ze : a = 0 → t = 0 := fun h => by linarith
  have s : 0 ≤ F t 0 := concave_step ht ht' h00 ha0 left (by positivity) (by
    intro h
    rw [ze h])
  have v : 0 ≤ F t (((1-r)/2-t)/2) := by
    apply concave_step (g := 0) ht ht' h0d had _ (by norm_num)
    · intro h
      rw [ze h]
    · simpa using right
  apply concave_step hl (by linarith) s v (eq t) hg
  intro h
  rw [show l = 0 by linarith]

lemma smallGap_nonneg (ha : 0 ≤ a) (ha' : a ≤ 9/50)
    (ht : 0 ≤ t) (ht' : t ≤ a) (hl : 0 ≤ l) (hl' : 2*l ≤ (1-r)/2 - t) :
    0 ≤ smallGap a r t l := by
  have hg : 0 ≤ (50*a/9) := by linarith
  have hh : 0 ≤ (1-50*a/9) := by linarith
  refine corners (smallGap a r) (g := 0) (by norm_num) ht ht' hl hl' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    unfold smallGap splitTerm secondTerm bonus
    ring
  · unfold smallGap splitTerm secondTerm bonus
    ring
  · unfold smallGap splitTerm secondTerm bonus
    ring
  · have hd : 0 ≤ 4*(2)*(-2*a^2 + a)-(a)^2 := by
      convert (show (0 : ℚ) ≤ 2223*(50*a/9)^2/2500 +
          36*(50*a/9)*(1-50*a/9)/25 by positivity) using 1
      ring
    convert parabola r (2) (a) (-2*a^2 + a) (by linarith) hd using 1
    unfold smallGap splitTerm secondTerm bonus
    ring
  · have hd : 0 ≤ 4*(2)*(-2*a^3 + 2*a^2)-(a)^2 := by
      convert (show (0 : ℚ) ≤ 24543*(50*a/9)^3/62500 +
          243*(50*a/9)^2*(1-50*a/9)/500 by positivity) using 1
      ring
    convert parabola r (2) (a) (-2*a^3 + 2*a^2) (by linarith) hd using 1
    unfold smallGap splitTerm secondTerm bonus
    ring
  · have hd : 0 ≤ 4*(3)*(-2*a^2 - 2*a + 1/2)-(4*a - 3/2)^2 := by
      convert (show (0 : ℚ) ≤ 147*(50*a/9)^2/500 +
          267*(50*a/9)*(1-50*a/9)/50 +
          15*(1-50*a/9)^2/4 by positivity) using 1
      ring
    convert parabola r (3) (4*a - 3/2) (-2*a^2 - 2*a + 1/2) (by linarith) hd using 1
    unfold smallGap splitTerm secondTerm bonus
    ring
  · have hd : 0 ≤ 4*(3)*(-2*a^3 + 8*a^2 - 4*a + 1/2)-(6*a - 3/2)^2 := by
      convert (show (0 : ℚ) ≤ 9627*(50*a/9)^3/62500 +
          1197*(50*a/9)^2*(1-50*a/9)/500 +
          117*(50*a/9)*(1-50*a/9)^2/20 +
          15*(1-50*a/9)^3/4 by positivity) using 1
      ring
    convert parabola r (3) (6*a - 3/2) (-2*a^3 + 8*a^2 - 4*a + 1/2) (by linarith) hd using 1
    unfold smallGap splitTerm secondTerm bonus
    ring

lemma largeGap_nonneg (ha : 9/50 ≤ a) (ha' : a ≤ 1/5)
    (ht : 0 ≤ t) (ht' : t ≤ a) (hl : 0 ≤ l) (hl' : 2*l ≤ (1-r)/2 - t) :
    0 ≤ largeGap a r t l := by
  have hg : 0 ≤ (50*a-9) := by linarith
  have hh : 0 ≤ (10-50*a) := by linarith
  refine corners (largeGap a r) (g := 1) (by norm_num) ht ht' hl hl' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    unfold largeGap splitTerm secondTerm rootTerm firstTerm bonus
    ring
  · unfold largeGap splitTerm secondTerm rootTerm firstTerm bonus
    ring
  · unfold largeGap splitTerm secondTerm rootTerm firstTerm bonus
    ring
  · have hd : 0 ≤ 4*(6*a - 1/16)*(-6*a^3 + 11*a^2/2 - a/3 - 1/16)-(4*a/3 - 3/8)^2 := by
      convert (show (0 : ℚ) ≤ 4121*(50*a-9)^4/22500 +
          33859*(50*a-9)^3*(10-50*a)/56250 +
          3242857*(50*a-9)^2*(10-50*a)^2/4500000 +
          689873*(50*a-9)*(10-50*a)^3/1875000 +
          825707*(10-50*a)^4/12500000 by positivity) using 1
      ring
    convert parabola r (6*a - 1/16) (4*a/3 - 3/8) (-6*a^3 + 11*a^2/2 - a/3 - 1/16) (by linarith) hd using 1
    unfold largeGap splitTerm secondTerm rootTerm firstTerm bonus
    ring
  · have hd : 0 ≤ 4*(6*a - 1/16)*(-6*a^3 + 197*a^2/36 - a/12 - 1/16)-(a/12 - 3/8)^2 := by
      convert (show (0 : ℚ) ≤ 2167*(50*a-9)^4/7500 +
          9229*(50*a-9)^3*(10-50*a)/9375 +
          618193*(50*a-9)^2*(10-50*a)^2/500000 +
          1265783*(50*a-9)*(10-50*a)^3/1875000 +
          1677107*(10-50*a)^4/12500000 by positivity) using 1
      ring
    convert parabola r (6*a - 1/16) (a/12 - 3/8) (-6*a^3 + 197*a^2/36 - a/12 - 1/16) (by linarith) hd using 1
    unfold largeGap splitTerm secondTerm rootTerm firstTerm bonus
    ring
  · have hd : 0 ≤ 4*(9*a - 1/8)*(-6*a^3 - 13*a^2/2 + 5*a/2 - 1/8)-(12*a^2 - 9*a/2 - 1/4)^2 := by
      convert (show (0 : ℚ) ≤ 67*(50*a-9)^3*(10-50*a)/1250 +
          401*(50*a-9)^2*(10-50*a)^2/3125 +
          12391*(50*a-9)*(10-50*a)^3/125000 +
          15219*(10-50*a)^4/625000 by positivity) using 1
      ring
    convert parabola r (9*a - 1/8) (12*a^2 - 9*a/2 - 1/4) (-6*a^3 - 13*a^2/2 + 5*a/2 - 1/8) (by linarith) hd using 1
    unfold largeGap splitTerm secondTerm rootTerm firstTerm bonus
    ring
  · have hd : 0 ≤ 4*(9*a - 1/8)*(18*a^3 - 215*a^2/18 + 11*a/4 - 1/8)-(18*a^2 - 23*a/4 - 1/4)^2 := by
      convert (show (0 : ℚ) ≤ 13391*(50*a-9)^4/90000 +
          212543*(50*a-9)^3*(10-50*a)/450000 +
          4788071*(50*a-9)^2*(10-50*a)^2/9000000 +
          605001*(50*a-9)*(10-50*a)^3/2500000 +
          839331*(10-50*a)^4/25000000 by positivity) using 1
      ring
    convert parabola r (9*a - 1/8) (18*a^2 - 23*a/4 - 1/4) (18*a^3 - 215*a^2/18 + 11*a/4 - 1/8) (by linarith) hd using 1
    unfold largeGap splitTerm secondTerm rootTerm firstTerm bonus
    ring

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

variable {X : Type}

structure Model (X : Type) where
  s : Finset X
  w : X → ℚ
  pos : ∀ x, 0 ≤ w x
  one : ∑ x ∈ s, w x = 1
  g : X → X → Bool
  valid : Round g

namespace Model

variable (M : Model X) {A B : Finset X}

def I (A : Finset X) (f : X → ℚ) : ℚ := ∑ x ∈ A, M.w x*f x
def mass (A : Finset X) : ℚ := ∑ x ∈ A, M.w x
def d (x : X) : ℚ := M.mass (nbr M.s M.g x)
def f (x : X) : ℚ := 1-2*M.d x
def mean : ℚ := M.I M.s M.f
def energy : ℚ := M.I M.s fun x => M.f x^2
def inside (b : X → Bool) : ℚ :=
  M.I M.s fun x => M.I (nbr M.s M.g x) fun y => if b x = b y then 1 else 0

lemma I_congr {f g : X → ℚ} (h : ∀ x ∈ A, f x = g x) : M.I A f = M.I A g :=
  sum_congr rfl fun x hx => congrArg (M.w x * ·) (h x hx)

lemma I_le {f g : X → ℚ} (h : ∀ x ∈ A, f x ≤ g x) : M.I A f ≤ M.I A g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (M.pos x)

lemma I_nonneg {f : X → ℚ} (h : ∀ x ∈ A, 0 ≤ f x) : 0 ≤ M.I A f :=
  sum_nonneg fun x hx => mul_nonneg (M.pos x) (h x hx)

lemma mass_nonneg (A : Finset X) : 0 ≤ M.mass A := sum_nonneg fun x _ => M.pos x
lemma mass_le (h : A ⊆ B) : M.mass A ≤ M.mass B :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => M.pos x)

lemma mass_full : M.mass M.s = 1 := M.one

lemma I_const (A : Finset X) (q : ℚ) : M.I A (fun _ => q) = M.mass A * q := by
  simp only [I, mass, sum_mul]

lemma I_add (A : Finset X) (f g : X → ℚ) :
    M.I A (fun x => f x + g x) = M.I A f + M.I A g := by
  simp only [I, mul_add, sum_add_distrib]

lemma I_sub (A : Finset X) (f g : X → ℚ) :
    M.I A (fun x => f x - g x) = M.I A f - M.I A g := by
  simp only [I, mul_sub, sum_sub_distrib]

lemma I_mul (A : Finset X) (q : ℚ) (f : X → ℚ) :
    M.I A (fun x => q * f x) = q * M.I A f := by
  simp only [I, mul_sum, mul_left_comm]

lemma I_mul' (A : Finset X) (q : ℚ) (f : X → ℚ) :
    M.I A (fun x => f x * q) = M.I A f * q := by
  simp only [I, sum_mul, mul_assoc]

lemma I_div (A : Finset X) (q : ℚ) (f : X → ℚ) :
    M.I A (fun x => f x / q) = M.I A f / q := by
  simp only [div_eq_mul_inv, I_mul']

lemma I_union [DecidableEq X] (h : Disjoint A B) (F : X → ℚ) :
    M.I (A ∪ B) F = M.I A F + M.I B F := sum_union h

lemma mass_union [DecidableEq X] (h : Disjoint A B) :
    M.mass (A ∪ B) = M.mass A + M.mass B := sum_union h

lemma mass_nbr (x : X) : M.mass (nbr M.s M.g x) = M.d x := rfl

lemma swap (A B : Finset X) (F : X → X → ℚ) :
    M.I A (fun x => M.I (nbr B M.g x) (F x)) =
      M.I B (fun y => M.I (nbr A M.g y) (fun x => F x y)) := by
  simp only [I,nbr,sum_filter,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    rw [M.valid.symm y x]
    split <;> ring

lemma swap_weight (A B : Finset X) (F : X → ℚ) :
    M.I A (fun x => M.I (nbr B M.g x) F) =
      M.I B (fun y => M.mass (nbr A M.g y)*F y) := by
  rw [M.swap A B (fun _ y => F y)]
  simp_rw [I_const]

lemma side_count (x : X) :
    M.inside (M.g x) = (M.f x - M.mean)/2 + M.I (nbr M.s M.g x) M.f := by
  let k (y : X) : ℚ := if M.g x y then 1 else 0
  have one (y z : X) (hyz : M.g y z) :
      (if M.g x y = M.g x z then (1 : ℚ) else 0) = 1 - k y - k z := by
    have := M.valid.tri x y z
    unfold k
    cases a : M.g x y <;> cases b : M.g x z <;> simp_all
  have inner (y : X) :
      M.I (nbr M.s M.g y) (fun z => if M.g x y = M.g x z then 1 else 0) =
        M.d y - M.d y*k y - M.I (nbr M.s M.g y) k := by
    rw [M.I_congr (A := nbr M.s M.g y) (g := fun z => 1-k y-k z) (fun z hz => one y z (mem_filter.mp hz).2)]
    rw [I_sub,I_sub,I_const,I_const,mass_nbr]
    ring
  have eq : M.I M.s (fun y => M.d y*k y) = M.I (nbr M.s M.g x) M.d := by
    simp only [I,nbr,k,sum_filter]
    exact sum_congr rfl fun y _ => by split <;> ring
  unfold inside
  simp_rw [inner]
  rw [I_sub,I_sub,swap_weight,eq]
  simp_rw [mass_nbr]
  rw [eq]
  unfold mean f
  simp only [I_sub,I_mul,I_const,mass_full,mass_nbr]
  ring

lemma side_avg : M.I M.s (fun x => M.inside (M.g x)) = (M.mean-M.energy)/2 := by
  simp_rw [side_count]
  rw [I_add, I_div, I_sub, I_const, mass_full, swap_weight]
  simp_rw [mass_nbr]
  have eq : M.I M.s (fun y => M.d y * M.f y) =
      M.I M.s (fun y => (M.f y-M.f y^2)/2) := by
    apply M.I_congr
    intro y _
    unfold f
    ring
  rw [eq,I_div,I_sub]
  unfold mean energy
  ring

lemma mean_sq : M.mean^2 ≤ M.energy := by
  have p := M.I_nonneg (A := M.s) (f := fun x => M.f x^2 - 2*M.mean*M.f x + M.mean^2)
    (fun x _ => by linarith only [sq_nonneg (M.f x-M.mean)])
  rw [I_add,I_sub,I_mul,I_const,mass_full] at p
  unfold mean energy at *
  linarith

end Model

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

namespace Model

variable {X : Type} (M : Model X)

def frac (z : X → ℚ) : ℚ :=
  M.I M.s fun x => M.I (nbr M.s M.g x) fun y => (1+z x*z y)/2

lemma frac_step [DecidableEq X] (z : X → ℚ) (v : X) :
    M.frac z = ((1+z v)/2)*M.frac (Function.update z v 1) +
      ((1-z v)/2)*M.frac (Function.update z v (-1)) := by
  let G (z : X → ℚ) (x y : X) := (1+z x*z y)/2
  have eq (x y : X) (h : M.g x y) : G z x y =
      ((1+z v)/2)*G (Function.update z v 1) x y +
      ((1-z v)/2)*G (Function.update z v (-1)) x y := by
    have ne : x ≠ y := fun e => by rw [e,M.valid.loop] at h; contradiction
    by_cases hx : x = v
    · subst x
      simp only [G,Function.update_self,Function.update_of_ne (Ne.symm ne)]
      ring
    by_cases hy : y = v
    · subst y
      simp only [G,Function.update_self,Function.update_of_ne hx]
      ring
    simp only [G,Function.update_of_ne hx,Function.update_of_ne hy]
    ring
  unfold frac
  rw [← I_mul,← I_mul,← I_add]
  apply M.I_congr
  intro x _
  rw [← I_mul,← I_mul,← I_add]
  exact M.I_congr fun y hy => eq x y (mem_filter.mp hy).2

lemma integral_frac (z : X → ℚ) (h : ∀ x ∈ M.s, z x = 1 ∨ z x = -1) :
    M.inside (fun v => decide (z v = 1)) = M.frac z := by
  unfold inside frac
  apply M.I_congr
  intro x hx
  apply M.I_congr
  intro y hy
  rcases h x hx with a|a <;> rcases h y (mem_filter.mp hy).1 with b|b <;>
    norm_num [a,b]

lemma round_one (A : Finset X) (z : X → ℚ) (hz : ∀ x, -1 ≤ z x ∧ z x ≤ 1)
    (full : ∀ x ∈ M.s, x ∉ A → z x = 1 ∨ z x = -1) :
    ∃ b : X → Bool, M.inside b ≤ M.frac z := by
  classical
  induction A using Finset.induction_on generalizing z with
  | empty =>
    exact ⟨_,le_of_eq (M.integral_frac z (fun x hx => full x hx (notMem_empty x)))⟩
  | @insert v A hv ih =>
    have step (a : ℚ) (ha : a = 1 ∨ a = -1) :
        ∃ b : X → Bool, M.inside b ≤ M.frac (Function.update z v a) := by
      apply ih
      · intro x
        by_cases e : x = v
        · subst x
          rw [Function.update_self]
          rcases ha with rfl|rfl <;> norm_num
        · rw [Function.update_of_ne e]
          exact hz x
      · intro x hx hA
        by_cases e : x = v
        · subst x
          rw [Function.update_self]
          exact ha
        · rw [Function.update_of_ne e]
          exact full x hx (by simp [e,hA])
    obtain ⟨b,hb⟩ := step 1 (Or.inl rfl)
    obtain ⟨c,hc⟩ := step (-1) (Or.inr rfl)
    by_cases e : M.inside b ≤ M.frac z
    · exact ⟨b,e⟩
    refine ⟨c,?_⟩
    by_contra! ne
    have ub := lt_of_lt_of_le (not_le.mp e) hb
    have uc := ne.trans_le hc
    have vv := hz v
    have q := M.frac_step z v
    rcases eq_or_lt_of_le vv.2 with h|h
    · rw [h] at q
      linarith
    · linarith only [q,mul_le_mul_of_nonneg_left ub.le
        (show 0 ≤ (1+z v)/2 by linarith),mul_lt_mul_of_pos_left uc
        (show 0 < (1-z v)/2 by linarith)]

theorem round_signs (z : X → ℚ) (hz : ∀ x, -1 ≤ z x ∧ z x ≤ 1) :
    ∃ b : X → Bool, M.inside b ≤ M.frac z :=
  M.round_one M.s z hz (fun _ h g => (g h).elim)

end Model

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

variable {X : Type} {M : Model X}

structure Frame (M : Model X) where
  x : X
  y : X
  xs : x ∈ M.s
  ys : y ∈ M.s
  xy : M.g x y
  top : ∀ u ∈ M.s, ∀ v ∈ M.s, M.g u v → M.f x + M.f y ≤ M.f u + M.f v

lemma Model.hasFrame (M : Model X) (hm : M.mean < 1) : Nonempty (Frame M) := by
  classical
  let E := (M.s ×ˢ M.s).filter fun e => M.g e.1 e.2
  have some : E.Nonempty := by
    by_contra h
    have ed (i : X) (hi : i ∈ M.s) : nbr M.s M.g i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj',ij⟩ := mem_filter.mp hj
      exact h ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj'⟩,ij⟩⟩
    have ff : M.mean = M.I M.s (fun _ => 1) := by
      apply M.I_congr
      intro i hi
      simp [f,d,ed i hi,mass]
    rw [ff,I_const,mass_full] at hm
    norm_num at hm
  obtain ⟨⟨x,y⟩,e,h⟩ := E.exists_min_image (fun e => M.f e.1+M.f e.2) some
  obtain ⟨p,q⟩ := mem_filter.mp e
  obtain ⟨xs,ys⟩ := mem_product.mp p
  exact ⟨x,y,xs,ys,q,fun u hu v hv uv => h (u,v)
    (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,uv⟩)⟩

namespace Frame

variable [DecidableEq X] (Q : Frame M)

def L := nbr M.s M.g Q.x
def R := nbr M.s M.g Q.y
def U := M.s \ (Q.L ∪ Q.R)
def a := M.mass Q.U
def skew := (M.f Q.x - M.f Q.y)/2
def left (u : X) := M.mass (nbr Q.L M.g u)
def right (u : X) := M.mass (nbr Q.R M.g u)
def t (u : X) := M.mass (nbr Q.U M.g u)
def l (u : X) := min (Q.left u) (Q.right u)

omit [DecidableEq X] in
lemma dis : Disjoint Q.L Q.R := M.valid.disjoint Q.xy
omit [DecidableEq X] in
lemma L_sub : Q.L ⊆ M.s := nbr_sub _ _ _
omit [DecidableEq X] in
lemma R_sub : Q.R ⊆ M.s := nbr_sub _ _ _
lemma U_sub : Q.U ⊆ M.s := sdiff_subset

lemma split (F : X → ℚ) : M.I M.s F = M.I Q.L F + M.I Q.R F + M.I Q.U F := by
  rw [← M.I_union Q.dis, ← M.I_union (show Disjoint (Q.L ∪ Q.R) Q.U from disjoint_sdiff_self_right)]
  rw [U,union_sdiff_of_subset (union_subset Q.L_sub Q.R_sub)]

lemma split_nbr (u : X) (F : X → ℚ) : M.I (nbr M.s M.g u) F =
    M.I (nbr Q.L M.g u) F + M.I (nbr Q.R M.g u) F + M.I (nbr Q.U M.g u) F := by
  have h := Q.split (fun z => if M.g u z then F z else 0)
  simpa only [nbr,Model.I,sum_filter,mul_ite,mul_zero] using h

lemma split_d (u : X) : Q.left u + Q.right u + Q.t u = M.d u := by
  have h := Q.split_nbr u (fun _ => 1)
  simp only [Model.I_const,mul_one] at h
  exact h.symm

lemma mass_parts : M.d Q.x + M.d Q.y + Q.a = 1 := by
  have h := Q.split (fun _ => 1)
  simp only [Model.I_const,mul_one,Model.mass_full] at h
  exact h.symm

lemma f_parts : M.f Q.x + M.f Q.y = 2*Q.a := by
  unfold Model.f
  linarith only [Q.mass_parts]

lemma a_pos : 0 ≤ Q.a := M.mass_nonneg _
lemma t_pos (u : X) : 0 ≤ Q.t u := M.mass_nonneg _
lemma t_le (u : X) : Q.t u ≤ Q.a := M.mass_le (nbr_sub _ _ _)
omit [DecidableEq X] in
lemma l_pos (u : X) : 0 ≤ Q.l u := le_min (M.mass_nonneg _) (M.mass_nonneg _)

lemma l_le (u : X) : 2*Q.l u ≤ (1-M.f u)/2-Q.t u := by
  unfold l Model.f
  linarith only [Q.split_d u, min_le_left (Q.left u) (Q.right u),
    min_le_right (Q.left u) (Q.right u)]

lemma L_min {v : X} (hv : v ∈ Q.L) : Q.a-Q.skew ≤ M.f v := by
  obtain ⟨vs,xv⟩ := mem_filter.mp hv
  unfold skew
  linarith only [Q.top _ Q.xs v vs xv, Q.f_parts]

lemma R_min {v : X} (hv : v ∈ Q.R) : Q.a+Q.skew ≤ M.f v := by
  obtain ⟨vs,yv⟩ := mem_filter.mp hv
  unfold skew
  linarith only [Q.top _ Q.ys v vs yv, Q.f_parts]

lemma L_mass : M.mass Q.L = (1-Q.a-Q.skew)/2 := by
  change M.d Q.x = _
  unfold skew
  have h := Q.f_parts
  unfold Model.f at *
  linarith

lemma R_mass : M.mass Q.R = (1-Q.a+Q.skew)/2 := by
  change M.d Q.y = _
  unfold skew
  have h := Q.f_parts
  unfold Model.f at *
  linarith

lemma a_le (hm : M.mean < 1) : Q.a ≤ M.mean := by
  have z : M.I M.s (fun u => M.d u) = (1-M.mean)/2 := by
    unfold Model.mean Model.f
    rw [Model.I_sub,Model.I_mul,Model.I_const,Model.mass_full]
    ring
  have p := M.I_le (A := M.s) (f := fun u => M.I (nbr M.s M.g u) fun _ => 2*Q.a)
    (g := fun u => M.I (nbr M.s M.g u) fun v => M.f u + M.f v)
    (fun u hu => M.I_le fun v hv => by
      rw [← Q.f_parts]
      exact Q.top u hu v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
  simp only [Model.I_add, Model.I_const, Model.mass_nbr] at p
  rw [M.I_mul',M.swap_weight] at p
  simp_rw [Model.mass_nbr] at p
  have e : M.I M.s (fun u => M.d u*M.f u) = (M.mean-M.energy)/2 := by
    rw [← M.side_avg]
    simp_rw [Model.side_count]
    rw [Model.I_add,Model.I_div,Model.I_sub,Model.I_const,Model.mass_full,
      M.swap_weight]
    simp_rw [Model.mass_nbr]
    unfold Model.mean
    ring
  rw [e,z] at p
  apply le_of_mul_le_mul_right _ (show 0 < 1-M.mean by linarith)
  linarith only [p,M.mean_sq]

end Frame

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

variable {X : Type} {M : Model X}

namespace Model

variable (M : Model X)

lemma five {x y u v w : X} (xy : M.g x y) (yw : M.g y w) (uw : M.g u w)
    (uv : M.g u v) (xv : M.g x v) :
    1 ≤ M.f x + M.f y + M.f u + M.f v + M.f w := by
  let k (x z : X) : ℕ := if M.g x z then 1 else 0
  have block (i j z : X) (h : M.g i j) : k i z + k j z ≤ 1 := by
    by_cases e : M.g i z
    · simp [k,e,M.valid.tri i j z h e]
    simp [k,e]
    split <;> decide
  have row (i : X) : M.I M.s (fun z => (k i z : ℚ)) = M.d i := by
    simp [I,k,d,mass,nbr,sum_filter]
  have p (z : X) (_ : z ∈ M.s) :
      (k x z : ℚ) + k y z + k u z + k v z + k w z ≤ 2 := by
    have a := block x y z xy
    have b := block y w z yw
    have c := block u w z uw
    have d := block u v z uv
    have e := block x v z xv
    exact_mod_cast (show k x z + k y z + k u z + k v z + k w z ≤ 2 by omega)
  have q := M.I_le p
  simp only [I_add, row, I_const, mass_full] at q
  unfold f
  linarith

lemma bonus_floor {A B : Finset X} {F G : X → ℚ}
    (hF : ∀ x ∈ A, 0 ≤ F x) (hG : ∀ y ∈ B, 0 ≤ G y)
    {p : ℚ} (h : ∀ x ∈ A, ∀ y ∈ B, p ≤ F x+G y) :
    min (M.mass A) (M.mass B) * p ≤ M.I A F + M.I B G := by
  by_cases hp : p ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (le_min (M.mass_nonneg _) (M.mass_nonneg _)) hp).trans
      (add_nonneg (M.I_nonneg hF) (M.I_nonneg hG))
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [mass,I,min_eq_left (show (0:ℚ) ≤ ∑ y ∈ B, M.w y from M.mass_nonneg B)]
    exact M.I_nonneg hG
  rcases B.eq_empty_or_nonempty with rfl|hb
  · simp [mass,I,min_eq_right (show (0:ℚ) ≤ ∑ x ∈ A, M.w x from M.mass_nonneg A)]
    exact M.I_nonneg hF
  obtain ⟨x,hx,mx⟩ := A.exists_min_image F ha
  obtain ⟨y,hy,my⟩ := B.exists_min_image G hb
  have a := M.I_le (f := fun _ => F x) mx
  have b := M.I_le (f := fun _ => G y) my
  rw [I_const] at a b
  apply (mul_le_mul_of_nonneg_left (h x hx y hy)
    (le_min (M.mass_nonneg A) (M.mass_nonneg B))).trans
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (hF x hx)).trans a)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (hG y hy)).trans b)

lemma I_floor {A B : Finset X} (sub : B ⊆ A) {F : X → ℚ} {c : ℚ}
    (h : ∀ x ∈ A, c ≤ F x) :
    M.I B (fun x => F x-c) ≤ M.I A F - M.mass A * c := by
  rw [← I_const,← I_sub]
  exact sum_le_sum_of_subset_of_nonneg sub fun x hx _ =>
    mul_nonneg (M.pos _) (sub_nonneg.mpr (h _ hx))

end Model

namespace Frame

variable [DecidableEq X] (Q : Frame M)

lemma outside_lower (u : X) : Q.a*(1-Q.a) + bonus Q.a (M.f u) (Q.l u) ≤
    M.I Q.L M.f + M.I Q.R M.f := by
  have x := M.I_floor (nbr_sub Q.L M.g u) (fun _ hv => Q.L_min hv)
  have y := M.I_floor (nbr_sub Q.R M.g u) (fun _ hv => Q.R_min hv)
  have p := M.bonus_floor (A := nbr Q.L M.g u) (B := nbr Q.R M.g u)
    (F := fun v => M.f v-(Q.a-Q.skew)) (G := fun v => M.f v-(Q.a+Q.skew))
    (fun v hv => sub_nonneg.mpr (Q.L_min (mem_filter.mp hv).1))
    (fun w hw => sub_nonneg.mpr (Q.R_min (mem_filter.mp hw).1))
    (p := 1-4*Q.a-M.f u) (by
      intro v hv w hw
      have a := M.five Q.xy (mem_filter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
        (mem_filter.mp hv).2 (mem_filter.mp (mem_filter.mp hv).1).2
      linarith only [a,Q.f_parts])
  rw [Q.L_mass] at x
  rw [Q.R_mass] at y
  change bonus Q.a (M.f u) (Q.l u) ≤ _ at p
  linarith only [x,y,p,sq_nonneg Q.skew]

lemma lower_first :
    M.I Q.U (fun u => firstTerm Q.a (M.f u) (Q.l u)) ≤ Q.a*M.mean := by
  have e := M.I_le (A := Q.U)
    (f := fun u => firstTerm Q.a (M.f u) (Q.l u))
    (g := fun u => M.I Q.L M.f + M.I Q.R M.f + Q.a*M.f u)
    (fun u _ => by unfold firstTerm; linarith only [Q.outside_lower u])
  rw [Model.I_add,Model.I_const,Model.I_mul] at e
  unfold Model.mean
  rw [Q.split]
  unfold a at *
  linarith only [e]

lemma lower_second :
    M.I Q.U (fun u => secondTerm Q.a (M.f u) (Q.l u)) +
      2*(Q.a*M.mean - M.I Q.U (fun u => firstTerm Q.a (M.f u) (Q.l u))) ≤ M.energy := by
  have h (A : Finset X) := M.I_nonneg (A := A)
    (f := fun u => M.f u^2 - 2*Q.a*M.f u + Q.a^2)
    (fun u _ => by linarith only [sq_nonneg (M.f u-Q.a)])
  have p := add_nonneg (h Q.L) (h Q.R)
  simp only [Model.I_add,Model.I_sub,Model.I_const,Model.I_mul,Q.L_mass,Q.R_mass] at p
  unfold Model.energy Model.mean
  rw [Q.split (fun x => M.f x^2),Q.split M.f]
  have z : M.I Q.U (fun u => secondTerm Q.a (M.f u) (Q.l u)) =
      M.I Q.U (fun u => M.f u^2 + (2*firstTerm Q.a (M.f u) (Q.l u) -
        Q.a*(1-Q.a) - 2*Q.a*M.f u)) := by
    apply M.I_congr
    intro u _
    unfold secondTerm firstTerm
    ring
  rw [z,Model.I_add,Model.I_sub,Model.I_sub,Model.I_mul,Model.I_const,Model.I_mul]
  unfold a at *
  linarith only [p]

end Frame

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

namespace Frame

variable {X : Type} [DecidableEq X] {M : Model X} (Q : Frame M)

lemma side_local (u : X) : M.inside (M.g u) ≤
    rootTerm Q.a M.mean (M.f u) (Q.t u) (Q.l u) + (Q.a*M.f u - Q.t u*M.f u) +
      (M.I (nbr Q.U M.g u) M.f - M.I Q.U M.f) := by
  have x := M.I_floor (nbr_sub Q.L M.g u) (fun _ hv => Q.L_min hv)
  have y := M.I_floor (nbr_sub Q.R M.g u) (fun _ hv => Q.R_min hv)
  rw [Model.I_sub,Model.I_const,Q.L_mass] at x
  rw [Model.I_sub,Model.I_const,Q.R_mass] at y
  change M.I _ _ - Q.left u * _ ≤ _ at x
  change M.I _ _ - Q.right u * _ ≤ _ at y
  have z : ((1-M.f u)/2-Q.t u-2*Q.l u)^2 = (Q.left u-Q.right u)^2 := by
    unfold l Model.f
    rw [← Q.split_d]
    rcases le_total (Q.left u) (Q.right u) with h|h
    · rw [min_eq_left h]
      ring
    · rw [min_eq_right h]
      ring
  have c : (1-M.f u)/2 = Q.left u + Q.right u + Q.t u := by
    rw [Q.split_d]
    unfold Model.f
    ring
  rw [M.side_count,Q.split_nbr]
  unfold rootTerm Model.mean
  rw [z,c,Q.split M.f]
  linarith only [x,y,sq_nonneg (Q.skew+(Q.left u-Q.right u)/2)]

lemma side_bound :
    M.I Q.U (fun u => M.inside (M.g u)) ≤
      M.I Q.U (fun u => rootTerm Q.a M.mean (M.f u) (Q.t u) (Q.l u)) := by
  have e := M.I_le (A := Q.U) (fun u _ => Q.side_local u)
  rw [Model.I_add,Model.I_add,Model.I_sub,Model.I_sub,
    M.I_mul Q.U Q.a M.f,M.I_const Q.U (M.I Q.U M.f),M.swap_weight] at e
  unfold a t at *
  linarith only [e]

lemma side_proxy :
    M.I Q.U (fun u => M.inside (M.g u)) ≤
      M.I Q.U (fun u => rootTerm Q.a (firstTerm Q.a (M.f u) (Q.l u)) (M.f u) (Q.t u) (Q.l u)) +
        (Q.a*M.mean - M.I Q.U (fun u => firstTerm Q.a (M.f u) (Q.l u)))/2 := by
  apply Q.side_bound.trans
  have z := M.I_congr (A := Q.U)
    (f := fun u => rootTerm Q.a M.mean (M.f u) (Q.t u) (Q.l u))
    (g := fun u => rootTerm Q.a (firstTerm Q.a (M.f u) (Q.l u)) (M.f u) (Q.t u) (Q.l u) +
      (M.mean-firstTerm Q.a (M.f u) (Q.l u))/2)
    (fun u _ => by unfold rootTerm; ring)
  rw [z,Model.I_add,Model.I_div,Model.I_sub,Model.I_const]
  exact le_rfl

end Frame

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

namespace Frame

variable {X : Type} [DecidableEq X] {M : Model X} (Q : Frame M)

def mark (e : ℚ) (u : X) : ℚ :=
  if u ∈ Q.L then 1 else if u ∈ Q.R then -1 else
  if Q.left u ≤ Q.right u then 1-e else e-1

lemma mark_L (e : ℚ) {u : X} (hu : u ∈ Q.L) : Q.mark e u = 1 := by simp [mark,hu]
lemma mark_R (e : ℚ) {u : X} (hu : u ∈ Q.R) : Q.mark e u = -1 := by
  simp [mark,hu,disjoint_right.mp Q.dis hu]
lemma mark_U (e : ℚ) {u : X} (hu : u ∈ Q.U) :
    Q.mark e u = if Q.left u ≤ Q.right u then 1-e else e-1 := by
  have h := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hu).2)
  simp [mark,h.1,h.2]

lemma mark_valid {e : ℚ} (he : 0 ≤ e) (he' : e ≤ 1) (u : X) :
    -1 ≤ Q.mark e u ∧ Q.mark e u ≤ 1 := by
  unfold mark
  split_ifs <;> constructor <;> linarith

def row (e : ℚ) (A : Finset X) (u : X) :=
  M.I (nbr A M.g u) (fun v => (1+Q.mark e u * Q.mark e v)/2)

lemma flip (e : ℚ) (A B : Finset X) :
    M.I A (Q.row e B) = M.I B (Q.row e A) := by
  unfold row
  rw [M.swap A B (fun u v => (1+Q.mark e u*Q.mark e v)/2)]
  exact M.I_congr fun _ _ => M.I_congr fun _ _ => by ring

lemma internal_zero (e : ℚ) (x : X) :
    M.I (nbr M.s M.g x) (Q.row e (nbr M.s M.g x)) = 0 := by
  have a : M.I (nbr M.s M.g x) (Q.row e (nbr M.s M.g x)) =
      M.I (nbr M.s M.g x) (fun _ => 0) := by
    apply M.I_congr
    intro u hu
    have h : nbr (nbr M.s M.g x) M.g u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨xv,uv⟩ := mem_filter.mp hv
      rw [M.valid.tri x u v (mem_filter.mp hu).2 (mem_filter.mp xv).2] at uv
      contradiction
    simp [row,h,Model.I]
  rw [a,Model.I_const,mul_zero]

lemma bridge_zero (e : ℚ) : M.I Q.L (Q.row e Q.R) = 0 := by
  have a : M.I Q.L (Q.row e Q.R) = M.I Q.L (fun _ => 0) := by
    apply M.I_congr
    intro u hu
    unfold row
    rw [M.I_congr (A := nbr Q.R M.g u) (f := fun v => (1+Q.mark e u*Q.mark e v)/2)
      (g := fun _ => 0) (fun v hv => by
        rw [Q.mark_L e hu,Q.mark_R e (mem_filter.mp hv).1]
        norm_num),Model.I_const,mul_zero]
  rw [a,Model.I_const,mul_zero]

lemma frac_rows (e : ℚ) :
    M.frac (Q.mark e) = M.I Q.U (fun u =>
      2*(Q.row e Q.L u + Q.row e Q.R u) + Q.row e Q.U u) := by
  change M.I M.s (Q.row e M.s) = _
  have p : M.I M.s (Q.row e M.s) =
      M.I M.s (fun u => Q.row e Q.L u + Q.row e Q.R u + Q.row e Q.U u) := by
    apply M.I_congr
    intro u _
    exact Q.split_nbr u _
  rw [p, Q.split]
  simp only [Model.I_add,Model.I_mul]
  have a : M.I Q.L (Q.row e Q.L) = 0 := Q.internal_zero e Q.x
  have b : M.I Q.R (Q.row e Q.R) = 0 := Q.internal_zero e Q.y
  rw [a,b,Q.flip e Q.R Q.L,Q.bridge_zero,Q.flip e Q.L Q.U,Q.flip e Q.R Q.U]
  ring

lemma cross (e : ℚ) {u : X} (hu : u ∈ Q.U) :
    2*(Q.row e Q.L u + Q.row e Q.R u) =
      2*(1-e)*Q.l u + e*(M.d u-Q.t u) := by
  have v : Q.row e Q.L u = Q.left u * ((1+Q.mark e u)/2) := by
    unfold row left
    rw [← Model.I_const]
    exact M.I_congr fun x hx => by rw [Q.mark_L e (mem_filter.mp hx).1,mul_one]
  have w : Q.row e Q.R u = Q.right u * ((1-Q.mark e u)/2) := by
    unfold row right
    rw [← Model.I_const]
    exact M.I_congr fun x hx => by rw [Q.mark_R e (mem_filter.mp hx).1]; ring
  rw [v,w,← Q.split_d,Q.mark_U e hu]
  unfold l
  split
  · rw [min_eq_left ‹_›]
    ring
  · rw [min_eq_right (le_of_not_ge ‹_›)]
    ring

lemma remainder (e : ℚ) {u : X} (hu : u ∈ Q.U) :
    Q.row e Q.U u ≤ Q.t u * (1-e+e^2/2) := by
  unfold row t
  rw [← Model.I_const]
  apply M.I_le
  intro v hv
  rw [Q.mark_U e hu,Q.mark_U e (mem_filter.mp hv).1]
  split_ifs <;> linarith only [sq_nonneg (1-e)]

lemma split_bound {e : ℚ} (he : 0 ≤ e) (he' : e ≤ 1) :
    ∃ c : X → Bool, M.inside c ≤
      M.I Q.U (fun u => splitTerm e (M.f u) (Q.t u) (Q.l u)) := by
  obtain ⟨c,hc⟩ := M.round_signs _ (Q.mark_valid he he')
  refine ⟨c,hc.trans ?_⟩
  rw [Q.frac_rows]
  apply M.I_le
  intro u hu
  rw [Q.cross e hu]
  unfold splitTerm Model.f
  linarith only [Q.remainder e hu]

end Frame

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

variable {X : Type} {M : Model X}

lemma Model.any_root (M : Model X) (A : Finset X) (h : 0 < M.mass A) {v : ℚ}
    (bound : M.I A (fun u => M.inside (M.g u)) ≤ M.mass A * v) :
    ∃ b : X → Bool, M.inside b ≤ v := by
  by_contra! bad
  obtain ⟨x,hx,hp⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  have p := lt_of_le_of_ne (M.pos x) (Ne.symm hp)
  have top : M.I A (fun _ => v) < M.I A (fun u => M.inside (M.g u)) := by
    exact sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (bad (M.g u)).le (M.pos u))
      ⟨x,hx,mul_lt_mul_of_pos_left (bad (M.g x)) p⟩
  rw [M.I_const] at top
  exact not_lt_of_ge bound top

namespace Frame

variable [DecidableEq X] (Q : Frame M)

lemma small (ha : Q.a ≤ 9/50) : ∃ b : X → Bool, M.inside b ≤ 2*M.energy := by
  obtain ⟨c,hc⟩ := Q.split_bound (e := 2*Q.a) (by linarith [Q.a_pos]) (by linarith)
  have p := M.I_nonneg (A := Q.U)
    (f := fun u => smallGap Q.a (M.f u) (Q.t u) (Q.l u))
    (fun u _ => smallGap_nonneg Q.a_pos ha (Q.t_pos _) (Q.t_le _) (Q.l_pos _) (Q.l_le _))
  unfold smallGap at p
  rw [Model.I_sub,Model.I_mul] at p
  refine ⟨c,?_⟩
  linarith only [Q.lower_first,Q.lower_second,p,hc]

lemma large (ha : 9/50 ≤ Q.a) (ha' : Q.a ≤ 1/5) :
    ∃ b : X → Bool, M.inside b ≤ 2*M.energy := by
  obtain ⟨c,hc⟩ := Q.split_bound (e := 1/3) (by norm_num) (by norm_num)
  by_cases test : M.inside c ≤ 2*M.energy
  · exact ⟨c,test⟩
  have p := M.I_nonneg (A := Q.U)
    (f := fun u => largeGap Q.a (M.f u) (Q.t u) (Q.l u))
    (fun u _ => largeGap_nonneg ha ha' (Q.t_pos _) (Q.t_le _) (Q.l_pos _) (Q.l_le _))
  unfold largeGap at p
  rw [Model.I_sub,Model.I_sub,Model.I_mul,Model.I_mul] at p
  apply M.any_root Q.U (show 0 < Q.a by linarith)
  change _ ≤ Q.a * _
  have lo := mul_le_mul_of_nonneg_left Q.lower_second (show 0 ≤ 6*Q.a by linarith)
  have left := mul_le_mul_of_nonneg_left
    ((lt_of_not_ge test).le.trans hc) (show 0 ≤ 2*Q.a by linarith)
  have extra := mul_nonneg (show 0 ≤ 12*Q.a-1/2 by linarith) (sub_nonneg.mpr Q.lower_first)
  linarith only [p,lo,left,extra,Q.side_proxy]

end Frame

theorem weighted (M : Model X) : ∃ b : X → Bool, M.inside b ≤ 2*M.energy := by
  classical
  by_cases hm : 1/5 ≤ M.mean
  · apply M.any_root M.s (by rw [M.mass_full]; norm_num)
    rw [M.side_avg,M.mass_full]
    linarith only [M.mean_sq,mul_nonneg (show 0 ≤ M.mean by linarith)
      (show 0 ≤ M.mean-1/5 by linarith)]
  have h : M.mean < 1 := by linarith
  obtain ⟨Q⟩ := M.hasFrame h
  rcases le_total Q.a (9/50) with s|s
  · exact Q.small s
  · exact Q.large s ((Q.a_le h).trans (not_le.mp hm).le)

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

variable {X : Type} {s : Finset X} {g : X → X → Bool}

def miss (g : X → X → Bool) (b : X → Bool) (x y : X) : ℕ :=
  if g x y then if b x = b y then 1 else 0 else 0

def loss (s : Finset X) (g : X → X → Bool) (b : X → Bool) :=
  ∑ x ∈ s, ∑ y ∈ s, miss g b x y

def equalModel (h : Round g) (p : 0 < s.card) : Model X where
  s := s
  w := fun _ => 1/(s.card : ℚ)
  pos := fun _ => by positivity
  one := by
    have hp : (s.card : ℚ) ≠ 0 := by positivity
    simp [hp]
  g := g
  valid := h

lemma equalWeight (h : Round g) (p : 0 < s.card) (b : X → Bool) :
    (s.card : ℚ)^2 * (equalModel h p).inside b = loss s g b := by
  simp only [Model.inside,Model.I,nbr,loss,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_filter]
  apply sum_congr rfl
  intro y _
  have hp : (s.card : ℚ) ≠ 0 := by positivity
  by_cases a : g x y <;> by_cases e : b x = b y <;>
    simp [equalModel,miss,a,e]
  field_simp

lemma equalEnergy (h : Round g) (p : 0 < s.card) :
    (s.card : ℚ)^3 * (equalModel h p).energy =
      ∑ x ∈ s, ((s.card : ℚ)-2*(deg s g x : ℚ))^2 := by
  unfold Model.energy Model.I
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have hd : (equalModel h p).d x = (deg s g x : ℚ)*(1/s.card) := by
    simp [Model.d, Model.mass, equalModel,deg]
  change (s.card : ℚ)^3 * ((equalModel h p).w x * ((equalModel h p).f x)^2) = _
  rw [Model.f,hd]
  have hp : (s.card : ℚ) ≠ 0 := by positivity
  change (s.card : ℚ)^3 * (1/s.card * (1-2*((deg s g x : ℚ)*(1/s.card)))^2) = _
  field_simp

theorem squared (s : Finset X) (h : Round g) :
    ∃ b : X → Bool, (s.card : ℚ) * loss s g b ≤
      2 * ∑ x ∈ s, ((s.card : ℚ) - 2*(deg s g x : ℚ))^2 := by
  by_cases p : 0 < s.card
  · obtain ⟨b,hb⟩ := weighted (equalModel h p)
    refine ⟨b,?_⟩
    rw [← equalWeight h p, ← equalEnergy h p]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (s.card : ℚ)^3 by positivity)]
  · refine ⟨fun _ => false,?_⟩
    simp [show s = ∅ from card_eq_zero.mp (by omega)]

theorem bipartite (s : Finset X) (h : Round g) :
    ∃ b : X → Bool, s.card * loss s g b +
      8 * ∑ x ∈ s, deg s g x * (s.card - deg s g x) ≤ 2*s.card^3 := by
  obtain ⟨b,hb⟩ := squared s h
  refine ⟨b,?_⟩
  have eq : (∑ x ∈ s, ((s.card : ℚ) - 2*(deg s g x : ℚ))^2) =
      (s.card : ℚ)^3 - 4 * (∑ x ∈ s, ((deg s g x * (s.card-deg s g x) : ℕ) : ℚ)) := by
    have h3 : (s.card : ℚ)^3 = ∑ _x ∈ s, (s.card : ℚ)^2 := by
      rw [sum_const,nsmul_eq_mul]
      ring
    rw [h3,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have hp : deg s g x ≤ s.card := card_le_card (nbr_sub _ _ _)
    rw [Nat.cast_mul,Nat.cast_sub hp]
    ring
  rw [eq] at hb
  have z := show (s.card : ℚ) * loss s g b +
      8 * ∑ x ∈ s, ((deg s g x * (s.card-deg s g x) : ℕ) : ℚ) ≤ 2*(s.card : ℚ)^3 by
    linarith only [hb]
  exact_mod_cast z

end
end PartitionCuts.Triangle.Balance

namespace PartitionCuts.Triangle.Balance

open Finset
noncomputable section

variable {X V : Type} {s : Finset X} {t : Finset V} {g : V → X → X → Bool} {d : ℕ}

lemma error_round (h : Tests s t g d) (b : V → X → Bool)
    (hd : d % 2 = 1) {x y : X} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    d+1 ≤ dist t b x y + (if parity t b x ≠ parity t b y then 1 else 0)
      + 2*∑ v ∈ t, miss (g v) (b v) x y := by
  have e := h.far x hx y hy ne
  rw [score_sum] at e
  have z : d ≤ dist t b x y + ∑ v ∈ t, miss (g v) (b v) x y := by
    apply e.trans
    unfold dist
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold miss
    split_ifs <;> simp_all
  simp only [dist_parity]
  split <;> omega

lemma error_sum (h : Tests s t g d) (b : V → X → Bool) (hd : d % 2 = 1) :
    2*s.card*(s.card-1)*(d+1) ≤ (t.card+1)*s.card^2 +
      4*(∑ v ∈ t, loss s (g v) (b v)) := by
  classical
  let c (x y : X) := if parity t b x ≠ parity t b y then 1 else 0
  let e (x y : X) := ∑ v ∈ t, miss (g v) (b v) x y
  have each (x) (hx : x ∈ s) : (s.card-1)*(d+1) ≤
      ∑ y ∈ s, (dist t b x y + c x y + 2*e x y) := by
    have step (y) (hy : y ∈ s.erase x) : d+1 ≤ dist t b x y + c x y + 2*e x y :=
      error_round h b hd hx (mem_erase.mp hy).2 (Ne.symm (mem_erase.mp hy).1)
    have p := sum_le_sum step
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx] at p
    exact p.trans (sum_le_sum_of_subset (erase_subset x s))
  have lo := sum_le_sum each
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at lo
  have cap : 2 * (∑ x ∈ s, ∑ y ∈ s, dist t b x y) ≤ t.card * s.card^2 := by
    unfold dist
    have eq : (∑ x ∈ s, ∑ y ∈ s, ∑ v ∈ t, if b v x ≠ b v y then 1 else 0) =
        ∑ v ∈ t, ∑ x ∈ s, ∑ y ∈ s, if b v x ≠ b v y then 1 else 0 := by
      rw [sum_comm (s := t)]
      exact sum_congr rfl fun x _ => sum_comm
    rw [eq,mul_sum]
    simpa using sum_le_sum (s := t) (fun v _ => cut_sum s (b v))
  have paid : (∑ x ∈ s, ∑ y ∈ s, e x y) = ∑ v ∈ t, loss s (g v) (b v) := by
    unfold e loss
    rw [sum_comm (s := t)]
    exact sum_congr rfl fun x _ => sum_comm
  have top : 2 * (∑ x ∈ s, ∑ y ∈ s, c x y) ≤ s.card^2 := cut_sum s (parity t b)
  linarith only [cap,lo,paid,top]

lemma loss_sum (h : Tests s t g d) :
    ∃ b : V → X → Bool, s.card*(∑ v ∈ t, loss s (g v) (b v)) +
      8*(∑ v ∈ t, ∑ x ∈ s, deg s (g v) x * (s.card-deg s (g v) x)) ≤
      2*t.card*s.card^3 := by
  classical
  have p (v) : ∃ c : X → Bool, v ∈ t → s.card*loss s (g v) c +
      8*(∑ x ∈ s, deg s (g v) x * (s.card-deg s (g v) x)) ≤ 2*s.card^3 := by
    by_cases hv : v ∈ t
    · obtain ⟨b,hb⟩ := bipartite s (h.valid v hv)
      exact ⟨b,fun _ => hb⟩
    · exact ⟨fun _ => false,fun hv' => (hv hv').elim⟩
  choose b hb using p
  have a := sum_le_sum hb
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at a
  exact ⟨b,a.trans_eq (by ring)⟩

theorem budget (h : Tests s t g d) (hd : d % 2 = 1) (big : 2 ≤ s.card) :
    (54*d+19)*s.card^2 + 32 ≤ 27*t.card*s.card^2 + 54*(d+1)*s.card := by
  obtain ⟨b,hb⟩ := loss_sum h
  have e := error_sum h b hd
  have p := h.odd_turns hd
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s.card by omega)
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le big
  rw [eq] at e p hb ⊢
  simp only [show 2+n-1 = n+1 by omega,show 2+n-2 = n by omega] at e p
  linarith only [Nat.mul_le_mul_left (2+n) e,hb,p]

theorem short (h : Tests s t g d) (hd : d % 2 = 1) (ht : t.card+1 = 2*d) :
    23*s.card ≤ 27*d+26 := by
  by_cases small : s.card < 2
  · omega
  have p := budget h hd (by omega)
  have q := congrArg (fun a : ℕ => a*s.card^2) ht
  have v : 23*s.card*s.card < (27*d+27)*s.card := by linarith only [p,q]
  have := Nat.lt_of_mul_lt_mul_right v
  omega

theorem half (h : Tests s t g d) (hd : d % 2 = 1) (big : 3 ≤ d) (ht : t.card = 2*d) :
    s.card ≤ 2*((27*d+26)/23) := by
  classical
  refine h.half ht (by omega) (by omega) ?_
  intro v hv u _ test
  have eq : (t.erase v).card + 1 = 2*d := by rw [card_erase_of_mem hv,ht]; omega
  have bound := short test hd eq
  omega

theorem odd_admits {m : ℕ} (h : Admits (2*d) d m) (hd : d % 2 = 1) (big : 3 ≤ d) :
    m ≤ 2*((27*d+26)/23) := by
  obtain ⟨w,hw⟩ := h.tests
  simpa using half hw hd big (by simp)

end
end PartitionCuts.Triangle.Balance

theorem Conjectures.ArxivProblems.OddPaletteTriangleBound :
  (by
  classical
  exact ∀ (d m : ℕ), d % 2 = 1 → 3 ≤ d →
    ∀ c : Fin m → Fin m → Finset (Fin (2*d)),
    (∀ x y, c x y = c y x) → (∀ x y, x ≠ y → (c x y).card = d) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∀ i, i ∈ c x y → i ∈ c x z → i ∉ c y z) →
    m ≤ 2*((27*d+26)/23)) := by
  intro d m hd h c symm size tri
  exact PartitionCuts.Triangle.Balance.odd_admits (m := m) ⟨c,symm,size,tri⟩ hd h
