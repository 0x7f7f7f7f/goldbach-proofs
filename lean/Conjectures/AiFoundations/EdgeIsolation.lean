import Mathlib

/-!
# Isolating successive edges in binary matrices

The order-regularity condition is from Hansen and Zwick.
See Hollanders, Gerencsér, Delvenne and Jungers, arXiv:1407.4293, Definitions 1 and 5.
This is a combinatorial construction, with no claim of MDP realizability.
-/
namespace Arch

open Finset

abbrev Path := ℕ → Bool

def countFlip (x : Path) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countFlip x j + (if x j = x (j+1) then 0 else 1)

def area (n : ℕ) (x : Path) := ∑ j ∈ range (n+1), countFlip x j

theorem count_le (x : Path) (j : ℕ) : countFlip x j ≤ j := by
  induction j with
  | zero => simp [countFlip]
  | succ j ih =>
    rw [countFlip]
    split <;> omega

theorem area_lt (n : ℕ) (x : Path) : area n x < (n+1)^2 := by
  calc
    _ ≤ ∑ _j ∈ range (n+1), n := sum_le_sum fun j hj =>
      (count_le x j).trans (by have := mem_range.mp hj; omega)
    _ < _ := by simp; nlinarith

lemma bit (x : Path) (hx : x 0 = false) (j : ℕ) :
    x j = decide (countFlip x j % 2 = 1) := by
  induction j with
  | zero => simp [hx,countFlip]
  | succ j ih =>
    rw [countFlip]
    by_cases h : x j = x (j+1)
    · simp [h, ← ih]
    · rw [ite_eq_right h]
      have ht : x (j+1) = (!(x j)) := by
        revert h
        cases x j <;> cases x (j+1) <;> simp
      rw [ht, ih]
      by_cases v : countFlip x j % 2 = 1
      · have w : (countFlip x j + 1) % 2 ≠ 1 := by omega
        simp only [v, decide_true, decide_eq_false w, Bool.not_true]
      · have w : (countFlip x j + 1) % 2 = 1 := by omega
        simp only [decide_eq_false v, Bool.not_false, w, decide_true]

/-- If two equally weighted walks are distinct, one of the first strict
leads singles out the new bit of the first walk. -/
theorem first_rise {n : ℕ} {x y : Path} (x0 : x 0 = false) (y0 : y 0 = false)
    (ha : area n x = area n y) (diff : ∃ i ≤ n, x i ≠ y i) :
    ∃ j < n, x (j+1) ≠ x j ∧ x j = y j ∧ y j = y (j+1) := by
  have lead : ∃ i ≤ n, countFlip y i < countFlip x i := by
    by_contra! le
    obtain ⟨i,hi,d⟩ := diff
    refine (ne_of_lt ?_) ha
    unfold area
    refine sum_lt_sum (fun j hj => le j (by have := mem_range.mp hj; omega)) ?_
    refine ⟨i,mem_range.mpr (by omega),lt_of_le_of_ne (le i hi) ?_⟩
    intro e
    exact d (by rw [bit x x0,bit y y0,e])
  have h := Nat.find_spec lead
  cases eg : Nat.find lead with
  | zero =>
    rw [eg] at h
    simp [countFlip] at h
  | succ j =>
    have pre : countFlip x j ≤ countFlip y j := by
      by_contra! ne
      exact Nat.find_min lead (m := j) (by omega) ⟨by omega,ne⟩
    rw [eg] at h
    obtain ⟨le,r⟩ := h
    rw [countFlip,countFlip] at r
    split at r <;> rename_i b <;> split at r <;> rename_i c
    all_goals try omega
    refine ⟨j,le,Ne.symm c,?_,b⟩
    rw [bit x x0,bit y y0,show countFlip x j = countFlip y j by omega]

/-- Each time between zero and the number of rows has a different word.
The two zero sentinels are not counted in the length k. -/
structure Tour (k : ℕ) where
  word : ℕ → Path
  zero : ∀ t, word t 0 = false
  stop : ∀ t i, k < i → word t i = false
  unique : ∀ t u, t < 2^k → u < 2^k → word t = word u → t = u
  near : ∀ t, t+1 < 2^k → ∃ j, ∀ i, word t i ≠ word (t+1) i → i = j

/-- Reflect the preceding tour and attach one more bit. -/
def tour : (k : ℕ) → Tour k
  | 0 => {
      word := fun _ _ => false
      zero := fun _ => rfl
      stop := fun _ _ _ => rfl
      unique := by simp
      near := by simp }
  | k+1 =>
    let g := tour k
    let a := 2^k
    let turn := fun t => if t < a then t else a*2-1-t
    let next := fun t i =>
      if i = k+1 then decide (a ≤ t) else g.word (turn t) i
    have high : ∀ t i, k+1 < i → next t i = false := by
      intro t i hi
      simp only [next,ite_eq_right (by omega : i ≠ k+1)]
      exact g.stop _ i (by omega)
    {
      word := next
      zero := fun t => by simp [next,g.zero]
      stop := high
      unique := by
        intro t u ht hu he
        rw [pow_succ] at ht hu
        change t < a*2 at ht
        change u < a*2 at hu
        have same := congrFun he (k+1)
        simp [next] at same
        have bound (v : ℕ) (h : v < a*2) : turn v < a := by
          dsimp [turn]
          split <;> omega
        have old : g.word (turn t) = g.word (turn u) := by
          funext i
          by_cases e : i = k+1
          · rw [g.stop _ _ (by omega), g.stop _ _ (by omega)]
          · simpa [next,e] using congrFun he i
        have eq := g.unique _ _ (bound t ht) (bound u hu) old
        dsimp [turn] at eq
        split_ifs at eq <;> omega
      near := by
        intro t ht
        rw [pow_succ] at ht
        change t+1 < a*2 at ht
        rcases lt_trichotomy (t+1) a with h|h|h
        · obtain ⟨j,hj⟩ := g.near t h
          refine ⟨j, fun i d => hj i ?_⟩
          by_cases b : i = k+1
          · simp [next,b,show ¬ a ≤ t by omega,show ¬a ≤ t+1 by omega] at d
          simpa [next,b,turn,h,show t < a by omega] using d
        · refine ⟨k+1, fun i d => ?_⟩
          have eq : turn t = turn (t+1) := by
            dsimp [turn]
            split_ifs <;> omega
          by_contra ne
          simp [next,ne,eq] at d
        · have h1 : turn (t+1) + 1 = turn t := by
            dsimp [turn]
            split_ifs <;> omega
          have h2 : turn (t+1) + 1 < a := by
            rw [h1]
            dsimp [turn]
            split <;> omega
          obtain ⟨j,hj⟩ := g.near _ h2
          refine ⟨j, fun i d => hj i ?_⟩
          rw [h1, ne_comm]
          by_cases b : i = k+1
          · simp [next,b,show a ≤ t by omega,show a ≤ t+1 by omega] at d
          simpa [next,b] using d
    }

def phase (t : ℕ) : Bool := decide (t % 2 = 1)

def Near (a b : ℕ) : Prop := a+1=b ∨ b+1=a

lemma Near.turn {a b : ℕ} (h : Near a b) : phase a ≠ phase b := by
  simp only [phase,Ne,decide_eq_decide]
  unfold Near at h
  omega

namespace Tour

variable {k : ℕ} (g : Tour k)

def row (t : ℕ) (i : Fin (k+1)) :=
  if phase t then g.word t i else g.word t (i.val+1)

def other (t : ℕ) (i : Fin (k+1)) :=
  if phase t then g.word t (i.val+1) else g.word t i

def walk (t : ℕ) (j : ℕ) :=
  if phase t then g.word t (k+1-j) else g.word t j

lemma origin (t : ℕ) : g.walk t 0 = false := by
  simp [walk,g.zero,g.stop t (k+1) (by omega)]

lemma differ {t u : ℕ} (ht : t < 2^k) (hu : u < 2^k)
    (ne : t ≠ u) (same : phase t = phase u) :
    ∃ i ≤ k+1, g.walk t i ≠ g.walk u i := by
  by_contra! eq
  apply ne
  apply g.unique t u ht hu
  funext i
  by_cases lt : k < i
  · rw [g.stop _ _ lt, g.stop _ _ lt]
  cases h : phase u
  · simpa [walk,same,h] using eq i (by omega)
  · simpa [walk,same,h,show k+1-(k+1-i) = i by omega] using eq (k+1-i) (by omega)

lemma contact {t u : ℕ} (ht : t < 2^k) (hu : u < 2^k)
    (ne : t ≠ u) (same : phase t = phase u)
    (eq : area (k+1) (g.walk t) = area (k+1) (g.walk u)) :
    ∃ i, g.row t i ≠ g.other t i ∧ g.other t i = g.other u i ∧
      g.other u i = g.row u i := by
  obtain ⟨j,hj,change,agree,stay⟩ := first_rise (g.origin t) (g.origin u) eq
    (g.differ ht hu ne same)
  cases h : phase u
  · refine ⟨⟨j,hj⟩,?_⟩
    simpa [walk,row,other,same,h] using And.intro change (And.intro agree stay)
  · refine ⟨⟨k-j,by omega⟩,?_⟩
    simpa [walk,row,other,same,h,show k+1-(j+1) = k-j by omega,
      show k+1-j = k-j+1 by omega] using And.intro change (And.intro agree stay)

lemma single {t u : ℕ} (ht : t < 2^k) (hu : u < 2^k) (hn : Near t u) :
    ∃ i, ∀ j, g.other t j ≠ g.row u j → j = i := by
  have close : ∃ r, ∀ j, g.word t j ≠ g.word u j → j = r := by
    rcases hn with rfl|rfl
    · exact g.near _ hu
    · obtain ⟨r,h⟩ := g.near _ ht
      exact ⟨r,fun j e => h j e.symm⟩
  obtain ⟨r,hr⟩ := close
  by_cases ex : ∃ i, g.other t i ≠ g.row u i
  · obtain ⟨i,h⟩ := ex
    refine ⟨i,fun j hj => Fin.ext ?_⟩
    have := hn.turn
    cases a : phase t <;> cases b : phase u <;> simp [a,b] at this
    all_goals
      simp only [other,row,a,b,Bool.false_eq_true,ite_true,ite_false] at h hj
      have := hr _ h
      have := hr _ hj
      omega
  · exact ⟨0,fun j h => (ex ⟨j,h⟩).elim⟩

/-- Label a vertex by the index of a possibly disturbed bit, together
with that bit in the vertex itself. -/
noncomputable def place (t u : ℕ) : Fin (k+1) := by
  classical
  exact if h : ∃ i, ∀ j, g.other t j ≠ g.row u j → j = i then h.choose else 0

/-- At a boundary the position can be arbitrary. Its bit must still come
from the vertex, just as it does at a real edge. -/
noncomputable def marker (t u : ℕ) : Fin (k+1) × Bool :=
  (g.place t u,g.row t (g.place t u))

abbrev Label (k : ℕ) :=
  Fin ((k+2)^2) × (Fin (k+1) × Bool) × (Fin (k+1) × Bool)

noncomputable def label (t : ℕ) : Label k :=
  (⟨area (k+1) (g.walk t), area_lt _ _⟩,g.marker t (t-1),g.marker t (t+1))

lemma safe {t u v : ℕ} (ht : t < 2^k) (hv : v < 2^k) (hn : Near t v)
    (he : g.label t = g.label u) {i : Fin (k+1)} (hi : g.row t i ≠ g.row u i) :
    g.other t i = g.row v i := by
  classical
  by_contra diff
  have ev : i = g.place t v := by
    unfold place
    rw [dite_eq_left (g.single ht hv hn)]
    exact (g.single ht hv hn).choose_spec i diff
  have f : ∃ w, g.marker t v = g.marker u w := by
    simp only [label,Prod.mk.injEq] at he
    rcases hn with e|e
    · exact ⟨u+1,by rw [← e]; exact he.2.2⟩
    · exact ⟨u-1,by rw [show v = t-1 by omega]; exact he.2.1⟩
  obtain ⟨w,hw⟩ := f
  simp only [marker,Prod.mk.injEq] at hw
  exact hi (by rw [ev,hw.2,hw.1])

/-- Isolate one endpoint among the vertices of any second edge with a
shared label. The other endpoint of the second edge may coincide with
the vertex sharing the label. -/
lemma isolate {a b c d : ℕ} (ha : a < 2^k) (hb : b < 2^k) (hc : c < 2^k)
    (hd : d < 2^k) (hab : Near a b) (hcd : Near c d ∨ c = d) (ne : a ≠ c)
    (ph : phase a = phase c) (eq : g.label a = g.label c) :
    ∃ i, g.row a i ≠ g.row b i ∧ g.row b i = g.row c i ∧ g.row c i = g.row d i := by
  obtain ⟨i,e,f,h⟩ := g.contact ha hc ne ph (congrArg (fun u : Label k => u.1.val) eq)
  have diff : g.row a i ≠ g.row c i := e.trans_eq (f.trans h)
  have b0 := g.safe ha hb hab eq diff
  refine ⟨i,e.trans_eq b0,b0.symm.trans (f.trans h),?_⟩
  rcases hcd with n|rfl
  · exact h.symm.trans (g.safe hc hd n eq.symm diff.symm)
  · rfl

end Tour

def Tags {k r : ℕ} (f : Tour.Label k → Finset (Fin r)) : Prop :=
  ∀ x y, x ≠ y → ∃ j, j ∈ f x ∧ j ∉ f y

lemma tags_exist (k r : ℕ) (enough :
    (k+2)^2 * (2*(k+1))^2 ≤ r.choose (r/2)) :
    ∃ f : Tour.Label k → Finset (Fin r), Tags f := by
  classical
  let pool := (univ : Finset (Fin r)).powersetCard (r/2)
  have size : Fintype.card (Tour.Label k) ≤ Fintype.card (↥pool) := by
    simp only [Tour.Label, Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_coe,pool,card_powersetCard,card_univ]
    convert enough using 1
    ring
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le size
  refine ⟨fun x => (c x).val,fun x y he => ?_⟩
  by_contra! h
  have eqcard (i : Tour.Label k) : (c i).val.card = r/2 :=
    (mem_powersetCard.mp (c i).property).2
  apply he
  exact c.injective (Subtype.ext (eq_of_subset_of_card_le (fun j hj => h j hj)
    (by rw [eqcard,eqcard])))

namespace Tour

variable {k r : ℕ} (g : Tour k) (f : Label k → Finset (Fin r))

abbrev Col (k r : ℕ) := Fin (k+1) ⊕ (Bool × Fin r)

noncomputable def panel (t : ℕ) : Col k r → Bool
  | .inl i => g.row t i
  | .inr (p,j) => decide (phase t = p ∧ j ∈ f (g.label t))

/-- Isolate a given endpoint of an edge from its other endpoint and both
endpoints of any comparison edge not containing it. -/
theorem cover (hf : Tags f) {a b c d : ℕ} (ha : a < 2^k) (hb : b < 2^k)
    (hc : c < 2^k) (hd : d < 2^k) (hab : Near a b) (hcd : Near c d ∨ c = d)
    (ne : a ≠ c) (nd : a ≠ d) :
    ∃ i, g.panel f a i ≠ g.panel f b i ∧ g.panel f b i = g.panel f c i ∧
      g.panel f c i = g.panel f d i := by
  by_cases ph : phase a = phase c ∧ g.label a = g.label c
  · obtain ⟨i,x,y,z⟩ := g.isolate ha hb hc hd hab hcd ne ph.1 ph.2
    exact ⟨.inl i,x,y,z⟩
  by_cases qh : phase a = phase d ∧ g.label a = g.label d
  · have dc : Near d c ∨ d = c := by unfold Near at *; tauto
    obtain ⟨i,x,y,z⟩ := g.isolate ha hb hd hc hab dc nd qh.1 qh.2
    exact ⟨.inl i,x,y.trans z,z.symm⟩
  have usable : ∃ j ∈ f (g.label a), (phase c = phase a → j ∉ f (g.label c)) ∧
      (phase d = phase a → j ∉ f (g.label d)) := by
    by_cases h : phase c = phase a
    · obtain ⟨j,u,v⟩ := hf _ _ (fun eq => ph ⟨h.symm,eq⟩)
      refine ⟨j,u,fun _ => v,fun hd => ?_⟩
      rcases hcd with m|rfl
      · exact (m.turn (h.trans hd.symm)).elim
      · exact v
    by_cases w : phase d = phase a
    · obtain ⟨j,u,v⟩ := hf _ _ (fun eq => qh ⟨w.symm,eq⟩)
      exact ⟨j,u,fun e => (h e).elim,fun _ => v⟩
    have ex : ∃ y : Label k, g.label a ≠ y := by
      obtain ⟨i,hi⟩ := exists_ne ((g.label a).2.1.2)
      exact ⟨((g.label a).1, ((g.label a).2.1.1,i), (g.label a).2.2),
        fun e => hi (congrArg (fun u : Label k => u.2.1.2) e).symm⟩
    obtain ⟨y,hy⟩ := ex
    obtain ⟨j,u,_⟩ := hf _ _ hy
    exact ⟨j,u,fun e => (h e).elim,fun e => (w e).elim⟩
  obtain ⟨j,u,v,w⟩ := usable
  refine ⟨.inr (phase a,j),?_⟩
  have nc : ¬ (phase c = phase a ∧ j ∈ f (g.label c)) := fun z => v z.1 z.2
  have nd' : ¬ (phase d = phase a ∧ j ∈ f (g.label d)) := fun z => w z.1 z.2
  simp only [panel,hab.turn.symm, u, and_self,decide_true,decide_eq_false nc,
    decide_eq_false nd',false_and,ne_eq]
  simp

end Tour

/-- Even the two orientations of every pair of disjoint edges may be
required. A repeated comparison vertex is allowed, too. -/
def Separate {m n : ℕ} (x : Fin m → Fin n → Bool) : Prop :=
  ∀ a b c d, Near a.val b.val → (Near c.val d.val ∨ c = d) →
    a ≠ c → a ≠ d → ∃ i, x a i ≠ x b i ∧ x b i = x c i ∧ x c i = x d i

theorem panel_exists (k r : ℕ) (enough :
    (k+2)^2 * (2*(k+1))^2 ≤ r.choose (r/2)) :
    ∃ x : Fin (2^k) → Fin (k+1+2*r) → Bool, Separate x := by
  obtain ⟨f,hf⟩ := tags_exist k r enough
  let equiv : Tour.Col k r ≃ Fin (k+1+2*r) := Fintype.equivFinOfCardEq
    (by simp [Tour.Col])
  refine ⟨fun a i => (tour k).panel f a.val (equiv.symm i), ?_⟩
  intro a b c d hab hcd ne nd
  obtain ⟨j,h⟩ := (tour k).cover f hf a.isLt b.isLt c.isLt d.isLt hab
    (hcd.imp_right (congrArg Fin.val)) (mt Fin.ext ne) (mt Fin.ext nd)
  exact ⟨equiv j,by simpa using h⟩

private lemma central (r : ℕ) : 2^r ≤ (r+1) * r.choose (r/2) := by
  rw [← Nat.sum_range_choose]
  simpa using sum_le_sum (s := range (r+1)) (fun i _ => Nat.choose_le_middle i r)

private lemma budget (u : ℕ) (pos : 0 < u) : ∃ r : ℕ, u ≤ 2^r ∧ 2^r < 2*u := by
  have ex : ∃ r : ℕ, u ≤ 2^r := ⟨u,Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases e : Nat.find ex with
  | zero => simp; omega
  | succ r =>
    have := Nat.find_min ex (m := r) (by omega)
    rw [pow_succ]
    omega

lemma small {n : ℕ} (pos : 0 < n) : ∃ x : Fin 2 → Fin n → Bool, Separate x := by
  refine ⟨fun a _ => decide (a.val = 0),?_⟩
  intro a b c d near _ ac ad
  unfold Near at near
  refine ⟨⟨0,pos⟩,?_⟩
  simp only [ne_eq,decide_eq_decide]
  omega

/-- In every positive dimension there are strongly order-regular matrices
within a polynomial factor of the counting bound. -/
theorem polynomial_gap (n : ℕ) (pos : 0 < n) :
    ∃ m : ℕ, 2 ≤ m ∧ 2^n ≤ 32*(n+1)^10 * m ∧
      ∃ x : Fin m → Fin n → Bool, Separate x := by
  obtain ⟨r,low,high⟩ := budget (2*(n+1)^5) (by positivity)
  have bound : 2^(1+2*r) ≤ 32*(n+1)^10 := by
    rw [pow_add, mul_comm 2 r, pow_mul]
    calc
      _ ≤ 2^1 * (2*(2*(n+1)^5))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le _)
      _ = _ := by ring
  by_cases fit : 1+2*r < n
  · let k := n - (1+2*r)
    have split : k+1+2*r = n := by omega
    have e : (k+2)^2 * (2*(k+1))^2 ≤ r.choose (r/2) := by
      have upper : (k+2)^2 * (2*(k+1))^2 ≤ (n+1)^2 * (2*(n+1))^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < r+1 by omega)
      calc
        _ ≤ (r+1)*((n+1)^2 * (2*(n+1))^2) := Nat.mul_le_mul_left _ upper
        _ = (2*(r+1))*(2*(n+1)^4) := by ring
        _ ≤ (n+1)*(2*(n+1)^4) := Nat.mul_le_mul_right _ (by omega)
        _ = 2*(n+1)^5 := by ring
        _ ≤ _ := low.trans (central r)
    refine ⟨2^k,?_,?_,?_⟩
    · exact Nat.one_lt_two_pow (show k ≠ 0 by omega)
    · conv_lhs => rw [show n = 1+2*r+k by omega, pow_add]
      exact Nat.mul_le_mul_right _ bound
    · rw [← split]
      exact panel_exists k r e
  · exact ⟨2,le_rfl,(Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt fit)).trans
      (bound.trans (Nat.le_mul_of_pos_right _ (by decide))),small pos⟩

end Arch

theorem Conjectures.AiFoundations.EdgeIsolation : (by
  classical
  exact
    ∀ n : ℕ, 0 < n →
      ∃ m : ℕ, 2 ≤ m ∧ 2^n ≤ 32 * (n+1)^10 * m ∧
        ∃ X : Fin m → Fin n → Bool, ∀ a b c d : Fin m,
          (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
          (c.val + 1 = d.val ∨ d.val + 1 = c.val ∨ c = d) →
          a ≠ c → a ≠ d →
          ∃ i, X a i ≠ X b i ∧ X b i = X c i ∧ X c i = X d i) := by
  intro n h
  obtain ⟨m,u,v,X,hX⟩ := Arch.polynomial_gap n h
  refine ⟨m,u,v,X,fun a b c d p q => hX a b c d p ?_⟩
  exact or_assoc.mpr q
