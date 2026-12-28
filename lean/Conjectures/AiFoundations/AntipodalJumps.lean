import Mathlib

/-!
# A common stopping time for simultaneous uphill jumps

Background: Schurr and Szabó, Jumping Doesn’t Help in Abstract Cubes,
Section 4 (BottomAntipodal). We count moves and exclude the stationary test.

CubeLift extends a finite family of comparisons to a score on every vertex.
Splice and BlockPath build those comparisons in a cube of controlled size.
CubePad places an orbit on a face reached in one step. Antipodes chooses
the parameters and checks all starting vertices outside that face.

The extension uses nonlinear contractions. This lower bound does not
assert that an ordinary discounted stochastic decision process realizes
these orientations.
-/

/-!
# Monotone contractions give abstract cubes

We order binary choices by policy values with a deterministic tie rule.
The proof works with arbitrary monotone contraction maps on a finite product.
-/
namespace CubeLift

open Finset
open scoped NNReal

abbrev Bits (I : Type) := I → Bool
abbrev Values (I : Type) := I → ℝ

variable {I : Type} [Fintype I]

structure Dynamics (I : Type) where
  rate : ℝ≥0
  small : rate < 1
  read : I → Bool → Values I → ℝ
  step : ∀ i a x y d, 0 ≤ d → (∀ j, x j ≤ y j + d) →
    read i a x ≤ read i a y + rate * d

namespace Dynamics
variable (s : Dynamics I)

def act (p : Bits I) (v : Values I) : Values I := fun i => s.read i (p i) v

lemma shrinks (p : Bits I) : ContractingWith s.rate (s.act p) := by
  refine ⟨s.small,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  have b := (dist_pi_le_iff (dist_nonneg (x := x) (y := y))).mp le_rfl
  have c (j : I) := abs_le.mp (Real.dist_eq (x j) (y j) ▸ b j : |x j - y j| ≤ dist x y)
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  apply abs_le.mpr
  have u := s.step i (p i) x y (dist x y) dist_nonneg (fun j => by linarith [(c j).2])
  have v := s.step i (p i) y x (dist x y) dist_nonneg (fun j => by linarith [(c j).1])
  unfold act
  constructor <;> linarith

noncomputable def val (p : Bits I) : Values I :=
  ContractingWith.fixedPoint _ (s.shrinks p)

lemma eval (p : Bits I) (i : I) : s.read i (p i) (s.val p) = s.val p i :=
  congrFun (s.shrinks p).fixedPoint_isFixedPt i

lemma unique (p : Bits I) (v : Values I) (e : ∀ i, s.read i (p i) v = v i) :
    s.val p = v :=
  (s.shrinks p).fixedPoint_unique' (s.shrinks p).fixedPoint_isFixedPt (funext e)

variable [Nonempty I]

lemma compare (p : Bits I) (x y : Values I)
    (sx : ∀ i, x i ≤ s.read i (p i) x) (sy : ∀ i, s.read i (p i) y ≤ y i) :
    x ≤ y := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => x j - y j) univ_nonempty
  by_contra h
  obtain ⟨j,hj⟩ := not_forall.mp h
  have b (l : I) : x l - y l ≤ x i - y i := hi l (mem_univ _)
  have d : 0 < x i - y i := by linarith [b j]
  have q := s.step i (p i) x y _ d.le (fun l => by linarith [b l])
  have sl : (s.rate:ℝ) < 1 := by exact_mod_cast s.small
  linarith [mul_lt_mul_of_pos_right sl d, sx i,sy i]

omit [Nonempty I] in
noncomputable def best (v : Values I) (i : I) : Bool :=
  decide (s.read i false v < s.read i true v)

omit [Nonempty I] [Fintype I] in
lemma wins (v : Values I) (i : I) (a : Bool) :
    s.read i a v ≤ s.read i (s.best v i) v := by
  unfold best
  by_cases h : s.read i false v < s.read i true v
  · rw [decide_eq_true h]
    cases a
    · exact h.le
    exact le_rfl
  rw [decide_eq_false h]
  cases a
  · exact le_rfl
  exact le_of_not_gt h

noncomputable def next (p : Bits I) : Bits I := s.best (s.val p)

/-- Two vertices agreeing on all fixed coordinates cannot both be
locally optimal on the remaining ones. -/
theorem separates (p q : Bits I)
    (h : ∀ i, p i ≠ q i → s.next p i = p i ∧ s.next q i = q i) :
    p = q := by
  have sub (x y : Bits I) (hy : ∀ i, x i ≠ y i → s.next y i = y i) :
      s.val x ≤ s.val y := by
    refine s.compare x _ _ (fun i => (s.eval x i).ge) fun i => ?_
    by_cases e : x i = y i
    · rw [e,s.eval]
    have w := s.wins (s.val y) i (x i)
    have b := hy i e
    unfold next at b
    rw [b,s.eval] at w
    exact w
  have e := le_antisymm (sub p q fun i u => (h i u).2)
    (sub q p fun i u => (h i (Ne.symm u)).1)
  funext i
  by_contra z
  obtain ⟨a,b⟩ := h i z
  unfold next at a b
  rw [e,b] at a
  exact z a.symm

end Dynamics

def ones (p : Bits I) := univ.filter fun i => p i = true

namespace Dynamics
variable (s : Dynamics I)

/-- Order by value, breaking ties in favour of the zero action. -/
def better (p q : Bits I) : Prop :=
  s.val p ≤ s.val q ∧ (s.val p = s.val q → (ones q).card < (ones p).card)

lemma trans {p q r : Bits I} (a : s.better p q) (b : s.better q r) :
    s.better p r := by
  refine ⟨a.1.trans b.1,fun h => ?_⟩
  have e : s.val p = s.val q := le_antisymm a.1 (b.1.trans h.ge)
  exact lt_trans (b.2 (e.symm.trans h)) (a.2 e)

noncomputable def rank (p : Bits I) : ℕ := by
  classical
  exact (univ.filter fun q => s.better q p).card

lemma rank_strict {p q : Bits I} (h : s.better p q) : s.rank p < s.rank q := by
  classical
  refine card_lt_card ⟨?_,?_⟩
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,s.trans (mem_filter.mp hr).2 h⟩
  intro sub
  have n : s.better p p := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ p,h⟩))).2
  exact (lt_irrefl _) (n.2 rfl)

variable [Nonempty I]

lemma ascent {p q : Bits I} (ne : p ≠ q)
    (h : ∀ i, p i ≠ q i → s.next p i = q i) :
    s.rank p < s.rank q := by
  have go (i : I) : s.val p i ≤ s.read i (q i) (s.val p) := by
    by_cases e : p i = q i
    · rw [← e,s.eval]
    exact (s.eval p i).ge.trans (by rw [← h i e]; exact s.wins _ _ _)
  refine s.rank_strict ⟨s.compare q _ _ go (fun i => (s.eval q i).le), fun same => ?_⟩
  have back (i : I) (hi : p i ≠ q i) : q i = false := by
    have eq := s.eval q i
    rw [← same] at eq
    have z := h i hi
    unfold next best at z
    cases f : q i
    · rfl
    rw [f] at eq z
    have old : p i = false := Bool.eq_false_iff.mpr fun e => hi (e.trans f.symm)
    have e := s.eval p i
    rw [old] at e
    exact False.elim ((decide_eq_true_eq.mp z).ne (e.trans eq.symm))
  apply card_lt_card
  constructor
  · intro i u
    obtain ⟨-,iqu⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨mem_univ _,by
      by_contra v
      have k := back i (fun w => v (w.trans iqu))
      simp [k] at iqu⟩
  intro sub
  apply ne
  funext i
  by_contra e
  have k := back i e
  have o : p i = true := Bool.eq_true_of_not_eq_false fun v => e (v.trans k.symm)
  have r := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,o⟩))).2
  simp [k] at r


end Dynamics

variable [DecidableEq I]

def flip (p : Bits I) (i : I) : Bits I := Function.update p i (!(p i))

omit [Fintype I] in
@[simp] lemma flipped (p : Bits I) (i : I) : flip p i i = !(p i) := by simp [flip]

omit [Fintype I] in
lemma kept (p : Bits I) {i j : I} (h : j ≠ i) : flip p i j = p j :=
  Function.update_of_ne h _ _

omit [Fintype I] in
lemma changes (p : Bits I) (i : I) : p ≠ flip p i := by
  intro h
  have z := congrFun h i
  rw [flipped] at z
  cases c : p i <;> simp [c] at z

/-- A potential increases strictly along each directed edge. Each face has
one sink. We use an ascending convention throughout. -/
def AbstractCube (f : Bits I → ℕ) : Prop :=
  (∀ p i, f (flip p i) ≠ f p) ∧
  ∀ (base : Bits I) (free : Finset I), ∃! p : Bits I,
    (∀ i, i ∉ free → p i = base i) ∧ ∀ i ∈ free, f (flip p i) ≤ f p

def jump (f : Bits I → ℕ) (p : Bits I) : Bits I :=
  fun i => if f p < f (flip p i) then !(p i) else p i

namespace Dynamics
variable [Nonempty I] (s : Dynamics I)

theorem edge (p : Bits I) (i : I) :
    (s.next p i = !(p i) ∧ s.rank p < s.rank (flip p i)) ∨
    (s.next p i = p i ∧ s.rank (flip p i) < s.rank p) := by
  have u (j : I) (h : p j ≠ flip p i j) : j = i := by
    by_contra e
    exact h (kept p e).symm
  by_cases eq : s.next p i = p i
  · refine Or.inr ⟨eq,s.ascent (changes p i).symm ?_⟩
    intro j h
    obtain rfl := u j (Ne.symm h)
    by_contra ne
    apply changes p j
    apply s.separates
    intro l d
    obtain rfl := u l d
    refine ⟨eq,?_⟩
    rw [flipped]
    revert ne
    cases p l <;> cases s.next (flip p l) l <;> simp
  have opp : s.next p i = !(p i) := by
    revert eq
    cases p i <;> cases s.next p i <;> simp
  refine Or.inl ⟨opp,s.ascent (changes p i) ?_⟩
  intro j h
  rw [u j h,flipped,opp]

theorem follows (p : Bits I) : jump s.rank p = s.next p := by
  funext i
  rcases s.edge p i with ⟨a,b⟩|⟨a,b⟩
  · simp [jump,b,a]
  simp [jump,b.not_gt,a]

theorem cube : AbstractCube s.rank := by
  constructor
  · intro p i
    rcases s.edge p i with ⟨-,h⟩|⟨-,h⟩
    · exact h.ne'
    exact h.ne
  intro base free
  classical
  let ok := fun p : Bits I => ∀ i, i ∉ free → p i = base i
  let face := univ.filter ok
  have mem (p : Bits I) : p ∈ face ↔ ok p := by simp [face]
  obtain ⟨p,hp,top⟩ := exists_max_image face s.rank ⟨base,(mem _).mpr fun _ _ => rfl⟩
  have peak (i : I) (hi : i ∈ free) : s.rank (flip p i) ≤ s.rank p := by
    refine top _ ((mem _).mpr fun j hj => ?_)
    rw [kept p (show j ≠ i by rintro rfl; contradiction)]
    exact (mem _).mp hp j hj
  have fixed (q : Bits I) (i : I) (h : s.rank (flip q i) ≤ s.rank q) :
      s.next q i = q i := by
    rw [← s.follows]
    simp [jump,h.not_gt]
  refine ⟨p,⟨(mem _).mp hp,peak⟩,?_⟩
  rintro q ⟨hq,rq⟩
  apply s.separates
  intro i d
  have j : i ∈ free := by
    by_contra h
    exact d ((hq i h).trans ((mem _).mp hp i h).symm)
  exact ⟨fixed q i (rq i j),fixed p i (peak i j)⟩

end Dynamics

section Interpolation

variable [Nonempty I] {T : Type} [Fintype T] [Nonempty T]

/-- The order-sensitive distance charges only positive coordinate changes. -/
noncomputable def gap (x y : Values I) : ℝ :=
  max 0 (univ.sup' univ_nonempty fun i => x i - y i)

omit [DecidableEq I] in
lemma gap_pos (x y : Values I) : 0 ≤ gap x y := le_max_left _ _

omit [DecidableEq I] in
lemma gap_le (x y : Values I) {d : ℝ} (h : 0 ≤ d)
    (b : ∀ i, x i ≤ y i + d) : gap x y ≤ d := by
  exact max_le h (sup'_le _ _ fun i _ => sub_le_iff_le_add'.mpr (b i))

omit [DecidableEq I] in
lemma le_gap (x y : Values I) (i : I) : x i - y i ≤ gap x y :=
  (le_sup' (f := fun j => x j - y j) (mem_univ i)).trans (le_max_right _ _)

omit [DecidableEq I] in
@[simp] lemma gap_self (x : Values I) : gap x x = 0 :=
  le_antisymm (gap_le _ _ le_rfl fun i => by simp) (gap_pos _ _)

/-- Extend a finite set of scalar samples, preserving monotonicity and
the one-sided Lipschitz constant. -/
noncomputable def lowerRoof (r : ℝ) (v : T → Values I) (w : T → ℝ)
    (x : Values I) : ℝ :=
  univ.inf' univ_nonempty fun t => w t + r * gap x (v t)

omit [DecidableEq I] in
theorem roof_step {r : ℝ} (hr : 0 ≤ r) (v : T → Values I) (w : T → ℝ)
    (x y : Values I) (d : ℝ) (hd : 0 ≤ d) (b : ∀ j, x j ≤ y j + d) :
    lowerRoof r v w x ≤ lowerRoof r v w y + r * d := by
  obtain ⟨t,_,ht⟩ := exists_min_image univ (fun t => w t + r * gap y (v t)) univ_nonempty
  have h₁ : lowerRoof r v w x ≤ w t + r * gap x (v t) :=
    inf'_le (f := fun t => w t + r * gap x (v t)) (mem_univ t)
  have h₂ : w t + r * gap y (v t) ≤ lowerRoof r v w y := le_inf' _ _ ht
  have h₃ : gap x (v t) ≤ gap y (v t) + d :=
    gap_le _ _ (add_nonneg (gap_pos _ _) hd) fun j => by
      linarith [le_gap y (v t) j,b j]
  linarith [mul_le_mul_of_nonneg_left h₃ hr]

omit [DecidableEq I] in
theorem roof_eval (r : ℝ) (v : T → Values I) (w : T → ℝ)
    (h : ∀ t u, w t - w u ≤ r * gap (v t) (v u)) (t : T) :
    lowerRoof r v w (v t) = w t := by
  apply le_antisymm
  · have z : lowerRoof r v w (v t) ≤ w t + r * gap (v t) (v t) :=
      inf'_le (f := fun u => w u + r * gap (v t) (v u)) (mem_univ t)
    simpa using z
  exact le_inf' _ _ fun u _ => sub_le_iff_le_add'.mp (h t u)

end Interpolation

section Realization

variable [Nonempty I] {T : Type} [Fintype T] [Nonempty T]

omit [DecidableEq I] in
theorem common_rate (v : T → Values I) (w : T → I → Bool → ℝ)
    (h : ∀ t u i a, w t i a ≤ w u i a ∨ w t i a - w u i a < gap (v t) (v u)) :
    ∃ r : ℝ≥0, r < 1 ∧
      ∀ t u i a, w t i a - w u i a ≤ r * gap (v t) (v u) := by
  let ratio := fun j : T × T × I × Bool =>
    (w j.1 j.2.2.1 j.2.2.2 - w j.2.1 j.2.2.1 j.2.2.2) / gap (v j.1) (v j.2.1)
  obtain ⟨⟨t,u,i,a⟩,_,b⟩ := exists_max_image univ ratio univ_nonempty
  let r := max 0 (ratio (t,u,i,a))
  have hr : 0 ≤ r := le_max_left _ _
  refine ⟨⟨r,hr⟩,?_,?_⟩
  · change r < 1
    refine max_lt zero_lt_one ?_
    change (w t i a - w u i a) / gap (v t) (v u) < 1
    rcases h t u i a with le|lt
    · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
        (gap_pos _ _)) zero_lt_one
    rcases (gap_pos (v t) (v u)).eq_or_lt with e|p
    · simp [← e]
    exact (div_lt_one p).mpr lt
  intro x y j d
  change w x j d - w y j d ≤ r * gap (v x) (v y)
  rcases h x y j d with le|lt
  · exact (sub_nonpos.mpr le).trans (mul_nonneg hr (gap_pos _ _))
  rcases (gap_pos (v x) (v y)).eq_or_lt with e|p
  · rw [← e,mul_zero]
    exact lt.le.trans e.ge
  exact (div_le_iff₀ p).mp ((b (x,y,j,d) (mem_univ _)).trans (le_max_right _ _))

omit [DecidableEq I] in
theorem realize (v : T → Values I) (w : T → I → Bool → ℝ)
    (h : ∀ t u i a, w t i a ≤ w u i a ∨ w t i a - w u i a < gap (v t) (v u)) :
    ∃ s : Dynamics I, ∀ t i a, s.read i a (v t) = w t i a := by
  obtain ⟨r,hr,b⟩ := common_rate v w h
  exact ⟨⟨r,hr,fun i a => lowerRoof r v (fun t => w t i a),
    fun i a => roof_step r.coe_nonneg v (fun t => w t i a)⟩,
    fun t i a => roof_eval _ _ (fun t => w t i a) (fun x y => b x y i a) t⟩

/-- Exact trace realization from strict finite interpolation inequalities.
The target policy is the full antipodal update. -/
theorem synthesize (v : T → Values I) (w : T → I → Bool → ℝ) (p q : T → Bits I)
    (h : ∀ t u i a, w t i a ≤ w u i a ∨ w t i a - w u i a < gap (v t) (v u))
    (fixed : ∀ t i, w t i (p t i) = v t i)
    (win : ∀ t i, w t i (!(q t i)) < w t i (q t i)) :
    ∃ f : Bits I → ℕ, AbstractCube f ∧ ∀ t, jump f (p t) = q t := by
  obtain ⟨s,e⟩ := realize v w h
  refine ⟨s.rank,s.cube,fun t => ?_⟩
  have eq : s.val (p t) = v t := s.unique _ _ fun i => (e _ _ _).trans (fixed t i)
  rw [s.follows]
  funext i
  unfold Dynamics.next Dynamics.best
  rw [eq, e,e]
  have m := win t i
  cases z : q t i
  · simp [z] at m
    exact decide_eq_false m.not_gt
  simp [z] at m
  exact decide_eq_true m

end Realization

section Certificate

variable {T : Type} [LinearOrder T]

/-- Binary rows p, prescribed successors q. A favorable coordinate is
changed at u but remains fixed at t on its new value. All maximizers
must be favorable, not just one. -/
def Certificate (p q : T → Bits I) (z : T → I → ℤ) : Prop :=
  ∀ u t, u < t → ∀ i, (∀ j, z t j - z u j ≤ z t i - z u i) →
    p u i ≠ q u i ∧ q u i = p t i ∧ p t i = q t i

def bonus (p q a : Bool) : ℤ := if a = p then 0 else if a = q then 1 else -1

lemma cap (p q a : Bool) : -1 ≤ bonus p q a ∧ bonus p q a ≤ 1 := by
  unfold bonus
  split_ifs <;> norm_num

lemma strict (p q : Bool) : bonus p q (!q) < bonus p q q := by
  cases p <;> cases q <;> decide

lemma slack {x y z w : Bool} (h : x ≠ y ∧ y = z ∧ z = w) (a : Bool) :
    bonus z w a < bonus x y a := by
  obtain ⟨ne,rfl,rfl⟩ := h
  revert ne
  cases x <;> cases y <;> cases a <;> decide

variable [Fintype T] [Nonempty T] [Nonempty I]

omit [DecidableEq I] in
lemma make_heights (z : T → I → ℤ) (τ : T → ℕ) (ho : StrictMono τ) :
    ∃ v : T → I → ℤ, (∀ u t, u < t → ∀ i, v u i + 2 ≤ v t i) ∧
    ∀ u t i j, z t i - z u i < z t j - z u j →
      (v t i - v u i) + 3 ≤ v t j - v u j := by
  obtain ⟨⟨x,y,l⟩,_,b⟩ := exists_max_image univ
    (fun j : T × T × I => z j.1 j.2.2 - z j.2.1 j.2.2) univ_nonempty
  let C := 4 * (z x l - z y l) + 3
  refine ⟨fun t i => C * τ t + 4 * z t i,?_,?_⟩
  · intro u t ut i
    have pos : 0 ≤ C := by
      have h : z x l - z x l ≤ z x l - z y l := b (x,x,l) (mem_univ _)
      unfold C
      omega
    have h : (τ u : ℤ) + 1 ≤ τ t := by exact_mod_cast ho ut
    have g : z u i - z t i ≤ z x l - z y l := b (u,t,i) (mem_univ _)
    have s := mul_le_mul_of_nonneg_left h pos
    rw [mul_add, mul_one] at s
    have e : 4 * (z x l - z y l) + 3 = C := rfl
    dsimp only
    omega
  intro u t i j d
  dsimp only
  omega

theorem Certificate.lift {p q : T → Bits I} {z : T → I → ℤ}
    (h : Certificate p q z) (τ : T → ℕ) (ho : StrictMono τ) :
    ∃ f : Bits I → ℕ, AbstractCube f ∧ ∀ t, jump f (p t) = q t := by
  obtain ⟨v,rise,scale⟩ := make_heights z τ ho
  let val := fun t i => (v t i : ℝ)
  let w := fun t i a => ((v t i + bonus (p t i) (q t i) a : ℤ) : ℝ)
  refine synthesize val w p q ?_ ?_ ?_
  · intro t u i a
    have bt := cap (p t i) (q t i) a
    have bu := cap (p u i) (q u i) a
    rcases lt_trichotomy t u with e|rfl|e
    · left
      have b := rise t u e i
      unfold w
      exact_mod_cast (show v t i + bonus (p t i) (q t i) a ≤
        v u i + bonus (p u i) (q u i) a by omega)
    · exact Or.inl le_rfl
    right
    suffices ∃ j, (v t i + bonus (p t i) (q t i) a) -
        (v u i + bonus (p u i) (q u i) a) < v t j - v u j by
      obtain ⟨j,hj⟩ := this
      apply lt_of_lt_of_le _ (le_gap _ _ j)
      unfold val w
      exact_mod_cast hj
    by_cases top : ∀ j, z t j - z u j ≤ z t i - z u i
    · have s := slack (h u t e i top) a
      exact ⟨i,by omega⟩
    obtain ⟨j,b⟩ := not_forall.mp top
    have s := scale u t i j (lt_of_not_ge b)
    exact ⟨j,by omega⟩
  · intro t i
    simp [w,val,bonus]
  intro t i
  unfold w
  exact_mod_cast add_lt_add_right (strict (p t i) (q t i)) (v t i)

end Certificate
end CubeLift


/-!
# Splicing local certificates

Reserve two banks of tag coordinates. At each row, just one
bank is active. An unmatched leading label forces a larger
difference than any main coordinate can attain.
-/
namespace Splice

open Finset CubeLift

variable {I L : Type} {r : ℕ}

def Exclusive (f : L → Finset (Fin r)) : Prop :=
  (∀ x, (f x).Nonempty) ∧ ∀ x y, x ≠ y → ∃ j, j ∈ f x ∧ j ∉ f y

theorem encode [Fintype L] (large : 2 ≤ r) (enough : Fintype.card L ≤ r.choose (r/2)) :
    ∃ f : L → Finset (Fin r), Exclusive f := by
  classical
  let pool := (univ : Finset (Fin r)).powersetCard (r/2)
  have size : Fintype.card L ≤ Fintype.card (↥pool) := by
    simpa only [Fintype.card_coe,pool,card_powersetCard,card_univ,
      Fintype.card_fin] using enough
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le size
  have eqcard (i : L) : (c i).val.card = r/2 :=
    (mem_powersetCard.mp (c i).property).2
  refine ⟨fun x => (c x).val,fun x => card_pos.mp (by rw [eqcard]; omega),fun x y he => ?_⟩
  by_contra! h
  apply he
  exact c.injective (Subtype.ext (eq_of_subset_of_card_le (fun j hj => h j hj)
    (by rw [eqcard,eqcard])))

def phase (t : ℕ) : Bool := decide (t % 2 = 1)

theorem turn (t : ℕ) : phase t ≠ phase (t+1) := by
  simp [phase]
  omega

def Witness (a b c d : Bool) : Prop := a ≠ b ∧ b = c ∧ c = d

def Dominates (H : ℤ) (a b c d : Bits I) (s t : I → ℤ) : Prop :=
  ∃ j, 3 * H < t j - s j ∧
    ∀ i, t j - s j ≤ t i - s i → Witness (a i) (b i) (c i) (d i)

abbrev Index (I : Type) (r : ℕ) := I ⊕ (Bool × Fin r)

def mark (f : L → Finset (Fin r)) (l : ℕ → L) (t : ℕ) (z : Bool × Fin r) : Bool :=
  decide (phase t = z.1 ∧ z.2 ∈ f (l t))

def tag (H : ℤ) (x y : Bool) : ℤ := if y then 0 else if x then -(3*H) else 3*H

def data (f : L → Finset (Fin r)) (l : ℕ → L) (p : ℕ → Bits I) (t : ℕ) :
    Bits (Index I r) := Sum.elim (p t) (mark f l t)

def energy (f : L → Finset (Fin r)) (l : ℕ → L) (H : ℤ) (s : ℕ → I → ℤ)
    (t u : ℕ) : Index I r → ℤ :=
  Sum.elim (s t) (fun z => tag H (mark f l t z) (mark f l u z))

def Same (l : ℕ → L) (t u : ℕ) : Prop := phase t = phase u ∧ l t = l u

lemma gain {H : ℤ} (h : 0 < H) {a b c d : Bool}
    (gt : 3*H < tag H c d - tag H a b) : Witness a b c d := by
  unfold tag at gt
  split_ifs at gt <;> simp_all [Witness] <;> omega

lemma sentinel {f : L → Finset (Fin r)} (hf : Exclusive f)
    (l : ℕ → L) (a c d : ℕ) (h : c+1=d ∨ c=d)
    (x : ¬ Same l a c) (y : ¬ Same l a d) :
    ∃ z : Bool × Fin r, mark f l a z = true ∧ mark f l (a+1) z = false ∧
      mark f l c z = false ∧ mark f l d z = false := by
  have usable : ∃ j ∈ f (l a), (phase c = phase a → j ∉ f (l c)) ∧
      (phase d = phase a → j ∉ f (l d)) := by
    by_cases e : phase a = phase c
    · obtain ⟨j,u,v⟩ := hf.2 _ _ (fun eq => x ⟨e,eq⟩)
      refine ⟨j,u,fun _ => v,fun hd => ?_⟩
      rcases h with rfl|rfl
      · exact (turn c (e.symm.trans hd.symm)).elim
      exact v
    by_cases eq : phase a = phase d
    · obtain ⟨j,u,v⟩ := hf.2 _ _ (fun g => y ⟨eq,g⟩)
      exact ⟨j,u,fun z => (e z.symm).elim,fun _ => v⟩
    obtain ⟨j,u⟩ := hf.1 (l a)
    exact ⟨j,u,fun z => (e z.symm).elim,fun z => (eq z.symm).elim⟩
  obtain ⟨j,hj,hc,hd⟩ := usable
  exact ⟨(phase a,j),by simp [mark,hj,(turn a).symm]; exact ⟨hc,hd⟩⟩

theorem join {f : L → Finset (Fin r)} (hf : Exclusive f)
    (l : ℕ → L) {H : ℤ} (hh : 0 < H) (p : ℕ → Bits I) (s : ℕ → I → ℤ)
    (a c d : ℕ) (h : c+1=d ∨ c=d) (small : ∀ i, s c i - s a i < 6*H)
    (matched : Same l a c ∨ Same l a d →
      Dominates H (p a) (p (a+1)) (p c) (p d) (s a) (s c))
    (i : Index I r)
    (top : ∀ j, energy f l H s c d j - energy f l H s a (a+1) j ≤
      energy f l H s c d i - energy f l H s a (a+1) i) :
    Witness (data f l p a i) (data f l p (a+1) i) (data f l p c i) (data f l p d i) := by
  by_cases m : Same l a c ∨ Same l a d
  · obtain ⟨j,u,v⟩ := matched m
    have b := top (.inl j)
    cases i with
    | inl i => exact v i b
    | inr i => exact gain hh (lt_of_lt_of_le u b)
  obtain ⟨z,x,y,g,k⟩ := sentinel hf l a c d h (not_or.mp m).1 (not_or.mp m).2
  have b := top (.inr z)
  have eq : energy f l H s c d (.inr z) - energy f l H s a (a+1) (.inr z) = 6*H := by
    simp [energy,x,y,g,k,tag]
    ring
  rw [eq] at b
  cases i with
  | inl i => exact False.elim ((small i).not_ge b)
  | inr i => exact gain hh (lt_of_lt_of_le (by omega : 3*H < 6*H) b)


variable [DecidableEq I] [Fintype I]

/-- The first m queries are distinct and the last query is at the sink. -/
def Journey (m : ℕ) (J : Type) [DecidableEq J] : Prop :=
  ∃ (f : Bits J → ℕ) (x : ℕ → Bits J), AbstractCube f ∧
    (∀ a b, a < b → b < m → x a ≠ x b) ∧
    (∀ a, a + 1 < m → jump f (x a) = x (a+1)) ∧
    jump f (x (m-1)) = x (m-1)

theorem journey {m : ℕ} (pos : 0 < m) {f : L → Finset (Fin r)} (hf : Exclusive f)
    (l : ℕ → L) {H : ℤ} (hh : 0 < H) (p : ℕ → Bits I) (s : ℕ → I → ℤ)
    (small : ∀ a c i, s c i - s a i < 6*H)
    (matched : ∀ a c d, a < c → c < m → d < m → c+1=d ∨ c=d →
      Same l a c ∨ Same l a d →
        Dominates H (p a) (p (a+1)) (p c) (p d) (s a) (s c)) :
    Journey m (Index I r) := by
  have hm : NeZero m := ⟨pos.ne'⟩
  have hn : Nonempty (Index I r) := by
    obtain ⟨j,_⟩ := hf.1 (l 0)
    exact ⟨Sum.inr (true,j)⟩
  let nxt := fun t => min (t+1) (m-1)
  let x := data f l p
  let z := fun t : Fin m => energy f l H s t.val (nxt t.val)
  have cert : Certificate (fun t : Fin m => x t.val) (fun t => x (nxt t.val)) z := by
    intro u t lt i top
    have e : nxt u.val = u.val + 1 := by unfold nxt; omega
    have cd : t.val+1 = nxt t.val ∨ t.val = nxt t.val := by unfold nxt; omega
    unfold z at top
    dsimp only
    rw [e] at top ⊢
    exact join hf l hh p s _ _ _ cd (small _ _)
      (matched _ _ _ lt t.isLt (by unfold nxt; omega) cd) i top
  obtain ⟨obj,cube,b⟩ := cert.lift Fin.val (fun _ _ h => h)
  have move (a : ℕ) (ha : a < m) : jump obj (x a) = x (nxt a) := b ⟨a,ha⟩
  refine ⟨obj,x,cube,?_,?_,?_⟩
  · intro a c ac cm
    let u : Fin m := ⟨a,ac.trans cm⟩
    let t : Fin m := ⟨c,cm⟩
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => z t j - z u j) univ_nonempty
    obtain ⟨h,v,-⟩ := cert u t ac j (fun i => hj i (mem_univ _))
    exact fun e => h ((congrFun e j).trans v.symm)
  · intro a h
    rw [move a (by omega), show nxt a = a+1 by unfold nxt; omega]
  rw [move (m-1) (by omega), show nxt (m-1) = m-1 by unfold nxt; omega]
end Splice


/-!
# Matched-label pairs for a path of binary blocks

Use h variable blocks between two zero blocks. On alternating rows
we read the right and left end of each of the h+1 intervals.
A transition in the underlying path can disturb a single column
across all the blocks.
-/
namespace BlockPath

open Finset CubeLift Splice

abbrev Place (h k : ℕ) := Fin (h+1) × Fin k

structure Walk (m h k : ℕ) where
  cell : ℕ → ℕ → Fin k → Bool
  left : ∀ t u, cell t 0 u = false
  right : ∀ t u, cell t (h+1) u = false
  distinct : ∀ s t, s < t → t < m → ∃ j ≤ h, ∃ u, cell s j u ≠ cell t j u
  spot : ℕ → Fin (k+1)
  quiet : ∀ s j (u : Fin k), (spot s).val ≠ u.val → cell s j u = cell (s+1) j u

namespace Walk

variable {m h k : ℕ} (g : Walk m h k)

def mask (t : ℕ) (j : Fin (h+1)) (i : Fin k) : Bool :=
  decide (g.cell t j i ≠ g.cell t (j.val+1) i)

def row (t : ℕ) (u : Place h k) :=
  if phase t then g.cell t u.1 u.2 else g.cell t (u.1.val+1) u.2

def layer (t : ℕ) (j : Fin (h+1)) := univ.filter fun i => g.mask t j i = true

def picture (t s : ℕ) : Fin (k+1) × (Fin (h+1) → Bool) :=
  (g.spot s,fun j => if hi : (g.spot s).val < k then
    g.mask t j ⟨(g.spot s).val,hi⟩ else false)

abbrev Stamp (h k : ℕ) :=
  (Fin (h+1) → Fin (k+1)) × (Fin (k+1) × (Fin (h+1) → Bool)) ×
    (Fin (k+1) × (Fin (h+1) → Bool))

def stamp (t : ℕ) : Stamp h k :=
  (fun j => ⟨(g.layer t j).card, Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩,g.picture t t,g.picture t (t-1))

lemma avoid {a b s t : ℕ} {j : Fin (h+1)} {i : Fin k}
    (eq : g.picture a s = g.picture b t) (d : g.mask a j i ≠ g.mask b j i) :
    (g.spot s).val ≠ i.val := by
  intro e
  unfold picture at eq
  obtain ⟨x,y⟩ := Prod.mk.inj eq
  rw [← x] at y
  apply d
  simpa [e] using congrFun y j

lemma lose {a b : ℕ} (e : g.stamp a = g.stamp b) (j : Fin (h+1))
    (d : g.mask a j ≠ g.mask b j) :
    ∃ i, g.mask a j i = true ∧ g.mask b j i = false := by
  have q : (g.layer a j).card = (g.layer b j).card :=
    congrArg Fin.val (congrFun (congrArg Prod.fst e) j)
  by_contra! no
  have eq : g.layer a j = g.layer b j := by
    apply eq_of_subset_of_card_le _ q.ge
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,Bool.eq_true_of_not_eq_false (no i (mem_filter.mp hi).2)⟩
  apply d
  funext i
  have q' : i ∈ g.layer a j ↔ i ∈ g.layer b j := by rw [eq]
  simpa [layer] using q'


lemma xor_step {x y a b : Bool} (e : decide (x ≠ y) = decide (a ≠ b)) :
    (x = a ↔ y = b) := by
  revert e
  cases x <;> cases y <;> cases a <;> cases b <;> decide

lemma prior {a b l : ℕ} (hl : l ≤ h+1)
    (e : ∀ j : Fin (h+1), j.val < l → g.mask a j = g.mask b j) (i : Fin k) :
    g.cell a l i = g.cell b l i := by
  induction l with
  | zero => simp [g.left]
  | succ l ih =>
    refine (xor_step (congrFun (e ⟨l,by omega⟩ (by simp)) i)).mp ?_
    exact ih (by omega) fun j hj => e j (by omega)

lemma after {a b l : ℕ} (hl : l ≤ h+1)
    (e : ∀ j : Fin (h+1), l ≤ j.val → g.mask a j = g.mask b j) (i : Fin k) :
    g.cell a l i = g.cell b l i := by
  induction hl using Nat.decreasingInduction with
  | self => simp [g.right]
  | of_succ l hl ih =>
    refine (xor_step (congrFun (e ⟨l,hl⟩ le_rfl) i)).mpr ?_
    exact ih fun j hj => e j (by omega)

lemma differ {a b : ℕ} (ab : a < b) (bm : b < m) :
    ∃ j, g.mask a j ≠ g.mask b j := by
  by_contra! allEq
  obtain ⟨l,hl,i,d⟩ := g.distinct a b ab bm
  exact d (g.prior (by omega) (fun j _ => allEq j) i)

def high (h : ℕ) : ℤ := (h : ℤ) + 1

def priority (t : ℕ) (j : Fin (h+1)) : ℤ :=
  if phase t then j.val+1 else high h - j.val

lemma range_priority (t : ℕ) (j : Fin (h+1)) :
    1 ≤ priority t j ∧ priority t j ≤ high h := by
  unfold priority high
  split <;> omega

def score (t : ℕ) (p : Place h k) : ℤ :=
  if (g.spot t).val = p.2.val then 0
  else if g.mask t p.1 p.2 then -(2 * high h + priority t p.1) else 2 * high h

lemma span (a b : ℕ) (i : Place h k) : g.score b i - g.score a i < 6 * high h := by
  have pa := range_priority a i.1
  have pb := range_priority b i.1
  unfold score
  split_ifs <;> omega

lemma above {a c : ℕ} {j : Fin (h+1)} {i : Fin k}
    (u : 3 * high h < g.score c (j,i) - g.score a (j,i)) :
    (g.spot a).val ≠ i.val ∧ (g.spot c).val ≠ i.val ∧
    g.mask a j i = true ∧ g.mask c j i = false ∧
    g.score c (j,i) - g.score a (j,i) = 4 * high h + priority a j := by
  have pa := range_priority a j
  have pc := range_priority c j
  simp only [score] at u ⊢
  split_ifs at u <;> simp_all <;> omega

lemma silent {c b : ℕ} {i : Fin k} (bdy : c+1 = b ∨ c = b)
    (hc : (g.spot c).val ≠ i.val) (j : ℕ) : g.cell c j i = g.cell b j i := by
  rcases bdy with rfl|rfl
  · exact g.quiet _ _ _ hc
  rfl

lemma copy_mask {c b : ℕ} {i : Fin k} (bdy : c+1 = b ∨ c = b)
    (hc : (g.spot c).val ≠ i.val) (j : Fin (h+1)) :
    g.mask c j i = g.mask b j i := by
  unfold mask
  rw [g.silent bdy hc j, g.silent bdy hc (j.val+1)]

lemma score_of_loss {a b c : ℕ} (e : g.stamp a = g.stamp b)
    (bdy : c+1 = b ∨ c = b) {j : Fin (h+1)} {i : Fin k}
    (u : g.mask a j i = true) (v : g.mask b j i = false) :
    g.score c (j,i) - g.score a (j,i) = 4 * high h + priority a j := by
  have ne : g.mask a j i ≠ g.mask b j i := by simp [u,v]
  simp only [stamp,Prod.mk.injEq] at e
  have ha := g.avoid e.2.1 ne
  have hc : (g.spot c).val ≠ i.val := by
    rcases bdy with rfl|rfl
    · exact g.avoid e.2.2.symm (Ne.symm ne)
    exact g.avoid e.2.1.symm (Ne.symm ne)
  have m := (g.copy_mask bdy hc j).trans v
  simp only [score,ite_eq_right ha,ite_eq_right hc,u,m,Bool.false_eq_true,↓reduceIte]
  ring

lemma hit {a b c d : ℕ} (cd : c+1 = d ∨ c=d) (cb : c+1 = b ∨ c=b)
    {j : Fin (h+1)} {i : Fin k}
    (ha : (g.spot a).val ≠ i.val) (hc : (g.spot c).val ≠ i.val)
    (u : g.mask a j i = true) (v : g.mask c j i = false)
    (top : ∀ l, g.mask a l ≠ g.mask b l → priority a l ≤ priority a j) :
    Witness (g.row a (j,i)) (g.row (a+1) (j,i)) (g.row c (j,i)) (g.row d (j,i)) := by
  have sw : g.cell a j i ≠ g.cell a (j.val+1) i := by simpa [mask] using u
  have ss : g.cell c j i = g.cell c (j.val+1) i := by simpa [mask] using v
  have x : g.row c (j,i) = g.cell c j i := by simp [row,ss]
  have y : g.row d (j,i) = g.cell c j i := by
    simp only [row, ← g.silent cd hc j,← g.silent cd hc (j.val+1)]
    simp [ss]
  rw [x,y]
  have w := turn a
  simp only [row,Witness,← g.quiet a j i ha,← g.quiet a (j.val+1) i ha]
  cases hp : phase a
  · have hl (l : Fin (h+1)) (lt : l.val < j.val) : g.mask a l = g.mask b l := by
      by_contra ne
      have r := top l ne
      simp [priority,hp] at r
      omega
    have same := (g.prior (by omega : j.val ≤ h+1) hl i).trans (g.silent cb hc _).symm
    have flip : phase (a+1) = true := by simp [hp] at w; exact w
    simpa [flip] using And.intro (Ne.symm sw) same
  have hl (l : Fin (h+1)) (lt : j.val+1 ≤ l.val) : g.mask a l = g.mask b l := by
    by_contra ne
    have r := top l ne
    simp [priority,hp] at r
    omega
  have same := ((g.after (by omega : j.val+1 ≤ h+1) hl i).trans (g.silent cb hc _).symm).trans ss.symm
  have flip : phase (a+1) = false := by simp [hp] at w; exact w
  simpa [flip] using And.intro sw same


theorem local_win {a b c d : ℕ} (ab : a < b) (bm : b < m)
    (cd : c+1=d ∨ c=d) (cb : c+1=b ∨ c=b) (eq : g.stamp a = g.stamp b) :
    Dominates (high h) (g.row a) (g.row (a+1)) (g.row c) (g.row d) (g.score a) (g.score c) := by
  have good (j : Fin (h+1)) (u : g.mask a j ≠ g.mask b j) :
      ∃ i, g.score c (j,i) - g.score a (j,i) = 4 * high h + priority a j := by
    obtain ⟨i,n,r⟩ := g.lose eq j u
    exact ⟨i,g.score_of_loss eq cb n r⟩
  obtain ⟨j,ne⟩ := g.differ ab bm
  obtain ⟨i,hi⟩ := good j ne
  obtain ⟨best,_,mx⟩ := exists_max_image univ
    (fun p => g.score c p - g.score a p) ⟨(j,i),mem_univ _⟩
  have large : 3 * high h < g.score c best - g.score a best := by
    refine lt_of_lt_of_le ?_ (mx (j,i) (mem_univ _))
    rw [hi]
    have bh := range_priority a j
    omega
  refine ⟨best,large,?_⟩
  rintro ⟨l,u⟩ up
  obtain ⟨ha,hc,v,w,x⟩ := g.above (large.trans_le up)
  apply g.hit cd cb ha hc v w
  intro q hq
  obtain ⟨r,hr⟩ := good q hq
  have le := (mx (q,r) (mem_univ _)).trans up
  rw [hr,x] at le
  exact le_of_add_le_add_left le

include g in
theorem through {r : ℕ} (hm : 0 < m) (large : 2 ≤ r)
    (size : (k+1)^(h+1) * ((k+1) * 2^(h+1))^2 ≤ r.choose (r/2)) :
    Journey m (Index (Place h k) r) := by
  obtain ⟨f,hf⟩ := encode (L := Stamp h k) large (by
    simp only [Stamp,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    simpa [sq] using size)
  refine journey hm hf g.stamp (H := high h) (by unfold high; omega) g.row g.score g.span ?_
  intro a c d ac cm dm cd hsame
  rcases hsame with s|s
  · exact g.local_win ac cm cd (.inr rfl) s.2
  exact g.local_win (by omega) dm cd cd s.2


end Walk

/- Reflected binary Gray listings. -/
namespace Gray

abbrev Path := ℕ → Bool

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

/-- Pack hk freely varying bits into h blocks between two empty blocks. -/
noncomputable def build (h k : ℕ) (hk : 0 < k) : Walk (2^(h*k)) h k := by
  let g := tour (h*k)
  let L := 2^(h*k)
  let w := fun t j (i : Fin k) =>
    if j = 0 then false else g.word (min t (L-1)) (k*(j-1)+i.val+1)
  let pivot := fun t => if u : t+1 < L then (g.near t u).choose else 0
  let spot := fun t => ((pivot t - 1) % k : ℕ)
  refine ⟨w,fun _ _ => rfl,?_,?_,fun t =>
    ⟨spot t,Nat.lt_succ_of_lt (Nat.mod_lt _ hk)⟩,?_⟩
  · intro t i
    simp only [w,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    exact g.stop _ _ (by rw [Nat.mul_comm h k]; omega)
  · intro a b ab bm
    change b < L at bm
    by_contra! same
    apply ab.ne
    apply g.unique _ _ (ab.trans bm) bm
    funext l
    by_cases u : l = 0
    · simp [u,g.zero]
    by_cases high : h*k < l
    · rw [g.stop _ _ high,g.stop _ _ high]
    have ub : (l-1) / k < h := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    let i : Fin k := ⟨(l-1) % k,Nat.mod_lt _ hk⟩
    have eq := same ((l-1)/k+1) (by omega) i
    have e : k * ((l-1)/k) + i.val + 1 = l := by
      rw [Nat.add_comm (k * _)]
      exact (congrArg (·+1) (Nat.mod_add_div (l-1) k)).trans (by omega)
    simpa [w,min_eq_left (by omega : a ≤ L-1),min_eq_left (by omega : b ≤ L-1),e] using eq
  intro a j i d
  change (pivot a - 1) % k ≠ i.val at d
  by_cases u : a+1 < L
  · by_cases v : j = 0
    · simp [w,v]
    simp only [w,ite_eq_right v,min_eq_left (by omega : a ≤ L-1),
      min_eq_left (by omega : a+1 ≤ L-1)]
    by_contra ne
    have eq : k*(j-1)+i.val+1 = pivot a := by
      unfold pivot
      rw [dite_eq_left u]
      exact (g.near a u).choose_spec _ ne
    apply d
    rw [← eq,Nat.add_sub_cancel,Nat.add_comm (k*_)]
    simp [Nat.mod_eq_of_lt i.isLt]
  simp [w,min_eq_right (by omega : L-1 ≤ a),min_eq_right (by omega : L-1 ≤ a+1)]

theorem many (h k r : ℕ) (hk : 0 < k) (large : 2 ≤ r)
    (size : (k+1)^(h+1) * ((k+1) * 2^(h+1))^2 ≤ r.choose (r/2)) :
    Journey (2^(h*k)) (Index (Place h k) r) :=
  (build h k hk).through (by positivity) large size
end Gray
end BlockPath



/-!
# Raising the success probability of hard starts

Embed an abstract cube in a face and orient the rest of the larger
cube to direct every vertex outside that face to one chosen start.
-/
namespace CubePad

open Finset CubeLift

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def Exclusive (f : Bits I → ℕ) : Prop :=
  ∀ p q, (∀ i, p i ≠ q i → f (CubeLift.flip p i) ≤ f p ∧ f (CubeLift.flip q i) ≤ f q) → p=q

lemma only [Fintype I] {f : Bits I → ℕ} (hf : AbstractCube f) : Exclusive f := by
  intro p q both
  let free := univ.filter fun i => p i ≠ q i
  obtain ⟨w,_,hw⟩ := hf.2 p free
  have m (i : I) : i ∈ free ↔ p i ≠ q i := by simp [free]
  have pp := hw p ⟨fun _ _ => rfl,fun i hi => (both i ((m i).mp hi)).1⟩
  have qq := hw q ⟨fun i hi => (of_not_not (mt (m i).mpr hi)).symm,
    fun i hi => (both i ((m i).mp hi)).2⟩
  exact pp.trans qq.symm

lemma complete [Fintype I] {f : Bits I → ℕ}
    (edges : ∀ p i, f (CubeLift.flip p i) ≠ f p) (h : Exclusive f) : AbstractCube f := by
  refine ⟨edges,?_⟩
  intro base free
  classical
  let ok := fun p : Bits I => ∀ i, i ∉ free → p i = base i
  let face := univ.filter ok
  have mem (p : Bits I) : p ∈ face ↔ ok p := by simp [face]
  obtain ⟨p,hp,top⟩ := exists_max_image face f ⟨base,(mem _).mpr fun _ _ => rfl⟩
  have peak (i : I) (hi : i ∈ free) : f (CubeLift.flip p i) ≤ f p := by
    refine top _ ((mem _).mpr fun j hj => ?_)
    rw [kept p (show j ≠ i by rintro rfl; contradiction)]
    exact (mem _).mp hp j hj
  refine ⟨p,⟨(mem _).mp hp,peak⟩,?_⟩
  rintro q ⟨hq,rq⟩
  apply h
  intro i d
  have j : i ∈ free := by
    by_contra e
    exact d ((hq i e).trans ((mem _).mp hp i e).symm)
  exact ⟨rq i j,peak i j⟩

omit [DecidableEq I] in
def project (e : I ↪ J) (x : Bits J) : Bits I := fun i => x (e i)

omit [DecidableEq I] in
noncomputable def pack (e : I ↪ J) (x : Bits I) : Bits J :=
  Function.extend e x (fun _ => false)

def inside (e : I ↪ J) (x : Bits J) : Prop :=
  ∀ j, j ∉ Set.range e → x j = false

variable (e : I ↪ J)

omit [DecidableEq I] [DecidableEq J] in
@[simp] lemma unpack (x : Bits I) (i : I) : pack e x (e i) = x i :=
  e.injective.extend_apply _ _ _

omit [DecidableEq I] [DecidableEq J] in
lemma blank (x : Bits I) : inside e (pack e x) := by
  intro j hj
  exact Function.extend_apply' _ _ _ hj

omit [DecidableEq I] [DecidableEq J] in
lemma repack (x : Bits J) (h : inside e x) : pack e (project e x) = x := by
  funext j
  by_cases u : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := u
    exact unpack _ _ _
  exact (blank _ _ _ u).trans (h _ u).symm

lemma flip_project (x : Bits J) (i : I) :
    project e (CubeLift.flip x (e i)) = CubeLift.flip (project e x) i := by
  funext j
  by_cases u : j = i
  · subst j
    simp [project]
  unfold project
  rw [kept x (e.injective.ne u),kept _ u]

omit [DecidableEq I] in
lemma flip_inside (x : Bits J) (i : I) : inside e (CubeLift.flip x (e i)) ↔ inside e x := by
  have a (j : J) (hj : j ∉ Set.range e) : CubeLift.flip x (e i) j = x j :=
    kept x fun eq => hj ⟨i,eq.symm⟩
  exact ⟨fun h j hj => (a j hj).symm.trans (h j hj),fun h j hj => (a j hj).trans (h j hj)⟩

variable [Fintype J]

def agree (x y : Bits J) := univ.filter fun j => x j = y j

omit [DecidableEq I] in
lemma more {x y : Bits J} {j : J} (ne : x j ≠ y j) :
    (agree x y).card < (agree (CubeLift.flip x j) y).card := by
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨m,p⟩ := mem_filter.mp hk
    have n : k ≠ j := by rintro rfl; contradiction
    exact mem_filter.mpr ⟨m,(kept x n).trans p⟩
  intro h
  have bit : (!x j) = y j := by
    revert ne
    cases x j <;> cases y j <;> simp
  exact ne (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,(flipped x j).trans bit⟩))).2

variable (f : Bits I → ℕ) (p : Bits I)

noncomputable def enlarge (x : Bits J) : ℕ := by
  classical
  exact if inside e x then Fintype.card J + 1 + f (project e x)
    else (agree x (pack e p)).card

omit [DecidableEq I] [DecidableEq J] in
lemma outside_score {x : Bits J} (hx : ¬ inside e x) :
    enlarge e f p x = (agree x (pack e p)).card := by
  classical
  simp [enlarge,hx]

omit [DecidableEq I] [DecidableEq J] in
lemma internal {x : Bits J} (hx : inside e x) :
    enlarge e f p x = Fintype.card J + 1 + f (project e x) := by
  classical
  simp [enlarge,hx]

omit [DecidableEq I] in
lemma rise {x : Bits J} (hx : ¬ inside e x) {j : J} (ne : x j ≠ pack e p j) :
    enlarge e f p x < enlarge e f p (CubeLift.flip x j) := by
  rw [outside_score _ _ _ hx]
  by_cases h : inside e (CubeLift.flip x j)
  · rw [internal _ _ _ h]
    have := card_le_univ (agree x (pack e p))
    omega
  rw [outside_score _ _ _ h]
  exact more ne

omit [DecidableEq I] [Fintype J] in
lemma inv (x : Bits J) (j : J) : CubeLift.flip (CubeLift.flip x j) j = x := by
  funext k
  by_cases h : k = j
  · simp [h]
  rw [kept _ h,kept _ h]

omit [DecidableEq I] in
lemma fall {x : Bits J} (hx : ¬ inside e x) {j : J} (eq : x j = pack e p j) :
    enlarge e f p (CubeLift.flip x j) < enlarge e f p x := by
  have n : ¬ inside e (CubeLift.flip x j) := by
    intro h
    apply hx
    intro k hk
    by_cases d : k = j
    · subst k
      exact eq.trans (blank e p _ hk)
    exact (kept x d).symm.trans (h _ hk)
  have ne : CubeLift.flip x j j ≠ pack e p j := by simp [eq]
  simpa only [inv] using rise e f p n ne


omit [DecidableEq I] in
lemma fixed_tail (x : Bits J) (j : J) (hj : j ∉ Set.range e)
    (ne : enlarge e f p (CubeLift.flip x j) ≤ enlarge e f p x) : x j = false := by
  by_contra u
  have n : ¬ inside e x := fun h => u (h _ hj)
  have d : x j ≠ pack e p j := by rw [blank _ _ _ hj]; exact u
  exact ne.not_gt (rise _ _ _ n d)

lemma original {x : Bits J} (hx : inside e x) (i : I) :
    enlarge e f p (CubeLift.flip x (e i)) = Fintype.card J + 1 + f (CubeLift.flip (project e x) i) := by
  rw [internal _ _ _ ((flip_inside e _ i).mpr hx), flip_project]

theorem cube [Fintype I] (hf : AbstractCube f) : AbstractCube (enlarge e f p) := by
  apply complete
  · intro x j
    by_cases u : inside e x
    · by_cases h : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := h
        rw [original _ _ _ u,internal _ _ _ u]
        exact fun eq => hf.1 _ _ (Nat.add_left_cancel eq)
      have v := u j h
      have y : ¬ inside e (CubeLift.flip x j) := by
        intro w
        have z := w j h
        simp [v] at z
      rw [internal _ _ _ u, outside_score _ _ _ y]
      have := card_le_univ (agree (CubeLift.flip x j) (pack e p))
      omega
    by_cases eq : x j = pack e p j
    · exact (fall _ _ _ u eq).ne
    exact (rise _ _ _ u eq).ne'
  intro x y both
  have tail (j : J) (hj : j ∉ Set.range e) : x j = y j := by
    by_contra d
    have u := both _ d
    exact d ((fixed_tail _ _ _ _ _ hj u.1).trans (fixed_tail _ _ _ _ _ hj u.2).symm)
  by_cases u : inside e x
  · have v : inside e y := fun j hj => (tail j hj).symm.trans (u j hj)
    have same : project e x = project e y := by
      apply only hf
      intro i d
      have z := both (e i) d
      rw [original _ _ _ u,internal _ _ _ u,original _ _ _ v,internal _ _ _ v] at z
      exact ⟨le_of_add_le_add_left z.1,le_of_add_le_add_left z.2⟩
    exact ((repack e x u).symm.trans (congrArg (pack e) same)).trans (repack e y v)
  have v : ¬ inside e y := fun h => u fun j hj => (tail j hj).trans (h j hj)
  funext j
  by_contra d
  obtain ⟨a,b⟩ := both j d
  have r : x j = pack e p j := by
    by_contra q
    exact a.not_gt (rise _ _ _ u q)
  exact b.not_gt (rise _ _ _ v (show y j ≠ pack e p j from fun w => d (r.trans w.symm)))

omit [DecidableEq I] in
theorem direct {x : Bits J} (h : ¬ inside e x) :
    jump (enlarge e f p) x = pack e p := by
  funext j
  by_cases u : x j = pack e p j
  · rw [jump,ite_eq_right (fall e f p h u).not_gt,u]
  rw [jump,ite_eq_left (rise e f p h u)]
  revert u
  cases x j <;> cases pack e p j <;> simp

theorem commute (y : Bits I) :
    jump (enlarge e f p) (pack e y) = pack e (jump f y) := by
  funext j
  have a := blank e y
  by_cases u : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := u
    have q : project e (pack e y) = y := funext (unpack e y)
    rw [jump,original e f p a,internal e f p a,q,unpack,unpack]
    simp [jump]
  have d : ¬ inside e (CubeLift.flip (pack e y) j) := by
    intro h
    have z := h j u
    simp [a j u] at z
  have small := card_le_univ (agree (CubeLift.flip (pack e y) j) (pack e p))
  rw [jump,outside_score _ _ _ d,internal _ _ _ a,a j u,blank e (jump f y) _ u]
  rw [ite_eq_right (by omega)]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma injective : Function.Injective (pack e) := by
  intro a b h
  funext i
  simpa only [unpack] using congrFun h (e i)

omit [DecidableEq I] [DecidableEq J] in
lemma few [Fintype I] (B : Finset (Bits J)) (h : ∀ x ∈ B, inside e x) :
    B.card ≤ 2^(Fintype.card I) := by
  classical
  have aux : B ⊆ univ.image (pack e) := fun x hx =>
    mem_image.mpr ⟨project e x,mem_univ _,repack e x (h x hx)⟩
  exact (card_le_card aux).trans (card_image_le.trans (by simp [Bits]))

end CubePad

/-!
# Antipodal iteration takes almost full exponential time

BottomAntipodal is the rule studied by Schurr and Szabó in
Jumping Doesn't Help in Abstract Cubes. We orient edges toward
larger values. Apart from an exponentially small exceptional set,
the trajectory has the same length and exceeds every fixed smaller
exponential base once the dimension is sufficiently large.
-/
namespace Antipodes

open CubeLift Splice CubePad BlockPath Filter Finset

def Long {J : Type} [DecidableEq J] (f : Bits J → ℕ) (m : ℕ) (x : Bits J) : Prop :=
  (∀ a b : ℕ, a < b → b ≤ m → (jump f)^[a] x ≠ (jump f)^[b] x) ∧
    (jump f)^[m+1] x = (jump f)^[m] x

lemma spread {I : Type} [DecidableEq I] [Fintype I] {m n k : ℕ}
    (hm : 0 < m) (budget : Fintype.card I + k ≤ n) (slow : Journey m I) :
    ∃ (f : Bits (Fin n) → ℕ) (E : Finset (Bits (Fin n))),
      AbstractCube f ∧ 2^k * E.card ≤ 2^n ∧ ∀ x ∉ E, Long f m x := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin n) by rw [Fintype.card_fin]; omega)
  obtain ⟨f,p,cube,path,moves,stop⟩ := slow
  let F := enlarge e f (p 0)
  let E := univ.filter (inside e)
  refine ⟨F,E,CubePad.cube _ _ _ cube,?_,?_⟩
  · have lim := few e E fun x hx => (mem_filter.mp hx).2
    calc
      _ ≤ 2^k * 2^(Fintype.card I) := Nat.mul_le_mul_left _ lim
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  intro x hx
  have away : ¬ inside e x := by simpa [E] using hx
  have step (t : ℕ) (ht : t < m) : (jump F)^[t+1] x = pack e (p t) := by
    induction t with
    | zero => exact direct _ _ _ away
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih (by omega),show F = _ from rfl,commute,moves t ht]
  constructor
  · rintro (_|a) (_|b) h u
    · omega
    · rw [Function.iterate_zero_apply,step b u]
      exact fun z => away (z.symm ▸ blank e (p b))
    · omega
    rw [step a (by omega),step b u]
    exact fun z => path a b (by omega) u (CubePad.injective _ z)
  have z : (jump F)^[m] x = pack e (p (m-1)) := by
    simpa [Nat.sub_add_cancel hm] using step (m-1) (by omega)
  rw [Function.iterate_succ_apply',z]
  exact (commute e f _ _).trans (congrArg (pack e) stop)

private lemma central (r : ℕ) : 2^r ≤ (r+1) * r.choose (r/2) := by
  rw [← Nat.sum_range_choose]
  simpa using sum_le_sum (s := range (r+1)) (fun i _ => Nat.choose_le_middle i r)

lemma pay (h : ℕ) : ∀ᶠ k : ℕ in atTop,
    (k+1)^(h+1) * ((k+1)*2^(h+1))^2 ≤ k.choose (k/2) := by
  let C : ℕ := 2^(h+4) * (2^(h+1))^2
  have pos : (0:ℝ) < C := by unfold C; positivity
  have t := tendsto_pow_const_div_const_pow_of_one_lt (h+4) (by norm_num : (1:ℝ) < 2)
  filter_upwards [t.eventually (gt_mem_nhds (show (0:ℝ) < (C:ℝ)⁻¹ by positivity)),
    eventually_ge_atTop 1] with k lim hk
  change (k:ℝ)^(h+4) / 2^k < (C:ℝ)⁻¹ at lim
  have small : C * k^(h+4) < 2^k := by
    have h₁ := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).mp lim
    have h₂ : (C:ℝ) * (k:ℝ)^(h+4) < 2^k := (lt_inv_mul_iff₀ pos).mp h₁
    exact_mod_cast h₂
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
  calc
    _ = (k+1)^(h+4) * (2^(h+1))^2 := by ring
    _ ≤ (2*k)^(h+4) * (2^(h+1))^2 := by gcongr; omega
    _ = C * k^(h+4) := by unfold C; rw [mul_pow]; ring
    _ ≤ _ := small.le.trans (central k)


theorem near_full {b : ℝ} (lo : 1 < b) (hi : b < 2) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (f : Bits (Fin n) → ℕ)
      (E : Finset (Bits (Fin n))), b^n < (m:ℝ) ∧ AbstractCube f ∧
        2^(n/d) * E.card ≤ 2^n ∧ ∀ x ∉ E, Long f m x := by
  have zero : 0 < b := by linarith
  have lim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div zero).mpr hi)
  obtain ⟨h,hb⟩ := (lim.eventually (eventually_gt_atTop (b^5))).exists
  change b^5 < (2/b)^h at hb
  rw [div_pow,lt_div_iff₀ (by positivity),mul_comm,← pow_add] at hb
  let d := h+4
  have pd : 0 < d := by omega
  refine ⟨d,pd,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 (pay h)
  filter_upwards [eventually_ge_atTop ((K+d)*d)] with n hn
  let k := n/d
  have hk : K+d ≤ k := (Nat.le_div_iff_mul_le pd).mpr hn
  have size := hK k (by omega)
  have budget : Fintype.card (Index (Place h k) k) + n/d ≤ n := by
    simp only [Index,Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool]
    apply le_trans _ (Nat.div_mul_le_self n d)
    change (h+1)*k+2*k+k ≤ k*(h+4)
    exact le_of_eq (by ring)
  have top : n ≤ (h+5)*k := by
    have lt : n < (k+1)*d := (Nat.div_lt_iff_lt_mul pd).mp (Nat.lt_succ_self _)
    have e : (k+1)*d + k = (h+5)*k + d := by unfold d; ring
    omega
  obtain ⟨f,E,hf,small,s⟩ := spread (by positivity) budget
    (Gray.many h k k (by omega) (by omega) size)
  refine ⟨2^(h*k),f,E,?_,hf,small,s⟩
  calc
    b^n ≤ b^((h+5)*k) := pow_le_pow_right₀ lo.le top
    _ = (b^(h+5))^k := pow_mul _ _ _
    _ < ((2:ℝ)^h)^k := pow_lt_pow_left₀ hb (by positivity) (by omega)
    _ = _ := by rw [← pow_mul]; norm_cast

end Antipodes

theorem Conjectures.AiFoundations.AntipodalJumps : (by
  classical
  exact
    ∀ b : ℝ, 1 < b → b < 2 → ∃ d : ℕ, 1 ≤ d ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∃ (m : ℕ) (f : (Fin n → Bool) → ℕ) (E : Finset (Fin n → Bool)),
        let flip := fun (p : Fin n → Bool) (i : Fin n) => Function.update p i (!(p i))
        let move := fun (p : Fin n → Bool) (i : Fin n) =>
          if f p < f (flip p i) then !(p i) else p i
        b^n < (m : ℝ) ∧
          ((∀ p i, f (flip p i) ≠ f p) ∧
            ∀ (base : Fin n → Bool) (free : Finset (Fin n)), ∃! p : Fin n → Bool,
              (∀ i, i ∉ free → p i = base i) ∧ ∀ i ∈ free, f (flip p i) ≤ f p) ∧
          2^(n/d) * E.card ≤ 2^n ∧ ∀ x ∉ E,
            (∀ a c : ℕ, a < c → c ≤ m → move^[a] x ≠ move^[c] x) ∧
            move^[m+1] x = move^[m] x) := by
  intro b lo hi
  exact Antipodes.near_full lo hi
