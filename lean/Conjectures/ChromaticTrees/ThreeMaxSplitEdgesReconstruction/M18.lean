import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M04
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M07
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M12
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M13
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M15
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M17
import Mathlib.Algebra.Module.LinearMap.Rat

noncomputable section

-- === StanleyM3.Path.Positions ===
section
/-! Actual positions, including position zero. The uniqueness and nesting
arguments require only that the lower orders add up to at least the ambient order. -/
namespace StanleyM3.Path
open RTree Centroid
open scoped Classical

variable {x y z w : RTree} {p q : List RTree} {i j k d : ℕ}

def Present (x : RTree) (j : ℕ) : Prop :=
  ∃ p : List RTree, ∃ y : RTree, span p = j ∧ plug p y = x

def route (x : RTree) (j : ℕ) : List RTree :=
  if h : Present x j then h.choose else []

def lower (x : RTree) (j : ℕ) : RTree :=
  if h : Present x j then h.choose_spec.choose else x

def upper (x : RTree) (j : ℕ) : RTree := upperPath (route x j)

theorem Present.spec (h : Present x j) : span (route x j) = j ∧ plug (route x j) (lower x j) = x := by
  rw [route, lower, dite_eq_left h, dite_eq_left h]
  exact h.choose_spec.choose_spec

theorem Present.add_order (h : Present x j) : j + (lower x j).order = x.order := by
  have e := congrArg order h.spec.2
  rwa [order_plug, h.spec.1] at e

theorem Present.lt_order (h : Present x j) : j < x.order :=
  (Nat.lt_add_of_pos_right (lower x j).order_pos).trans_eq h.add_order

theorem Present.nonempty (h : Present x j) (hj : 0 < j) : route x j ≠ [] :=
  mt (zero_iff _).mpr (h.spec.1.trans_ne hj.ne')

theorem Present.upper_order (h : Present x j) (hj : 0 < j) : (upper x j).order = j :=
  (order_upper (h.nonempty hj)).trans h.spec.1

theorem Present.lower_mem (h : Present x j) (hj : 0 < j) :
    lower x j ∈ descendants x := by
  have hm := plugged_descendant (h.nonempty hj) (lower x j)
  rwa [h.spec.2] at hm

theorem present_zero (x : RTree) : Present x 0 := ⟨[], x, rfl, rfl⟩

@[simp] theorem route_zero (x : RTree) : route x 0 = [] :=
  (zero_iff _).mp (present_zero x).spec.1

@[simp] theorem lower_zero (x : RTree) : lower x 0 = x := by
  have h := (present_zero x).spec.2
  rwa [route_zero, plug] at h

theorem present_iff (hj : 0 < j) : Present x j ↔ 0 < number x (x.order - j) := by
  constructor
  · intro h
    have := h.add_order
    exact number_pos.mpr ⟨_, h.lower_mem hj, by omega⟩
  intro hn
  obtain ⟨y, hy, ho⟩ := number_pos.mp hn
  obtain ⟨p, _, hp⟩ := of_descendant hy
  have hh := congrArg order hp
  rw [order_plug] at hh
  have := y.order_pos
  exact ⟨p, y, by omega, hp⟩

theorem indicator (x : RTree) (hj : 0 < j) (hb : 2 * j ≤ x.order) :
    number x (x.order - j) = if Present x j then 1 else 0 := by
  have := at_most_one (x := x) (j := x.order - j) (by omega)
  split
  · next h =>
    have hp := (present_iff hj).mp h
    omega
  · next h =>
    have hp := mt (present_iff hj).mpr h
    omega

theorem identify (hb : 2 * j ≤ x.order) (hs : span p = j) (he : plug p y = x) :
    route x j = p ∧ lower x j = y := by
  have h : Present x j := ⟨p, y, hs, he⟩
  have hl : (plug (route x j) (lower x j)).order ≤ 2 * (lower x j).order := by
    rw [h.spec.2]
    have := h.add_order
    omega
  exact same_position (h.spec.2.trans he.symm) hl (h.spec.1.trans hs.symm)

theorem nested_positions (hi : Present x i) (hj : Present x j)
    (hij : i ≤ j) (hb : i + j ≤ x.order) :
    ∃ r, route x j = route x i ++ r ∧ lower x i = plug r (lower x j) ∧ span r = j - i := by
  have hi' := hi.add_order
  have hj' := hj.add_order
  obtain ⟨r, hr, hl⟩ := chain (hi.spec.2.trans hj.spec.2.symm)
    (by rw [hi.spec.2]; omega) (by omega)
  have h := hj.spec.1
  rw [hr, span_append, hi.spec.1] at h
  exact ⟨r, hr, hl, by omega⟩

theorem ordered_descendant (hi : Present x i) (hj : Present x j)
    (hij : i < j) (hb : i + j ≤ x.order) :
    lower x j ∈ descendants (lower x i) := by
  obtain ⟨r, _, hl, hr⟩ := nested_positions hi hj hij.le hb
  rw [hl]
  exact plugged_descendant (mt (zero_iff _).mpr (by omega)) _

def Consecutive (x : RTree) (i j : ℕ) : Prop :=
  Present x i ∧ Present x j ∧ i < j ∧ ∀ d, i < d → d < j → ¬ Present x d

theorem prefix_present (hp : Present x i) (he : lower x i = plug q y) :
    Present x (i + span q) :=
  ⟨route x i ++ q, y, by rw [span_append, hp.spec.1], by rw [plug_append, ← he, hp.spec.2]⟩

theorem segment (h : Consecutive x i j) (hb : i + j ≤ x.order) :
    ∃ w, route x j = route x i ++ [w] ∧ lower x i = link w (lower x j) ∧
      w.order = j - i ∧ upper x j = plug (route x i) w := by
  obtain ⟨hi, hj, hij, hnone⟩ := h
  obtain ⟨r, hr, hl, hs⟩ := nested_positions hi hj hij.le hb
  cases r with
  | nil => rw [span] at hs; omega
  | cons w r =>
    rw [span] at hs
    have h0 : r = [] := by
      by_contra hn
      have hr' := span_pos hn
      have hw := w.order_pos
      have hh : lower x i = plug [w] (plug r (lower x j)) := hl
      have hp := prefix_present hi hh
      rw [span, span, add_zero] at hp
      exact hnone _ (by omega) (by omega) hp
    subst r
    rw [span, add_zero] at hs
    exact ⟨w, hr, hl, hs, by rw [upper, hr, upper_snoc]⟩

theorem consecutive_child (h : Consecutive x i j) (hb : i + j ≤ x.order) :
    lower x j ∈ (lower x i).children := by
  obtain ⟨w, _, he, _⟩ := segment h hb
  rw [he, children_link]
  exact Multiset.mem_cons_self ..

/-- The common positions corollary, stated for a pair of columns.
The single-edge table is the only comparison input. -/
theorem positions (ho : x.order = y.order)
    (hn : ∀ k, 0 < k → k < x.order → number x k = number y k) :
    (∀ j, 2 * j < x.order → (Present x j ↔ Present y j)) ∧
    (∀ j, 0 < j → 2 * j < x.order →
      number x (x.order - j) = if Present x j then 1 else 0) ∧
    (∀ i j, Present x i → Present x j → i < j → 2 * j < x.order →
      lower x j ∈ descendants (lower x i)) ∧
    (∀ i j, Consecutive x i j → 2 * j < x.order → lower x j ∈ (lower x i).children) ∧
    (∀ k, 0 < k → k < x.order →
      (layer x.P k).coeff (Finsupp.single k 1) = (layer y.P k).coeff (Finsupp.single k 1)) := by
  refine ⟨?_, fun _ hp hb => indicator x hp hb.le,
    fun _ _ hi hj hij hb => ordered_descendant hi hj hij (by omega),
    fun _ _ h hb => consecutive_child h (by have := h.2.2.1; omega),
    fun k hk hk' => common_layer_number (hn k hk hk')⟩
  intro j hb
  by_cases h0 : j = 0
  · subst j
    exact iff_of_true (present_zero _) (present_zero _)
  have hp := Nat.pos_of_ne_zero h0
  rw [present_iff hp, present_iff hp, hn _ (by omega) (by omega), ho]

end StanleyM3.Path
end

-- === StanleyM3.Path.Recovery ===
section
/-! Recovery from the ordered upper trees. Removing a known frame is
injective even if several of its children coincide with the path child. -/
namespace StanleyM3.Path
open RTree
open scoped Classical

variable {x y z w : RTree} {i j k d L : ℕ}

theorem previous (hj : Present x j) (hp : 0 < j) : ∃ i, Consecutive x i j := by
  let S := (Finset.range j).filter (Present x)
  have h : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, present_zero x⟩⟩
  have hh := Finset.mem_filter.mp (S.max'_mem h)
  exact ⟨S.max' h, hh.2, hj, Finset.mem_range.mp hh.1, fun d hd hd' h' =>
    hd.not_ge (Finset.le_max' S d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd', h'⟩))⟩

structure SameThrough (x y : RTree) (L : ℕ) : Prop where
  order : x.order = y.order
  present : ∀ j ≤ L, Present x j ↔ Present y j
  upper : ∀ j ≤ L, 0 < j → Present x j → Path.upper x j = Path.upper y j

theorem SameThrough.symm (h : SameThrough x y L) : SameThrough y x L :=
  ⟨h.order.symm, fun j hj => (h.present j hj).symm, fun j hj hp hy =>
    (h.upper j hj hp ((h.present j hj).mpr hy)).symm⟩

theorem SameThrough.mono (h : SameThrough x y L) (hk : k ≤ L) : SameThrough x y k :=
  ⟨h.order, fun j hj => h.present j (hj.trans hk), fun j hj => h.upper j (hj.trans hk)⟩

theorem SameThrough.consecutive (h : SameThrough x y L) (hj : j ≤ L)
    (hc : Consecutive x i j) : Consecutive y i j := by
  obtain ⟨hi, hp, hij, hn⟩ := hc
  exact ⟨(h.present i (hij.le.trans hj)).mp hi, (h.present j hj).mp hp, hij,
    fun d hd hd' => mt (h.present d (hd'.le.trans hj)).mpr (hn d hd hd')⟩

/-- The ordered upper types recover the entire sequence of segments. -/
theorem SameThrough.route_eq (h : SameThrough x y L) (hj : j ≤ L) (hb : 2*j ≤ x.order) :
    route x j = route y j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hp : Present x j
    · by_cases h0 : j = 0
      · simp [h0]
      have hj' := Nat.pos_of_ne_zero h0
      obtain ⟨i, hc⟩ := previous hp hj'
      have hij := hc.2.2.1
      obtain ⟨w, hw, _, _, h1⟩ := segment hc (by omega)
      obtain ⟨z, hz, _, _, h2⟩ := segment (h.consecutive hj hc) (by rw [← h.order]; omega)
      have hr := ih i hij (by omega) (by omega)
      have e := h.upper j hj hj' hp
      rw [h1, h2, hr] at e
      rw [hw, hz, hr, plug_injective _ e]
    · have hn : ¬ Present y j := mt (h.present j hj).mpr hp
      simp [route, hp, hn]

theorem exists_large_child (h : Present x d) (hp : 0 < d) :
    ∃ z ∈ x.children, x.order ≤ d + z.order := by
  obtain ⟨p, y, hs, rfl⟩ := h
  cases p with
  | nil => simp [span] at hs; omega
  | cons w p =>
    refine ⟨plug p y, by simp [plug], ?_⟩
    rw [span] at hs
    rw [plug, order_link]
    omega

theorem at_link (w y : RTree) : Present (link w y) w.order :=
  ⟨[w], y, by simp [span], rfl⟩

theorem link_identify (hw : w.order ≤ y.order) :
    route (link w y) w.order = [w] ∧ lower (link w y) w.order = y :=
  identify (by rw [order_link]; omega) (by simp [span]) rfl

theorem upper_first (hw : w.order ≤ y.order) : upper (link w y) w.order = w := by
  rw [upper, (link_identify hw).1]
  simp [upperPath]

theorem lift_position (w : RTree) (h : Present y d) : Present (link w y) (w.order + d) :=
  ⟨w :: route y d, lower y d, by rw [span, h.spec.1], by rw [plug, h.spec.2]⟩

theorem descend_position (h : Present (link w y) j) (hj : 0 < j)
    (hb : 2*j ≤ (link w y).order) (hw : w.order ≤ y.order) :
    w.order ≤ j ∧ Present y (j - w.order) := by
  obtain ⟨p, z, hs, he⟩ := h
  cases p with
  | nil => simp [span] at hs; omega
  | cons u p =>
    rw [span] at hs
    rw [plug] at he
    rw [order_link] at hb
    have h' := congrArg order he
    rw [order_link, order_link, order_plug] at h'
    obtain ⟨hz, rfl⟩ := large_link_eq he (by rw [order_link, order_plug]; omega)
    exact ⟨by omega, p, z, by omega, hz⟩

theorem shift_present (hb : 2*(w.order+d) ≤ (link w y).order) :
    Present (link w y) (w.order+d) ↔ Present y d := by
  refine ⟨fun h => ?_, lift_position _⟩
  have hw := w.order_pos
  have hh := descend_position h (by omega) hb (by rw [order_link] at hb; omega)
  rw [Nat.add_sub_cancel_left] at hh
  exact hh.2

theorem shift_identify (hb : 2*(w.order+d) ≤ (link w y).order) (h : Present y d) :
    route (link w y) (w.order+d) = w :: route y d ∧
      lower (link w y) (w.order+d) = lower y d :=
  identify hb (by rw [span, h.spec.1]) (by rw [plug, h.spec.2])

theorem upper_shift (hb : 2*(w.order+d) ≤ (link w y).order)
    (hd : 0 < d) (h : Present y d) :
    upper (link w y) (w.order+d) = link w (upper y d) := by
  rw [upper, (shift_identify hb h).1, upperPath, ite_eq_right (h.nonempty hd)]
  rfl

end StanleyM3.Path
end

-- === StanleyM3.Path.Truncation ===
section
/-! The product along a path omits every path child. Rebuilding above a
given last segment is an explicit rational linear map on its polynomial. -/
namespace StanleyM3.Path
open RTree M3 Polynomial

variable {x y z w : RTree} {p q : List RTree} {i j k d L : ℕ}

def off : List RTree → R
  | [] => 1
  | w :: p => w.P * off p

def product (x : RTree) (j : ℕ) := off (route x j)

theorem off_append (p q : List RTree) : off (p ++ q) = off p * off q := by
  induction p <;> simp [off, *, mul_assoc]

theorem off_zero (p : List RTree) : layer (off p) 0 = 1 := by
  induction p with
  | nil => simp [off, layer]
  | cons w p ih =>
    rw [off, layer, map_mul, coeff_mul]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    change layer w.P 0 * layer (off p) 0 = _
    rw [P_zero, ih, one_mul]

theorem off_start (p : List RTree) : Starts 0 (off p) :=
  starts_zero.mpr (by rw [off_zero]; exact one_ne_zero)

theorem product_zero (x : RTree) (j : ℕ) : layer (product x j) 0 = 1 :=
  off_zero _

theorem SameThrough.product_eq (h : SameThrough x y L) (hj : j ≤ L) (hb : 2*j ≤ x.order) :
    product x j = product y j := by rw [product, product, h.route_eq hj hb]

theorem truncate_Q (x : RTree) : Agree x.order x.Q x.P := by
  intro i hi
  rw [layer, wt_Q, coeff_add, coeff_C_mul_X_pow, ite_eq_right hi.ne, add_zero]
  rfl

/-- Keeping all the path edges is valid through every weight below
the order of the subtree at the bottom of the path. -/
theorem truncate_path (p : List RTree) (x : RTree) :
    Agree x.order (plug p x).P (off p * x.P) := by
  induction p with
  | nil => simp [plug, off, Agree.refl]
  | cons w p ih =>
    have h := (truncate_Q (plug p x)).mono (show x.order ≤ (plug p x).order by
      rw [order_plug]; omega)
    rw [plug, P_link, off, mul_assoc]
    exact (Agree.refl _ _).mul (h.trans ih)

theorem remove_path (h : Present x j) :
    Agree (x.order - j) x.P (product x j * (lower x j).P) := by
  have ht := truncate_path (route x j) (lower x j)
  rw [h.spec.2] at ht
  have := h.add_order
  exact ht.mono (by omega)

/-- Equation (correctpath), with the segment and its attachment point. -/
theorem correctpath (hc : Consecutive x i j) (hb : i + j ≤ x.order) :
    ∃ w, lower x i = link w (lower x j) ∧ w.order = j-i ∧
      upper x j = plug (route x i) w ∧
      Agree (j-i) (upper x j).P (product x i * w.P) ∧ layer (product x i) 0 = 1 := by
  obtain ⟨w, _, hw, ho, he⟩ := segment hc hb
  exact ⟨w, hw, ho, he, by rw [he, ← ho]; exact truncate_path _ _, product_zero ..⟩

theorem same_prefix (p : List RTree) (ho : x.order = y.order) (hk : k ≤ x.order) :
    Agree k (plug p x).P (plug p y).P ↔ Agree k x.P y.P := by
  have hx := (truncate_path p x).mono hk
  have hy := (truncate_path p y).mono (hk.trans_eq ho)
  constructor
  · intro h
    have he := (hx.symm.trans h).trans hy
    rw [mul_comm (off p), mul_comm (off p)] at he
    exact he.cancel (off_start _)
  intro h
  exact (hx.trans ((Agree.refl _ _).mul h)).trans hy.symm

theorem restore_segment (p : List RTree) (ho : x.order = y.order)
    (he : Agree x.order (plug p x).P (plug p y).P) : x = y :=
  P_injective (((same_prefix p ho le_rfl).mp he).eq_of_bound x.P_degree
    (y.P_degree.trans_eq ho.symm))

/-- One upward step, when the current lower tree has order n. -/
def raiseMap (w : RTree) (n : ℕ) : R →+ R where
  toFun f := w.P * (f + complete n f)
  map_zero' := by simp [complete, layer]
  map_add' f g := by
    have he : complete n (f+g) = complete n f + complete n g := by
      simp [complete, layer, mul_add, Finset.sum_add_distrib]
    rw [he]
    ring

def rebuild : List RTree → ℕ → R →+ R
  | [], _ => AddMonoidHom.id _
  | w :: p, n => (raiseMap w (span p + n)).comp (rebuild p n)

def returnMap (p : List RTree) (n : ℕ) : R →ₗ[ℚ] R := (rebuild p n).toRatLinearMap

theorem rebuild_P (p : List RTree) (x : RTree) :
    rebuild p x.order x.P = (plug p x).P := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    rw [rebuild, AddMonoidHom.comp_apply, ih, plug, P_link, Q_eq, U, order_plug]
    rfl

theorem return_P (p : List RTree) (x : RTree) :
    returnMap p x.order x.P = (plug p x).P := rebuild_P p x

theorem return_layers (p : List RTree) (x : RTree) :
    (plug p x).P = ∑ i ∈ Finset.range x.order, returnMap p x.order (layer x.P i) := by
  rw [← map_sum, ← StanleyM3.expand x.P_degree, return_P]

theorem return_upper (hc : Consecutive x i j) (hb : i + j ≤ x.order) :
    ∃ w, lower x i = link w (lower x j) ∧ w.order = j-i ∧
      (upper x j).P = returnMap (route x i) (j-i) w.P := by
  obtain ⟨w, _, hw, ho, he⟩ := segment hc hb
  exact ⟨w, hw, ho, by rw [← ho, return_P, he]⟩

end StanleyM3.Path
end

-- === StanleyM3.Path.Marked ===
section
/-! A marked large component has a unique highest vertex. The derivative
of the omitted polynomial records the upper tree with its root omitted.
Completion then restores precisely the root factor of the upper tree. -/
namespace StanleyM3.Path
open RTree Finset Polynomial
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical

variable {x y z w : RTree} {i j k d b : ℕ}

/-- The coefficient of the mark of size a-j in a branch of order a. -/
def E (x : RTree) (j : ℕ) : R := pderiv (x.order-j) x.Q

def piece (f : RTree → R) (x : RTree) (j d : ℕ) : R :=
  if Present x d then f (upper x d) * layer (lower x d).P (j-d) else 0

def column (f : RTree → R) (x : RTree) (j : ℕ) : R :=
  ∑ d ∈ Icc 1 j, piece f x j d

theorem trim_sum (f : ℕ → R) (hp : 0 < b) (hb : b ≤ j)
    (hz : ∀ d, 0 < d → d < b → f d = 0) :
    ∑ d ∈ Icc 1 j, f d = f b + ∑ i ∈ Icc 1 (j-b), f (b+i) := by
  have hs : Icc b j ⊆ Icc 1 j :=
    fun _ h => mem_Icc.mpr ⟨hp.trans_le (mem_Icc.mp h).1, (mem_Icc.mp h).2⟩
  have he : ∑ d ∈ Icc b j, f d = ∑ d ∈ Icc 1 j, f d := by
    apply sum_subset hs
    intro d hd h
    obtain ⟨hp', hj⟩ := mem_Icc.mp hd
    exact hz d hp' (lt_of_not_ge (fun h' => h (mem_Icc.mpr ⟨h', hj⟩)))
  rw [← he, ← add_sum_erase _ f (mem_Icc.mpr ⟨le_rfl, hb⟩)]
  congr 1
  symm
  refine sum_bij (fun i _ => b+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro i _ k _ he
    exact Nat.add_left_cancel he
  intro d hd
  obtain ⟨hne, h⟩ := mem_erase.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact ⟨d-b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

theorem piece_shift (hw : w.order ≤ j) (hb : 2*j ≤ (link w y).order)
    (hp : 0 < i) (hi : i ≤ j-w.order) :
    piece P (link w y) j (w.order+i) = w.P * piece Q y (j-w.order) i := by
  have h : 2*(w.order+i) ≤ (link w y).order := by omega
  unfold piece
  by_cases he : Present y i
  · rw [ite_eq_left (lift_position w he), ite_eq_left he, upper_shift h hp he, P_link,
      (shift_identify h he).2, mul_assoc, Nat.sub_sub]
  rw [ite_eq_right (mt (shift_present h).mp he), ite_eq_right he, mul_zero]

theorem step_column (hw : w.order ≤ j) (hb : 2*j ≤ (link w y).order) :
    column P (link w y) j = w.P * (layer y.P (j-w.order) + column Q y (j-w.order)) := by
  have hwy : w.order ≤ y.order := by rw [order_link] at hb; omega
  rw [column, trim_sum _ w.order_pos hw, mul_add, column, mul_sum]
  · congr 1
    · rw [piece, ite_eq_left (at_link ..), upper_first hwy, (link_identify hwy).2]
    exact sum_congr rfl fun _ hi => piece_shift hw hb (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  intro d hp hd
  have hn : ¬Present (link w y) d := fun h =>
    hd.not_ge (descend_position h hp (by omega) hwy).1
  rw [piece, ite_eq_right hn]

theorem layer_product_pure (f : R) {g : R} (hg : Pure i g) (k : ℕ) :
    layer (f*g) k = if i ≤ k then layer f (k-i) * g else 0 := by
  unfold Pure at hg
  simp only [layer, map_mul, hg, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]

theorem complete_product (f : R) {g : R} (hg : Pure i g) (h : i ≤ j) :
    complete j (f*g) = complete (j-i) f * g := by
  rw [complete, ← sum_range_add_sum_Ico _ h, sum_Ico_eq_sum_range]
  have hz : ∑ k ∈ range i, p (j-k) * layer (f*g) k = 0 := by
    exact sum_eq_zero fun k hk => by
      rw [layer_product_pure _ hg, ite_eq_right (not_le_of_gt (mem_range.mp hk)), mul_zero]
  rw [hz, zero_add, complete, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [layer_product_pure _ hg, ite_eq_left (by omega), Nat.add_sub_cancel_left,
    Nat.sub_sub, mul_assoc]

theorem complete_sum {α : Type} (s : Finset α) (j : ℕ) (f : α → R) :
    complete j (∑ i ∈ s, f i) = ∑ i ∈ s, complete j (f i) := by
  simp only [complete, layer, map_sum, finsetSum_coeff, mul_sum]
  rw [sum_comm]

theorem restore_piece (hd : 0 < d) (hdj : d ≤ j) :
    piece P x j d + complete j (piece P x j d) = piece Q x j d := by
  unfold piece
  by_cases h : Present x d
  · rw [ite_eq_left h, ite_eq_left h, complete_product _ (layer_pure ..) (Nat.sub_le _ _),
      Nat.sub_sub_self hdj, Q_eq, U, h.upper_order hd, add_mul]
  simp [h, complete, layer]

theorem restore_column (x : RTree) (j : ℕ) :
    column P x j + complete j (column P x j) = column Q x j := by
  rw [column, complete_sum, ← sum_add_distrib, column]
  exact sum_congr rfl fun _ h => restore_piece (mem_Icc.mp h).1 (mem_Icc.mp h).2

theorem restore_mark (hj : j < x.order)
    (h : pderiv (x.order-j) x.P = column P x j) :
    E x j = layer x.P j + column Q x j := by
  rw [E, Connected.pderiv_Q x hj, h, add_assoc, restore_column]

theorem empty_column (f : RTree → R) (h : ∀ y ∈ x.children, y.order < x.order-j) :
    column f x j = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hp, hl⟩ := mem_Icc.mp hd
  have hn : ¬Present x d := by
    intro h'
    obtain ⟨y, hy, he⟩ := exists_large_child h' hp
    have := h y hy
    omega
  rw [piece, ite_eq_right hn]

/-- Equation (highest). No separate choice of an embedding or of an
enumeration of sibling subtrees enters the formula. -/
theorem highest (x : RTree) (hj : 2*j < x.order) :
    pderiv (x.order-j) x.P = column P x j := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    by_cases h : ∀ y ∈ x.children, y.order < x.order-j
    · rw [Connected.pderiv_P h, empty_column _ h]
    push Not at h
    obtain ⟨y, hy, ht⟩ := h
    obtain ⟨w, rfl⟩ := link_of_child hy
    rw [order_link] at hj ht
    have hp := w.order_pos
    have hw : w.order ≤ j := by omega
    have hsmall := ih (j-w.order) (by omega) y (by omega)
    have hE := restore_mark (by omega) hsmall
    have hlow : pderiv ((link w y).order-j) w.P = 0 :=
      Connected.pderiv_of_degree (w.P_degree.trans (by rw [order_link]; omega))
    rw [P_link, pderiv_mul, hlow, zero_mul, zero_add, step_column hw (by rw [order_link]; omega),
      ← hE, E, order_link, show w.order + y.order - j = y.order - (j-w.order) by omega]

theorem marked_lower (x : RTree) (hj : 2*j < x.order) :
    E x j = layer x.P j + ∑ d ∈ Icc 1 j, piece Q x j d :=
  restore_mark (by omega) (highest x hj)

@[simp] theorem E_zero (x : RTree) : E x 0 = 1 := by
  rw [marked_lower x (by simpa using x.order_pos), P_zero]
  simp

end StanleyM3.Path
end

-- === StanleyM3.Path.Division ===
section
/-! Coefficients of the formal quotient by an off-path product.
Only indices up to the requested weight enter the finite formula. -/
namespace StanleyM3.Path
open RTree M3 Finset HFT.Profiles
open scoped Classical

variable {x y : RTree} {f g c : R} {i j d n L : ℕ}

def invLayer (c : R) (i : ℕ) : R := invSeq (layer c) i

def quotient (f c : R) (i : ℕ) : R :=
  ∑ h ∈ range (i+1), invLayer c (i-h) * layer f h

theorem invLayer_pure (c : R) (i : ℕ) : Pure i (invLayer c i) :=
  inv_pure _ (layer_pure c) i

theorem invLayer_zero (c : R) : invLayer c 0 = 1 := by
  rw [invLayer, inv_rec, ite_eq_left rfl]

theorem quotient_zero (x : RTree) (c : R) : quotient x.P c 0 = 1 := by
  simp [quotient, invLayer_zero, P_zero]

theorem quotient_congr (h : Agree n f g) (c : R) (hi : i < n) :
    quotient f c i = quotient g c i := by
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [h k (by omega)]

theorem quotient_series (f c : R) (i : ℕ) :
    quotient f c i = PowerSeries.coeff i
      ((wt f : PowerSeries R) * (wt c : PowerSeries R).invOfUnit 1) := by
  have h : PowerSeries.mk (layer c) = (wt c : PowerSeries R) := by
    ext n
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
    rfl
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k _
  rw [invLayer, invSeq, h, Polynomial.coeff_coe, mul_comm]
  rfl

theorem quotient_mul (f : R) (hc : layer c 0 = 1) (i : ℕ) :
    quotient (c * f) c i = layer f i := by
  have h : PowerSeries.constantCoeff (wt c : PowerSeries R) = ↑(1 : Rˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hc
  rw [quotient_series, mul_comm c, map_mul wt, Polynomial.coe_mul, mul_assoc,
    PowerSeries.mul_invOfUnit _ _ h, mul_one, Polynomial.coeff_coe]
  rfl

theorem divide_path (hd : Present x d) (hi : i < x.order - d) :
    quotient x.P (product x d) i = layer (lower x d).P i :=
  (quotient_congr (remove_path hd) _ hi).trans (quotient_mul _ (product_zero ..) _)

def term (x : RTree) (j d : ℕ) : R :=
  if Present x d then (upper x d).Q * quotient x.P (product x d) (j-d) else 0

theorem term_eq_piece (hd : d ≤ j) (hj : j < x.order) :
    term x j d = piece Q x j d := by
  rw [term, piece]
  split
  · next h => rw [divide_path h (by omega)]
  rfl

/-- The marked coefficient is the original layer plus the contributions
of the earlier and current positions, omitting the absent positions. -/
theorem markpath (x : RTree) (hj : 2*j < x.order) :
    E x j = layer x.P j + ∑ d ∈ Icc 1 j, term x j d := by
  rw [marked_lower x hj]
  congr 1
  exact sum_congr rfl fun _ hd => (term_eq_piece (mem_Icc.mp hd).2 (by omega)).symm

theorem current_term (x : RTree) (j : ℕ) :
    term x j j = if Present x j then (upper x j).Q else 0 := by
  simp [term, quotient_zero]

theorem SameThrough.term_eq (h : SameThrough x y L)
    (hd : d ≤ L) (hp : 0 < d) (hdj : d ≤ j) (hb : 2*d ≤ x.order) (he : Agree j x.P y.P) :
    term x j d = term y j d := by
  by_cases hx : Present x d
  · rw [term, term, ite_eq_left hx, ite_eq_left ((h.present d hd).mp hx),
      h.upper d hd hp hx, h.product_eq hd hb, quotient_congr he _ (by omega)]
  rw [term, term, ite_eq_right hx, ite_eq_right (mt (h.present d hd).mpr hx)]

def earlier (x : RTree) (j : ℕ) : R := ∑ d ∈ Ico 1 j, term x j d

theorem firstmark (x : RTree) (hp : 0 < j) (hj : 2*j < x.order) :
    E x j = earlier x j + layer x.P j + if Present x j then (upper x j).Q else 0 := by
  rw [markpath x hj, ← add_sum_erase _ _ (mem_Icc.mpr ⟨hp, le_rfl⟩), current_term]
  have hs : (Icc 1 j).erase j = Ico 1 j := by
    ext d
    rw [mem_erase, mem_Icc, mem_Ico]
    omega
  rw [hs, earlier]
  ring

theorem SameThrough.earlier_eq (h : SameThrough x y (j-1))
    (hj : 2*j < x.order) (he : Agree j x.P y.P) : earlier x j = earlier y j := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp, hl⟩ := mem_Ico.mp hd
  exact h.term_eq (by omega) hp hl.le (by omega) he

end StanleyM3.Path
end

-- === StanleyM3.Path.Convolution ===
section
/-! The kernel of the marked-coefficient convolution. The support and
upper-type data through L determine one common kernel through L. -/
namespace StanleyM3.Path
open RTree Finset Polynomial
open scoped Classical

variable {x y : RTree} {j d l L : ℕ}

def summand (x : RTree) (l d : ℕ) : R :=
  if Present x d then (upper x d).Q * invLayer (product x d) (l-d) else 0

def K (x : RTree) (l : ℕ) : R :=
  (if l = 0 then 1 else 0) + ∑ d ∈ Icc 1 l, summand x l d

@[simp] theorem K_zero (x : RTree) : K x 0 = 1 := by simp [K]

theorem K_pos (x : RTree) (hl : 0 < l) :
    K x l = ∑ d ∈ Icc 1 l, summand x l d := by rw [K, ite_eq_right hl.ne', zero_add]

theorem SameThrough.K_eq (h : SameThrough x y L) (hl : l ≤ L) (hb : 2*l ≤ x.order) :
    K x l = K y l := by
  rw [K, K]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hp, hh⟩ := mem_Icc.mp hd
  have hd' := hh.trans hl
  by_cases hx : Present x d
  · rw [summand, summand, ite_eq_left hx, ite_eq_left ((h.present d hd').mp hx),
      h.upper d hd' hp hx, h.product_eq hd' (by omega)]
  rw [summand, summand, ite_eq_right hx, ite_eq_right (mt (h.present d hd').mpr hx)]

theorem K_bound (x : RTree) (l : ℕ) : (wt (K x l)).natDegree ≤ l := by
  by_cases h : l = 0
  · simp [h]
  rw [K_pos x (Nat.pos_of_ne_zero h), map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  obtain ⟨hp, hh⟩ := mem_Icc.mp hd
  rw [summand]
  split
  · next hx =>
    rw [map_mul]
    refine natDegree_mul_le.trans ?_
    have hq := (bounds (upper x d)).1.trans_eq (hx.upper_order hp)
    have hi : (wt (invLayer (product x d) (l-d))).natDegree ≤ l-d := by
      rw [invLayer_pure]
      exact natDegree_C_mul_X_pow_le ..
    omega
  simp

theorem K_constant (x : RTree) (l : ℕ) : layer (K x l) 0 = if Present x l then 1 else 0 := by
  by_cases h : l = 0
  · simp [h, layer, present_zero]
  have hp := Nat.pos_of_ne_zero h
  rw [K_pos x hp, layer, map_sum, finsetSum_coeff, sum_eq_single_of_mem l
    (mem_Icc.mpr ⟨hp, le_rfl⟩)]
  · rw [summand]
    split
    · next hl =>
      rw [Nat.sub_self, invLayer_zero, mul_one]
      exact (bounds _).2
    · simp
  intro d hd hne
  have hdl := (mem_Icc.mp hd).2
  change layer (summand x l d) 0 = 0
  rw [summand]
  split
  · rw [layer_product_pure _ (invLayer_pure ..), ite_eq_right (by omega)]
  simp [layer]

theorem term_expand (x : RTree) (j d : ℕ) :
    term x j d = ∑ h ∈ range (j-d+1), summand x (j-h) d * layer x.P h := by
  by_cases hp : Present x d
  · rw [term, ite_eq_left hp, quotient, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [summand, ite_eq_left hp, mul_assoc, show j-d-h = j-h-d by omega]
  simp [term, summand, hp]

theorem triangle (f : ℕ → ℕ → R) (j : ℕ) :
    ∑ d ∈ Icc 1 j, ∑ h ∈ range (j-d+1), f d h =
      ∑ h ∈ range (j+1), ∑ d ∈ Icc 1 (j-h), f d h := by
  calc
    _ = ∑ d ∈ Icc 1 j, ∑ h ∈ range (j+1), if d+h ≤ j then f d h else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hh := (mem_Icc.mp hd).2
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext h
      rw [mem_filter, mem_range, mem_range]
      omega
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h hh => ?_
      have hh' := mem_range.mp hh
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      rw [mem_filter, mem_Icc, mem_Icc]
      omega

/-- Equation (markpath) in convolution form. -/
theorem convolution (x : RTree) (hj : 2*j < x.order) :
    E x j = ∑ h ∈ range (j+1), K x (j-h) * layer x.P h := by
  rw [markpath x hj]
  simp only [term_expand]
  rw [triangle (fun d h => summand x (j-h) d * layer x.P h) j]
  simp only [K, add_mul, sum_add_distrib, sum_mul]
  congr 1
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)), Nat.sub_self, ite_eq_left rfl, one_mul]
  intro h hh hn
  have := mem_range.mp hh
  rw [ite_eq_right (by omega), zero_mul]

end StanleyM3.Path
end

-- === StanleyM3.Path.FirstMark ===
section
/-! At a first failure the lower part of the mark determines both the presence
of the current position and its upper type. Equality of the full mark then
determines the current layer as well. -/
namespace StanleyM3.Path
open RTree M3
open scoped Classical

variable {x y : RTree} {j k L : ℕ}

/-- Absence is recorded separately from all present upper trees. -/
def code (x : RTree) (j : ℕ) : Option RTree :=
  if Present x j then some (upper x j) else none

def extra (x : RTree) (j : ℕ) : R :=
  if Present x j then (upper x j).Q else 0

theorem code_eq_iff : code x j = code y j ↔
    (Present x j ↔ Present y j) ∧ (Present x j → upper x j = upper y j) := by
  by_cases hx : Present x j <;> by_cases hy : Present y j <;> simp [code, hx, hy]

theorem extra_eq (h : code x j = code y j) : extra x j = extra y j := by
  obtain ⟨he, hu⟩ := code_eq_iff.mp h
  by_cases hx : Present x j
  · simp [extra, hx, he.mp hx, hu hx]
  simp [extra, hx, mt he.mpr hx]

theorem extra_zero (x : RTree) (j : ℕ) :
    layer (extra x j) 0 = if Present x j then 1 else 0 := by
  rw [extra]
  split
  · exact (bounds _).2
  simp [layer]

theorem extra_test (hj : 0 < j) :
    Agree j (extra x j) (extra y j) ↔ code x j = code y j := by
  refine ⟨fun he => ?_, fun h => by rw [extra_eq h]; exact Agree.refl _ _⟩
  have hz := he 0 hj
  rw [extra_zero, extra_zero] at hz
  have hp : Present x j ↔ Present y j := by
    by_cases hx : Present x j <;> by_cases hy : Present y j <;> simp_all only [↓reduceIte,
      one_ne_zero, zero_ne_one, iff_self]
  refine code_eq_iff.mpr ⟨hp, ?_⟩
  intro hx
  have hy := hp.mp hx
  rw [extra, extra, ite_eq_left hx, ite_eq_left hy] at he
  have h₁ := truncate_Q (upper x j)
  have h₂ := truncate_Q (upper y j)
  rw [hx.upper_order hj] at h₁
  rw [hy.upper_order hj] at h₂
  exact P_injective (((h₁.symm.trans he).trans h₂).eq_of_bound
    ((upper x j).P_degree.trans_eq (hx.upper_order hj))
    ((upper y j).P_degree.trans_eq (hy.upper_order hj)))

theorem upper_low (x : RTree) {i : ℕ} (hi : i < j) :
    layer (layer x.P j) i = 0 := by
  rw [layer, layer_pure, Polynomial.coeff_C_mul_X_pow, ite_eq_right hi.ne]

theorem SameThrough.first_eq (h : SameThrough x y (j-1)) (hj : 0 < j)
    (hb : 2*j < x.order) (he : Agree j x.P y.P) :
    E x j - E y j = (layer x.P j - layer y.P j) + (extra x j - extra y j) := by
  rw [firstmark x hj hb, firstmark y hj (hb.trans_eq h.order), h.earlier_eq hb he, extra, extra]
  ring

theorem SameThrough.mark_test (h : SameThrough x y (j-1)) (hj : 0 < j)
    (hb : 2*j < x.order) (he : Agree j x.P y.P) :
    Agree j (E x j) (E y j) ↔ code x j = code y j := by
  rw [← extra_test hj, ← agree_sub, ← agree_sub (F := extra x j) (G := extra y j),
    h.first_eq hj hb he]
  have hz : Agree j (layer x.P j - layer y.P j) 0 :=
    agree_sub.mpr fun _ hi => (upper_low x hi).trans (upper_low y hi).symm
  have ht := hz.add (Agree.refl j (extra x j - extra y j))
  rw [zero_add] at ht
  exact ⟨ht.symm.trans, ht.trans⟩

theorem SameThrough.full_mark (h : SameThrough x y (j-1)) (hj : 0 < j)
    (hb : 2*j < x.order) (he : Agree j x.P y.P) :
    E x j = E y j ↔ code x j = code y j ∧ layer x.P j = layer y.P j := by
  have hd := h.first_eq hj hb he
  constructor
  · intro hh
    have hc := (h.mark_test hj hb he).mp (by rw [hh]; exact Agree.refl _ _)
    rw [hh, sub_self, extra_eq hc, sub_self, add_zero] at hd
    exact ⟨hc, sub_eq_zero.mp hd.symm⟩
  rintro ⟨hc, hl⟩
  rw [hl, sub_self, extra_eq hc, sub_self, zero_add] at hd
  exact sub_eq_zero.mp hd

theorem sameThrough_iff (ho : x.order = y.order) :
    SameThrough x y L ↔ ∀ j ≤ L, 0 < j → code x j = code y j := by
  refine ⟨fun h j hj hp => code_eq_iff.mpr ⟨h.present _ hj, h.upper _ hj hp⟩, ?_⟩
  intro h
  refine ⟨ho, ?_, fun j hj hp => (code_eq_iff.mp (h _ hj hp)).2⟩
  intro j hj
  by_cases h0 : j = 0
  · simp [h0, present_zero]
  exact (code_eq_iff.mp (h _ hj (Nat.pos_of_ne_zero h0))).1

theorem marks_through (ho : x.order = y.order) (hb : 2*L < x.order) :
    (∀ j ≤ L, E x j = E y j) ↔ SameThrough x y L ∧ Agree (L+1) x.P y.P := by
  induction L with
  | zero =>
    have hs : SameThrough x y 0 :=
      (sameThrough_iff ho).mpr (fun _ h h' => by omega)
    have ha : Agree (0+1) x.P y.P := by
      intro j hj
      rw [show j = 0 by omega, P_zero, P_zero]
    exact ⟨fun _ => ⟨hs, ha⟩, fun _ j hj => by rw [show j=0 by omega, E_zero, E_zero]⟩
  | succ L ih =>
    have hp : 0 < L+1 := by omega
    constructor
    · intro h
      obtain ⟨hs, ha⟩ := (ih (by omega)).mp fun j hj => h j (by omega)
      obtain ⟨hc, hl⟩ := (hs.full_mark hp hb ha).mp (h _ le_rfl)
      refine ⟨(sameThrough_iff ho).mpr ?_, ?_⟩
      · intro j hj hj'
        rcases hj.eq_or_lt with rfl | hlt
        · exact hc
        exact (sameThrough_iff ho).mp hs j (by omega) hj'
      intro j hj
      by_cases he : j = L+1
      · rwa [he]
      exact ha j (by omega)
    rintro ⟨hs, ha⟩ j hj
    have hs' := hs.mono (show L ≤ L+1 by omega)
    have ha' := ha.mono (show L+1 ≤ L+1+1 by omega)
    rcases hj.eq_or_lt with rfl | hlt
    · exact (hs'.full_mark hp hb ha').mpr
        ⟨(sameThrough_iff ho).mp hs _ le_rfl hp, ha _ (by omega)⟩
    exact (ih (by omega)).mpr ⟨hs',ha'⟩ _ (by omega)

end StanleyM3.Path
end

-- === StanleyM3.Path.Induction ===
section
/-! Interface to the two centroid lists. The induction assertion uses
all members of their multiset sum, including repeated rooted types. -/
namespace StanleyM3.Path
open RTree M3
open MvPolynomial (pderiv)
open scoped Classical

variable {t l h u v : Multiset RTree} {x y : RTree} {a m s L k j : ℕ}

def CommonUpper (t : Multiset RTree) (L : ℕ) : Prop :=
  ∀ j ≤ L, 0 < j → Common t (fun x => code x j)

/-- The three simultaneous conclusions in the induction assertion of §4. -/
structure Assertion (a : ℕ) (t : Multiset RTree) (L : ℕ) : Prop where
  layers : Layers t (L+1)
  upper : CommonUpper t L
  marks : Marked a t (L+1)

theorem CommonUpper.same (h : CommonUpper t L) (hx : x ∈ t) (hy : y ∈ t)
    (ho : x.order = y.order) : SameThrough x y L :=
  (sameThrough_iff ho).mpr fun i hi hp => h i hi hp x hx y hy

theorem E_eq (ho : x.order = a) (j : ℕ) : E x j = pderiv (a-j) x.Q := by rw [E, ho]

theorem marks_recover (ha : ∀ x ∈ t, x.order = a) (hb : 2*L < a)
    (hm : Marked a t (L+1)) : Assertion a t L := by
  have hs (x : RTree) (hx : x ∈ t) (y : RTree) (hy : y ∈ t) :
      SameThrough x y L ∧ Agree (L+1) x.P y.P := by
    apply (marks_through ((ha x hx).trans (ha y hy).symm) (hb.trans_eq (ha x hx).symm)).mp
    intro j hj
    rw [E_eq (ha x hx), E_eq (ha y hy)]
    exact hm j (by omega) x hx y hy
  exact ⟨fun i hi x hx y hy => (hs x hx y hy).2 i hi,
    fun i hi hp x hx y hy =>
      (sameThrough_iff ((ha x hx).trans (ha y hy).symm)).mp (hs x hx y hy).1 i hi hp, hm⟩

theorem assertion_iff (ha : ∀ x ∈ t, x.order = a) (hb : 2*L < a) :
    Assertion a t L ↔ Marked a t (L+1) :=
  ⟨Assertion.marks, marks_recover ha hb⟩

theorem assertion_zero (ha : ∀ x ∈ t, x.order = a) (hp : 0 < a) : Assertion a t 0 := by
  apply marks_recover ha (by omega)
  intro i hi x hx y hy
  change pderiv (a-i) x.Q = pderiv (a-i) y.Q
  rw [← E_eq (ha x hx), ← E_eq (ha y hy), show i=0 by omega, E_zero, E_zero]

/-- The common convolution matrix is determined by the upper types,
without requiring equality of the omitted layers of the original branches. -/
theorem common_kernel (ha : ∀ x ∈ t, x.order = a) (ht : t ≠ 0)
    (hu : CommonUpper t L) (hb : 2*L < a) :
    ∃ f : ℕ → R, f 0 = 1 ∧ ∀ j ≤ L, (wt (f j)).natDegree ≤ j ∧
      ∀ x ∈ t, f j = K x j ∧ layer (f j) 0 = (if Present x j then 1 else 0) ∧
        pderiv (a-j) x.Q = ∑ i ∈ Finset.range (j+1), f (j-i) * layer x.P i := by
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr ht)
  refine ⟨K z, K_zero _, ?_⟩
  intro j hj
  refine ⟨K_bound _ _, ?_⟩
  intro x hx
  have h := hu.same hz hx ((ha z hz).trans (ha x hx).symm)
  have he : K z j = K x j := h.K_eq hj (by rw [ha z hz]; omega)
  refine ⟨he, by rw [he, K_constant], ?_⟩
  rw [← E_eq (ha x hx), convolution x (by rw [ha x hx]; omega)]
  exact Finset.sum_congr rfl fun i _ => by rw [h.K_eq (show j-i ≤ L by omega)
    (by rw [ha z hz]; omega)]

structure Failure (a : ℕ) (t : Multiset RTree) (k : ℕ) : Prop where
  positive : 0 < k
  half : 2*k < a
  before : Assertion a t (k-1)
  now : ¬ Common t (fun x => pderiv (a-k) x.Q)

theorem Failure.pref (hf : Failure a t k) : Layers t k := by
  have h := hf.before.layers
  rwa [Nat.sub_add_cancel hf.positive] at h

theorem Failure.common_earlier (hf : Failure a t k) (ha : ∀ x ∈ t, x.order = a) :
    Common t (fun x => earlier x k) := by
  intro x hx y hy
  exact (hf.before.upper.same hx hy ((ha _ hx).trans (ha _ hy).symm)).earlier_eq
    (hf.half.trans_eq (ha _ hx).symm) (fun i hi => hf.pref i hi x hx y hy)

theorem Failure.gamma (hf : Failure a t k) (ha : ∀ x ∈ t, x.order = a)
    (hu : Common t (fun x => code x k)) : ¬ Common t (fun x => layer x.P k) := by
  intro h
  apply hf.now
  intro x hx y hy
  change pderiv (a-k) x.Q = pderiv (a-k) y.Q
  rw [← E_eq (ha x hx), ← E_eq (ha y hy)]
  exact ((hf.before.upper.same hx hy ((ha _ hx).trans (ha _ hy).symm)).full_mark
    hf.positive (hf.half.trans_eq (ha _ hx).symm)
    (fun i hi => hf.pref i hi x hx y hy)).mpr ⟨hu x hx y hy, h x hx y hy⟩

theorem Failure.change (hf : Failure a t k) (ha : ∀ x ∈ t, x.order = a) :
    ¬ Common t (fun x => code x k) ∨ ¬ Common t (fun x => layer x.P k) :=
  or_iff_not_imp_left.mpr (fun h => hf.gamma ha (not_not.mp h))

/-- No earlier failure is assumed. The terminal estimate supplies one,
and the leading mark test identifies the first such index. -/
theorem first_failure (q : Pair a m s l h u v) :
    ∃ k, m*k < a ∧ Failure a (l+h) k := by
  obtain ⟨x, hx, y, hy, j, hj, hxy⟩ := q.failure
  have hm := q.three
  have ha := q.pos
  have hjm : m*j < a := by
    have := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp hj
    rw [mul_comm] at this
    omega
  have hb : 2*j < a :=
    (Nat.mul_le_mul_right j (show 2 ≤ m by omega)).trans_lt hjm
  have he : ∃ k, ¬ Common (l+h) (fun x => pderiv (a-k) x.Q) := by
    by_contra! hall
    have h₀ := marks_recover q.maximal hb (fun k _ => hall k)
    exact hxy (h₀.layers j (by omega) x (Multiset.mem_add.mpr (.inl hx))
      y (Multiset.mem_add.mpr (.inr hy)))
  let k := Nat.find he
  have hn : ¬ Common (l+h) (fun x => pderiv (a-k) x.Q) := Nat.find_spec he
  have hp : Marked a (l+h) k :=
    fun i hi => not_not.mp (Nat.find_min he hi)
  have hk : k ≤ j := by
    by_contra! hk
    have h₀ := marks_recover q.maximal hb (fun i hi => hp i (by omega))
    exact hxy (h₀.layers j (by omega) x (Multiset.mem_add.mpr (.inl hx))
      y (Multiset.mem_add.mpr (.inr hy)))
  have hk' : 0 < k := Nat.pos_of_ne_zero fun h0 =>
    hn (by rw [h0]; exact (assertion_zero q.maximal ha).marks 0 (by omega))
  refine ⟨k, (Nat.mul_le_mul_left m hk).trans_lt hjm, hk', by omega, ?_, hn⟩
  apply marks_recover q.maximal (by omega)
  rwa [Nat.sub_add_cancel hk']

end StanleyM3.Path
end

-- === StanleyM3.Path.LastCut ===
section
/-! The last path cut recurrence. In a quotient of two nested off-path
products the denominator cancels as an actual list pref. -/
namespace StanleyM3.Path
open RTree Finset
open scoped Classical

variable {x y w : RTree} {i j d b k : ℕ}

/-- The off-path factors between two positions, including the upper
endpoint of this interval and excluding the lower one. -/
def ratio (x : RTree) (i j : ℕ) : R :=
  off ((route x j).drop (route x i).length)

theorem product_ratio (hi : Present x i) (hj : Present x j)
    (h : i ≤ j) (hb : i+j ≤ x.order) :
    product x j = product x i * ratio x i j := by
  obtain ⟨r, he, _, _⟩ := nested_positions hi hj h hb
  simp [product, ratio, he, off_append]

theorem quotient_ratio (hi : Present x i) (hj : Present x j)
    (h : i ≤ j) (hb : i+j ≤ x.order) (k : ℕ) :
    quotient (product x j) (product x i) k = layer (ratio x i j) k := by
  rw [product_ratio hi hj h hb, quotient_mul _ (product_zero ..)]

def lastCut (f : RTree → R) (x : RTree) (j i : ℕ) : R :=
  if Present x i then f (upper x i) * complete (j-i) (ratio x i j) else 0

theorem lastCut_restore (hp : 0 < i) (hi : i ≤ j) :
    lastCut P x j i + complete j (lastCut P x j i) = lastCut Q x j i := by
  unfold lastCut
  split
  · next h =>
    rw [complete_product _ (complete_pure ..) (Nat.sub_le _ _), Nat.sub_sub_self hi,
      Q_eq, U, h.upper_order hp, add_mul]
  simp [complete, layer]

theorem lastCut_extend (h : Present y d) (hb : 2*(w.order+d) ≤ (link w y).order)
    (hp : 0 < i) (hi : i ≤ d) :
    lastCut P (link w y) (w.order+d) (w.order+i) = w.P * lastCut Q y d i := by
  have hb' : 2*(w.order+i) ≤ (link w y).order := by omega
  by_cases hi' : Present y i
  · have hr : ratio (link w y) (w.order+i) (w.order+d) = ratio y i d := by
      simp [ratio, (shift_identify hb h).1, (shift_identify hb' hi').1]
    rw [lastCut, lastCut, ite_eq_left (lift_position w hi'), ite_eq_left hi',
      upper_shift hb' hp hi', P_link, hr, Nat.add_sub_add_left, mul_assoc]
  rw [lastCut, lastCut, ite_eq_right (mt (shift_present hb').mp hi'),
    ite_eq_right hi', mul_zero]

theorem lastCut_head (h : Present y d) (hb : 2*(w.order+d) ≤ (link w y).order) :
    lastCut P (link w y) (w.order+d) w.order = w.P * complete d (product y d) := by
  have hwy : w.order ≤ y.order := by rw [order_link] at hb; omega
  have hr : ratio (link w y) w.order (w.order+d) = product y d := by
    simp [ratio, product, (shift_identify hb h).1, (link_identify hwy).1]
  rw [lastCut, ite_eq_left (at_link ..), upper_first hwy, hr, Nat.add_sub_cancel_left]

theorem lastCut_none (hw : w.order ≤ y.order) (hp : 0 < i) (hi : i < w.order) (j : ℕ) :
    lastCut P (link w y) j i = 0 := by
  have hn : ¬Present (link w y) i :=
    fun h => hi.not_ge (descend_position h hp (by rw [order_link]; omega) hw).1
  rw [lastCut, ite_eq_right hn]

theorem lastCut_sum (h : Present y d) (hd : 0 < d)
    (hb : 2*(w.order+d) ≤ (link w y).order) :
    ∑ i ∈ Icc 1 (w.order+d-1), lastCut P (link w y) (w.order+d) i =
      w.P * complete d (product y d) + w.P * ∑ i ∈ Icc 1 (d-1), lastCut Q y d i := by
  rw [trim_sum _ w.order_pos (by omega), lastCut_head h hb,
    show w.order+d-1-w.order = d-1 by omega, mul_sum]
  · congr 1
    exact sum_congr rfl fun i hi => lastCut_extend h hb (mem_Icc.mp hi).1
      ((mem_Icc.mp hi).2.trans (Nat.sub_le _ _))
  exact fun _ hp hi => lastCut_none (by rw [order_link] at hb; omega) hp hi _

theorem complete_pair (j : ℕ) (f g : R) : complete j (f+g) = complete j f + complete j g := by
  simp [complete, layer, mul_add, sum_add_distrib]

theorem close_recurrence (h : Present x j) (hp : 0 < j)
    (he : (upper x j).P = product x j + ∑ i ∈ Icc 1 (j-1), lastCut P x j i) :
    (upper x j).Q = product x j + complete j (product x j) +
      ∑ i ∈ Icc 1 (j-1), lastCut Q x j i := by
  rw [Q_eq, U, h.upper_order hp, he, complete_pair, complete_sum, add_add_add_comm,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ hi => lastCut_restore (mem_Icc.mp hi).1
    ((mem_Icc.mp hi).2.trans (Nat.sub_le _ _))

/-- Equation (pathrec). The product alone represents the case without
a cut on the path. The summand classifies the last such cut. -/
theorem pathrec (h : Present x j) (hp : 0 < j) (hb : 2*j ≤ x.order) :
    (upper x j).P = product x j + ∑ i ∈ Icc 1 (j-1), lastCut P x j i := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    obtain ⟨y, hy, ho⟩ := exists_large_child h hp
    obtain ⟨w, rfl⟩ := link_of_child hy
    have hw : w.order ≤ j := by rw [order_link] at ho; omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
    have hwy : w.order ≤ y.order := by rw [order_link] at hb; omega
    by_cases hz : d = 0
    · subst d
      rw [Nat.add_zero, upper_first hwy, sum_eq_zero, add_zero]
      · simp [product, (link_identify hwy).1, off]
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Icc.mp hi
      exact lastCut_none hwy h1 (by omega) _
    have hd := Nat.pos_of_ne_zero hz
    have h' := (shift_present hb).mp h
    have hp' := w.order_pos
    have hh := ih d (by omega) h' hd (by rw [order_link] at hb; omega)
    have he : product (link w y) (w.order+d) = w.P * product y d := by
      rw [product, (shift_identify hb h').1, off, product]
    rw [upper_shift hb hd h', P_link, close_recurrence h' hd hh,
      he, lastCut_sum h' hd hb, mul_add, mul_add, add_assoc]

end StanleyM3.Path
end

-- === StanleyM3.Path.Variation ===
section
/-! First differences with or without geometric specialization. The off-path
product has constant layer one, so it leaves the first unequal layer unchanged. -/
namespace StanleyM3.Path
open RTree M3 Polynomial HFT.High

variable {x y z w : RTree} {i j k d L : ℕ}

theorem layer_sub (f g : R) (k : ℕ) : layer (f-g) k = layer f k - layer g k := by
  simp [layer]

theorem off_lead {A : Type} [CommRing A] (π : R →+* A)
    (p : List RTree) (f : R) (h : ∀ i < k, π (layer f i) = 0) :
    π (layer (off p * f) k) = π (layer f k) := by
  rw [layer, map_mul, coeff_mul, map_sum]
  rw [Finset.sum_eq_single_of_mem (0, k) (by simp)]
  · change π (layer (off p) 0 * layer f k) = _
    rw [off_zero, one_mul]
  rintro ⟨i, j⟩ hij hne
  simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hij hne
  change π (layer (off p) i * layer f j) = _
  rw [map_mul, h j (by omega), mul_zero]

theorem plug_lead {A : Type} [CommRing A] (π : R →+* A)
    (p : List RTree) (ho : x.order = y.order) (hk : k < x.order)
    (h : ∀ i < k, π (layer (x.P-y.P) i) = 0) :
    π (layer ((plug p x).P - (plug p y).P) k) = π (layer (x.P-y.P) k) := by
  rw [layer_sub, truncate_path p x _ hk, truncate_path p y _ (hk.trans_eq ho),
    ← layer_sub, ← mul_sub, off_lead π p _ h]

/-- The same first weight and the same leading difference, as in (segfirst). -/
theorem first_variation (p : List RTree) (ho : x.order = y.order) (hne : x ≠ y) :
    ∃ k, 0 < k ∧ k < x.order ∧
      Starts k (x.P-y.P) ∧ Starts k ((plug p x).P-(plug p y).P) ∧
      layer ((plug p x).P-(plug p y).P) k = layer (x.P-y.P) k := by
  let k := first (x.P-y.P)
  have hs : Starts k (x.P-y.P) := starts (sub_ne_zero.mpr (mt (fun h => P_injective h) hne))
  have hk : k < x.order := by
    by_contra! hh
    exact hne (P_injective (agree_sub.mp hs.1 |>.mono hh |>.eq_of_bound x.P_degree
      (y.P_degree.trans_eq ho.symm)))
  have hp : 0 < k := Nat.pos_of_ne_zero (fun he => hs.2 (by rw [he, layer_sub, P_zero, P_zero, sub_self]))
  have he : layer ((plug p x).P-(plug p y).P) k = layer (x.P-y.P) k :=
    plug_lead (RingHom.id R) p ho hk (agree_zero.mp hs.1)
  exact ⟨k, hp, hk, hs, ⟨agree_sub.mpr ((same_prefix p ho hk.le).mpr (agree_sub.mp hs.1)),
    he.trans_ne hs.2⟩, he⟩

/-- At order d the first d-1 layers already determine the tree under
the substitution sending every weight-i monomial to its ξ-polynomial. -/
theorem geometric_prefix (ho : x.order = y.order)
    (he : ∀ i < x.order - 1, barR (layer (x.P-y.P) i) = 0) : x = y := by
  have hcut : HFT.cut x.order (x.P-y.P) = x.P-y.P := by
    rw [map_sub, HFT.cut_P x le_rfl, HFT.cut_P y ho.ge]
  have hx := order_children x
  have hy := order_children y
  suffices x.children = y.children by rw [← node_children x, this, node_children]
  apply Connected.forest_prefix_geo (by omega)
  intro i hi
  have hh : Connected.geo (layer (x.P-y.P) i) = 0 := by
    ext v
    rw [coeff_zero]
    apply Connected.geo_layer_low (v := v+1) hcut _ v (by omega)
    intro j _
    rw [he i (by omega), coeff_zero]
  rw [layer_sub, map_sub, sub_eq_zero] at hh
  exact hh

theorem geometric_variation (p : List RTree) (ho : x.order = y.order) (hne : x ≠ y) :
    ∃ k, 0 < k ∧ k + 2 ≤ x.order ∧
      (∀ i < k, barR (layer (x.P-y.P) i) = 0 ∧
        barR (layer ((plug p x).P-(plug p y).P) i) = 0) ∧
      barR (layer (x.P-y.P) k) ≠ 0 ∧
      barR (layer ((plug p x).P-(plug p y).P) k) = barR (layer (x.P-y.P) k) := by
  have hh : ∃ k, k < x.order-1 ∧ barR (layer (x.P-y.P) k) ≠ 0 := by
    by_contra! h
    exact hne (geometric_prefix ho h)
  let k := Nat.find hh
  obtain ⟨hk, hn⟩ := Nat.find_spec hh
  change k < x.order-1 at hk
  have hp : 0 < k := Nat.pos_of_ne_zero (fun he => hn (by
    change barR (layer (x.P-y.P) k) = 0
    rw [he, layer_sub, P_zero, P_zero, sub_self, map_zero]))
  have hl (i : ℕ) (hi : i < k) : barR (layer (x.P-y.P) i) = 0 := by
    by_contra hi'
    exact Nat.find_min hh hi ⟨by omega, hi'⟩
  refine ⟨k, hp, by omega, ?_, hn, plug_lead barR p ho (by omega) hl⟩
  intro i hi
  exact ⟨hl i hi, (plug_lead barR p ho (show i < x.order by omega)
    (fun j hj => hl _ (hj.trans hi))).trans (hl i hi)⟩

theorem changing_segment (hp : SameThrough x y i) (hx : Consecutive x i j)
    (hy : Consecutive y i j) (hb : 2*j ≤ x.order) (hne : upper x j ≠ upper y j) :
    ∃ v w, v.order = j-i ∧ w.order = j-i ∧ v ≠ w ∧
      upper x j = plug (route x i) v ∧ upper y j = plug (route x i) w ∧
      lower x i = link v (lower x j) ∧ lower y i = link w (lower y j) := by
  have hij := hx.2.2.1
  obtain ⟨v, _, hv, hv', h1⟩ := segment hx (by omega)
  obtain ⟨w, _, hw, hw', h2⟩ := segment hy (by rw [← hp.order]; omega)
  rw [← hp.route_eq le_rfl (by omega)] at h2
  exact ⟨v, w, hv', hw', fun e => hne (by rw [h1, h2, e]), h1, h2, hv, hw⟩

end StanleyM3.Path
end

-- === StanleyM3.HighCol.Cost ===
section
/-! Ordinary degree after identifying the low labels with ξ v^i.
Here p₀ is ξ and p₁ is v, so the original weight grading is unchanged.
When d = 1 no positive label is identified. -/
namespace StanleyM3.HighCol

open Polynomial RTree M3
open MvPolynomial (pderiv pderiv_mul constantCoeff)
open HFT.High (barR bar_p)

variable {d i j r n a h : ℕ} {F G : R} {x y : RTree}

def low (d i : ℕ) : R := if i < d then p 0 * p 1 ^ i else p i

def cost (d : ℕ) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (low d i) * X

def part (d n : ℕ) (F : R) := (cost d F).coeff n

theorem cost_p (d i : ℕ) : cost d (p i) = C (low d i) * X := MvPolynomial.aeval_X .. 

theorem pure_low (d i : ℕ) : Pure i (low d i) := by
  rw [low]
  split
  · simp only [Pure, map_mul, wt_p, pow_zero, mul_one, map_pow, pow_one, mul_pow]
    ring
  exact wt_p i

theorem cost_rule (d i : ℕ) : Pure i ((cost d (p i)).coeff 1) ∧
    cost d (p i) = C ((cost d (p i)).coeff 1) * X := by
  rw [cost_p, coeff_mul_X, coeff_C_zero]
  exact ⟨pure_low d i, rfl⟩

theorem graded (d : ℕ) : Graded (cost d) := by
  intro i n
  by_cases h : n = 1
  · subst n
    exact (cost_rule d i).1
  have hz : (cost d (p i)).coeff n = 0 := by
    rw [cost_p, ← pow_one (X : R[X]), coeff_C_mul_X_pow, ite_eq_right h]
  simp [hz, Pure]

theorem layer_part (d n : ℕ) (F : R) (i : ℕ) :
    layer (part d n F) i = part d n (layer F i) := (graded d).comm F n i

theorem part_degree (d n : ℕ) (F : R) :
    (wt (part d n F)).natDegree ≤ (wt F).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change layer _ _ = _
  rw [layer_part, show layer F i = 0 from coeff_eq_zero_of_natDegree_lt hi,
    part, map_zero, coeff_zero]

theorem part_zero (d : ℕ) (F : R) :
    part d 0 F = MvPolynomial.C (constantCoeff F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [part, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G h k =>
    rw [part, map_add, coeff_add, map_add, map_add]
    exact congrArg₂ (· + ·) h k
  | mul_X F i _ =>
    rw [part, map_mul, cost_p, ← mul_assoc, coeff_mul_X_zero, map_mul,
      MvPolynomial.constantCoeff_X, mul_zero, map_zero]

theorem part_sub (d n : ℕ) (F G : R) :
    part d n (F-G) = part d n F - part d n G := by simp [part]

theorem part_add (d n : ℕ) (F G : R) :
    part d n (F+G) = part d n F + part d n G := by simp [part]

theorem part_mul_p (d n : ℕ) (F : R) (i : ℕ) :
    part d (n+1) (F * p i) = part d n F * low d i := by
  rw [part, map_mul, cost_p, ← mul_assoc, coeff_mul_X, coeff_mul_C]
  rfl

theorem deriv_low (hd : 0 < d) (hr : d ≤ r) (i : ℕ) :
    pderiv r (low d i) = if i = r then 1 else 0 := by
  rw [low]
  split
  · next hi =>
    by_cases h : i = 0
    · subst i
      rw [pow_zero, mul_one, p, MvPolynomial.pderiv_X_of_ne (by omega), ite_eq_right (by omega)]
    rw [pderiv_mul, p, p, MvPolynomial.pderiv_X_of_ne (by omega), MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (by omega), mul_zero, mul_zero, zero_mul, add_zero,
      ite_eq_right (by omega)]
  by_cases h : i = r
  · subst i
    rw [p, MvPolynomial.pderiv_X_self, ite_eq_left rfl]
  rw [p, MvPolynomial.pderiv_X_of_ne h, ite_eq_right h]

theorem deriv_part (hd : 0 < d) (hr : d ≤ r) (n : ℕ) (F : R) :
    pderiv r (part d (n+1) F) = part d n (pderiv r F) := by
  induction F using MvPolynomial.induction_on generalizing n with
  | C a => simp [part, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G ih hg =>
    rw [part_add, map_add, ih, hg, map_add, part_add]
  | mul_X F i ih =>
    rw [part_mul_p, pderiv_mul, deriv_low hd hr, pderiv_mul]
    have hh : pderiv r (part d n F) * low d i = part d n (pderiv r F * p i) := by
      cases n with
      | zero => simp [part_zero, p]
      | succ n => rw [ih, part_mul_p]
    rw [hh]
    by_cases h : i = r
    · subst i
      rw [ite_eq_left rfl, mul_one, MvPolynomial.pderiv_X_self, mul_one, part_add]
    rw [ite_eq_right h, mul_zero, add_zero, MvPolynomial.pderiv_X_of_ne h, mul_zero, add_zero]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.LowGeometry ===
section
/-! Geometric specialization detects rooted types. In weights strictly
less than d each ordinary component is a scalar times ξ^h v^i, so a
nonzero difference between equal-order segments has at least two weights. -/
namespace StanleyM3.HighCol
open Polynomial RTree M3 HFT.High
variable {d i j r n a h : ℕ} {F G : R} {x y : RTree}

def ones : R →+* ℚ := MvPolynomial.eval fun _ => 1

theorem bar_cost (F : R) (d : ℕ) : (cost d F).map ones = barR F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [algebraMap_apply, ones, MvPolynomial.algebraMap_eq, barR]
  | add F G ih hg => rw [map_add, Polynomial.map_add, ih, hg, map_add]
  | mul_X F i ih =>
    rw [map_mul, cost_p, Polynomial.map_mul, ih, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, map_mul, bar_p]
    have hv : ones (low d i) = 1 := by unfold low; split <;> simp [ones, p]
    rw [hv, map_one, one_mul]

theorem bar_part (d h : ℕ) (F : R) : ones (part d h F) = (barR F).coeff h := by
  rw [← bar_cost F d, coeff_map]
  rfl

theorem cost_P_injective (d : ℕ) (ho : x.order = y.order) (he : cost d x.P = cost d y.P) :
    x = y := by
  apply Path.geometric_prefix ho
  intro i _
  have h : cost d (x.P-y.P) = 0 := by rw [map_sub, he, sub_self]
  ext k
  rw [← bar_part d, ← layer_part, part, h, coeff_zero]
  simp [layer]

theorem bar_P (x : RTree) : barR x.P = (1+X)^(x.order-1) := by
  induction x using RTree.induction with
  | h s ih =>
    rw [P_node, order_node, Nat.add_sub_cancel]
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons y s h =>
      have hy := ih y (Multiset.mem_cons_self ..)
      have hs := h (fun z hz => ih z (Multiset.mem_cons_of_mem hz))
      rw [forest_cons, total_cons, map_mul, hs, pow_add, Q_eq, map_add, hy,
        bar_completion, (barred_values _).2]
      have he : (1+X : ℚ[X])^y.order = (1+X)^(y.order-1) * (1+X) :=
        (congrArg (fun i => (1+X : ℚ[X])^i) (Nat.sub_add_cancel y.order_pos).symm).trans
          (pow_succ ..)
      rw [he]
      ring

theorem low_part (F : R) (hi : i < d) (h : ℕ) :
    part d h (layer F i) =
      p 1 ^ i * p 0 ^ h * MvPolynomial.C ((barR (layer F i)).coeff h) := by
  induction F using MvPolynomial.induction_on generalizing h i with
  | C a =>
    cases i <;> cases h <;>
      simp [part, layer, wt, barR, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G ih hg =>
    rw [Connected.layer_add, part_add, ih hi, hg hi, map_add, coeff_add, map_add, mul_add]
  | mul_X F j ih =>
    rw [layer_mul_p]
    split
    · next hj =>
      cases h with
      | zero =>
        rw [part_zero, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero,
          map_mul, bar_p, coeff_mul_X_zero, map_zero, mul_zero]
      | succ h =>
        rw [part_mul_p, ih (by omega), low, ite_eq_left (by omega), map_mul, bar_p, coeff_mul_X]
        have he : p 1 ^ i = p 1 ^ (i-j) * p 1 ^ j :=
          (congrArg (fun k => p 1 ^ k) (Nat.sub_add_cancel hj).symm).trans (pow_add ..)
        rw [he, pow_succ]
        ring
    simp [part]

theorem low_detect (F : R) (hi : i < d) (h : ℕ) :
    layer (part d h F) i ≠ 0 ↔ (barR (layer F i)).coeff h ≠ 0 := by
  rw [layer_part, low_part F hi]
  simp [p, MvPolynomial.X_ne_zero]

theorem part_degree_lt (d h : ℕ) (ho : x.order = y.order) :
    (wt (part d h (x.P-y.P))).natDegree < x.order := by
  refine (part_degree d h _).trans_lt ?_
  rw [map_sub]
  exact (natDegree_sub_le ..).trans_lt
    (max_lt_iff.mpr ⟨x.P_degree, y.P_degree.trans_eq ho.symm⟩)

theorem part_P_layer_zero (d h : ℕ) (x y : RTree) :
    layer (part d h (x.P-y.P)) 0 = 0 := by
  rw [layer_part, Path.layer_sub, P_zero, P_zero, sub_self, part, map_zero, coeff_zero]

theorem two_weights (hx : x.order ≤ d) (hy : y.order = x.order)
    (hne : part d h (x.P-y.P) ≠ 0) :
    ∃ b B, 0 < b ∧ b < B ∧ B < d ∧
      layer (part d h (x.P-y.P)) b ≠ 0 ∧ layer (part d h (x.P-y.P)) B ≠ 0 := by
  let F := x.P-y.P
  have ho := hy.symm
  have hd : (wt F).natDegree < d := by
    unfold F
    rw [map_sub]
    exact (natDegree_sub_le ..).trans_lt
      (max_lt_iff.mpr ⟨x.P_degree.trans_le hx, y.P_degree.trans_le (hy.trans_le hx)⟩)
  have hd' := (part_degree d h F).trans_lt hd
  let i := first (part d h F)
  have hi : layer (part d h F) i ≠ 0 := (starts hne).2
  have hid : i < d := (le_natDegree_of_ne_zero hi).trans_lt hd'
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun e => hi (e ▸ part_P_layer_zero d h x y))
  have hs : ∑ j ∈ Finset.range d, (barR (layer F j)).coeff h = 0 := by
    rw [← finsetSum_coeff, ← map_sum, ← StanleyM3.expand hd]
    simp [F, bar_P, ho]
  obtain ⟨j, hj, hji, hj'⟩ : ∃ j ∈ Finset.range d, j ≠ i ∧ (barR (layer F j)).coeff h ≠ 0 := by
    by_contra! hn
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hid) hn] at hs
    exact (low_detect F hid h).mp hi hs
  have hjd := Finset.mem_range.mp hj
  have hh := (low_detect F hjd h).mpr hj'
  rcases lt_or_gt_of_ne hji with hjl | hjl
  · exact ⟨j, i, Nat.pos_of_ne_zero (fun e => hh (e ▸ part_P_layer_zero d h x y)), hjl, hid, hh, hi⟩
  exact ⟨i, j, hi0, hjl, hjd, hi, hh⟩

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Near ===
section
/-! Agreement in ordinary degree after pderiv_zero geometric specialization.
Completion raises this degree by one, and multiplication by a normalized
factor preserves the first difference. -/
namespace StanleyM3.HighCol
open Polynomial RTree
open MvPolynomial (pderiv)
variable {d i j r n a h : ℕ} {F G H J : R} {x y : RTree}

def Near (d n : ℕ) (F G : R) := ∀ i < n, part d i F = part d i G

theorem Near.mono (h : Near d n F G) (hi : i ≤ n) : Near d i F G :=
  fun _ hj => h _ (hj.trans_le hi)

theorem near_succ : Near d (n+1) F G ↔ Near d n F G ∧ part d n (F-G) = 0 := by
  rw [part_sub, sub_eq_zero]
  refine ⟨fun h => ⟨h.mono (Nat.le_succ n), h n (Nat.lt_succ_self _)⟩, ?_⟩
  rintro ⟨h, h'⟩ i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
  · exact h'
  exact h i hlt

theorem Near.add (h : Near d n F G) (h' : Near d n H J) : Near d n (F+H) (G+J) :=
  fun i hi => by rw [part_add, part_add, h i hi, h' i hi]

theorem Near.mul (h : Near d n F G) (h' : Near d n H J) : Near d n (F*H) (G*J) := by
  intro i hi
  rw [part, part, map_mul, map_mul, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := Finset.mem_antidiagonal.mp hb
  exact congrArg₂ (· * ·) (h b.1 (by omega)) (h' b.2 (by omega))

theorem Near.mul_first (h : Near d n F G) (H : R) :
    part d n ((F-G)*H) = part d n (F-G) * part d 0 H := by
  rw [part, map_mul, coeff_mul, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · rfl
  rintro ⟨i, j⟩ hb hne
  simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hb hne
  change part d i (F-G) * part d j H = _
  rw [part_sub, h i (by omega), sub_self, zero_mul]

theorem Near.product_first (h : Near d n F H) (h' : Near d n G J) :
    part d n (F*G-H*J) =
      part d n (F-H) * part d 0 G + part d 0 H * part d n (G-J) := by
  rw [show F*G-H*J = (F-H)*G + (G-J)*H by ring, part_add,
    h.mul_first, h'.mul_first, mul_comm _ (part d 0 H)]

theorem Near.cancel (h : Near d n F H) (h' : Near d n (F*G) (H*J))
    (hu : part d 0 H = 1) : Near d n G J := by
  induction n with
  | zero => exact fun _ hi => by omega
  | succ n ih =>
    obtain ⟨hf, he⟩ := near_succ.mp h
    obtain ⟨hp, hq⟩ := near_succ.mp h'
    have hg := ih hf hp
    rw [hf.product_first hg, he, zero_mul, zero_add, hu, one_mul] at hq
    exact near_succ.mpr ⟨hg, hq⟩

theorem Near.deriv (hd : 0 < d) (hr : d ≤ r) (h : Near d (n+1) F G) :
    Near d n (pderiv r F) (pderiv r G) := by
  intro i hi
  rw [← deriv_part hd hr, ← deriv_part hd hr, h (i+1) (by omega)]

theorem Near.complete (h : Near d n F G) (k : ℕ) :
    Near d (n+1) (StanleyM3.complete k F) (StanleyM3.complete k G) := by
  intro i hi
  cases i with
  | zero => simp [part_zero, StanleyM3.complete, p]
  | succ i =>
    rw [part, part, StanleyM3.complete, StanleyM3.complete, map_sum, map_sum, finsetSum_coeff,
      finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    change part d (i+1) (_ * _) = part d (i+1) (_ * _)
    rw [mul_comm, mul_comm (p _), part_mul_p, part_mul_p, ← layer_part, ← layer_part, h i (by omega)]

theorem Near.leading_Q (ho : x.order = y.order) (h : Near d n x.P y.P) :
    part d n (x.Q-y.Q) = part d n (x.P-y.P) := by
  rw [Q_eq, Q_eq, part_sub, part_add, part_add, U, U, ho, (h.complete y.order) n (by omega),
    part_sub, add_sub_add_right_eq_sub]

theorem Near.toQ (ho : x.order = y.order) (h : Near d n x.P y.P) : Near d n x.Q y.Q := by
  rw [Q_eq, Q_eq, U, U, ho]
  exact h.add ((h.complete _).mono (Nat.le_succ _))

theorem Near.toP (ho : x.order = y.order) (h : Near d n x.Q y.Q) : Near d n x.P y.P := by
  induction n with
  | zero => exact fun _ hi => by omega
  | succ n ih =>
    obtain ⟨hh, he⟩ := near_succ.mp h
    have hp := ih hh
    exact near_succ.mpr ⟨hp, (hp.leading_Q ho).symm.trans he⟩

theorem part_P_zero (d : ℕ) (x : RTree) : part d 0 x.P = 1 := by
  rw [part_zero, Centroid.constant_P, map_one]

theorem part_Q_zero (d : ℕ) (x : RTree) : part d 0 x.Q = 1 := by
  rw [part_zero, Centroid.constant_Q, map_one]

theorem near_P_one (d : ℕ) (x y : RTree) : Near d 1 x.P y.P := by
  intro i hi
  rw [show i = 0 by omega, part_P_zero, part_P_zero]

theorem eval_tail_iff (ho : x.order = y.order) :
    cost d (M3.tailQ x) = cost d (M3.tailQ y) ↔ x = y := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  rw [M3.tailQ, M3.tailQ, ho, map_sub, map_sub, sub_left_inj] at h
  apply cost_P_injective d ho
  ext i : 2
  have hn : Near d (i+1) x.Q y.Q := fun j _ => by rw [part, part, h]
  exact hn.toP ho i (by omega)

theorem tail_diff (ho : x.order = y.order) (d : ℕ) :
    cost d (M3.tailQ x) - cost d (M3.tailQ y) = cost d (x.Q-y.Q) := by
  rw [M3.tailQ, M3.tailQ, ho, map_sub, map_sub, sub_sub_sub_cancel_right, map_sub]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Linear ===
section
/-! Monic linear forms in one distinguished label. Partial derivatives
give the coordinate without choosing an order on the other variables. -/
namespace StanleyM3.HighCol
open Polynomial RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self)
variable {d i j r n a h : ℕ} {F G H L : R} {x y : RTree}

theorem subst_self (r : ℕ) (F : R) : subst r (p r) F = F := by
  have h : subst r (p r) = AlgHom.id ℚ R := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = r
    · subst i
      exact subst_at .. 
    exact subst_ne _ hi
  rw [h]
  rfl

theorem mark_injective (r : ℕ) : Function.Injective (mark r) := by
  intro f g h
  have e := congrArg (eval (p r)) h
  rwa [mark_eval, mark_eval, subst_self, subst_self] at e

theorem fixed (h : pderiv r F = 0) (G : R) : subst r G F = F := by
  have hd : derivative (mark r F) = 0 := by rw [← mark_deriv, h, map_zero]
  have hg : subst r G F = subst r (p r) F := by
    rw [← mark_eval, ← mark_eval, eq_C_of_derivative_eq_zero hd, eval_C, eval_C]
  exact hg.trans (subst_self ..)

theorem shift_one (h : pderiv r F = 0) {G : R} (he : F+G = 0) :
    (subst r (p r + G)).comp (subst r (p r + F)) = AlgHom.id ℚ R := by
  apply MvPolynomial.algHom_ext
  intro i
  change subst r _ (subst r _ (p i)) = p i
  by_cases hi : i = r
  · subst i
    rw [subst_at, map_add, subst_at, fixed h, add_assoc, add_comm G F, he, add_zero]
  rw [subst_ne _ hi, subst_ne _ hi]

theorem linear_prime (h : pderiv r L = 1) : Prime L := by
  let F := L-p r
  have hf : pderiv r F = 0 := by rw [show F = L-p r from rfl, map_sub, h, p, pderiv_X_self, sub_self]
  have hg : pderiv r (-F) = 0 := by rw [map_neg, hf, neg_zero]
  let e := AlgEquiv.ofAlgHom _ _ (shift_one hg (neg_add_cancel _)) (shift_one hf (add_neg_cancel _))
  have he : e (p r) = L := by
    change subst r (p r + F) (p r) = L
    rw [subst_at, show F = L-p r from rfl, add_sub_cancel]
  rw [← he, MulEquiv.prime_iff e]
  exact MvPolynomial.prime_X

theorem linear_factor (hL : pderiv r L = 1) (hF : pderiv r (pderiv r F) = 0) (hd : L ∣ F) :
    F = L * pderiv r F := by
  by_cases hz : F = 0
  · rw [hz, map_zero, mul_zero]
  have hd2 : derivative (derivative (mark r F)) = 0 := by
    rw [← mark_deriv, ← mark_deriv, hF, map_zero]
  rw [derivative_eq_zero, natDegree_derivative] at hd2
  have hp : (mark r L).natDegree ≠ 0 := derivative_ne_zero.mp (by
    rw [← mark_deriv, hL, map_one]; exact one_ne_zero)
  obtain ⟨G, rfl⟩ := hd
  have hm : mark r L * mark r G ≠ 0 := by
    rw [← map_mul]
    exact (map_ne_zero_iff _ (mark_injective r)).mpr hz
  rw [map_mul, natDegree_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at hd2
  have hg : pderiv r G = 0 := by
    apply mark_injective r
    rw [mark_deriv, map_zero, derivative_eq_zero]
    omega
  rw [pderiv_mul, hL, hg, mul_zero, add_zero, one_mul]

theorem linear_unique (hL : pderiv r L = 1) (hF : pderiv r F = 1) (hd : L ∣ F) :
    F = L := by
  simpa only [hF, mul_one] using linear_factor hL (F := F) (by rw [hF, MvPolynomial.pderiv_one]) hd

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Shape ===
section
/-! The ordinary linear part is the single-edge vector. Its coordinates
sum to the number of proper descendants, so an increase at the largest
varying index forces a strict decrease at another varying index. -/
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv)
variable {d i j r n a h : ℕ} {F G H L : R} {x y : RTree}

def entry (d : ℕ) (x : RTree) : R[X] := cost d (tailQ x)

def lin (d : ℕ) (x : RTree) : R := (entry d x).coeff 1

theorem entry_zero (d : ℕ) (x : RTree) : (entry d x).coeff 0 = 1 := by
  change part d 0 _ = _
  rw [tailQ, part_sub, part_Q_zero, part_zero, MvPolynomial.constantCoeff_X, map_zero, sub_zero]

theorem entry_injective (ho : x.order = y.order) :
    entry d x = entry d y ↔ x = y := eval_tail_iff ho

theorem lin_sub (d : ℕ) (ho : x.order = y.order) :
    lin d x - lin d y = part d 1 (x.P-y.P) := by
  rw [lin, lin, ← coeff_sub, entry, entry, tail_diff ho]
  exact (near_P_one d x y).leading_Q ho

theorem deriv_P_const (d i : ℕ) (x : RTree) :
    part d 0 (pderiv i x.P) = (number x i : R) := by
  rw [part_zero, Centroid.single_deriv, number_coeff, map_natCast]

theorem deriv_Q_const (d : ℕ) (hi : i < x.order) :
    part d 0 (pderiv i x.Q) = (number x i : R) := by
  rw [part_zero, Centroid.single_deriv, Q_eq, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, number_coeff, Centroid.coeff_U, ite_eq_right hi.ne, add_zero, map_natCast]

theorem deriv_lin (hd : 0 < d) (hi : d ≤ i) (ho : x.order = y.order) :
    pderiv i (lin d x - lin d y) = (number x i : R) - number y i := by
  rw [lin_sub d ho, deriv_part hd hi, map_sub, part_sub, deriv_P_const, deriv_P_const]

theorem sum_number (x : RTree) : ∑ i ∈ Finset.range x.order, number x i = x.order - 1 := by
  have hs (s : Multiset ℕ) (h : ∀ i ∈ s, i < x.order) :
      ∑ i ∈ Finset.range x.order, s.count i = s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons j s ih =>
      have hj := h j (Multiset.mem_cons_self ..)
      have ht := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
      simp only [Multiset.count_cons, Finset.sum_add_distrib, ht, Multiset.card_cons]
      simp [hj]
  rw [show (fun i => number x i) = fun i => ((Centroid.descendants x).map order).count i from rfl,
    hs, Multiset.card_map, ← Centroid.card_descendants x, Nat.add_sub_cancel]
  intro i hi
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hi
  exact Centroid.descendant_lt hy

theorem negative_index (ho : x.order = y.order) (hr : r < x.order)
    (hr' : number y r < number x r)
    (hc : ∀ i, i < d ∨ r < i → number x i = number y i) :
    ∃ i, d ≤ i ∧ i < r ∧ number x i < number y i := by
  by_contra! h
  have hs : ∀ i, number y i ≤ number x i := by
    intro i
    rcases lt_trichotomy i r with hi | hi | hi
    · rcases lt_or_ge i d with hd | hd
      · exact (hc i (Or.inl hd)).ge
      exact h i hd hi
    · exact hi.symm ▸ hr'.le
    exact (hc i (Or.inr hi)).ge
  have he := Finset.sum_lt_sum (s := Finset.range x.order) (fun i _ => hs i)
    ⟨r, Finset.mem_range.mpr hr, hr'⟩
  rw [sum_number x, ho, sum_number y] at he
  exact lt_irrefl _ he

/-- Conditions on a normalized difference between presence and absence. -/
structure Shape (d r : ℕ) (L : R) : Prop where
  monic : pderiv r L = 1
  above : ∀ i, r < i → pderiv i L = 0
  rational : ∀ i, d ≤ i → ∃ c : ℚ, pderiv i L = MvPolynomial.C c
  negative : ∃ i, d ≤ i ∧ i < r ∧ ∃ c : ℚ, c < 0 ∧ pderiv i L = MvPolynomial.C c

theorem shape (hd : 0 < d) (hdr : d < r) (ho : x.order = y.order)
    (hr : r < x.order) (hx : number x r = 1) (hy : number y r = 0)
    (hc : ∀ i, i < d ∨ r < i → number x i = number y i) :
    Shape d r (lin d x - lin d y) := by
  have he (i : ℕ) (hi : d ≤ i) :
      pderiv i (lin d x - lin d y) = MvPolynomial.C ((number x i : ℚ) - number y i) := by
    rw [deriv_lin hd hi ho, map_sub, map_natCast, map_natCast]
  refine ⟨?_, ?_, fun i hi => ⟨_, he i hi⟩, ?_⟩
  · simp [deriv_lin hd hdr.le ho, hx, hy]
  · intro i hi
    rw [deriv_lin hd (hdr.trans hi).le ho, hc i (.inr hi), sub_self]
  obtain ⟨i, hi, hi', hi''⟩ := negative_index ho hr (by omega : number y r < number x r) hc
  exact ⟨i, hi, hi', _, sub_neg.mpr (Nat.cast_lt.mpr hi''), he i hi⟩

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Stem ===
section
/-! Simultaneous descent along large children. In the interval [r,a) with
2r > a, a child of order at least r excludes any other such child. The
ordinary linear terms therefore recover its order in both trees. -/
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_P pderiv_of_degree)
variable {d i j r n a h : ℕ} {F G H J L : R} {x y z u v w : RTree}

theorem derive_link (hu : u.order ≤ i) (z : RTree) :
    pderiv i (link u z).P = u.P * pderiv i z.Q := by
  rw [P_link, pderiv_mul, pderiv_of_degree (u.P_degree.trans_le hu), zero_mul, zero_add]

theorem derive_tip (hu : u.order ≤ z.order) :
    pderiv z.order (link u z).P = u.P := by
  rw [derive_link hu, top_deriv rfl, mul_one]

theorem derive_beyond (hu : u.order ≤ i) (hz : z.order < i) :
    pderiv i (link u z).P = 0 := by
  rw [derive_link hu, pderiv_of_degree ((bounds z).1.trans_lt hz), mul_zero]

theorem has_tip (h : pderiv i x.P ≠ 0) : ∃ u z, x = link u z ∧ i ≤ z.order := by
  have hc : ¬∀ y ∈ x.children, y.order < i := fun hh => h (pderiv_P hh)
  push Not at hc
  obtain ⟨z, hz, hi⟩ := hc
  obtain ⟨u, he⟩ := link_of_child hz
  exact ⟨u, z, he, hi⟩

theorem pair_tip (hd : 0 < d) (hz : d < z.order) (hu : u.order ≤ d)
    (ho : (link u z).order = y.order) (hp : Near d 2 (link u z).P y.P) :
    ∃ v w, y = link v w ∧ w.order = z.order ∧ u.order = v.order := by
  have hzero : part d 0 (pderiv z.order y.P) = 1 := by
    rw [← hp.deriv hd hz.le 0 (by decide), derive_tip (hu.trans hz.le), part_P_zero]
  have hn : pderiv z.order y.P ≠ 0 := fun h => by simp [h, part] at hzero
  obtain ⟨v, w, rfl, hw⟩ := has_tip hn
  rw [order_link, order_link] at ho
  have he : w.order = z.order := by
    by_contra hh
    have hk := hp.deriv hd (hz.le.trans hw) 0 (by decide)
    rw [derive_beyond (by omega) (by omega), derive_tip (by omega), part_P_zero] at hk
    simp [part] at hk
  exact ⟨v, w, rfl, he, by omega⟩

/-- Data unchanged when an earlier segment agrees to the required
ordinary degree. The high pderiv_zero derivatives refer to the first difference. -/
structure Trace (d h : ℕ) (L J : R) (x y : RTree) : Prop where
  order : x.order = y.order
  near : Near d (h+1) x.P y.P
  high : ∀ i, d ≤ i → pderiv i (part d (h+1) (x.P-y.P)) = pderiv i L * J

theorem Trace.pair (ht : Trace d h L J x y) (hd : 0 < d) (hdr : d < r)
    (hh : 0 < h) (hL : Shape d r L) (hJ : J ≠ 0) (hs : x.order ≤ r+d) :
    ∃ u v z w, x = link u z ∧ y = link v w ∧ z.order = w.order ∧ r ≤ z.order ∧
      u.order = v.order ∧ u.order ≤ d := by
  have hm := ht.high r hdr.le
  rw [hL.monic, one_mul, deriv_part hd hdr.le, map_sub] at hm
  have ho := ht.order
  have hp := ht.near.mono (show 2 ≤ h+1 by omega)
  by_cases hx : pderiv r x.P ≠ 0
  · obtain ⟨u, z, rfl, hz⟩ := has_tip hx
    rw [order_link] at hs
    obtain ⟨v, w, he, hw, hu⟩ := pair_tip hd (hdr.trans_le hz) (by omega) ho hp
    exact ⟨u, v, z, w, rfl, he, hw.symm, hz, hu, by omega⟩
  have hy : pderiv r y.P ≠ 0 := by
    intro hy
    apply hJ
    simp [← hm, hy, not_ne_iff.mp hx, part]
  obtain ⟨v, w, rfl, hw⟩ := has_tip hy
  rw [order_link] at ho
  have ho' : (link v w).order = x.order := ht.order.symm
  obtain ⟨u, z, he, hz, hv⟩ := pair_tip hd (hdr.trans_le hw) (by omega) ho'
    (fun i hi => (hp i hi).symm)
  exact ⟨u, v, z, w, he, rfl, hz, hw.trans_eq hz.symm, hv.symm, by omega⟩

theorem Trace.frame (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hz : d ≤ z.order) (hu : u.order ≤ d) (hv : v.order ≤ d)
    (ho : z.order = w.order) :
    Near d h u.P v.P ∧ part d h (u.P-v.P) = pderiv z.order L * J := by
  have hf := ht.near.deriv hd hz
  have he := ht.high z.order hz
  rw [deriv_part hd hz, map_sub] at he
  have hx := derive_tip (hu.trans hz)
  have hy : pderiv z.order (link v w).P = v.P := by
    rw [ho]
    exact derive_tip (hv.trans (hz.trans_eq ho))
  rw [hx, hy] at hf he
  exact ⟨hf, he⟩

theorem near_tail (hu : Near d n u.P v.P) (ho : z.order = w.order)
    (hp : Near d n (link u z).P (link v w).P) : Near d n z.P w.P := by
  rw [P_link, P_link] at hp
  exact (hu.cancel hp (part_P_zero ..)).toP ho

theorem link_first (hu : Near d n u.P v.P) (ho : z.order = w.order)
    (hz : Near d n z.P w.P) :
    part d n ((link u z).P-(link v w).P) = part d n (u.P-v.P) + part d n (z.P-w.P) := by
  rw [P_link, P_link, hu.product_first (hz.toQ ho), part_P_zero, part_Q_zero,
    mul_one, one_mul, hz.leading_Q ho]

theorem deriv_part_small (hi : d ≤ i) (hu : u.order ≤ d) (hv : v.order ≤ d) (n : ℕ) :
    pderiv i (part d n (u.P-v.P)) = 0 := by
  apply pderiv_of_degree
  refine (part_degree ..).trans_lt ?_
  rw [map_sub]
  exact (natDegree_sub_le ..).trans_lt
    (max_lt_iff.mpr ⟨u.P_degree.trans_le (hu.trans hi), v.P_degree.trans_le (hv.trans hi)⟩)

theorem Trace.descend (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : r < z.order) (hu : u.order ≤ d) (hv : v.order ≤ d) (ho : z.order = w.order) :
    Trace d h L J z w := by
  obtain ⟨hf, he⟩ := ht.frame hd (hdr.trans hz).le hu hv ho
  rw [hL.above _ hz, zero_mul] at he
  have hf' := near_succ.mpr ⟨hf, he⟩
  have hy := near_tail hf' ho ht.near
  refine ⟨ho, hy, ?_⟩
  intro i hi
  have hm := ht.high i hi
  rwa [link_first hf' ho hy, map_add, deriv_part_small hi hu hv, zero_add] at hm

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.AtSplit ===
section
/-! At the r-edge the frame contributes J and the lower tree contributes
−J in the first varying ordinary degree. The derivative inside the lower
tree has weight strictly less than r-i. Thus the two layers at and above
that boundary can be compared without any additional path choices. -/
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_complete pderiv_layer)
variable {d i r n a h : ℕ} {F G H J L : R} {x y z u v w : RTree}

theorem Near.derive_last (hd : 0 < d) (hi : d ≤ i) (he : Near d h F G)
    (hz : pderiv i (part d h (F-G)) = 0) :
    Near d h (pderiv i F) (pderiv i G) := by
  intro k hk
  rw [← deriv_part hd hi, ← deriv_part hd hi]
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with h' | h'
  · rw [← Nat.succ_eq_add_one, h', ← sub_eq_zero, ← map_sub, ← part_sub, hz]
  rw [he _ h']

theorem deriv_Q_first (hz : z.order = r) (hw : w.order = r) (hi : 0 < i) (hi' : i ≤ r)
    (he : Near d h (pderiv i z.P) (pderiv i w.P)) :
    part d h (pderiv i z.Q - pderiv i w.Q) =
      part d h (pderiv i (z.P-w.P)) + layer (part d h (z.P-w.P)) (r-i) := by
  have ht := (he.complete (r-i)) h (Nat.lt_succ_self _)
  rw [Q_eq, Q_eq, map_add, map_add, U, U, hz, hw,
    pderiv_complete _ hi hi', pderiv_complete _ hi hi', map_sub]
  simp only [part_add, part_sub, layer_part, Path.layer_sub, ht]
  ring

theorem Trace.split_data (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order ≤ d) :
    Near d h u.P v.P ∧ part d h (u.P-v.P) = J ∧
    Near d h z.P w.P ∧ part d h (z.P-w.P) = -J := by
  have ho := hz.trans hw.symm
  obtain ⟨hf, he⟩ := ht.frame hd (hdr.le.trans_eq hz.symm) hu hv ho
  rw [hz, hL.monic, one_mul] at he
  obtain ⟨hn, hh⟩ := near_succ.mp ht.near
  have hy := near_tail hf ho hn
  rw [link_first hf ho hy, he] at hh
  exact ⟨hf, he, hy, eq_neg_of_add_eq_zero_right hh⟩

/-- The correction at weight r-i comes from completing the lower tree.
The ordinary leading parts in the two subtrees cancel before differentiation. -/
theorem Trace.split_mark (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order ≤ d)
    (hi : d ≤ i) (hi' : i < r) :
    pderiv i L * J = J * (number z i : R) +
      (part d h (pderiv i (z.P-w.P)) - layer J (r-i)) := by
  obtain ⟨hf, he, hy, hh⟩ := ht.split_data hd hdr hL hz hw hu hv
  have hj : pderiv i J = 0 := he ▸ deriv_part_small hi hu hv h
  have ho := hz.trans hw.symm
  have hp := hy.derive_last hd hi (by rw [hh, map_neg, hj, neg_zero])
  have hq := (hy.toQ ho).derive_last hd hi
    (by rw [hy.leading_Q ho, hh, map_neg, hj, neg_zero])
  have hm := ht.high i hi
  rw [deriv_part hd hi, map_sub, derive_link (hu.trans hi), derive_link (hv.trans hi),
    hf.product_first hq, he, deriv_Q_const d (hi'.trans_eq hz.symm), part_P_zero, one_mul,
    deriv_Q_first hz hw (hd.trans_le hi) hi'.le hp, hh, show layer (-J) (r-i) = -layer J (r-i)
      by simp [layer], ← sub_eq_add_neg] at hm
  exact hm.symm

theorem vanish_above (hz : z.order = r) (hw : w.order = r) (hi : r ≤ n+i) (d h : ℕ) :
    layer (part d h (pderiv i (z.P-w.P))) n = 0 := by
  have h₁ : layer (z.P-w.P) (n+i) = 0 := by
    rw [Path.layer_sub, show layer z.P (n+i) = 0 from
      coeff_eq_zero_of_natDegree_lt (z.P_degree.trans_le (hz.trans_le hi)),
      show layer w.P (n+i) = 0 from coeff_eq_zero_of_natDegree_lt
        (w.P_degree.trans_le (hw.trans_le hi)), sub_zero]
  have h₂ := pderiv_layer (z.P-w.P) (n+i) i
  rw [h₁, map_zero, ite_eq_left (by omega), Nat.add_sub_cancel] at h₂
  rw [layer_part, ← h₂, part, map_zero, coeff_zero]

theorem layer_const_mul (c : ℚ) (F : R) (n : ℕ) :
    layer (MvPolynomial.C c * F) n = MvPolynomial.C c * layer F n := by
  have hc : wt (MvPolynomial.C c) = C (MvPolynomial.C c) := by
    simp [wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [layer, map_mul, hc, coeff_C_mul]
  rfl

theorem Trace.scalar (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order ≤ d)
    (hi : d ≤ i) (hi' : i < r) {c : ℚ} (hc : pderiv i L = MvPolynomial.C c)
    (hn : r-i ≤ n) (hj : layer J n ≠ 0) :
    c = (number z i : ℚ) - if n = r-i then 1 else 0 := by
  have he := ht.split_mark hd hdr hL hz hw hu hv hi hi'
  rw [hc, mul_comm J, ← map_natCast (MvPolynomial.C (σ := ℕ) (R := ℚ)) (number z i)] at he
  have hh := congrArg (fun A => layer A n) he
  rw [layer_const_mul, Connected.layer_add, layer_const_mul, Path.layer_sub,
    vanish_above hz hw (by omega), zero_sub] at hh
  have hp : layer (layer J (r-i)) n = if n = r-i then layer J n else 0 := by
    rw [layer, layer_pure, coeff_C_mul_X_pow]
    split
    · next h' => rw [h']
    rfl
  rw [hp] at hh
  apply MvPolynomial.C_injective (σ := ℕ)
  apply mul_right_cancel₀ hj
  rw [hh, map_sub, sub_mul]
  split <;> simp [sub_eq_add_neg]

theorem Trace.no_split (ht : Trace d h L J (link u z) (link v w))
    (hd : 0 < d) (hdr : d < r) (hL : Shape d r L) (hJ : J ≠ 0)
    (hz : z.order = r) (hw : w.order = r) (hu : u.order ≤ d) (hv : v.order = u.order) :
    False := by
  have hvd := hv.trans_le hu
  obtain ⟨_, he, _⟩ := ht.split_data hd hdr hL hz hw hu hvd
  obtain ⟨b, B, hb, hlt, _, hb', hB⟩ := two_weights hu hv (he.trans_ne hJ)
  rw [he] at hb' hB
  by_cases hk : b ≤ r-d
  · have hi : d ≤ r-b := by omega
    have hi' : r-b < r := by omega
    obtain ⟨c, hc⟩ := hL.rational _ hi
    have h1 := ht.scalar hd hdr hL hz hw hu hvd hi hi' hc (by omega) hb'
    have h2 := ht.scalar hd hdr hL hz hw hu hvd hi hi' hc (by omega) hB
    rw [ite_eq_left (by omega)] at h1
    rw [ite_eq_right (by omega)] at h2
    exact one_ne_zero (sub_right_injective (h1.symm.trans h2))
  obtain ⟨i, hi, hi', c, hc, hc'⟩ := hL.negative
  have h1 := ht.scalar hd hdr hL hz hw hu hvd hi hi' hc' (by omega) hb'
  rw [ite_eq_right (by omega), sub_zero] at h1
  exact hc.not_ge (h1.symm ▸ Nat.cast_nonneg _)

end StanleyM3.HighCol
end

end
