import Mathlib.Data.Real.Basic

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace OneInclusion

inductive Row : Nat → Type where
  | nil : Row 0
  | cons {n : Nat} (bit : Bool) (tail : Row n) : Row (n+1)
  deriving DecidableEq

open Row

variable {n k : Nat}

def size : {n : Nat} → Row n → Nat
  | 0, nil => 0
  | _+1, cons b s => size s + if b then 1 else 0

def Agree : {n : Nat} → Row n → Row n → Row n → Prop
  | 0, nil, nil, nil => True
  | _+1, cons b s, cons c x, cons e y => (b = true → c = e) ∧ Agree s x y

def Shatters (F : Row n → Prop) (s : Row n) : Prop :=
  ∀ y : Row n, ∃ x, F x ∧ Agree s x y

def VCAtMost (F : Row n → Prop) (d : Nat) : Prop :=
  ∀ s : Row n, Shatters F s → size s ≤ d

abbrev Weight (n : Nat) := Row n → Nat

variable {M : Type}

def slice (w : Row (n+1) → M) (b : Bool) : Row n → M :=
  fun x => w (cons b x)

section Ordered

variable [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]

local instance : Std.Associative (α := M) (· + ·) :=
  ⟨add_assoc⟩
local instance : Std.Commutative (α := M) (· + ·) :=
  ⟨add_comm⟩

def support (w : Row n → M) (x : Row n) : Prop := w x ≠ 0

def total : {n : Nat} → (Row n → M) → M
  | 0, w => w nil
  | n+1, w => total (n := n) (slice w false) + total (n := n) (slice w true)

def edgeMass : {n : Nat} → (Row n → M) → M
  | 0, _ => 0
  | n+1, w => edgeMass (n := n) (slice w false) + edgeMass (n := n) (slice w true)
      + total (fun x => min (slice w false x) (slice w true x))

def lower (u v : Row n → M) : Row n → M := fun x => min (u x) (v x)

omit [LinearOrder M] [IsOrderedAddMonoid M]  in
theorem total_add (u v : Row n → M) :
    total (fun x => u x + v x) = total u + total v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₀ := ih (slice u false) (slice v false)
    have h₁ := ih (slice u true) (slice v true)
    simp only [total]
    unfold slice at h₀ h₁ ⊢
    dsimp only
    rw [h₀, h₁]
    first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem total_mono (u v : Row n → M) (h : ∀ x, u x ≤ v x) :
    total u ≤ total v := by
  induction n with
  | zero => exact h nil
  | succ n ih =>
    simp only [total]
    exact add_le_add (ih _ _ fun x => h (cons false x))
      (ih _ _ fun x => h (cons true x))

omit [AddCommMonoid M] [IsOrderedAddMonoid M] in
theorem min_left {x y : M} (h : x ≤ y) : min x y = x :=
  Std.le_antisymm Std.min_le_left (Std.le_min_iff.mpr ⟨Std.le_refl _, h⟩)

omit [AddCommMonoid M] [IsOrderedAddMonoid M] in
theorem min_right {x y : M} (h : y ≤ x) : min x y = y :=
  Std.le_antisymm Std.min_le_right (Std.le_min_iff.mpr ⟨h, Std.le_refl _⟩)

omit [AddCommMonoid M] [IsOrderedAddMonoid M] in
theorem min_swap (x y : M) : min x y = min y x := by
  rcases Std.le_total (a := x) (b := y) with h | h
  · rw [min_left h, min_right h]
  · rw [min_right h, min_left h]

section Sorting

omit [AddCommMonoid M] [IsOrderedAddMonoid M]  in
theorem max_left {x y : M} (h : y ≤ x) : max x y = x :=
  Std.le_antisymm (Std.max_le_iff.mpr ⟨Std.le_refl _, h⟩) Std.left_le_max

omit [AddCommMonoid M] [IsOrderedAddMonoid M]  in
theorem max_right {x y : M} (h : x ≤ y) : max x y = y :=
  Std.le_antisymm (Std.max_le_iff.mpr ⟨h, Std.le_refl _⟩) Std.right_le_max

def upper (u v : Row n → M) : Row n → M := fun x => max (u x) (v x)

omit [IsOrderedAddMonoid M] in
theorem max_min_add (x y : M) : max x y + min x y = x + y := by
  rcases Std.le_total (a := x) (b := y) with h | h
  · rw [max_right h, min_left h, add_comm]
  · rw [max_left h, min_right h]

omit [IsOrderedAddMonoid M] in
theorem total_split (u v : Row n → M) :
    total (upper u v) + total (lower u v) = total u + total v := by
  rw [← total_add, ← total_add]
  congr 1
  funext x
  exact max_min_add _ _

theorem sort_pair (a b c d : M) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  rw [← max_min_add (min a c) (min b d)]
  apply add_le_add
  · exact Std.max_le_iff.mpr
      ⟨Std.le_min_iff.mpr ⟨Std.le_trans Std.min_le_left Std.left_le_max,
                            Std.le_trans Std.min_le_right Std.left_le_max⟩,
       Std.le_min_iff.mpr ⟨Std.le_trans Std.min_le_left Std.right_le_max,
                            Std.le_trans Std.min_le_right Std.right_le_max⟩⟩
  · exact Std.le_min_iff.mpr
      ⟨Std.le_min_iff.mpr ⟨Std.le_trans Std.min_le_left Std.min_le_left,
                            Std.le_trans Std.min_le_right Std.min_le_left⟩,
       Std.le_min_iff.mpr ⟨Std.le_trans Std.min_le_left Std.min_le_right,
                            Std.le_trans Std.min_le_right Std.min_le_right⟩⟩

theorem edge_sort (u v : Row n → M) :
    edgeMass u + edgeMass v ≤ edgeMass (upper u v) + edgeMass (lower u v) := by
  induction n with
  | zero => simp only [edgeMass]; exact Std.le_refl _
  | succ n ih =>
    have h₀ := ih (slice u false) (slice v false)
    have h₁ := ih (slice u true) (slice v true)
    have h₂ :
        total (lower (slice u false) (slice u true)) +
        total (lower (slice v false) (slice v true)) ≤
        total (lower (slice (upper u v) false) (slice (upper u v) true)) +
        total (lower (slice (lower u v) false) (slice (lower u v) true)) := by
      rw [← total_add, ← total_add]
      exact total_mono _ _ fun x => sort_pair (u (cons false x)) (v (cons false x))
        (u (cons true x)) (v (cons true x))
    have h := add_le_add (add_le_add h₀ h₁) h₂
    simp only [edgeMass]
    unfold upper lower slice at h ⊢
    dsimp only at h ⊢
    ac_nf at h ⊢

omit [IsOrderedAddMonoid M]  in

theorem shatters_upper (w : Row (n+1) → M) (s : Row n)
    (h : Shatters (support (upper (slice w false) (slice w true))) s) :
    Shatters (support w) (cons false s) := by
  intro y
  cases y with
  | cons b y =>
    obtain ⟨x, hx, ha⟩ := h y
    simp only [support, upper, slice] at hx
    by_cases h₀ : w (cons false x) = 0
    · have h₁ : w (cons true x) ≠ 0 := by
        intro hz
        rw [h₀, hz, max_left (Std.le_refl 0)] at hx
        exact hx rfl
      exact ⟨cons true x, h₁, by simp [Agree, ha]⟩
    · exact ⟨cons false x, h₀, by simp [Agree, ha]⟩

omit [IsOrderedAddMonoid M]  in

theorem shatters_lower (w : Row (n+1) → M) (hw : ∀ x, 0 ≤ w x) (s : Row n)
    (h : Shatters (support (lower (slice w false) (slice w true))) s) :
    Shatters (support w) (cons true s) := by
  intro y
  cases y with
  | cons b y =>
    obtain ⟨x, hx, ha⟩ := h y
    refine ⟨cons b x, ?_, by simp [Agree, ha]⟩
    simp only [support, lower, slice] at hx
    intro hz
    cases b
    · rw [hz, min_left (hw _)] at hx
      exact hx rfl
    · rw [hz, min_right (hw _)] at hx
      exact hx rfl

theorem smul_mono {a b : Nat} (h : a ≤ b) {x : M} (hx : 0 ≤ x) : a • x ≤ b • x := by
  induction h with
  | refl => exact Std.le_refl _
  | step _ ih =>
    rw [succ_nsmul]
    have hh := add_le_add ih hx
    rw [add_zero] at hh
    exact hh

theorem edge_budget (w : Row n → M) (hw : ∀ x, 0 ≤ w x) (d offset : Nat)
    (h : ∀ s, Shatters (support w) s → size s + offset ≤ d) :
    edgeMass w + offset • total w ≤ d • total w := by
  induction n generalizing offset with
  | zero =>
    simp only [edgeMass, total, zero_add]
    by_cases he : w nil = 0
    · rw [he, nsmul_zero, nsmul_zero]
    · have hs : Shatters (support w) nil := by
        intro y
        cases y
        exact ⟨nil, he, trivial⟩
      have bound := h nil hs
      simp only [size, Nat.zero_add] at bound
      exact smul_mono bound (hw _)
  | succ n ih =>
    let u := slice w false
    let v := slice w true
    have hu : ∀ s, Shatters (support (upper u v)) s → size s + offset ≤ d := by
      intro s hs
      simpa [size] using h _ (shatters_upper w s hs)
    have hl : ∀ s, Shatters (support (lower u v)) s → size s + (offset+1) ≤ d := by
      intro s hs
      have h' := h _ (shatters_lower w hw s hs)
      simp only [size, ↓reduceIte] at h'
      omega
    have hnu : ∀ x, 0 ≤ upper u v x :=
      fun x => Std.le_trans (hw (cons false x)) Std.left_le_max
    have hnl : ∀ x, 0 ≤ lower u v x := fun x =>
      Std.le_min_iff.mpr ⟨hw (cons false x), hw (cons true x)⟩
    have iu := ih (upper u v) hnu offset hu
    have il := ih (lower u v) hnl (offset+1) hl
    rw [succ_nsmul] at il
    have h2 : total w = total (upper u v) + total (lower u v) := by
      rw [total_split, total]
    change edgeMass u + edgeMass v + total (lower u v) + offset • total w ≤ d • total w
    rw [h2, nsmul_add, nsmul_add]
    have h₃ := add_le_add_left (edge_sort u v) (total (lower u v))
    have h₄ := add_le_add_left h₃ (offset • total (upper u v) + offset • total (lower u v))
    apply Std.le_trans h₄
    have h₅ := add_le_add iu il
    ac_nf at h₅ ⊢

end Sorting

theorem weighted_edges (w : Row n → M) (d : Nat) (hw : ∀ x, 0 ≤ w x)
    (h : VCAtMost (support w) d) :
    edgeMass w ≤ d • total w := by
  classical
  letI : Max M := ⟨fun a b => if a ≤ b then b else a⟩
  letI : Std.LawfulOrderSup M := by
    constructor
    intro a b c
    change (if a ≤ b then b else a) ≤ c ↔ a ≤ c ∧ b ≤ c
    split
    next h => exact ⟨fun hb => ⟨Std.le_trans h hb, hb⟩, fun t => t.2⟩
    next h =>
      have hh : b ≤ a := Std.le_total.resolve_left h
      exact ⟨fun ha => ⟨ha, Std.le_trans hh ha⟩, fun t => t.1⟩
  simpa only [zero_nsmul, add_zero] using
    edge_budget w hw d 0 (by simpa [VCAtMost] using h)
end Ordered

noncomputable def indicator (F : Row n → Prop) : Weight n := by
  classical
  exact fun x => if F x then 1 else 0

theorem support_indicator (F : Row n → Prop) : support (indicator F) = F := by
  funext x
  by_cases h : F x <;> simp [support, indicator, h]

noncomputable def vertices (F : Row n → Prop) := total (indicator F)
noncomputable def edges (F : Row n → Prop) := edgeMass (indicator F)

theorem edges_le (F : Row n → Prop) (d : Nat) (h : VCAtMost F d) :
    edges F ≤ d * vertices F := by
  exact weighted_edges (indicator F) d (fun x => Nat.zero_le _) (by rw [support_indicator] <;> exact h)

def distance : {n : Nat} → Row n → Row n → Nat
  | 0, nil, nil => 0
  | _+1, cons b x, cons c y => if b = c then distance x y else distance x y + 1

theorem distance_zero (x y : Row n) : distance x y = 0 ↔ x = y := by
  induction n with
  | zero => cases x; cases y; simp [distance]
  | succ n ih =>
    cases x with
    | cons a x =>
      cases y with
      | cons b y => cases a <;> cases b <;> simp [distance, ih]

section PairSums

variable [AddCommMonoid M]

local instance : Std.Associative (α := M) (· + ·) :=
  ⟨add_assoc⟩
local instance : Std.Commutative (α := M) (· + ·) :=
  ⟨add_comm⟩

theorem total_succ (f : Row (n+1) → M) :
    total f = total (fun x => f (cons false x)) + total (fun x => f (cons true x)) := by
  rw [total]
  rfl

theorem total_zero : total (n := n) (fun _ => (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total_succ, ih, add_zero]

theorem total_single (x : Row n) (f : Row n → M) :
    total (fun y => if x = y then f y else 0) = f x := by
  induction n with
  | zero => cases x; simp [total]
  | succ n ih =>
    cases x with
    | cons b x =>
      cases b <;> simp [total_succ, total_zero, ih, add_zero, zero_add]

variable [LinearOrder M]

def pairSum (u v : Row n → M) :=
  total (fun x => total (fun y =>
    if distance x y = 1 then min (u x) (v y) else 0))

theorem pairSum_succ (u v : Row (n+1) → M) :
    pairSum u v =
      pairSum (slice u false) (slice v false) + total (lower (slice u false) (slice v true))
      + (total (lower (slice u true) (slice v false)) + pairSum (slice u true) (slice v true)) := by
  have step : ∀ k : Nat, k + 1 = 1 ↔ k = 0 := by intro k; omega
  unfold pairSum lower slice
  simp only [total_succ, distance, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, step, distance_zero, total_single, total_add]

theorem edgeMass_correct (w : Row n → M) :
    (total (fun x => total (fun y =>
      if distance x y = 1 then min (w x) (w y) else 0))) = 2 • edgeMass w := by
  change pairSum w w = 2 • edgeMass w
  induction n with
  | zero => simp [pairSum, total, distance, edgeMass, nsmul_zero]
  | succ n ih =>
    have swap : lower (slice w true) (slice w false) = lower (slice w false) (slice w true) := by
      funext x
      apply min_swap
    rw [pairSum_succ, swap, ih, ih, edgeMass]
    have twice (a : M) : 2 • a = a + a := by
      rw [succ_nsmul, one_nsmul]
    simp only [twice]
    unfold lower
    first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

end PairSums

theorem weighted_pairs [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]

    (w : Row n → M) (d : Nat) (hw : ∀ x, 0 ≤ w x) (h : VCAtMost (support w) d) :
    total (fun x => total (fun y =>
      if distance x y = 1 then min (w x) (w y) else 0)) ≤ 2 • (d • total w) := by
  rw [edgeMass_correct]
  exact nsmul_le_nsmul_right (weighted_edges w d hw h) 2

theorem rational_edges (w : Row n → Rat) (d : Nat) (hw : ∀ x, 0 ≤ w x)
    (h : VCAtMost (support w) d) :
    edgeMass w ≤ (d : Rat) * total w := by
  have h' := weighted_edges w d hw h
  rw [nsmul_eq_mul] at h'
  exact h'

theorem edge_count_correct (F : Row n → Prop) :
    (total (fun x => total (fun y =>
      if distance x y = 1 then min (indicator F x) (indicator F y) else 0))) =
      2 * edges F :=
  edgeMass_correct (indicator F)

inductive Projection : Nat → Nat → Type where
  | done : Projection 0 0
  | skip {n k : Nat} (p : Projection n k) : Projection (n+1) k
  | keep {n k : Nat} (p : Projection n k) : Projection (n+1) (k+1)

namespace Projection

def read : {n k : Nat} → Projection n k → Row n → Row k
  | _, _, done, nil => nil
  | _, _, skip p, cons _ x => read p x
  | _, _, keep p, cons b x => cons b (read p x)

def pad : {n k : Nat} → Projection n k → Row k → Row n
  | _, _, done, nil => nil
  | _, _, skip p, x => cons false (pad p x)
  | _, _, keep p, cons b x => cons b (pad p x)

theorem size_pad (p : Projection n k) (s : Row k) : size (p.pad s) = size s := by
  induction p with
  | done => cases s; rfl
  | skip p ih => simp [pad, size, ih]
  | keep p ih => cases s; simp [pad, size, ih]

theorem agree_pad (p : Projection n k) (x y : Row n) (s : Row k) :
    Agree (p.pad s) x y ↔ Agree s (p.read x) (p.read y) := by
  induction p with
  | done => cases x; cases y; cases s; rfl
  | skip p ih => cases x; cases y; simp [pad, read, Agree, ih]
  | keep p ih => cases x; cases y; cases s; simp [pad, read, Agree, ih]

def project (p : Projection n k) (F : Row n → Prop) : Row k → Prop :=
  fun y => ∃ x, F x ∧ p.read x = y

theorem shattering_lifts (p : Projection n k) (F : Row n → Prop) (s : Row k)
    (h : Shatters (p.project F) s) : Shatters F (p.pad s) := by
  intro y
  obtain ⟨z, ⟨x, hx, rfl⟩, ha⟩ := h (p.read y)
  exact ⟨x, hx, (p.agree_pad x y s).mpr ha⟩

theorem vc_project (p : Projection n k) (F : Row n → Prop) (d : Nat)
    (h : VCAtMost F d) : VCAtMost (p.project F) d := by
  intro s hs
  simpa [size_pad] using h _ (p.shattering_lifts F s hs)

theorem projected_edges (p : Projection n k) (F : Row n → Prop) (d : Nat)
    (h : VCAtMost F d) :
    edges (p.project F) ≤ d * vertices (p.project F) :=
  edges_le _ d (p.vc_project F d h)

theorem projected_weighted_edges [AddCommMonoid M] [LinearOrder M]
    [IsOrderedAddMonoid M]  (p : Projection n k) (F : Row n → Prop)
    (d : Nat) (h : VCAtMost F d) (w : Row k → M) (hw : ∀ y, 0 ≤ w y)
    (sub : ∀ y, w y ≠ 0 → p.project F y) :
    edgeMass w ≤ d • total w := by
  apply weighted_edges w d hw
  intro s hs
  apply p.vc_project F d h s
  intro y
  obtain ⟨x, hx, ha⟩ := hs y
  exact ⟨x, sub x hx, ha⟩

end Projection

def branch (F : Row (n+1) → Prop) (b : Bool) : Row n → Prop :=
  fun x => F (cons b x)

def union (F G : Row n → Prop) : Row n → Prop := fun x => F x ∨ G x
def inter (F G : Row n → Prop) : Row n → Prop := fun x => F x ∧ G x

theorem vertices_split (F : Row (n+1) → Prop) :
    vertices F = vertices (branch F false) + vertices (branch F true) := by
  unfold vertices
  rw [total_succ]
  rfl

theorem vertices_union_inter (F G : Row n → Prop) :
    vertices (union F G) + vertices (inter F G) = vertices F + vertices G := by
  unfold vertices
  rw [← total_add, ← total_add]
  congr 1
  funext x
  by_cases hx : F x <;> by_cases hy : G x <;> simp [indicator, union, inter, hx, hy]

theorem vertices_mono (F G : Row n → Prop) (h : ∀ x, F x → G x) :
    vertices F ≤ vertices G := by
  apply total_mono
  intro x
  by_cases hx : F x
  · simp [indicator, hx, h x hx]
  · simp [indicator, hx]

namespace Projection

theorem read_branch (p : Projection n k) (F : Row (n+1) → Prop) (b : Bool) :
    branch ((keep p).project F) b = p.project (branch F b) := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, hx, e⟩
    cases x with
    | cons c x =>
      simp only [read, cons.injEq] at e
      obtain ⟨rfl, ey⟩ := e
      exact ⟨x, hx, ey⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨cons b x, hx, rfl⟩

theorem project_skip (p : Projection n k) (F : Row (n+1) → Prop) :
    (skip p).project F = p.project (union (branch F false) (branch F true)) := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | cons b x =>
      cases b
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
  · rintro ⟨x, hx | hx, rfl⟩
    · exact ⟨cons false x, hx, rfl⟩
    · exact ⟨cons true x, hx, rfl⟩

theorem project_union (p : Projection n k) (F G : Row n → Prop) :
    p.project (union F G) = union (p.project F) (p.project G) := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

theorem project_inter (p : Projection n k) (F G : Row n → Prop) :
    ∀ y, p.project (inter F G) y → inter (p.project F) (p.project G) y := by
  rintro y ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨⟨x, hx, rfl⟩, ⟨x, hx', rfl⟩⟩

theorem projected_split (p : Projection n k) (F : Row (n+1) → Prop) :
    vertices (p.project (union (branch F false) (branch F true))) +
    vertices (p.project (inter (branch F false) (branch F true))) ≤
    vertices ((keep p).project F) := by
  rw [vertices_split, read_branch, read_branch, project_union,
    ← vertices_union_inter (p.project (branch F false)) (p.project (branch F true))]
  exact Nat.add_le_add_left (vertices_mono _ _ (p.project_inter _ _)) _

end Projection

def selected : {n : Nat} → (s : Row n) → Projection n (size s)
  | 0, nil => .done
  | _+1, cons false s => .skip (selected s)
  | _+1, cons true s => .keep (selected s)

def maskSum (a b : Nat) : {n : Nat} → Weight n → Nat
  | 0, w => w nil
  | n+1, w => b * maskSum a b (n := n) (slice w false)
             + a * maskSum a b (n := n) (slice w true)

theorem maskSum_add (a b : Nat) (u v : Weight n) :
    maskSum a b (fun s => u s + v s) = maskSum a b u + maskSum a b v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₀ := ih (slice u false) (slice v false)
    have h₁ := ih (slice u true) (slice v true)
    simp only [maskSum]
    unfold slice at h₀ h₁ ⊢
    dsimp only
    rw [h₀, h₁, Nat.mul_add, Nat.mul_add]
    omega

theorem maskSum_mono (a b : Nat) (u v : Weight n) (h : ∀ s, u s ≤ v s) :
    maskSum a b u ≤ maskSum a b v := by
  induction n with
  | zero => exact h nil
  | succ n ih =>
    simp only [maskSum]
    exact Nat.add_le_add (Nat.mul_le_mul_left b (ih _ _ fun s => h (cons false s)))
      (Nat.mul_le_mul_left a (ih _ _ fun s => h (cons true s)))

theorem maskSum_one (a b : Nat) (n : Nat) :
    maskSum a b (n := n) (fun _ => 1) = (a+b)^n := by
  induction n with
  | zero => simp [maskSum]
  | succ n ih =>
    simp only [maskSum]
    unfold slice
    dsimp only
    rw [ih, ← Nat.add_mul, Nat.add_comm b a, Nat.pow_succ']

noncomputable def traceCount (F : Row n → Prop) : Weight n :=
  fun s => vertices ((selected s).project F)

noncomputable def projectionSum (a b : Nat) (F : Row n → Prop) :=
  maskSum a b (traceCount F)

theorem projection_split (a b : Nat) (F : Row (n+1) → Prop) :
    (a+b) * projectionSum a b (union (branch F false) (branch F true)) +
    a * projectionSum a b (inter (branch F false) (branch F true)) ≤
    projectionSum a b F := by
  let U := union (branch F false) (branch F true)
  let I := inter (branch F false) (branch F true)
  have h₀ : slice (traceCount F) false = traceCount U := by
    funext s
    exact congrArg vertices ((selected s).project_skip F)
  have h₁ : maskSum a b (traceCount U) + maskSum a b (traceCount I)
      ≤ maskSum a b (slice (traceCount F) true) := by
    rw [← maskSum_add]
    exact maskSum_mono a b _ _ fun s => (selected s).projected_split F
  change (a+b) * maskSum a b (traceCount U) + a * maskSum a b (traceCount I)
    ≤ maskSum a b (traceCount F)
  rw [maskSum, h₀, Nat.add_mul]
  have h₂ := Nat.mul_le_mul_left a h₁
  rw [Nat.mul_add] at h₂
  omega

theorem empty_projection (F : Row 0 → Prop) : Projection.done.project F = F := by
  funext y
  cases y
  apply propext
  constructor
  · rintro ⟨x, hx, _⟩
    cases x
    exact hx
  · exact fun hx => ⟨nil, hx, rfl⟩

theorem shatters_union (F : Row (n+1) → Prop) (s : Row n)
    (h : Shatters (union (branch F false) (branch F true)) s) :
    Shatters F (cons false s) := by
  intro y
  cases y with
  | cons b y =>
    obtain ⟨x, hx | hx, ha⟩ := h y
    · exact ⟨cons false x, hx, by simp [Agree, ha]⟩
    · exact ⟨cons true x, hx, by simp [Agree, ha]⟩

theorem shatters_inter (F : Row (n+1) → Prop) (s : Row n)
    (h : Shatters (inter (branch F false) (branch F true)) s) :
    Shatters F (cons true s) := by
  intro y
  cases y with
  | cons b y =>
    obtain ⟨x, ⟨h₀, h₁⟩, ha⟩ := h y
    cases b
    · exact ⟨cons false x, h₀, by simp [Agree, ha]⟩
    · exact ⟨cons true x, h₁, by simp [Agree, ha]⟩

theorem powers_compare (a b d offset : Nat) (h : offset ≤ d) :
    a^d * (a+b)^offset ≤ (a+b)^d * a^offset := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ ≤ a^offset * (a+b)^t * (a+b)^offset :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right a b) t))
    _ = _ := by first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem projection_budget (F : Row n → Prop) (a b d offset : Nat)
    (h : ∀ s, Shatters F s → size s + offset ≤ d) :
    a^d * (a+b)^offset * (a+b)^n * vertices F ≤
      (a+b)^d * a^offset * projectionSum a b F := by
  induction n generalizing offset with
  | zero =>
    have hz : projectionSum a b F = vertices F := by
      exact congrArg vertices (empty_projection F)
    rw [hz, Nat.pow_zero, Nat.mul_one]
    by_cases hn : F nil
    · have hs : Shatters F nil := by
        intro y
        cases y
        exact ⟨nil, hn, trivial⟩
      have bound := h nil hs
      simp only [size, Nat.zero_add] at bound
      exact Nat.mul_le_mul_right _ (powers_compare a b d offset bound)
    · simp [vertices, total, indicator, hn]
  | succ n ih =>
    let U := union (branch F false) (branch F true)
    let I := inter (branch F false) (branch F true)
    have hu : ∀ s, Shatters U s → size s + offset ≤ d := by
      intro s hs
      simpa [size] using h _ (shatters_union F s hs)
    have hi : ∀ s, Shatters I s → size s + (offset+1) ≤ d := by
      intro s hs
      have h' := h _ (shatters_inter F s hs)
      simp only [size, ↓reduceIte] at h'
      omega
    have vu : vertices F = vertices U + vertices I := by
      rw [vertices_union_inter, vertices_split]
    calc
      _ = (a+b) * (a^d * (a+b)^offset * (a+b)^n * vertices U)
          + a^d * (a+b)^(offset+1) * (a+b)^n * vertices I := by
        rw [vu, Nat.mul_add, Nat.pow_succ, Nat.pow_succ]
        first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ (a+b) * ((a+b)^d * a^offset * projectionSum a b U)
          + (a+b)^d * a^(offset+1) * projectionSum a b I :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih U offset hu)) (ih I (offset+1) hi)
      _ = (a+b)^d * a^offset * ((a+b) * projectionSum a b U + a * projectionSum a b I) := by
        rw [Nat.pow_succ, Nat.mul_add]
        first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (projection_split a b F)

theorem size_le (s : Row n) : size s ≤ n := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons b s ih => cases b <;> simp [size] <;> omega

theorem total_scale (c : Nat) (u : Weight n) :
    total (fun x => c * u x) = c * total u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, total_succ u, ih (fun x => u (cons false x)),
        ih (fun x => u (cons true x)), Nat.mul_add]

theorem maskSum_expansion (a b : Nat) (u : Weight n) :
    maskSum a b u = total (fun s => a ^ size s * b ^ (n - size s) * u s) := by
  induction n with
  | zero => simp [total, maskSum, size]
  | succ n ih =>
    rw [maskSum, total_succ, ih, ih, ← total_scale, ← total_scale]
    congr 1
    · congr 1
      funext s
      have h := size_le s
      have hs : n+1-size s = n-size s+1 := by omega
      simp only [slice, size, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hs, Nat.pow_succ]
      first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    · congr 1
      funext s
      simp only [slice, size, ↓reduceIte, Nat.succ_sub_succ, Nat.pow_succ]
      first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem projection_lower_bound (F : Row n → Prop) (a b d : Nat)
    (h : VCAtMost F d) :
    a^d * (a+b)^n * vertices F ≤ (a+b)^d * projectionSum a b F := by
  simpa using projection_budget F a b d 0 (by simpa [VCAtMost] using h)

theorem projection_lower_bound_explicit (F : Row n → Prop) (a b d : Nat)
    (h : VCAtMost F d) :
    a^d * (a+b)^n * vertices F ≤
      (a+b)^d * total (fun s =>
        a ^ size s * b ^ (n - size s) * vertices ((selected s).project F)) := by
  have bound := projection_lower_bound F a b d h
  unfold projectionSum at bound
  rw [maskSum_expansion] at bound
  exact bound

inductive Axis : Nat → Type where
  | first {n : Nat} : Axis n
  | later {n : Nat} (i : Axis n) : Axis (n+1)

namespace Axis

def all : (n : Nat) → Projection n n
  | 0 => .done
  | n+1 => .keep (all n)

theorem read_all (x : Row n) : (all n).read x = x := by
  induction x with
  | nil => rfl
  | cons _ _ ih => simp [all, Projection.read, ih]

theorem project_all (F : Row n → Prop) : (all n).project F = F := by
  funext y
  apply propext
  simp [Projection.project, read_all]

def erase : {n : Nat} → Axis n → Projection (n+1) n
  | n, first => .skip (all n)
  | _+1, later i => .keep (erase i)

def sum : {n : Nat} → (Axis n → Nat) → Nat
  | 0, f => f first
  | n+1, f => f first + sum (n := n) (fun i => f (later i))

theorem sum_add (u v : Axis n → Nat) :
    sum (fun i => u i + v i) = sum u + sum v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i => u (later i)) (fun i => v (later i))]
    omega

noncomputable def loss (F : Row (n+1) → Prop) (i : Axis n) :=
  vertices F - vertices (i.erase.project F)

theorem vertices_first (F : Row (n+1) → Prop) :
    vertices (first.erase.project F) + vertices (inter (branch F false) (branch F true)) =
    vertices F := by
  rw [erase, Projection.project_skip, project_all, vertices_union_inter, vertices_split]

theorem vertices_later (F : Row (n+2) → Prop) (i : Axis n) :
    vertices ((later i).erase.project F) =
    vertices (i.erase.project (branch F false)) + vertices (i.erase.project (branch F true)) := by
  rw [erase, vertices_split, Projection.read_branch, Projection.read_branch]

theorem erase_le (i : Axis n) (F : Row (n+1) → Prop) :
    vertices (i.erase.project F) ≤ vertices F := by
  induction i with
  | first =>
    have h := vertices_first F
    omega
  | later i ih =>
    rw [vertices_later, vertices_split F]
    exact Nat.add_le_add (ih _) (ih _)

theorem loss_first (F : Row (n+1) → Prop) :
    loss F first = vertices (inter (branch F false) (branch F true)) := by
  have h := vertices_first F
  unfold loss
  omega

theorem loss_later (F : Row (n+2) → Prop) (i : Axis n) :
    loss F (later i) = loss (branch F false) i + loss (branch F true) i := by
  have h₀ := erase_le i (branch F false)
  have h₁ := erase_le i (branch F true)
  unfold loss
  rw [vertices_later, vertices_split F]
  omega

theorem edges_split (F : Row (n+1) → Prop) :
    edges F = edges (branch F false) + edges (branch F true)
      + vertices (inter (branch F false) (branch F true)) := by
  have h :
      (fun x => min (slice (indicator F) false x) (slice (indicator F) true x)) =
      indicator (inter (branch F false) (branch F true)) := by
    funext x
    by_cases h₀ : F (cons false x) <;> by_cases h₁ : F (cons true x) <;>
      simp [slice, indicator, inter, branch, h₀, h₁]
  unfold edges
  rw [edgeMass, h]
  rfl

theorem deletion_identity (F : Row (n+1) → Prop) :
    sum (loss F) = edges F := by
  induction n with
  | zero =>
    rw [sum, loss_first, edges_split]
    simp [edges, edgeMass]
  | succ n ih =>
    rw [sum, loss_first, edges_split]
    simp only [loss_later]
    rw [sum_add (loss (branch F false)) (loss (branch F true)), ih, ih, Nat.add_comm]

theorem projected_deletion_loss (p : Projection n (k+1)) (F : Row n → Prop)
    (d : Nat) (h : VCAtMost F d) :
    sum (loss (p.project F)) ≤ d * vertices (p.project F) := by
  rw [deletion_identity]
  exact p.projected_edges F d h

end Axis

end OneInclusion
