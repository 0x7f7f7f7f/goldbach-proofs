import Mathlib

/-!
# Bounded transfer between the two Latin tableau questions

Chow, Fan, Goemans and Vondrák, arXiv:math/0205288, Lemma 4,
Theorem 2 and Section 6. Chow and Tiefenbruck, arXiv:2408.04086,
introduction and chromatic difference sequence. See also Wu and Peng,
Zenodo 24991632, Proposition 5.1 for the scalar condition on wide partitions.

The forward obstruction is classical. For the converse we build a wide
diagram for which every row-Latin filling restricts to an optimal one.
The size bounds apply to each admissible cover by leading lines.
Neither universal existence conjecture is asserted.
-/

/-! Cut profiles and conjugate diagrams. All indices start at zero. -/
open Finset YoungDiagram

namespace FerrersCut

variable (D : YoungDiagram)

/-- Remaining area after a leading rows and b leading columns are removed. -/
def core (a b : ℕ) := #(D.cells.filter fun p => a ≤ p.1 ∧ b ≤ p.2)

@[simp] theorem area : core D 0 0 = D.cells.card := by
  simp [core]

theorem swap (a b : ℕ) : core D.transpose b a = core D a b := by
  unfold core
  refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨x,y⟩
    simp [mem_cells,mem_transpose,and_comm]
  rintro ⟨x,y⟩
  simp [mem_cells,mem_transpose,and_comm]

theorem vanished {a b : ℕ} (h : D.rowLen a ≤ b) : core D a b = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ h'
  simp only [mem_filter,mem_cells,mem_iff_lt_rowLen] at h'
  exact (not_lt_of_ge (le_trans (D.rowLen_anti _ _ h'.2.1) (h.trans h'.2.2))) h'.1

theorem first (a b : ℕ) :
    core D a b = core D (a+1) b + (D.rowLen a - b) := by
  let U := D.cells.filter fun p => a ≤ p.1 ∧ b ≤ p.2
  have d : U.filter (fun p => a+1 ≤ p.1) =
      D.cells.filter (fun p => a+1 ≤ p.1 ∧ b ≤ p.2) := by
    ext p
    simp only [U,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,
      fun h => ⟨⟨h.1,Nat.le_of_succ_le h.2.1,h.2.2⟩,h.2.1⟩⟩
  have e : U.filter (fun p => ¬ a+1 ≤ p.1) =
      {a} ×ˢ Ico b (D.rowLen a) := by
    ext ⟨x,y⟩
    simp only [U,mem_filter,mem_product,mem_singleton,mem_Ico,mem_cells,
      mem_iff_lt_rowLen]
    by_cases h : x = a
    · subst x
      omega
    omega
  have q := card_filter_add_card_filter_not (s := U) (fun p => a+1 ≤ p.1)
  rw [d,e,card_product,card_singleton,one_mul,Nat.card_Ico] at q
  exact q.symm

theorem overlap (a b t k : ℕ) :
    core D a b + core D (a+k) (b+t) ≤
      core D a (b+t) + core D (a+k) b + k*t := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have l := first D (a+k) b
    have r := first D (a+k) (b+t)
    rw [← Nat.add_assoc, Nat.succ_mul]
    omega

theorem full (a b t k : ℕ) (ht : t ≤ D.rowLen (a+k) - b) :
    core D a b + core D (a+k) (b+t) =
      core D a (b+t) + core D (a+k) b + k*t := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have x := D.rowLen_anti (a+k) (a+(k+1)) (by omega)
    have l := first D (a+k) b
    have r := first D (a+k) (b+t)
    have ht' := ht.trans (Nat.sub_le_sub_right x b)
    specialize ih ht'
    rw [← Nat.add_assoc, Nat.succ_mul]
    omega

def attainable (k m : ℕ) : Prop := ∃ a b, k*(a+b) + core D a b = m

theorem exists_cut (k : ℕ) : ∃ m, attainable D k m := ⟨_,0,0,rfl⟩

/-- The numerical cut profile, defined without a matching theorem. -/
noncomputable def H (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_cut D k)

theorem upper (k a b : ℕ) : H D k ≤ k*(a+b) + core D a b := by
  classical
  exact Nat.find_min' (exists_cut D k) ⟨a,b,rfl⟩

theorem minimizer (k : ℕ) : ∃ a b, H D k = k*(a+b) + core D a b := by
  classical
  obtain ⟨a,b,h⟩ := Nat.find_spec (exists_cut D k)
  exact ⟨a,b,h.symm⟩

theorem row (k a b : ℕ) :
    H D k + core D (a+k) b ≤ k*(a+b) + core D a b := by
  let t := D.rowLen (a+k) - b
  have h := full D a b t k le_rfl
  have v : core D (a+k) (b+t) = 0 := vanished D (by unfold t; omega)
  have c := upper D k a (b+t)
  rw [← Nat.add_assoc, Nat.mul_add] at c
  omega

theorem transpose : H D.transpose = H D := by
  funext k
  apply le_antisymm
  · obtain ⟨a,b,h⟩ := minimizer D k
    rw [h,add_comm a b,← swap]
    exact upper _ _ _ _
  obtain ⟨a,b,h⟩ := minimizer D.transpose k
  rw [h,add_comm a b,swap]
  exact upper _ _ _ _

theorem column (k a b : ℕ) :
    H D k + core D a (b+k) ≤ k*(a+b) + core D a b := by
  simpa only [transpose,swap,add_comm b a] using row D.transpose k b a

/-- Spend one optimal cut twice. Only the k by t intersection can
be charged twice, even when the residual has an irregular boundary. -/
theorem packing (k t : ℕ) : H D k + H D t ≤ H D (k+t) + k*t := by
  obtain ⟨a,b,h⟩ := minimizer D (k+t)
  have r := row D k a b
  have c := column D t a b
  have x := overlap D a b t k
  rw [h,add_mul]
  omega

theorem mono : Monotone (H D) := by
  intro k t le
  obtain ⟨a,b,h⟩ := minimizer D t
  rw [h]
  exact (upper D k a b).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)

@[simp] theorem nil : H D 0 = 0 := by
  have h := upper D 0 0 (D.rowLen 0)
  simpa [vanished D (show D.rowLen 0 ≤ D.rowLen 0 from le_rfl)] using h

theorem total (k : ℕ) : H D k ≤ D.cells.card := by
  simpa using upper D k 0 0

theorem saturation {n : ℕ} (hr : D.rowLen 0 ≤ n) (hc : D.colLen 0 ≤ n) :
    H D n = D.cells.card := by
  obtain ⟨a,b,h⟩ := minimizer D n
  have clip (L : YoungDiagram) (cap : L.rowLen 0 ≤ n) (x y : ℕ) :
      core L 0 y ≤ core L x y + n*x := by
    induction x with
    | zero => simp
    | succ x ih =>
      have step := first L x y
      have lim := (L.rowLen_anti 0 x (Nat.zero_le _)).trans cap
      rw [Nat.mul_succ]
      omega
  have r := clip D hr a b
  have c := clip D.transpose (by rwa [rowLen_transpose]) b 0
  rw [swap,swap,area] at c
  apply le_antisymm (total _ _)
  rw [h,mul_add]
  omega

noncomputable def diff (i : ℕ) := H D (i+1) - H D i

theorem step (i : ℕ) : H D (i+1) = H D i + diff D i :=
  (Nat.add_sub_of_le (mono D (Nat.le_succ _))).symm

theorem decreasing : Antitone (diff D) := by
  apply antitone_nat_of_succ_le
  intro i
  obtain ⟨a,b,h⟩ := minimizer D (i+1)
  have l := upper D i a b
  have r := upper D (i+1+1) a b
  simp only [add_mul,one_mul] at r h
  unfold diff
  omega

/-- Build a diagram from an eventually zero, decreasing sequence. -/
def diagram {r : ℕ → ℕ} {m : ℕ} (hr : Antitone r) (_hm : r m = 0) : YoungDiagram where
  cells := ((range m) ×ˢ (range (r 0))).filter fun p => p.2 < r p.1
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨h₁,h₂⟩
    change x ≤ i at h₁
    change y ≤ j at h₂
    simp only [Finset.mem_coe,mem_filter,mem_product,mem_range]
    intro h
    exact ⟨⟨h₁.trans_lt h.1.1,h₂.trans_lt h.1.2⟩,
      (h₂.trans_lt h.2).trans_le (hr h₁)⟩

theorem by_tests {m n : ℕ} (h : ∀ y, y < m ↔ y < n) : m = n :=
  le_antisymm (le_of_not_gt fun l => (lt_irrefl _) ((h n).mp l))
    (le_of_not_gt fun l => (lt_irrefl _) ((h m).mpr l))

theorem row_diagram {r : ℕ → ℕ} {m : ℕ} (hr : Antitone r) (hm : r m = 0) (x : ℕ) :
    (diagram hr hm).rowLen x = r x := by
  apply by_tests
  intro y
  rw [← mem_iff_lt_rowLen]
  change (x,y) ∈ (((range m) ×ˢ (range (r 0))).filter fun p => p.2 < r p.1) ↔ _
  simp only [mem_filter,mem_product,mem_range]
  refine ⟨fun h => h.2,fun h => ⟨⟨?_,h.trans_le (hr (Nat.zero_le _))⟩,h⟩⟩
  by_contra! bad
  exact (h.trans_le (hr bad)).not_ge (by omega)

structure Box (n : ℕ) : Prop where
  rows : D.rowLen 0 ≤ n
  cols : D.colLen 0 ≤ n

variable {D} {n : ℕ}

theorem Box.sat (B : Box D n) : H D n = D.cells.card := saturation _ B.rows B.cols

theorem Box.height (B : Box D n) : D.rowLen n = 0 := by
  by_contra! h
  exact Nat.not_lt_of_ge B.cols (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
    (Nat.pos_of_ne_zero h)))

theorem Box.last (B : Box D n) : diff D n = 0 := by
  unfold diff
  rw [B.sat]
  exact Nat.sub_eq_zero_of_le (total _ _)

noncomputable def shadow (B : Box D n) := (diagram (decreasing D) B.last).transpose

theorem shadow_col (B : Box D n) (i : ℕ) : (shadow B).colLen i = diff D i := by
  rw [shadow,colLen_transpose,row_diagram]

theorem shadow_box (B : Box D n) : Box (shadow B) n := by
  constructor
  · by_contra! h
    have m := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
    rw [shadow_col,B.last] at m
    omega
  rw [shadow_col,diff,nil,zero_add]
  have h := upper D 1 0 n
  rw [vanished D B.rows] at h
  omega

variable (B : Box D n)

theorem first_col (L : YoungDiagram) (a b : ℕ) :
    core L a b = core L a (b+1) + (L.colLen b - a) := by
  simpa only [swap,rowLen_transpose] using first L.transpose b a

theorem charge (a b k : ℕ) :
    H D (b+k) + core (shadow B) a (b+k) ≤
      H D b + core (shadow B) a b + a*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := first_col (shadow B) a (b+k)
    rw [shadow_col] at e
    rw [← Nat.add_assoc,step D (b+k),Nat.mul_succ]
    omega

theorem exact_charge (a b k : ℕ) (hk : b+k ≤ (shadow B).rowLen a) :
    H D (b+k) + core (shadow B) a (b+k) =
      H D b + core (shadow B) a b + a*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := first_col (shadow B) a (b+k)
    have u : a < (shadow B).colLen (b+k) :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
    rw [shadow_col] at e u
    specialize ih (by omega)
    rw [← Nat.add_assoc,step D (b+k),Nat.mul_succ]
    omega

theorem envelope (a b : ℕ) :
    ∃ k, H D (b+k) = H D b + core (shadow B) a b + a*k := by
  by_cases h : (shadow B).rowLen a ≤ b
  · exact ⟨0,by simp [vanished _ h]⟩
  let k := (shadow B).rowLen a - b
  have e : b+k = (shadow B).rowLen a := by unfold k; omega
  have r := exact_charge B a b k e.le
  rw [vanished _ e.ge,add_zero] at r
  exact ⟨k,r⟩

/-- A partition is wide precisely when every row suffix dominates
its own conjugate, expressed as a comparison of residual areas. -/
def Wide (L : YoungDiagram) : Prop := ∀ a b, core L (a+b) 0 ≤ core L a b

theorem shadow_wide : Wide (shadow B) := by
  intro a b
  obtain ⟨k,h⟩ := envelope B (a+b) 0
  have p := packing D b k
  have c := charge B a b k
  rw [zero_add,nil,zero_add,add_mul] at h
  omega

theorem shadow_lower (a b : ℕ) : core (shadow B) (a+b) 0 ≤ core D a b := by
  obtain ⟨k,h⟩ := envelope B (a+b) 0
  have p := upper D k a b
  rw [zero_add,nil,zero_add,mul_comm] at h
  omega

theorem mass0 (k : ℕ) :
    H D k + core (shadow B) 0 k = (shadow B).cells.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have c := first_col (shadow B) 0 k
    rw [shadow_col,Nat.sub_zero] at c
    rw [step D k]
    omega

theorem shadow_area : (shadow B).cells.card = D.cells.card := by
  have e := mass0 B n
  rw [vanished _ (shadow_box B).rows,add_zero,B.sat] at e
  exact e.symm

theorem mass (k : ℕ) : H D k + core (shadow B) 0 k = D.cells.card := by
  rw [mass0,shadow_area]

include B in
theorem slope (a k : ℕ) : H D (a+k) ≤ H D a + n*k := by
  have l := (shadow_box B).cols
  rw [shadow_col] at l
  induction k with
  | zero => simp
  | succ k ih =>
    have f := (decreasing D (Nat.zero_le (a+k))).trans l
    rw [← add_assoc,step _ (a+k),Nat.mul_succ]
    omega

theorem wide_hull (L : YoungDiagram) :
    Wide L ↔ ∀ k, H L k + core L 0 k = L.cells.card := by
  constructor
  · intro w k
    obtain ⟨a,b,h⟩ := minimizer L k
    have u := column L k 0 0
    have v := overlap L 0 0 k (a+b)
    have e := w a b
    rw [area] at u v
    simp only [zero_add,mul_zero,add_zero] at u v
    rw [h,mul_comm] at u ⊢
    omega
  intro h a b
  let k := L.rowLen (a+b)
  have p := upper L k a b
  have c := full L 0 0 k (a+b) (by simp [k])
  rw [zero_add,zero_add,area,vanished _ (show L.rowLen (a+b) ≤ k from le_rfl),
    mul_comm (a+b)] at c
  have r := h k
  omega
end FerrersCut

/-! Embedding a Ferrers diagram into a wide partition. -/
namespace FerrersCut
open Finset YoungDiagram

variable {D : YoungDiagram} {n c : ℕ} (B : Box D n)

noncomputable def wing (D L : YoungDiagram) (c i : ℕ) :=
  if i < c then c + D.rowLen i else L.rowLen (i-c)

theorem wing_down (hc : n ≤ c) : Antitone (wing D (shadow B) c) := by
  intro i j h
  unfold wing
  by_cases hi : i < c
  · rw [ite_eq_left hi]
    split
    · exact Nat.add_le_add_left (D.rowLen_anti _ _ h) _
    have e := ((shadow B).rowLen_anti 0 (j-c) (Nat.zero_le _)).trans
      ((shadow_box B).rows.trans hc)
    omega
  rw [ite_eq_right hi,ite_eq_right (show ¬ j < c by omega)]
  exact (shadow B).rowLen_anti _ _ (Nat.sub_le_sub_right h _)

theorem wing_zero : wing D (shadow B) c (c+n) = 0 := by
  rw [wing,ite_eq_right (by omega),Nat.add_sub_cancel_left,(shadow_box B).height]

noncomputable def block (hc : n ≤ c) := diagram (wing_down B hc) (wing_zero B)

variable (hc : n ≤ c)

theorem top {i : ℕ} (hi : i < c) : (block B hc).rowLen i = c + D.rowLen i := by
  rw [block,row_diagram,wing,ite_eq_left hi]

theorem bottom (i : ℕ) : (block B hc).rowLen (c+i) = (shadow B).rowLen i := by
  rw [block,row_diagram,wing,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem core_by_rows {L T : YoungDiagram} {a b x y m : ℕ}
    (zeroL : L.rowLen (a+m) ≤ b) (zeroT : T.rowLen (x+m) ≤ y)
    (matchup : ∀ i < m, L.rowLen (a+i) - b = T.rowLen (x+i) - y) :
    core L a b = core T x y := by
  induction m generalizing a x with
  | zero =>
    simp only [add_zero] at zeroL zeroT
    rw [vanished L zeroL,vanished T zeroT]
  | succ m ih =>
    have e := matchup 0 (Nat.succ_pos _)
    simp only [add_zero] at e
    rw [first L,first T,e]
    have t (i j : ℕ) : i+1+j = i+(j+1) := by omega
    refine congrArg (· + (T.rowLen x - y)) (ih ?_ ?_ ?_)
    · rwa [t]
    · rwa [t]
    intro i hi
    rw [t,t x]
    exact matchup (i+1) (by omega)

theorem low (a b : ℕ) : core (block B hc) (c+a) b = core (shadow B) a b := by
  apply core_by_rows (m := n)
  · rw [add_assoc,bottom]
    have u := (shadow B).rowLen_anti n (a+n) (by omega)
    rw [(shadow_box B).height] at u
    omega
  · have u := (shadow B).rowLen_anti n (a+n) (by omega)
    rw [(shadow_box B).height] at u
    omega
  intro i _
  rw [add_assoc,bottom]

theorem right (a b : ℕ) :
    core (block B hc) a (c+b) = core D a b := by
  apply core_by_rows (m := c)
  · have v := (block B hc).rowLen_anti (c+0) (a+c) (by omega)
    rw [bottom] at v
    exact v.trans ((shadow_box B).rows.trans (by omega))
  · have u := D.rowLen_anti n (a+c) (by omega)
    rw [B.height] at u
    omega
  intro i _
  by_cases h : a+i < c
  · rw [top B hc h]
    omega
  have u := D.rowLen_anti n (a+i) (by omega)
  rw [B.height] at u
  have v := (block B hc).rowLen_anti (c+0) (a+i) (by omega)
  rw [bottom] at v
  have e := (shadow_box B).rows
  omega

theorem square {a b : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    core (block B hc) a b =
      (c-a)*(c-b) + core D a 0 + core (shadow B) 0 b := by
  induction ha using Nat.decreasingInduction with
  | self =>
    have h := low B hc 0 b
    have v := D.rowLen_anti n c hc
    rw [B.height] at v
    simpa [vanished D v] using h
  | of_succ a ha ih =>
    rw [first _ a b,ih,top B hc ha,first D a 0]
    have t : c-a = (c-(a+1))+1 := by omega
    rw [t,Nat.succ_mul]
    omega

theorem corner {a b : ℕ} (h : a+b ≤ c) :
    core (block B hc) (a+b) 0 ≤ core (block B hc) a b := by
  rw [square B hc h (Nat.zero_le _),square B hc (by omega) (by omega),
    Nat.sub_zero,area,shadow_area]
  have p := row D b a 0
  have m := mass B b
  rw [add_zero,mul_comm] at p
  have q : (c-a)*(c-b) = (c-(a+b))*c + a*b := by
    have e : c-a = c-(a+b)+b := by omega
    have f : c-b = c-(a+b)+a := by omega
    rw [e,f,show (c-(a+b))*c = (c-(a+b))*(c-(a+b)+a+b) by
      rw [show c-(a+b)+a+b=c by omega]]
    ring
  omega

theorem witness (s : ℕ) :
    ∃ k ≤ n, H D k = core (shadow B) s 0 + s*k := by
  let k := (shadow B).rowLen s
  have h := exact_charge B s 0 k (by simp [k])
  have e : (shadow B).rowLen s ≤ k := le_rfl
  rw [zero_add,nil,zero_add,vanished _ e,add_zero] at h
  exact ⟨k, ((shadow B).rowLen_anti 0 s (Nat.zero_le _)).trans
    (shadow_box B).rows,h⟩

theorem singleton (D : YoungDiagram) (k : ℕ) : H D k ≤ H D 1 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := decreasing D (Nat.zero_le k)
    change diff D k ≤ H D (0+1) - H D 0 at s
    rw [nil,zero_add,Nat.sub_zero] at s
    rw [step _ k,Nat.mul_succ]
    omega

theorem cross (hp : n+H D 1 ≤ c) {a b : ℕ}
    (ha : a ≤ c) (hb : b ≤ c) (h : c ≤ a+b) :
    core (block B hc) (a+b) 0 ≤ core (block B hc) a b := by
  let x := c-a
  let y := c-b
  let s := a+b-c
  rw [square B hc ha hb,show a+b = c+s by unfold s; omega,low]
  change core (shadow B) s 0 ≤ x*y + _ + _
  obtain ⟨k,hk,r⟩ := witness B s
  have ay : a = s+y := by unfold s y; omega
  have bx : b = s+x := by unfold s x; omega
  by_cases hx : n ≤ x
  · have v := upper D k a 0
    have e := Nat.mul_le_mul_right y (hk.trans hx)
    rw [add_zero,mul_comm,show a*k = s*k+k*y by rw [ay]; ring] at v
    omega
  by_cases hy : n ≤ y
  · have v := charge B b 0 k
    have w := shadow_wide B 0 b
    have e := Nat.mul_le_mul_left x (hk.trans hy)
    rw [zero_add,nil,zero_add,show b*k=s*k+x*k by rw [bx]; ring] at v
    rw [zero_add] at w
    omega
  have p := singleton D k
  by_cases hs : H D 1 ≤ s
  · have m := Nat.mul_le_mul_right k hs
    omega
  have e : H D 1 - s ≤ x+y-n := by unfold x y s; omega
  have t : (H D 1 - s)*k ≤ (x+y-n)*n := Nat.mul_le_mul e hk
  have g : (x+y-n)*n + (n-x)*(n-y) = x*y := by
    have hx' := Nat.sub_add_cancel (show x ≤ n by omega)
    have hy' := Nat.sub_add_cancel (show y ≤ n by omega)
    have ht := Nat.sub_add_cancel (show n ≤ x+y by omega)
    have alg (u v w : ℕ) (hu : u+x=n) (hv : v+y=n) (hw : w+n=x+y) :
        w*n + u*v + (x+y)*n = x*y + (x+y)*n := by
      have l : w*n + n*n = (x+y)*n := by rw [← add_mul,hw]
      have r : u*v + (x+y)*n = x*y + n*n := by
        calc
          _ = u*v + (x*(v+y)+y*(u+x)) := by rw [hu,hv,add_mul]
          _ = x*y + (u+x)*(v+y) := by ring
          _ = _ := by rw [hu,hv]
      rw [add_assoc,r,add_left_comm,l]
    exact Nat.add_right_cancel (alg _ _ _ hx' hy' ht)
  rw [Nat.sub_mul] at t
  omega

/-- A square with two wings. Its side can be as short as the maximum
side of the original plus the first cut value. -/
theorem block_wide (hp : n+H D 1 ≤ c) : Wide (block B hc) := by
  intro a b
  by_cases h : c ≤ a
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_assoc,low,low]
    exact shadow_wide B _ _
  by_cases g : c ≤ b
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le g
    rw [right,show a+(c+t) = c+(a+t) by omega,low]
    exact shadow_lower B _ _
  by_cases e : a+b ≤ c
  · exact corner B hc e
  exact cross B hc hp (by omega) (by omega) (by omega)
end FerrersCut

/-! Transfer from the free-matroid wide partition conjecture to the
simultaneous coloring conjecture. No invocation of integral max flow is needed. -/
namespace FerrersCut

abbrev Squares (D : YoungDiagram) := ↥D.cells

variable {D : YoungDiagram} {n c : ℕ}

def conflict (u v : Squares D) :=
  u ≠ v ∧ (u.val.1 = v.val.1 ∨ u.val.2 = v.val.2)

def Optimal (D : YoungDiagram) : Prop := by
  classical
  exact ∃ g : Squares D → ℕ, (∀ u v, conflict u v → g u ≠ g v) ∧
    ∀ (k : ℕ) (A : Fin k → Set (Squares D)),
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ conflict u v) →
      (⋃ i, A i).ncard ≤ #(univ.filter fun v => g v < k)

theorem upper_union (k : ℕ) (A : Fin k → Set (Squares D))
    (hA : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ conflict u v) :
    (⋃ i, A i).ncard ≤ H D k := by
  classical
  obtain ⟨a,b,e⟩ := minimizer D k
  let U := ⋃ i, A i
  let R := D.cells.filter fun p => a ≤ p.1 ∧ b ≤ p.2
  let W := ((Fin a ⊕ Fin b) × Fin k) ⊕ ↥R
  have hi (v : U) : ∃ i, v.val ∈ A i := Set.mem_iUnion.mp v.property
  choose pick hp using hi
  let encode : U → W := fun v =>
    if ha : v.val.val.1 < a then Sum.inl (Sum.inl ⟨_,ha⟩,pick v)
    else if hb : v.val.val.2 < b then Sum.inl (Sum.inr ⟨_,hb⟩,pick v)
    else Sum.inr ⟨v.val.val,mem_filter.mpr ⟨v.val.property,le_of_not_gt ha,le_of_not_gt hb⟩⟩
  have inj : Function.Injective encode := by
    intro u v h
    have same (eq : pick u = pick v) (line :
        u.val.val.1 = v.val.val.1 ∨ u.val.val.2 = v.val.val.2) : u = v := by
      apply Subtype.ext
      by_contra bad
      exact hA _ _ (hp u) _ (eq.symm ▸ hp v) ⟨bad,line⟩
    unfold encode at h
    split_ifs at h
    · have l := Sum.inl.inj h
      exact same (congrArg Prod.snd l) (.inl
        (congrArg Fin.val (Sum.inl.inj (congrArg Prod.fst l))))
    · cases congrArg Prod.fst (Sum.inl.inj h)
    · cases congrArg Prod.fst (Sum.inl.inj h)
    · have l := Sum.inl.inj h
      exact same (congrArg Prod.snd l) (.inr
        (congrArg Fin.val (Sum.inr.inj (congrArg Prod.fst l))))
    · have e' := congrArg Subtype.val (Sum.inr.inj h)
      exact Subtype.ext (Subtype.ext e')
  have h := Fintype.card_le_of_injective encode inj
  rw [e,← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [W,R,core,Nat.mul_comm] using h

/-- All colors are zero based. Each row contains every smaller symbol
and cells sharing a coordinate receive different symbols. -/
structure Latin (D : YoungDiagram) where
  paint : ℕ → ℕ → ℕ
  proper : ∀ {i j u v : ℕ}, (i,j) ∈ D → (u,v) ∈ D →
    (i = u ∨ j = v) → paint i j = paint u v → (i,j) = (u,v)
  complete : ∀ {i t : ℕ}, t < D.rowLen i → ∃ j, (i,j) ∈ D ∧ paint i j = t

variable (B : Box D n) (hc : n ≤ c)

include B in
theorem row_bound {i j : ℕ} (h : (i,j) ∈ D) : i < n :=
  (mem_iff_lt_colLen.mp h).trans_le
    ((D.colLen_anti _ _ (Nat.zero_le _)).trans B.cols)

theorem lift_right (u : Squares D) :
    (u.val.1,c+u.val.2) ∈ block B hc := by
  have h : (u.val.1,u.val.2) ∈ D := u.property
  rw [mem_iff_lt_rowLen,top B hc ((row_bound B h).trans_le hc)]
  exact Nat.add_lt_add_left (mem_iff_lt_rowLen.mp h) _

theorem back_right {i j : ℕ} (h : (i,j) ∈ block B hc) (hj : c ≤ j) :
    (i,j-c) ∈ D := by
  rw [mem_iff_lt_rowLen] at h ⊢
  by_cases hi : i < c
  · rw [top B hc hi] at h
    omega
  have v := (block B hc).rowLen_anti (c+0) i (by omega)
  rw [bottom] at v
  have r := (shadow_box B).rows
  omega

def before (D : YoungDiagram) (k : ℕ) := D.cells.filter fun p => p.2 < k

theorem counts {k : ℕ} (hk : k ≤ c) : #(before (block B hc) k) = c*k + H D k := by
  have e := card_filter_add_card_filter_not (s := (block B hc).cells)
    (fun p => p.2 < k)
  have g : #(before (block B hc) k) + core (block B hc) 0 k =
      (block B hc).cells.card := by simpa [core,before] using e
  rw [← area (block B hc),square B hc (Nat.zero_le _) (Nat.zero_le _),
    square B hc (Nat.zero_le _) hk,Nat.sub_zero,
    area D,area (shadow B),shadow_area] at g
  have p := mass B k
  rw [Nat.mul_sub] at g
  have l := Nat.mul_le_mul_left c hk
  omega

variable (T : Latin (block B hc))

def extracted (v : Squares D) := T.paint v.val.1 (c+v.val.2)

theorem color_safe (u v : Squares D) (h : conflict u v) :
    extracted B hc T u ≠ extracted B hc T v := by
  intro bad
  have p := T.proper (lift_right B hc u) (lift_right B hc v)
    (h.2.imp_right (congrArg (c+·))) bad
  apply h.1
  have e := Prod.mk.inj p
  exact Subtype.ext (Prod.ext e.1 (Nat.add_left_cancel e.2))

theorem realize {k : ℕ} (hk : k ≤ c) :
    H D k ≤ #(univ.filter fun v => extracted B hc T v < k) := by
  classical
  let R := before (block B hc) k
  let U := univ.filter fun v => extracted B hc T v < k
  have good (p : R) : p.val.2 < k := (mem_filter.mp p.property).2
  have choose_col (p : R) : ∃ j, (p.val.1,j) ∈ block B hc ∧
      T.paint p.val.1 j = p.val.2 :=
    T.complete (mem_iff_lt_rowLen.mp (mem_filter.mp p.property).1)
  choose j hj using choose_col
  have inWing (p : R) (h : ¬ j p < c) :
      (p.val.1,j p-c) ∈ D.cells := back_right B hc (hj p).1 (le_of_not_gt h)
  have inPrefix (p : R) (h : ¬ j p < c) :
      (⟨_,inWing p h⟩ : Squares D) ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change T.paint p.val.1 (c+(j p-c)) < k
    rw [Nat.add_sub_of_le (le_of_not_gt h),(hj p).2]
    exact good p
  let encode (p : R) : (Fin c × Fin k) ⊕ ↥U :=
    if h : j p < c then .inl (⟨_,h⟩,⟨_,good p⟩)
    else .inr ⟨_,inPrefix p h⟩
  have inj : Function.Injective encode := by
    intro p q h
    unfold encode at h
    split_ifs at h
    · have e := Sum.inl.inj h
      have ej : j p = j q := congrArg Fin.val (congrArg Prod.fst e)
      have et : p.val.2 = q.val.2 := congrArg Fin.val (congrArg Prod.snd e)
      have f := T.proper (hj p).1 (hj q).1 (.inr ej)
        ((hj p).2.trans (et.trans (hj q).2.symm))
      exact Subtype.ext (Prod.ext (Prod.mk.inj f).1 et)
    · have e := congrArg (fun u : U => u.val.val) (Sum.inr.inj h)
      have e₁ : p.val.1 = q.val.1 := (Prod.mk.inj e).1
      have e₂ : j p - c = j q - c := (Prod.mk.inj e).2
      have ej : j p = j q := by omega
      apply Subtype.ext
      refine Prod.ext e₁ ?_
      rw [← (hj p).2,← (hj q).2,e₁,ej]
  have h := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
  rw [show R = before (block B hc) k from rfl,counts B hc hk] at h
  exact Nat.le_of_add_le_add_left h

theorem realizes_all (k : ℕ) :
    H D k ≤ #(univ.filter fun v => extracted B hc T v < k) := by
  have e : H D k ≤ H D (min k n) := by
    rcases le_total k n with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,B.sat]
    exact total _ _
  refine (e.trans (realize B hc T ((min_le_right k n).trans hc))).trans
    (card_le_card ?_)
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2 (min_le_left _ _)⟩

include T in
theorem transfer : Optimal D := by
  refine ⟨extracted B hc T,color_safe B hc T,?_⟩
  exact fun k A h => (upper_union k A h).trans (realizes_all B hc T k)

def FreeWide := ∀ L : YoungDiagram, Wide L → Nonempty (Latin L)

end FerrersCut

/-! Finite capacitated incidence assignments via ordinary Hall. -/
open Finset

namespace Capacity

variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

/-- Each incidence can either use one of its row's discard slots or
one slot in the corresponding column. -/
def ports (d : I → ℕ) (c : J → ℕ) (R : Finset I) (C : Finset J) :=
  (R.sigma (fun i => range (d i))).disjSum (C.sigma (fun j => range (c j)))

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem size (d : I → ℕ) (c : J → ℕ) (R : Finset I) (C : Finset J) :
    (ports d c R C).card = ∑ i ∈ R, d i + ∑ j ∈ C, c j := by
  simp [ports,card_sigma]

abbrev Link (A : I → Finset J) := {p : I × J // p.2 ∈ A p.1}

def available (A : I → Finset J) (d : I → ℕ) (c : J → ℕ) (p : Link A) :=
  ports d c {p.val.1} {p.val.2}

omit [Fintype I] in
theorem many (A : I → Finset J) (d : I → ℕ) (c : J → ℕ) (S : Finset (Link A)) :
    ports d c (S.image fun p => p.val.1) (S.image fun p => p.val.2) ⊆
      S.biUnion (available A d c) := by
  intro z h
  rcases mem_disjSum.mp h with ⟨⟨i,t⟩,m,rfl⟩|⟨⟨j,t⟩,m,rfl⟩
  · obtain ⟨u,v⟩ := mem_sigma.mp m
    obtain ⟨p,hp,h⟩ := mem_image.mp u
    refine mem_biUnion.mpr ⟨p,hp,mem_disjSum.mpr (.inl ⟨_,?_,rfl⟩)⟩
    exact mem_sigma.mpr ⟨mem_singleton.mpr h.symm,v⟩
  obtain ⟨u,v⟩ := mem_sigma.mp m
  obtain ⟨p,hp,h⟩ := mem_image.mp u
  refine mem_biUnion.mpr ⟨p,hp,mem_disjSum.mpr (.inr ⟨_,?_,rfl⟩)⟩
  exact mem_sigma.mpr ⟨mem_singleton.mpr h.symm,v⟩

theorem allocate (A : I → Finset J) (d : I → ℕ) (c : J → ℕ)
    (cuts : ∀ C : Finset J, ∑ i, (#(A i ∩ C) - d i) ≤ ∑ j ∈ C, c j) :
    ∃ f : Link A → ((Σ _ : I, ℕ) ⊕ (Σ _ : J, ℕ)),
      Function.Injective f ∧ ∀ p, f p ∈ available A d c p := by
  let all := univ.biUnion fun i : I => ({i} ×ˢ A i)
  have inside (p : Link A) : p.val ∈ all :=
    mem_biUnion.mpr ⟨p.val.1,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,p.property⟩⟩
  let : Finite (Link A) := Finite.of_injective (fun p => (⟨p.val,inside p⟩ : all))
    (fun _ _ e => Subtype.ext (congrArg (fun z : all => z.val) e))
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro S
  let C := S.image fun p => p.val.2
  let R := S.image fun p => p.val.1
  refine le_trans ?_ (card_le_card (many A d c S))
  rw [size,card_eq_sum_card_image (fun p : Link A => p.val.1) S]
  have lim : ∑ i ∈ R, (#(A i ∩ C) - d i) ≤ ∑ j ∈ C, c j :=
    (sum_le_sum_of_subset (subset_univ R)).trans (cuts C)
  apply le_trans _ (Nat.add_le_add_left lim _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have le : #(S.filter fun p => p.val.1 = i) ≤ #(A i ∩ C) := by
    apply card_le_card_of_injOn (fun p : Link A => p.val.2)
    · intro p hp
      obtain ⟨g,rfl⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨p.property,mem_image_of_mem _ g⟩
    intro p hp q hq e
    exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e)
  exact le.trans (by omega)

/-- Capacitated version of Hall for sets of distinct representatives.
Row i wants r i different members of A i. Column j can be used c j times. -/
theorem demanded (A : I → Finset J) (r : I → ℕ) (c : J → ℕ)
    (room : ∀ i, r i ≤ #(A i))
    (cut : ∀ C : Finset J, ∑ i, (r i - #(A i \ C)) ≤ ∑ j ∈ C, c j) :
    ∃ T : I → Finset J, (∀ i, T i ⊆ A i) ∧ (∀ i, #(T i) = r i) ∧
      ∀ j, #(univ.filter fun i => j ∈ T i) ≤ c j := by
  classical
  let d (i : I) := #(A i) - r i
  have test (C : Finset J) : ∑ i, (#(A i ∩ C) - d i) ≤ ∑ j ∈ C, c j := by
    apply le_trans _ (cut C)
    refine sum_le_sum fun i _ => ?_
    have e := card_sdiff_add_card_inter (A i) C
    have l := room i
    unfold d
    omega
  obtain ⟨f,inj,hit⟩ := allocate A d c test
  let keep (i : I) (j : J) := ∃ h : j ∈ A i, ∃ z < c j,
    f ⟨(i,j),h⟩ = .inr ⟨j,z⟩
  let B (i : I) := (A i).filter (keep i)
  have sat (i : I) : r i ≤ #(B i) := by
    let L := (A i).filter fun j => ¬ keep i j
    have loss (j : L) : ∃ z : Fin (d i),
        f ⟨(i,j.val),(mem_filter.mp j.property).1⟩ = .inl ⟨i,z.val⟩ := by
      have m := hit ⟨(i,j.val),(mem_filter.mp j.property).1⟩
      rcases mem_disjSum.mp m with ⟨⟨u,t⟩,ht,hf⟩|⟨⟨u,t⟩,ht,hf⟩
      · simp only [mem_sigma,mem_singleton,mem_range] at ht
        obtain ⟨rfl,h⟩ := ht
        exact ⟨⟨t,h⟩,hf.symm⟩
      simp only [mem_sigma,mem_singleton,mem_range] at ht
      obtain ⟨rfl,h⟩ := ht
      exact ((mem_filter.mp j.property).2 ⟨(mem_filter.mp j.property).1,t,h,hf.symm⟩).elim
    choose g hg using loss
    have mono : Function.Injective g := by
      intro a b e
      have k := hg a
      rw [e] at k
      exact Subtype.ext (congrArg (fun p : Link A => p.val.2) (inj (k.trans (hg b).symm)))
    have bound := Fintype.card_le_of_injective _ mono
    rw [Fintype.card_coe,Fintype.card_fin] at bound
    have eq : #(B i) + #L = #(A i) := card_filter_add_card_filter_not (keep i)
    have u := room i
    unfold d at bound
    omega
  choose T sub sz using fun i => exists_subset_card_eq (sat i)
  refine ⟨T,fun i => (sub i).trans (filter_subset _ _),sz,?_⟩
  intro j
  let C := univ.filter fun i => j ∈ T i
  have pay (i : C) : ∃ h : j ∈ A i.val, ∃ z : Fin (c j),
      f ⟨(i.val,j),h⟩ = .inr ⟨j,z.val⟩ := by
    obtain ⟨h,x,hx,e⟩ := (mem_filter.mp (sub i.val (mem_filter.mp i.property).2)).2
    exact ⟨h,⟨x,hx⟩,e⟩
  choose h g hg using pay
  have mono : Function.Injective g := by
    intro a b e
    have k := hg a
    rw [e] at k
    exact Subtype.ext (congrArg (fun p : Link A => p.val.1) (inj (k.trans (hg b).symm)))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ mono

theorem criteria (A : I → Finset J) (r : I → ℕ) (c : J → ℕ) :
    (∃ T : I → Finset J, (∀ i, T i ⊆ A i) ∧ (∀ i, #(T i) = r i) ∧
      ∀ j, #(univ.filter fun i => j ∈ T i) ≤ c j) ↔
    (∀ i, r i ≤ #(A i)) ∧
      ∀ C : Finset J, ∑ i, (r i - #(A i \ C)) ≤ ∑ j ∈ C, c j := by
  refine ⟨?_,fun h => demanded A r c h.1 h.2⟩
  rintro ⟨T,sub,sz,m⟩
  refine ⟨fun i => (sz i) ▸ card_le_card (sub i),?_⟩
  intro C
  calc
    _ ≤ ∑ i, #(T i ∩ C) := by
      refine sum_le_sum fun i _ => ?_
      have l := card_le_card (sdiff_subset_sdiff (sub i) (Subset.refl C))
      have e := card_sdiff_add_card_inter (T i) C
      rw [sz] at e
      omega
    _ = ∑ j ∈ C, #(univ.filter fun i => j ∈ T i) := by
      have t (j : J) : #(univ.filter fun i => j ∈ T i) =
          ∑ i, if j ∈ T i then 1 else 0 := by simp
      simp only [t]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm]
      simp
    _ ≤ _ := sum_le_sum fun j _ => m j
end Capacity

namespace Capacity
variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

/-- Subtracting a common deficit from every summand removes at least
that deficit in total, unless nothing remains. -/
theorem clipping (v : I → ℕ) (t : ℕ) :
    (∑ i, (v i - t)) ≤ (∑ i, v i) - t := by
  by_cases h : ∀ i, v i ≤ t
  · simp [fun i => Nat.sub_eq_zero_of_le (h i)]
  push Not at h
  obtain ⟨x,hx⟩ := h
  have le : ∑ i ∈ univ.erase x, (v i - t) ≤ ∑ i ∈ univ.erase x, v i :=
    sum_le_sum (fun i _ => Nat.sub_le _ _)
  rw [← add_sum_erase _ (fun i => v i - t) (mem_univ x),
    ← add_sum_erase _ v (mem_univ x)]
  omega

/-- Prescribed row and column caps, with a global allowance R for
unfilled row slots. If feasible this also allows a row cap larger than
the size of its neighborhood. -/
theorem partial_fill (A : I → Finset J) (r : I → ℕ) (c : J → ℕ) (R : ℕ)
    (cut : ∀ C : Finset J, ∑ i, (r i - #(A i \ C)) ≤ (∑ j ∈ C, c j) + R) :
    ∃ T : I → Finset J, (∀ i, T i ⊆ A i) ∧ (∀ i, #(T i) ≤ r i) ∧
      (∀ j, #(univ.filter fun i => j ∈ T i) ≤ c j) ∧
      (∑ i, r i) ≤ (∑ i, #(T i)) + R := by
  let U : Finset (Fin R) := univ
  let B (i) := (A i).disjSum U
  let w : J ⊕ Fin R → ℕ := Sum.elim c (fun _ => 1)
  have room (i) : r i ≤ #(B i) := by
    have h := single_le_sum (f := fun i => r i - #(A i \ ∅)) (s := univ)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have l := h.trans (cut ∅)
    simp [B,U] at l ⊢
    omega
  have guard (S : Finset (J ⊕ Fin R)) :
      ∑ i, (r i - #(B i \ S)) ≤ ∑ j ∈ S, w j := by
    let C := S.toLeft
    let F := S.toRight
    have h : C.disjSum F = S := disjSum_eq_iff.mpr ⟨rfl,rfl⟩
    have hl : #F ≤ R := by simpa [U] using card_le_card (show F ⊆ U from subset_univ _)
    have lc : #(U \ F) = R - #F := by rw [card_sdiff_of_subset (subset_univ _)]; simp
    have e (i) : r i - #(B i \ S) = (r i - #(A i \ C)) - (R - #F) := by
      have z : B i \ S = (A i \ C).disjSum (U \ F) := by
        rw [← h]
        ext j
        cases j <;> simp [B]
      rw [z,card_disjSum,lc,Nat.sub_sub]
    simp_rw [e]
    apply (clipping (fun i => r i - #(A i \ C)) _).trans
    apply (Nat.sub_le_sub_right (cut C) _).trans
    rw [← h,sum_disjSum]
    simp [w]
    omega
  obtain ⟨T,sub,ed,lim⟩ := demanded B r w room guard
  have l (i) : #(T i).toLeft + #(T i).toRight = r i := by
    rw [← card_disjSum,show (T i).toLeft.disjSum (T i).toRight = T i from
      disjSum_eq_iff.mpr ⟨rfl,rfl⟩,ed]
  refine ⟨fun i => (T i).toLeft,?_,?_,?_,?_⟩
  · intro i x hx
    exact inl_mem_disjSum.mp (sub i (by simpa using hx : Sum.inl x ∈ T i))
  · intro i
    exact (Nat.le_add_right _ _).trans (l i).le
  · intro j
    simpa [w] using lim (.inl j)
  have rlim : ∑ i, #(T i).toRight ≤ R := by
    have point (j : Fin R) : ∑ i, (if j ∈ (T i).toRight then 1 else 0) ≤ 1 := by
      simpa [w] using lim (.inr j)
    have total := sum_le_sum (s := univ) fun j _ => point j
    rw [sum_comm] at total
    have e (i : I) : (∑ j : Fin R, if j ∈ (T i).toRight then 1 else 0) = #(T i).toRight := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      simp
    simp_rw [e] at total
    simpa using total
  simp_rw [← l]
  rw [sum_add_distrib]
  exact Nat.add_le_add_left rlim _

def Fills (A : I → Finset J) (r : I → ℕ) (c : J → ℕ) (R : ℕ) :=
  ∃ T : I → Finset J, (∀ i, T i ⊆ A i) ∧ (∀ i, #(T i) ≤ r i) ∧
    (∀ j, #(univ.filter fun i => j ∈ T i) ≤ c j) ∧
    (∑ i, r i) ≤ (∑ i, #(T i)) + R

/-- Exact deficiency theorem with arbitrary finite rows, arbitrary
columns, forbidden entries and separate upper bounds on both sides. -/
theorem defect (A : I → Finset J) (r : I → ℕ) (c : J → ℕ) (R : ℕ) :
    Fills A r c R ↔
    ∀ C : Finset J, ∑ i, (r i - #(A i \ C)) ≤ (∑ j ∈ C, c j) + R := by
  refine ⟨?_,partial_fill A r c R⟩
  rintro ⟨T,sub,l,m,h⟩ C
  have bound := ((criteria A (fun i => #(T i)) c).mp
    ⟨T,sub,fun _ => rfl,m⟩).2 C
  have t : ∑ i, (r i - #(A i \ C)) + (∑ i, #(T i)) ≤
      ∑ i, (#(T i) - #(A i \ C)) + (∑ i, r i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun i _ => by have := l i; omega
  omega
end Capacity

/-! Integral regular matrices and matching layers. -/
open Finset

namespace PermLayer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hall's condition follows by measuring the area over the chosen rows. -/
theorem peel (A : V → V → ℕ) {k : ℕ}
    (row : ∀ x, ∑ y, A x y = k+1) (col : ∀ y, ∑ x, A x y = k+1) :
    ∃ p : Equiv.Perm V, ∀ x, 0 < A x (p x) := by
  let N (x : V) := univ.filter fun y => 0 < A x y
  have hall (R : Finset V) : #R ≤ #(R.biUnion N) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    calc
      _ = ∑ x ∈ R, ∑ y, A x y := by simp [row,mul_comm]
      _ = ∑ x ∈ R, ∑ y ∈ R.biUnion N, A x y := by
        refine sum_congr rfl fun x hx => Eq.symm ?_
        refine sum_subset (subset_univ _) fun y _ hy => ?_
        by_contra! h
        exact hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero h⟩⟩)
      _ ≤ ∑ y ∈ R.biUnion N, ∑ x, A x y := by
        rw [sum_comm]
        exact sum_le_sum fun y _ => sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp [col,mul_comm]
  obtain ⟨f,inj,p⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,
    fun x => (mem_filter.mp (p x)).2⟩

/-- A nonnegative integral matrix with all margins k is a sum of k
permutation matrices, counting multiplicity. -/
theorem factor (A : V → V → ℕ) (k : ℕ)
    (row : ∀ x, ∑ y, A x y = k) (col : ∀ y, ∑ x, A x y = k) :
    ∃ p : Fin k → Equiv.Perm V, ∀ x y, A x y = ∑ i, if p i x = y then 1 else 0 := by
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0,fun x y => ?_⟩
    have h := single_le_sum (s := univ) (f := A x) (fun _ _ => Nat.zero_le _) (mem_univ y)
    rw [row] at h
    simpa using h
  | succ k ih =>
    obtain ⟨p,hit⟩ := peel A row col
    let B (x y : V) := A x y - if p x = y then 1 else 0
    have back (x y : V) : A x y = (if p x = y then 1 else 0) + B x y := by
      unfold B
      apply Eq.symm
      apply Nat.add_sub_of_le
      split
      · subst y
        exact hit x
      exact Nat.zero_le _
    have r (x : V) : ∑ y, B x y = k := by
      have e := row x
      simp_rw [back x] at e
      rw [sum_add_distrib] at e
      simp at e
      omega
    have c (y : V) : ∑ x, B x y = k := by
      have e := col y
      simp_rw [fun x => back x y] at e
      rw [sum_add_distrib] at e
      simp [← p.eq_symm_apply] at e
      omega
    obtain ⟨q,hq⟩ := ih B r c
    refine ⟨Fin.cons p q,fun x y => ?_⟩
    rw [back x y,hq,Fin.sum_univ_succ]
    simp

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Double a rectangular array and place deficits on the diagonal.
No arbitrary choices or equal-size assumptions on the two sides. -/
def reflect (M : I → J → ℕ) (k : ℕ) : I ⊕ J → I ⊕ J → ℕ
  | .inl i, .inl i' => if i = i' then k - ∑ j, M i j else 0
  | .inr j, .inr j' => if j = j' then k - ∑ i, M i j else 0
  | .inl i, .inr j => M i j
  | .inr j, .inl i => M i j

theorem regularize (M : I → J → ℕ) (k : ℕ)
    (row : ∀ i, ∑ j, M i j ≤ k) (col : ∀ j, ∑ i, M i j ≤ k) :
    ∃ p : Fin k → Equiv.Perm (I ⊕ J), ∀ x y,
      M x y = ∑ t, if p t (.inl x) = .inr y then 1 else 0 := by
  have symm (x y) : reflect M k x y = reflect M k y x := by
    cases x <;> cases y <;> simp only [reflect]
    all_goals split
    all_goals subst_vars; simp
    all_goals intro h; cases h; contradiction
  have r (x) : ∑ y, reflect M k x y = k := by
    rw [Fintype.sum_sum_type]
    cases x with
    | inl i => simpa [reflect] using Nat.sub_add_cancel (row i)
    | inr j => simpa [reflect] using Nat.add_sub_of_le (col j)
  have c (y) : ∑ x, reflect M k x y = k :=
    (sum_congr rfl (fun x _ => symm x y)).trans (r y)
  obtain ⟨p,h⟩ := factor (reflect M k) k r c
  exact ⟨p,fun x y => h (.inl x) (.inr y)⟩

theorem layers (A : I → Finset J) (k : ℕ)
    (row : ∀ i, #(A i) ≤ k) (col : ∀ j, #(univ.filter fun i => j ∈ A i) ≤ k) :
    ∃ p : Fin k → Equiv.Perm (I ⊕ J), ∀ x y,
      y ∈ A x ↔ ∃ t, p t (.inl x) = .inr y := by
  let M (i : I) (j : J) : ℕ := if j ∈ A i then 1 else 0
  obtain ⟨p,h⟩ := regularize M k (by simpa [M]) (by simpa [M])
  refine ⟨p,fun i j => ?_⟩
  have e := h i j
  simp [M] at e
  have pos : 0 < (if j ∈ A i then 1 else 0 : ℕ) ↔
      0 < #(univ.filter fun t => p t (.inl i) = .inr j) := by rw [e]
  by_cases q : j ∈ A i <;> simpa [q,card_pos,filter_nonempty_iff] using pos
end PermLayer

/-! Simultaneous color optimality implies a row-Latin tableau in
every wide case. First certify a separate optimum at each budget. -/
namespace FerrersCut

variable {D : YoungDiagram} {n : ℕ} (B : Box D n)

include B in
/-- A row-by-row formula for the residual area. -/
theorem width_sum (a b : ℕ) :
    core D a b = ∑ i : Fin n, if a ≤ i.val then D.rowLen i.val - b else 0 := by
  let S := D.cells.filter (fun p => a ≤ p.1 ∧ b ≤ p.2)
  have small : Set.MapsTo Prod.fst (↑S : Set (ℕ × ℕ)) ↑(range n) := by
    intro p hp
    exact mem_range.mpr (row_bound B (mem_filter.mp hp).1)
  change #S = ∑ i : Fin n, (fun i => if a ≤ i then D.rowLen i - b else 0) i.val
  rw [card_eq_sum_card_fiberwise small,Fin.sum_univ_eq_sum_range (fun i => if a ≤ i then D.rowLen i - b else 0) n]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : a ≤ i
  · have f : S.filter (fun p => p.1 = i) = {i} ×ˢ Ico b (D.rowLen i) := by
      ext ⟨x,y⟩
      simp only [S,mem_filter,mem_cells,mem_iff_lt_rowLen,mem_product,mem_singleton,mem_Ico]
      by_cases h : x = i
      · subst x
        omega
      omega
    rw [f,card_product,card_singleton,one_mul,Nat.card_Ico,ite_eq_left e]
  have f : S.filter (fun p => p.1 = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    exact e (mem_filter.mp h).2.1
  rw [f,card_empty,ite_eq_right e]

def initial (n r : ℕ) := univ.filter fun i : Fin n => i.val < r

theorem pref_card {r : ℕ} (hr : r ≤ n) : #(initial n r) = r := by
  have e : #(initial n r) = #(range r) := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · exact fun i h => mem_range.mpr (mem_filter.mp h).2
    · exact fun _ _ _ _ h => Fin.ext h
    intro j hj
    exact ⟨⟨j,(mem_range.mp hj).trans_le hr⟩,
      mem_filter.mpr ⟨mem_univ _,mem_range.mp hj⟩,rfl⟩
  rw [e,card_range]

include B in
theorem budget (k b : ℕ) :
    (∑ i : Fin n, (k - (D.rowLen i.val - b))) + H D k ≤ k*b + n*k := by
  let a := D.colLen (k+b)
  have al : a ≤ n := (D.colLen_anti 0 (k+b) (Nat.zero_le _)).trans B.cols
  have id (i : Fin n) : (k - (D.rowLen i.val - b)) +
      (if a ≤ i.val then D.rowLen i.val - b else 0) +
      (if i.val < a then k else 0) = k := by
    have gt : i.val < a ↔ k+b < D.rowLen i.val := by
      unfold a
      rw [← mem_iff_lt_colLen,mem_iff_lt_rowLen]
    split_ifs <;> omega
  have tally : (∑ i : Fin n, (k - (D.rowLen i.val - b))) + core D a b + k*a = n*k := by
    have f : (∑ i : Fin n, if i.val < a then k else 0) = k*a := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      change #(initial n a) * k = k*a
      rw [pref_card al,mul_comm]
    rw [width_sum B,← f,← sum_add_distrib,← sum_add_distrib]
    simp [id]
  have l := upper D k a b
  rw [mul_add] at l
  omega

include B in
theorem fill (k : ℕ) : ∃ T : Fin n → Finset (Fin n),
    (∀ i, ∀ j ∈ T i, (i.val,j.val) ∈ D) ∧
    (∀ i, #(T i) ≤ k) ∧
    (∀ j, #(univ.filter fun i => j ∈ T i) ≤ k) ∧
    H D k ≤ ∑ i, #(T i) := by
  let R := n*k - H D k
  let A := fun i : Fin n => initial n (D.rowLen i.val)
  let r (_ : Fin n) := k
  have test (C : Finset (Fin n)) :
      ∑ i, (r i - #(A i \ C)) ≤ (∑ j ∈ C, r j) + R := by
    have h : ∑ i, (r i - #(A i \ C)) ≤
        ∑ i : Fin n, (k - (D.rowLen i.val - #C)) := by
      apply sum_le_sum
      intro i _
      have l := card_le_card_sdiff_add_card (s := A i) (t := C)
      have e : #(A i) = D.rowLen i.val :=
        pref_card ((D.rowLen_anti 0 _ (Nat.zero_le _)).trans B.rows)
      unfold r
      omega
    have g := budget B k #C
    change _ ≤ (∑ _j ∈ C, k) + R
    simp only [sum_const,smul_eq_mul]
    rw [mul_comm #C]
    unfold R
    omega
  obtain ⟨T,sub,lc,rc,h⟩ := Capacity.partial_fill A r r R test
  refine ⟨T,fun i j h => mem_iff_lt_rowLen.mpr (mem_filter.mp (sub i h)).2,lc,rc,?_⟩
  have b := upper D k n 0
  rw [vanished D B.height.le,add_zero,add_zero,mul_comm] at b
  simp [r,R] at h
  omega

theorem tight (D : YoungDiagram) (k : ℕ) :
    ∃ A : Fin k → Set (Squares D),
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ conflict u v) ∧
      (⋃ i, A i).ncard = H D k := by
  classical
  let n := max (D.rowLen 0) (D.colLen 0)
  have b : Box D n := ⟨le_max_left _ _,le_max_right _ _⟩
  obtain ⟨T,ok,r,c,h⟩ := fill b k
  obtain ⟨p,layer⟩ := PermLayer.layers T k r c
  let A (t : Fin k) : Set (Squares D) :=
    {v | ∃ i j : Fin n, v.val = (i.val,j.val) ∧ p t (.inl i) = .inr j}
  have safe : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ conflict u v := by
    rintro t u ⟨i,j,e,l⟩ v ⟨a,b,f,m⟩ ⟨ne,rel⟩
    apply ne
    apply Subtype.ext
    rw [e,f]
    rw [e,f] at rel
    rcases rel with r'|c'
    · have q : i = a := Fin.ext r'
      subst a
      rw [Sum.inr.inj (l.symm.trans m)]
    have q : j = b := Fin.ext c'
    subst b
    rw [Sum.inl.inj ((p t).injective (l.trans m.symm))]
  refine ⟨A,safe,le_antisymm (upper_union k A safe) (h.trans ?_)⟩
  let P := univ.sigma T
  let U := ⋃ i, A i
  let cell (x : P) : Squares D :=
    ⟨(x.val.1.val,x.val.2.val),ok _ _ (mem_sigma.mp x.property).2⟩
  have hit (x : P) : cell x ∈ U := by
    obtain ⟨t,m⟩ := (layer x.val.1 x.val.2).mp (mem_sigma.mp x.property).2
    exact Set.mem_iUnion.mpr ⟨t,x.val.1,x.val.2,rfl,m⟩
  let f (x : P) : U := ⟨cell x,hit x⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨i,j⟩,a⟩ ⟨⟨u,v⟩,b⟩ e
    have q : (i.val,j.val) = (u.val,v.val) := congrArg (fun x : U => x.val.val) e
    have e₁ : i = u := Fin.ext (Prod.mk.inj q).1
    have e₂ : j = v := Fin.ext (Prod.mk.inj q).2
    subst u v
    rfl
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  have d := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe] at d
  simpa only [P,card_sigma] using d

theorem row_count (D : YoungDiagram) (k : ℕ) :
    (before D k).card + core D 0 k = D.cells.card := by
  simpa [before,core] using
    card_filter_add_card_filter_not (s := D.cells) (fun p => p.2 < k)

theorem latin_of_wide (w : Wide D) (opt : Optimal D) : Nonempty (Latin D) := by
  classical
  obtain ⟨g,safe,m⟩ := opt
  let paint (i j : ℕ) := if h : (i,j) ∈ D.cells then g ⟨(i,j),h⟩ else 0
  have p (v : Squares D) : paint v.val.1 v.val.2 = g v := by
    unfold paint
    rw [dite_eq_left v.property]
  refine ⟨⟨paint,?_,?_⟩⟩
  · intro i j u v a b h e
    let x : Squares D := ⟨(i,j),a⟩
    let y : Squares D := ⟨(u,v),b⟩
    have eq : g x = g y := (p x).symm.trans (e.trans (p y))
    have sub : x = y := by
      by_contra ne
      exact safe x y ⟨ne,h⟩ eq
    exact congrArg Subtype.val sub
  intro i t ht
  let k := D.rowLen i
  let U := univ.filter fun v => g v < k
  let V := before D k
  let j (x : U) := if k ≤ D.rowLen x.val.val.1 then g x.val else x.val.val.2
  have good (x : U) : g x.val < k := (mem_filter.mp x.property).2
  have use (x : U) : (x.val.val.1,j x) ∈ V := by
    have inside : x.val.val.2 < D.rowLen x.val.val.1 :=
      mem_iff_lt_rowLen.mp x.val.property
    have ok := good x
    simp only [V,before,mem_filter,mem_cells,mem_iff_lt_rowLen,j]
    split <;> omega
  let f (x : U) : V := ⟨_,use x⟩
  have mono : Function.Injective f := by
    intro x y e
    have a := congrArg (fun q : V => q.val) e
    have b : x.val.val.1 = y.val.val.1 := (Prod.mk.inj a).1
    have d : j x = j y := (Prod.mk.inj a).2
    unfold j at d
    rw [b] at d
    apply Subtype.ext
    split at d
    · by_contra ne
      exact safe _ _ ⟨ne,.inl b⟩ d
    exact Subtype.ext (Prod.ext b d)
  have card : Fintype.card V ≤ Fintype.card U := by
    obtain ⟨A,s,h⟩ := tight D k
    have v := m k A s
    rw [h] at v
    have e := (wide_hull D).mp w k
    have q := row_count D k
    rw [Fintype.card_coe,Fintype.card_coe]
    exact (Nat.le_of_add_le_add_right (q.trans e.symm).le).trans v
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨mono,le_antisymm (Fintype.card_le_of_injective _ mono) card⟩).2
  have q : (i,t) ∈ V := mem_filter.mpr ⟨mem_iff_lt_rowLen.mpr ht,ht⟩
  obtain ⟨x,e⟩ := onto ⟨_,q⟩
  have eq := congrArg (fun y : V => y.val) e
  have h : x.val.val.1 = i := (Prod.mk.inj eq).1
  have et : j x = t := (Prod.mk.inj eq).2
  unfold j at et
  rw [h,ite_eq_left (show k ≤ D.rowLen i from le_rfl)] at et
  refine ⟨x.val.val.2,?_,?_⟩
  · rw [← h]
    exact x.val.property
  rw [← h,p,et]

end FerrersCut

namespace FerrersCut

def Rows (D : YoungDiagram) :=
  ∃ f : ℕ → ℕ → ℕ,
    (∀ i j u v : ℕ, (i,j) ∈ D → (u,v) ∈ D →
      (i = u ∨ j = v) → f i j = f u v → (i,j) = (u,v)) ∧
    ∀ i t : ℕ, t < D.rowLen i → ∃ j, (i,j) ∈ D ∧ f i j = t

theorem rows_iff {D : YoungDiagram} : Rows D ↔ Nonempty (Latin D) := by
  constructor
  · rintro ⟨f,g,h⟩
    exact ⟨⟨f,fun {_ _ _ _} => g _ _ _ _,fun {_ _} => h _ _⟩⟩
  rintro ⟨T⟩
  exact ⟨T.paint,fun _ _ _ _ => T.proper,fun _ _ => T.complete⟩

theorem dimensions {D : YoungDiagram} {n c : ℕ} (B : Box D n) (hc : n ≤ c) :
    (block B hc).rowLen 0 ≤ c + D.rowLen 0 ∧
    (block B hc).colLen 0 ≤ c + H D 1 := by
  constructor
  · by_cases h : 0 < c
    · exact (top B hc h).le
    have v := (shadow_box B).rows
    have e := bottom B hc 0
    rw [show c+0=0 by omega] at e
    omega
  by_contra! h
  have p := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  rw [bottom,← mem_iff_lt_rowLen,mem_iff_lt_colLen,shadow_col,diff,nil,zero_add,Nat.sub_zero] at p
  omega

def Correspondence : Prop := 
  ∀ D : YoungDiagram,
    let n := max (D.rowLen 0) (D.colLen 0)
    (Wide D → ¬ Rows D → ¬ Optimal D) ∧
    (¬ Optimal D → ∀ a b : ℕ, D.rowLen a ≤ b →
      ∃ L : YoungDiagram, Wide L ∧ ¬ Rows L ∧
        L.rowLen 0 ≤ n + (a+b) + D.rowLen 0 ∧ L.colLen 0 ≤ n + 2*(a+b))

theorem bounds : Correspondence := by
  intro D n
  constructor
  · exact fun w f h => f (rows_iff.mpr (latin_of_wide w h))
  intro fail a b cover
  have u := upper D 1 a b
  rw [vanished D cover,one_mul,add_zero] at u
  have B : Box D n := ⟨le_max_left _ _,le_max_right _ _⟩
  have hc : n ≤ n + H D 1 := Nat.le_add_right _ _
  obtain ⟨r,s⟩ := dimensions B hc
  refine ⟨_,block_wide B hc le_rfl,?_,by omega,by omega⟩
  intro h
  obtain ⟨T⟩ := rows_iff.mp h
  exact fail (transfer B hc T)

end FerrersCut

theorem Conjectures.PaperProblems.TableauObstruction : (by
  classical
  exact
    let wide := fun D : YoungDiagram =>
      let tail := fun a b : ℕ =>
        (D.cells.filter fun v => a ≤ v.1 ∧ b ≤ v.2).card
      ∀ a b : ℕ, tail (a+b) 0 ≤ tail a b
    let latin := fun D : YoungDiagram =>
      ∃ f : ℕ → ℕ → ℕ,
        (∀ i j u v : ℕ, (i,j) ∈ D → (u,v) ∈ D →
          (i = u ∨ j = v) → f i j = f u v → (i,j) = (u,v)) ∧
        ∀ i t : ℕ, t < D.rowLen i → ∃ j, (i,j) ∈ D ∧ f i j = t
    let optimal := fun D : YoungDiagram =>
      let V := ↥D.cells
      let E := fun u v : V => u ≠ v ∧ (u.val.1 = v.val.1 ∨ u.val.2 = v.val.2)
      ∃ g : V → ℕ, (∀ u v, E u v → g u ≠ g v) ∧
        ∀ (k : ℕ) (A : Fin k → Set V),
          (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ E u v) →
          (⋃ i, A i).ncard ≤ (Finset.univ.filter fun v => g v < k).card
    ∀ D : YoungDiagram,
      let n := max (D.rowLen 0) (D.colLen 0)
      (wide D → ¬ latin D → ¬ optimal D) ∧
      (¬ optimal D → ∀ a b : ℕ, D.rowLen a ≤ b →
        ∃ L : YoungDiagram, wide L ∧ ¬ latin L ∧
          L.rowLen 0 ≤ n + (a+b) + D.rowLen 0 ∧ L.colLen 0 ≤ n + 2*(a+b))) := FerrersCut.bounds
