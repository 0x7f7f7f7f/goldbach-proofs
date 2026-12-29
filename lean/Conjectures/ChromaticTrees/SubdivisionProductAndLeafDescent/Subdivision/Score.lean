import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Scan

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

def blank (_ : ℕ) := False
def hit (b i : ℕ) := i % b = 0 ∨ i % b = 1
def score (b : ℕ) (x : RTree) := scan (flag blank (hit b)) x fun _ => 1

/-- The two-part terms having one part divisible by b. -/
def twoParts (b : ℕ) (l : Bag) := l.card = 2 ∧ ∃ i ∈ l, b ∣ i

def C (b : ℕ) (d : Multiset Bag) := d.countP (twoParts b)

theorem no_cut (x : RTree) (f : State → ℕ) :
    scan (clean blank) x f = f (x.order,0) := by
  induction x using branch_ind generalizing f with
  | single => simp
  | graft x y ih jh =>
    rw [scan_clean,ih,jh]
    simp [blank,pass,keep]

theorem no_cut_mem (x : RTree) : (x.order,0) ∈ cuts x := by
  induction x using branch_ind with
  | single => simp
  | graft x y ih jh =>
    apply mem_branch.mpr
    exact ⟨_,ih,_,jh,.inl (by simp [keep])⟩

theorem profile_order {x y : RTree} (h : profile x = profile y) : x.order = y.order := by
  have h' : close (x.order,0) ∈ profile y := h ▸ Multiset.mem_map.mpr ⟨_,no_cut_mem x,rfl⟩
  simpa [close] using (valid_profile h').2

@[simp] theorem score_tip (b : ℕ) : score b tip = 0 := by simp [score]

theorem score_branch (b : ℕ) (x y : RTree) :
    score b (branch x y) = score b x + score b y + if hit b y.order then 1 else 0 := by
  unfold score
  rw [scan_flag,no_cut,no_cut,no_cut]
  simp only [no_cut]
  unfold pass extra
  simp [blank]

theorem flag_blank {q : ℕ → Prop} {s : Bag} :
    flag blank q s ↔ ∃ i, q i ∧ s = {i} := by
  have h : s.filter (fun i => ¬blank i) = s :=
    Multiset.filter_eq_self.mpr fun _ _ => id
  simp [flag,h]

theorem countP_run (x : RTree) (p : Bag → Prop) [DecidablePred p] :
    (profile x).countP p = run x fun a => if p (close a) then 1 else 0 := by
  unfold profile run
  induction cuts x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.countP_cons,ih,Multiset.map_cons,Multiset.sum_cons,add_comm]

theorem count_run (x : RTree) (l : Bag) :
    (profile x).count l = run x fun a => if l = close a then 1 else 0 := by
  unfold profile run
  induction cuts x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.count_cons,ih,Multiset.map_cons,Multiset.sum_cons,add_comm]

theorem twoParts_iff {x : RTree} {b : ℕ} (hb : 2 ≤ b) (hn : x.order % b = 1)
    {a : State} (ha : a ∈ cuts x) :
    twoParts b (close a) ↔ flag blank (hit b) a.2 := by
  rw [flag_blank]
  have hh (i : ℕ) (hi : a.2 = {i}) : (b ∣ a.1) ↔ i % b = 1 := by
    have e := (valid ha).2.2
    rw [hi,Multiset.sum_singleton] at e
    rw [← e] at hn
    constructor
    · intro h
      rwa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod] at hn
    intro h
    rw [Nat.add_mod,h] at hn
    apply Nat.dvd_of_mod_eq_zero
    have g := Nat.mod_lt a.1 (by omega : 0 < b)
    by_cases k : a.1 % b + 1 < b
    · rw [Nat.mod_eq_of_lt k] at hn
      omega
    rw [show a.1 % b + 1 = b by omega,Nat.mod_self] at hn
    omega
  have he (i : ℕ) (hi : a.2 = {i}) : twoParts b (close a) ↔ hit b i := by
    simp [twoParts,close,hi,hh i hi,hit]
    rw [Nat.dvd_iff_mod_eq_zero,or_comm]
  constructor
  · intro h
    have hs : a.2.card = 1 := by simpa [close] using h.1
    obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp hs
    exact ⟨i,(he i hi).mp h,hi⟩
  rintro ⟨i,h,hi⟩
  exact (he i hi).mpr h

theorem C_eq_score {x : RTree} {b : ℕ} (hb : 2 ≤ b) (hn : x.order % b = 1) :
    C b (profile x) = score b x := by
  rw [C,countP_run]
  exact run_congr fun _ ha => if_congr (twoParts_iff hb hn ha) rfl rfl

end StanleyRed.Subdivision
