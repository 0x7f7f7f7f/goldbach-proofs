import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Score
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Repoint

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

def cap (b : ℕ) (f : ℕ → ℕ) (a : State) := if a.1 ≤ b then f a.1 else 0
def row (b : ℕ) (x : RTree) (f : ℕ → ℕ) := scan (clean (· = b)) x (cap b f)
def marked (b : ℕ) (x : RTree) (f : ℕ → ℕ) :=
  scan (flag (· = b) (· = 1)) x (cap b f)

def fuse (b : ℕ) (f : ℕ → ℕ) (r s : ℕ) :=
  (if r+s ≤ b then f (r+s) else 0) + if s=b then f r else 0

def single (f : ℕ → ℕ) (r s : ℕ) := if s=1 then f r else 0

theorem pass_cap (b : ℕ) (f : ℕ → ℕ) (P Q : Bag → Prop) (x y : RTree) :
    (scan P x fun a => scan Q y (pass (· = b) (cap b f) a)) =
      scan P x (cap b fun r => scan Q y (cap b (fuse b f r))) := by
  apply scan_congr
  intro a _ _
  by_cases h : a.1 ≤ b
  · rw [cap,ite_eq_left h]
    apply scan_congr
    intro c _ _
    by_cases k : c.1 ≤ b
    · by_cases he : c.1 = b <;> by_cases hk : a.1+c.1 ≤ b <;>
        simp [pass,cap,keep,drop,fuse,h,k,he,hk]
    simp [pass,cap,keep,k,show ¬ a.1+c.1 ≤ b by omega,
      show c.1 ≠ b by omega]
  rw [cap,ite_eq_right h,← scan_zero Q y]
  apply scan_congr
  intro c _ _
  simp [pass,keep,drop,cap,h,show ¬ a.1+c.1 ≤ b by omega]

theorem extra_cap {b : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ) (P Q : Bag → Prop) (x y : RTree) :
    (scan P x fun a => scan Q y (extra (· = b) (· = 1) (cap b f) a)) =
      scan P x (cap b fun r => scan Q y (cap b (single f r))) := by
  apply scan_congr
  intro a _ _
  by_cases h : a.1 ≤ b
  · rw [cap,ite_eq_left h]
    apply scan_congr
    intro c _ _
    by_cases hc : c.1 = 1
    · simp [extra,cap,single,drop,h,hc,show 1 ≤ b by omega,show 1 ≠ b by omega]
    simp [extra,cap,single,hc]
  rw [cap,ite_eq_right h,← scan_zero Q y]
  apply scan_congr
  intro c _ _
  simp [extra,drop,cap,h]

theorem row_branch (b : ℕ) (f : ℕ → ℕ) (x y : RTree) :
    row b (branch x y) f = row b x (fun r => row b y (fuse b f r)) := by
  unfold row
  rw [scan_clean,pass_cap]

theorem marked_branch {b : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ) (x y : RTree) :
    marked b (branch x y) f = (marked b x fun r => row b y (fuse b f r))
      + (row b x fun r => marked b y (fuse b f r))
      + (row b x fun r => row b y (single f r)) := by
  unfold marked row
  rw [scan_flag,pass_cap,pass_cap,extra_cap hb]

def prev (b r : ℕ) := if r = 1 then b else r-1

/-- The root component has r vertices, k components are already closed,
and q counts alternatives with one closed singleton. -/
inductive Tiling (b : ℕ) : RTree → ℕ → ℕ → ℕ → Prop
  | leaf : Tiling b tip 1 0 0
  | detach {x y : RTree} {r k l q t : ℕ} :
      Tiling b x r k q → Tiling b y b l t →
      Tiling b (branch x y) r (k+l+1) (q + if r=1 then t else 0)
  | attach {x y : RTree} {r s k l q t : ℕ} :
      Tiling b x r k q → Tiling b y s l t → r+s ≤ b →
      Tiling b (branch x y) (r+s) (k+l) ((if r=1 then 0 else q) + t + if s=1 then 1 else 0)

variable {b r s k q : ℕ} {x : RTree}

theorem tiled {a : State} (ha : a ∈ cuts x) (h : clean (· = b) a.2) (hr : a.1 ≤ b) :
    ∃ k q, Tiling b x a.1 k q := by
  induction x using branch_ind generalizing a with
  | single =>
    simp only [cuts_tip,Multiset.mem_singleton] at ha
    exact ⟨0,0,by rw [ha]; exact .leaf⟩
  | graft x y ih jh =>
    obtain ⟨u,hu,c,hc,rfl|rfl⟩ := mem_branch.mp ha
    · obtain ⟨k,q,hx⟩ := ih hu (clean_add.mp h).1 (Nat.le_of_add_right_le hr)
      obtain ⟨l,t,hy⟩ := jh hc (clean_add.mp h).2 (Nat.le_of_add_left_le hr)
      exact ⟨_,_,.attach hx hy hr⟩
    obtain ⟨k,q,hx⟩ := ih hu (clean_add.mp h).1 hr
    obtain ⟨he,hc'⟩ := clean_cons.mp (clean_add.mp h).2
    obtain ⟨l,t,hy⟩ := jh hc hc' (le_of_eq he)
    rw [show c.1=b from he] at hy
    exact ⟨_,_,.detach hx hy⟩

theorem Tiling.range (h : Tiling b x r k q) (hb : 2 ≤ b) : 0 < r ∧ r ≤ b := by
  induction h with
  | leaf => omega
  | detach _ _ ih _ => exact ih
  | attach _ _ _ ih jh => omega

theorem Tiling.size (h : Tiling b x r k q) : x.order = b*k+r := by
  induction h with
  | leaf => simp
  | detach _ _ ih jh | attach _ _ _ ih jh =>
    rw [order_branch,ih,jh]
    ring

theorem Tiling.row_eval (h : Tiling b x r k q) (hb : 2 ≤ b) (f : ℕ → ℕ) :
    row b x f = f r := by
  induction h generalizing f with
  | leaf => simp [row,cap,show 1 ≤ b by omega]
  | @detach x y r k l q t hx _ ih jh =>
    have hp := (hx.range hb).1
    rw [row_branch,ih,jh]
    simp [fuse,show ¬ r+b ≤ b by omega]
  | @attach x y r s k l q t hx _ hs ih jh =>
    have hp := (hx.range hb).1
    rw [row_branch,ih,jh]
    simp [fuse,hs,show s ≠ b by omega]

theorem Tiling.flag_eval (h : Tiling b x r k q) (hb : 2 ≤ b) (f : ℕ → ℕ) :
    marked b x f = q * f (prev b r) := by
  induction h generalizing f with
  | leaf => simp [marked]
  | @detach x y r k l q t hx hy ih jh =>
    have hp := (hx.range hb).1
    have h1 : b ≠ 1 := by omega
    have hh : b-1 ≠ b := by omega
    rw [marked_branch hb,ih,hy.row_eval hb,hx.row_eval hb,jh,hx.row_eval hb,hy.row_eval hb]
    by_cases hr : r=1
    · subst r
      simp [fuse,single,prev,h1,show ¬ b+b ≤ b by omega,hh,
        show 1+(b-1) = b by omega,add_mul]
    simp [fuse,single,prev,h1,hr,hh,show ¬r+(b-1) ≤ b by omega,
      show ¬r-1+b ≤ b by omega]
  | @attach x y r s k l q t hx hy hs ih jh =>
    have hp := (hx.range hb).1
    have hq := (hy.range hb).1
    have h1 : s ≠ b := by omega
    have h2 : r+s ≠ 1 := by omega
    have hs' : s-1 ≠ b := by omega
    rw [marked_branch hb,ih,hy.row_eval hb,hx.row_eval hb,jh,hx.row_eval hb,hy.row_eval hb]
    have hx' : fuse b f (prev b r) s = if r=1 then 0 else f (prev b (r+s)) := by
      by_cases hr : r=1
      · simp [fuse,prev,h1,hr,show ¬b+s ≤ b by omega]
      simp [fuse,prev,h1,h2,hr,show r-1+s = r+s-1 by omega,show r+s-1 ≤ b by omega]
    have hy' : fuse b f r (prev b s) = f (prev b (r+s)) := by
      by_cases hs'' : s=1
      · simp [fuse,prev,hs'',hp.ne',show ¬r+b ≤ b by omega]
      simp [fuse,prev,h2,hs'',hs',show r+(s-1) = r+s-1 by omega,show r+s-1 ≤ b by omega]
    rw [hx',hy',add_mul,add_mul]
    by_cases hr : r=1 <;> by_cases hs'' : s=1 <;>
      simp [single,hr,hs'',prev,hp.ne']

end StanleyRed.Subdivision
