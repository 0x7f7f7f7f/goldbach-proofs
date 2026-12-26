import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1Internal

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Countable saturation for internal predicates, in the bounded-history model.
   Reference statements from openai/math, RankCircuits.NSA.Saturation,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   We construct a single simultaneous representation and diagonalize pointwise. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit

variable {I : Obj.{0}} {j : Stage} {α : Sample → Type}

/-- A default in each fibre lets us keep the same stage for a whole sequence. -/
theorem Rep.at_support (h : Rep j I α) (a : ∀ i, α i) (x : I)
    (hs : support (payload x) ≤ j) : ∃ y : ∀ i, α i, Rep j x y := by
  classical
  obtain ⟨d,hd⟩ := support_le hs
  have e : (fun i => (d i).type) =ᶠ[base j] α := by
    apply geq.mp
    change tok (g j d) = _
    rw [hd, tok_payload, rep_obj.mp h]
  refine ⟨fun i => if t : (d i).type = α i then cast t (d i).val else a i, ?_⟩
  unfold Rep
  rw [← hd]
  refine geq.mpr (e.mono fun i hi => ?_)
  dsimp only
  rw [dif_pos hi]
  exact (D.mk.injEq ..).mpr ⟨hi, (cast_heq hi (d i).val).symm⟩

theorem simultaneous_rep (a : ℕ → I) (s : Stage) :
    ∃ (j : Stage) (α : Sample → Type) (v : ℕ → ∀ i, α i),
      s ≤ j ∧ Rep j I α ∧ ∀ n, Rep j (a n) (v n) := by
  obtain ⟨t,ht⟩ := Stage.sequence_bound fun n => support (payload (a n))
  let j := t.joint s
  have hs (n : ℕ) : support (payload (a n)) ≤ j := (ht n).trans (Stage.le_joint_left ..)
  obtain ⟨d,hd⟩ := support_le (hs 0)
  have hi : Rep j I (fun i => (d i).type) := by
    apply rep_obj.mpr
    change I.token = tok (g j d)
    rw [hd, tok_payload]
  choose v hv using fun n => hi.at_support (fun i => (d i).val) (a n) (hs n)
  exact ⟨j,_,v,Stage.le_joint_right ..,hi,hv⟩

theorem extend_seq (x : ℕ → I) :
    ∃ f : Arr HNat I, ∀ n, ieval f (std n) = x n := by
  obtain ⟨j,α,v,_,hi,hv⟩ := simultaneous_rep x .first
  obtain ⟨f,hf⟩ := ((rep_std j ℕ).arr hi).exists_represented (fun i n => v n i)
  exact ⟨f, fun n => (Rep.eval (rep_std j ℕ) hi hf (rep_std j n)).unique (hv n)⟩

theorem extend_fixed {β : Type} (x : ℕ → Hy β) :
    ∃ f : Arr HNat (fixed β), ∀ n, ieval f (std n) = x n := extend_seq x

theorem idx_large_at (j : Stage) (n : ℕ) : ∀ᶠ i in base j, n ≤ i.idx :=
  (ShelfModel.idx_ge (fun _ => n)).mono fun _ h => h

private theorem all_upto (p : ℕ → Sample → Prop) (n : ℕ)
    (h : ∀ m ≤ n, ∀ᶠ i in base j, p m i) : ∀ᶠ i in base j, ∀ m ≤ n, p m i := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    refine ((ih fun m hm => h m (Nat.le_succ_of_le hm)).and (h _ le_rfl)).mono ?_
    intro i hi m hm
    rcases Nat.eq_or_lt_of_le hm with e|e
    · subst m
      exact hi.2
    · exact hi.1 m (Nat.le_of_lt_succ e)

private theorem diagonal (q : ℕ → ∀ i, α i → Prop) (v : ℕ → ∀ i, α i)
    (h : ∀ n, ∀ m ≤ n, ∀ᶠ i in base j, q m i (v n i)) :
    ∃ y : ∀ i, α i, ∀ m, ∀ᶠ i in base j, q m i (y i) := by
  classical
  let good (i : Sample) := (Finset.range (i.idx+1)).filter fun n => ∀ m ≤ n, q m i (v n i)
  let k (i : Sample) := if e : (good i).Nonempty then (good i).max' e else 0
  refine ⟨fun i => v (k i) i, fun m => ?_⟩
  have hm : ∀ᶠ i in base j, m ∈ good i := by
    refine ((idx_large_at j m).and (all_upto (fun l i => q l i (v m i)) m (h m))).mono ?_
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi.1),hi.2⟩
  refine hm.mono fun i hi => ?_
  have he : (good i).Nonempty := ⟨m,hi⟩
  have hk : k i ∈ good i := by simp only [k, dif_pos he]; exact Finset.max'_mem _ _
  have hle : m ≤ k i := by simp only [k, dif_pos he]; exact Finset.le_max' _ _ hi
  exact (Finset.mem_filter.mp hk).2 _ hle

theorem saturation_ipred (P : ℕ → IPred I)
    (h : ∀ n, ∃ x, ∀ m ≤ n, x ∈ P m) : ∃ x, ∀ m, x ∈ P m := by
  choose a ha using h
  obtain ⟨s,hs⟩ := Stage.sequence_bound fun n => support (payload (P n))
  obtain ⟨j,α,v,hsj,hi,hv⟩ := simultaneous_rep a s
  have ht := rep_std j Prop
  choose q hq using fun n => (hi.arr ht).at_support (fun _ _ => False) (P n)
    ((hs n).trans hsj)
  have hh (n m : ℕ) (e : m ≤ n) : ∀ᶠ i in base j, q m i (v n i) :=
    (rep_truth (Rep.eval hi ht (hq m) (hv n))).mp (ha n m e)
  obtain ⟨y,hy⟩ := diagonal q v hh
  obtain ⟨x,hx⟩ := hi.exists_represented y
  exact ⟨x,fun m => (rep_truth (Rep.eval hi ht (hq m) hx)).mpr (hy m)⟩

theorem initial_std {n : ℕ} {k : Hy ℕ} (h : k ≤ std n) :
    ∃ m ≤ n, k = std m := by
  obtain ⟨j,v,rfl⟩ := hy_single_germ k
  have e : ∀ᶠ i in base j, v i ≤ n := by
    rw [← germ_const j n] at h
    exact (hyPred₂_iff (· ≤ ·)).mp h
  suffices ∃ m ≤ n, ∀ᶠ i in base j, v i = m by
    obtain ⟨m,hm,f⟩ := this
    exact ⟨m,hm,(germ_eq.mpr f).trans (germ_const j m)⟩
  clear h
  induction n with
  | zero => exact ⟨0,le_rfl,e.mono fun _ hi => Nat.eq_zero_of_le_zero hi⟩
  | succ n ih =>
    have t : ∀ᶠ i in base j, v i ≤ n ∨ v i = n+1 := e.mono fun _ hi => by omega
    rcases Ultrafilter.eventually_or.mp t with l|r
    · obtain ⟨m,hm,f⟩ := ih l
      exact ⟨m,Nat.le_succ_of_le hm,f⟩
    · exact ⟨_,le_rfl,r⟩

end Conjectures.Bsd.ShaAvArenaV2.NSA
