import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5CoordinatesChecked
import Conjectures.TriangleLogSaving.Ph05.PH5FFFBase
import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan0
import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan1
import Conjectures.TriangleLogSaving.Ph05.PH5Geometry
import Conjectures.TriangleLogSaving.Ph05.PH5Packed
import Conjectures.TriangleLogSaving.Ph05.PH5Recovery

/- PH5FFFRoute -/
section
/- The 11-bit dispatch table names a task for each of the four choices of
the erased extra row. Check every routing decision against the original
key and its orientation, independently of the minor computations. -/
namespace F.PH5Support.Batch.FFF
open Finset

def repWord : ℕ := 0x24ab25413c09d806e1b900682740ac0c101b030402809d02b810c010012009806c01c05702b010c00801101b80d805600900d805c02e0140098048022002007003401800b0048020008002
def quick (x : ℕ) := (repWord >>> (13*slot x)) % 8192

theorem quick_eq : ∀ x ∈ extraRows, quick x = rep x := by decide +kernel

def has (a b c x : ℕ) : Bool := x == quick a || x == quick b || x == quick c

def pay (s : Sheet) (u ix e a b c : ℕ) : Bool :=
  let g := task s ix
  decide (ix < s.size) && works u e g && decide (a ≠ e ∧ b ≠ e ∧ c ≠ e) &&
    has a b c g.a && has a b c g.b && has a b c g.c

def settled (s : Sheet) (p : Fin 5) (n : ℕ) : Bool :=
  let q := entry p n
  let a := field q 0
  let b := field q 1
  let c := field q 2
  let d := field q 3
  let u := orient (keySet p n)
  pay s u (dispatch s n 0) a b c d && pay s u (dispatch s n 1) b a c d &&
  pay s u (dispatch s n 2) c a b d && pay s u (dispatch s n 3) d a b c

def routes (s : Sheet) (p : Fin 5) (lo len : ℕ) :=
  (List.range len).all fun i => settled s p (lo+i)

def Linked (s : Sheet) (p : Fin 5) (lo hi : ℕ) :=
  ∀ n, lo ≤ n → n < hi → settled s p n = true

theorem Linked.range {s : Sheet} {p : Fin 5} {lo hi : ℕ}
    (h : routes s p lo (hi-lo) = true) : Linked s p lo hi := by
  intro i hlo hhi
  have proof := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hlo] using proof

theorem Linked.join {s : Sheet} {p : Fin 5} {i j k : ℕ} (h : Linked s p i j)
    (g : Linked s p j k) : Linked s p i k := by
  intro n hn hk
  by_cases t : n < j
  · exact h n hn t
  exact g n (Nat.le_of_not_gt t) hk

def Ticket (p : Fin 5) (n e : ℕ) : Prop :=
  ∃ g : Task, checked p.val g = true ∧ works (orient (keySet p n)) e g = true ∧
    g.a ∈ ((keySet p n).erase e).image rep ∧
    g.b ∈ ((keySet p n).erase e).image rep ∧
    g.c ∈ ((keySet p n).erase e).image rep

theorem ticket_of_pay {s : Sheet} {p : Fin 5} {n ix e a b c : ℕ}
    (hv : Valid s p.val 0 s.size) (hn : n < keyCount p)
    (ha : a ∈ keySet p n) (hb : b ∈ keySet p n) (hc : c ∈ keySet p n)
    (ok : pay s (orient (keySet p n)) ix e a b c = true) : Ticket p n e := by
  simp only [pay,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨lt,works'⟩,⟨an,bn,cn⟩⟩,a'⟩,b'⟩,c'⟩ := ok
  have inside (x : ℕ) (hx : has a b c x = true) : x ∈ ((keySet p n).erase e).image rep := by
    simp only [has,Bool.or_eq_true,beq_iff_eq] at hx
    rcases hx with (rfl|rfl)|rfl
    · exact mem_image.mpr ⟨a,mem_erase.mpr ⟨an,ha⟩,(quick_eq _ (extra_subset hn ha)).symm⟩
    · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨bn,hb⟩,(quick_eq _ (extra_subset hn hb)).symm⟩
    exact mem_image.mpr ⟨c,mem_erase.mpr ⟨cn,hc⟩,(quick_eq _ (extra_subset hn hc)).symm⟩
  exact ⟨task s ix,hv ix (Nat.zero_le _) lt,works',inside _ a',inside _ b',inside _ c'⟩

theorem tickets {s : Sheet} {p : Fin 5} (hv : Valid s p.val 0 s.size)
    (hl : Linked s p 0 (keyCount p)) {n e : ℕ} (hn : n < keyCount p)
    (he : e ∈ keySet p n) : Ticket p n e := by
  have ok := hl n (Nat.zero_le _) hn
  simp only [settled,Bool.and_eq_true] at ok
  have h0 : field (entry p n) 0 ∈ keySet p n := by simp [keySet]
  have h1 : field (entry p n) 1 ∈ keySet p n := by simp [keySet]
  have h2 : field (entry p n) 2 ∈ keySet p n := by simp [keySet]
  have h3 : field (entry p n) 3 ∈ keySet p n := by simp [keySet]
  simp only [keySet,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ticket_of_pay hv hn h1 h2 h3 ok.1.1.1
  · exact ticket_of_pay hv hn h0 h2 h3 ok.1.1.2
  · exact ticket_of_pay hv hn h0 h1 h3 ok.1.2
  exact ticket_of_pay hv hn h0 h1 h2 ok.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem linked4 : Linked sheet4 4 0 633 := by
  apply Linked.range
  decide +kernel

end F.PH5Support.Batch.FFF
end

/- PH5FFFSound -/
section
/-! Each occupied fixed triple has an integer minor.  Only indices
forbidden by the actual orientation may be skipped. -/
namespace F.PH5Support.Batch.FFF
open F.PH5Support.Packed

def nz (x y z : Raw) (i j k : ℕ) : Prop :=
  det3 (x.read i) (y.read i) (z.read i) (x.read j) (y.read j) (z.read j)
    (x.read k) (y.read k) (z.read k) ≠ 0

variable {p e u i j k t : ℕ} {g : Task}

theorem admit_mem (h : admits g e = true) : e ∈ jobs g := by
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact List.mem_map.mpr ⟨slot e,List.mem_filter.mpr ⟨List.mem_range.mpr h.1.1,h.2⟩,h.1.2⟩

theorem omitted {x : ℕ} (hw : works u e g = true)
    (hm : k ∈ voidAt g.holes x t) : allowed u e ⟨x,t,k⟩ = true := by
  obtain ⟨h,mh,ek⟩ := List.mem_map.mp hm
  obtain ⟨hh,c⟩ := List.mem_filter.mp mh
  simp only [Bool.and_eq_true,beq_iff_eq] at c
  rw [← c.1,← c.2,← ek]
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hw).2 h hh

theorem checked_triangle {n : ℕ}
    (hc : checked p g = true) (hw : works u e g = true)
    (hn : n < freeN) (ei : byte (triple freeT n) 0 = i)
    (ej : byte (triple freeT n) 1 = j) (ek : byte (triple freeT n) 2 = k)
    (ai : accept u i = true) (aj : accept u j = true) (ak : accept u k = true) :
    nz (raw p g.a) (raw p g.b) (raw p g.c) i j k := by
  have testAt := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 n (List.mem_range.mpr hn)
  have ok := Bool.or_eq_true_iff.mp testAt
  rcases ok with pass|skip
  · simp only [test,ei,ej,ek] at pass
    exact bne_iff_ne.mp pass
  have no := omitted hw (List.contains_iff_mem.mp skip)
  simp [allowed,ei,ej,ek,ai,aj,ak] at no

theorem unmarked {s : List ℕ} (hj : j ∉ s) :
    (marks 96 s).testBit (96*j+95) = false := by
  induction s with
  | nil => simp [marks]
  | cons a s ih =>
    have hn : a ≠ j := fun e => hj (List.mem_cons.mpr (Or.inl e.symm))
    have ht := ih fun h => hj (List.mem_cons_of_mem a h)
    change (Packed.hi 96 a ||| marks 96 s).testBit (96*j+95) = false
    rw [Nat.testBit_or,hi_off (by decide : 0 < 96) hn,ht,Bool.false_or]

theorem checked_pair
    (hc : checked p g = true) (hw : works u e g = true) (he : e ≠ 0)
    (ht : t ∈ ffPairs e) (ei : byte t 0 = i) (ej : byte t 1 = j)
    (ai : accept u i = true) (aj : accept u j = true) (ak : accept u k = true)
    (mi : ¬i < 26) (mj : ¬j < 26) (mk : ¬k < 26)
    (hi : i < 192) (hj : j < 192) (hk : k < 192)
    (hm : (ffMask i j).testBit (96*k+95) = true) :
    nz (raw p g.a) (raw p g.b) (raw p g.c) i j k := by
  have job := admit_mem (Bool.and_eq_true_iff.mp hw).1
  have pass := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 e job) t ht
  have keep : k ∉ voidAt g.holes e t := by
    intro skipped
    have no := omitted hw skipped
    simp [allowed,he,ei,ej,ai,aj,ak] at no
  have flag : (select 96 (ffMask i j) (voidAt g.holes e t)).testBit (96*k+95) = true := by
    rw [select,Nat.testBit_xor,Nat.testBit_and,hm,unmarked keep,Bool.true_and,Bool.xor_false]
  simp only [testPair,ei,ej] at pass
  have det := verify3_sound
    (x := (raw p g.a).read) (y := (raw p g.b).read) (z := (raw p g.c).read)
    (fun a _ => raw_bound _ a) (fun a _ => raw_bound _ a) (fun a _ => raw_bound _ a)
    (raw_small p g.a) (raw_small p g.b) (raw_small p g.c)
    (by decide : 0 < 192) hi hj hk flag pass
  simp only [shift,ite_eq_right mi,ite_eq_right mj,ite_eq_right mk] at det
  exact det

end F.PH5Support.Batch.FFF
end

/- PH5FFFLink0 -/
section
namespace F.PH5Support.Batch.FFF

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_0 : Linked sheet0 0 0 550 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_550 : Linked sheet0 0 550 1100 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_1100 : Linked sheet0 0 1100 1650 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_1650 : Linked sheet0 0 1650 2200 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_2200 : Linked sheet0 0 2200 2750 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_2750 : Linked sheet0 0 2750 3300 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_3300 : Linked sheet0 0 3300 3850 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_3850 : Linked sheet0 0 3850 4400 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_4400 : Linked sheet0 0 4400 4950 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_4950 : Linked sheet0 0 4950 5500 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_5500 : Linked sheet0 0 5500 6050 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_6050 : Linked sheet0 0 6050 6600 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0_6600 : Linked sheet0 0 6600 6618 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked0 : Linked sheet0 0 0 6618 :=
  (Linked.join (Linked.join (Linked.join linked0_0 (Linked.join linked0_550 linked0_1100)) (Linked.join linked0_1650 (Linked.join linked0_2200 linked0_2750))) (Linked.join (Linked.join linked0_3300 (Linked.join linked0_3850 linked0_4400)) (Linked.join (Linked.join linked0_4950 linked0_5500) (Linked.join linked0_6050 linked0_6600))))

end F.PH5Support.Batch.FFF
end

/- PH5FFFLink1 -/
section
namespace F.PH5Support.Batch.FFF

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_0 : Linked sheet1 1 0 550 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_550 : Linked sheet1 1 550 1100 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_1100 : Linked sheet1 1 1100 1650 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_1650 : Linked sheet1 1 1650 2200 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_2200 : Linked sheet1 1 2200 2750 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_2750 : Linked sheet1 1 2750 3300 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_3300 : Linked sheet1 1 3300 3850 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_3850 : Linked sheet1 1 3850 4400 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_4400 : Linked sheet1 1 4400 4950 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_4950 : Linked sheet1 1 4950 5500 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_5500 : Linked sheet1 1 5500 6050 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1_6050 : Linked sheet1 1 6050 6570 := by
  apply Linked.range
  decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem linked1 : Linked sheet1 1 0 6570 :=
  (Linked.join (Linked.join (Linked.join linked1_0 (Linked.join linked1_550 linked1_1100)) (Linked.join linked1_1650 (Linked.join linked1_2200 linked1_2750))) (Linked.join (Linked.join linked1_3300 (Linked.join linked1_3850 linked1_4400)) (Linked.join linked1_4950 (Linked.join linked1_5500 linked1_6050))))

end F.PH5Support.Batch.FFF
end

/- PH5FFFAssemble -/
section
/-! Three free columns. Without an erased extra row, a crossing pair is
a pivot in the enlarged table of big-row contrasts. With an erased extra
row, use the three remaining representatives from its dispatch record. -/
namespace F.PH5Support.Batch.FFF
open Finset
open F.PH5Support.Packed (shift)

variable {p : Fin 5} {n e i j k : ℕ} {s t q : Finset ℕ} {y : ℕ → ℝ}

def columns (s : Finset ℕ) : Finset Contrast :=
  s.image (fun i => (i,175,175))

theorem columns_three : columns {i,j,k} = {(i,175,175),(j,175,175),(k,175,175)} := by
  simp only [columns,image_insert,image_singleton]

theorem below (hi : i ∈ freeRows) : i < 175 := mem_range.mp (mem_sdiff.mp hi).1

theorem beyond (q : Finset ℕ) (hi : i ∈ freeRows) : ¬liftCol q i < 26 := by
  have h : ¬i < 26 := fun a => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_range.mpr a))
  unfold liftCol
  split <;> omega

theorem to_minor {a b c : Raw} (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows)
    (form : s = {i,j,k})
    (ha : rowGood y (a.read ∘ liftCol q))
    (hb : rowGood y (b.read ∘ liftCol q))
    (hc : rowGood y (c.read ∘ liftCol q))
    (hd : nz a b c (liftCol q i) (liftCol q j) (liftCol q k)) :
    Minor y (columns s) := by
  rw [form,columns_three]
  refine Minor.three Subset.rfl ha hb hc ?_
  simp only [face_eval_point (below hi),face_eval_point (below hj),face_eval_point (below hk),
    Function.comp_apply]
  exact hd

theorem remaining {x : ℕ} (hn : n < keyCount p)
    (hx : x ∈ ((keySet p n).erase e).image rep)
    (ht : ∑ i ∈ range 26, y i = 0)
    (h0 : ∀ u ∈ keySet p n, u ∉ ({e} : Finset ℕ) → rowGood y (coef p u)) :
    rowGood y ((raw p.val x).read ∘ liftCol (keySet p n)) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨ne,mem⟩ := mem_erase.mp hu
  have h := extend_zero (p := p) (q := keySet p n) (x := u) (unique_pivot hn)
    mem ht (h0 u mem (fun h => ne (mem_singleton.mp h)))
  refine Eq.trans (sum_congr rfl ?_) h
  intro i hmem
  exact congrArg (fun t : ℤ => (t : ℝ) * y i)
    (raw_rep p (extra_subset hn mem) (liftCol_lt (keySet p n) (mem_range.mp hmem)))

def FamilyReady (p : Fin 5) (n : ℕ) :=
  ∃ (g : Family) (b : Branch), familyOk p.val g = true ∧ b ∈ g.kids ∧
    orient (keySet p n) ∈ b.choices ∧ (keySet p n).image rep = {g.a,g.b,g.c,b.fourth}

theorem fixed_pair (hn : n < keyCount p) (hy : Residual s y)
    (h0 : ∀ x ∈ keySet p n, rowGood y (coef p x)) (hc : FamilyReady p n)
    (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows)
    (ord : i < j) (hik : i ≠ k) (hjk : j ≠ k)
    (form : s = {i,j,k}) (edge : EdgeAt p i j) : Minor y (columns s) := by
  obtain ⟨f,b,hf,hb,ho,four⟩ := hc
  have adj : TQuad.adj (mask p i) (mask p j) = true := by
    simpa only [EdgeAt,atMask,ite_eq_left (below hi),ite_eq_left (below hj)] using edge
  let q := keySet p n
  obtain ⟨g,hg,r,hr,eg,ei,ej⟩ := ff_big_entry q hi hj ord adj
  have bg : g < 175 := (mem_range.mp (mem_sdiff.mp hg).1).trans (by decide)
  have flag := ff_big_mask q hg hi hj hk hik hjk
  have perm := permits_lift q bg (below hi) (below hj) (below hk) eg ei ej
  have det := Family.certBig hf hb hr (liftCol_lt q (below hk))
    (by rw [eg,ei,ej]; exact flag) ⟨orient q,ho,perm⟩
  simp only [bigNZ,ei,ej,shift,ite_eq_right (beyond q hi),
    ite_eq_right (beyond q hj),ite_eq_right (beyond q hk)] at det
  obtain ⟨ha,hb',hc',hd⟩ := raw_four_good hn four hy.large h0
  rcases det with h|h|h|h
  · exact to_minor hi hj hk form ha hb' hc' h
  · exact to_minor hi hj hk form ha hb' hd h
  · exact to_minor hi hj hk form ha hd hc' h
  exact to_minor hi hj hk form hd hb' hc' h

theorem erased_triangle (hn : n < keyCount p) (hy : Residual s y)
    (h0 : ∀ x ∈ keySet p n, x ∉ ({e} : Finset ℕ) → rowGood y (coef p x))
    (hc : Ticket p n e)
    (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows)
    (ord : i < j ∧ j < k) (form : s = {i,j,k}) (tri : TriangleAt p i j k) :
    Minor y (columns s) := by
  obtain ⟨w,passed,used,ha,hb,hc'⟩ := hc
  have adj : FaceTri p i j k := by
    simpa only [TriangleAt,EdgeAt,atMask,FaceTri,ite_eq_left (below hi),
      ite_eq_left (below hj),ite_eq_left (below hk)] using tri
  let q := keySet p n
  obtain ⟨r,hr,ei,ej,ek⟩ := free_entry q hi hj hk ord adj
  have hd := checked_triangle passed used hr ei ej ek
    (accept_lift q (below hi)) (accept_lift q (below hj)) (accept_lift q (below hk))
  exact to_minor hi hj hk form (remaining hn ha hy.large h0)
    (remaining hn hb hy.large h0) (remaining hn hc' hy.large h0) hd

theorem erased_pair (hn : n < keyCount p) (hy : Residual s y)
    (h0 : ∀ x ∈ keySet p n, x ∉ ({e} : Finset ℕ) → rowGood y (coef p x))
    (he : e ∈ keySet p n) (hc : Ticket p n e)
    (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows)
    (ord : i < j) (hik : i ≠ k) (hjk : j ≠ k)
    (form : s = {i,j,k}) (tri : TriangleAt p i j (175+e)) :
    Minor y (columns s) := by
  obtain ⟨w,passed,used,ha,hb,hc'⟩ := hc
  have extra := extra_subset hn he
  have ne : e ≠ 0 := fun h => (by decide : 0 ∉ extraRows) (h ▸ extra)
  have adj : TQuad.adj (mask p i) (mask p j) = true ∧
      TQuad.adj (mask p i) (em e) = true ∧ TQuad.adj (mask p j) (em e) = true := by
    have low : ¬175+e < 175 := by omega
    simpa only [TriangleAt,EdgeAt,atMask,ite_eq_left (below hi),ite_eq_left (below hj),
      ite_eq_right low,Nat.add_sub_cancel_left] using tri
  let q := keySet p n
  obtain ⟨r,hr,ei,ej⟩ := ff_pair_entry q extra hi hj ord adj
  have hd := checked_pair passed used ne hr ei ej
    (accept_lift q (below hi)) (accept_lift q (below hj)) (accept_lift q (below hk))
    (beyond q hi) (beyond q hj) (beyond q hk)
    (liftCol_lt q (below hi)) (liftCol_lt q (below hj)) (liftCol_lt q (below hk))
    (ff_mask q hi hj hk hik hjk)
  exact to_minor hi hj hk form (remaining hn ha hy.large h0)
    (remaining hn hb hy.large h0) (remaining hn hc' hy.large h0) hd

theorem order_three (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : s = {i,j,k}) :
    ∃ a b c, a ∈ freeRows ∧ b ∈ freeRows ∧ c ∈ freeRows ∧ a < b ∧ b < c ∧ s = {a,b,c} := by
  have aux {a b c : ℕ} (ha : a ∈ freeRows) (hb : b ∈ freeRows) (hc : c ∈ freeRows)
      (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) (h : s = {a,b,c}) :
      ∃ x y z, x ∈ freeRows ∧ y ∈ freeRows ∧ z ∈ freeRows ∧ x < y ∧ y < z ∧ s = {x,y,z} := by
    rcases lt_or_gt_of_ne hbc with bc|cb
    · exact ⟨a,b,c,ha,hb,hc,hab,bc,h⟩
    rcases lt_or_gt_of_ne hac with ac|ca
    · exact ⟨a,c,b,ha,hc,hb,ac,cb,h.trans (congrArg (insert a) (pair_comm _ _))⟩
    · exact ⟨c,a,b,hc,ha,hb,ca,hab,
        h.trans ((congrArg (insert a) (pair_comm b c)).trans (insert_comm a c {b}))⟩
  rcases lt_or_gt_of_ne hij with ij|ji
  · exact aux hi hj hk ij hik hjk he
  exact aux hj hi hk ji hjk hik (he.trans (insert_comm i j {k}))

theorem three_free (hn : n < keyCount p) (h : Pattern p (keySet p n) s t)
    (hy : Residual s y) (hr : ∀ x ∈ keySet p n, x ∉ t → rowGood y (coef p x))
    (hc : FamilyReady p n) (ht : ∀ e ∈ keySet p n, Ticket p n e)
    (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : s = {i,j,k}) :
    Minor y {(i,175,175),(j,175,175),(k,175,175)} := by
  rw [← columns_three,← he]
  obtain ⟨a,b,c,ha,hb,hc',ab,bc,f⟩ := order_three hi hj hk hij hik hjk he
  have ac := ab.trans bc
  have f' : s = {a,c,b} := f.trans (congrArg (insert a) (pair_comm _ _))
  have f'' : s = {b,c,a} :=
    f.trans ((insert_comm a b {c}).trans (congrArg (insert b) (pair_comm a c)))
  cases h.outside3 ab.ne ac.ne bc.ne f with
  | none ht' cross =>
    subst t
    have hr' := fun x hx => hr x hx (notMem_empty _)
    rcases cross with edge|edge|edge
    · exact fixed_pair hn hy hr' hc ha hb hc' ab ac.ne bc.ne f edge
    · exact fixed_pair hn hy hr' hc ha hc' hb ac ab.ne bc.ne' f' edge
    exact fixed_pair hn hy hr' hc hb hc' ha bc ab.ne' ac.ne' f'' edge
  | @single x hx ht' cross =>
    subst t
    have ticket := ht x hx
    rcases cross with tri|tri|tri|tri
    · exact erased_triangle hn hy hr ticket ha hb hc' ⟨ab,bc⟩ f tri
    · exact erased_pair hn hy hr hx ticket ha hb hc' ab ac.ne bc.ne f tri
    · exact erased_pair hn hy hr hx ticket ha hc' hb ac ab.ne bc.ne' f' tri
    exact erased_pair hn hy hr hx ticket hb hc' ha bc ab.ne' ac.ne' f'' tri

end F.PH5Support.Batch.FFF
end
