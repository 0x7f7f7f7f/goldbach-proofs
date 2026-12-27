import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5Recovery

/- PH5LeafBase -/
section
namespace F.PH5Support.LeafCase
open Finset Packed

def anchorRows (p : Fin 5) : List ℕ :=
  let xs := [2,4,8,9,13,14,15,17,18,19,20,23,25,27,32,54,55,62,63,67,
    87,96,101,109,110,111,126,156,157,192,193,255,292,312,313,482]
  if p.val = 2 then 43::441::xs else if p.val = 3 then 441::630::4692::4693::86::293::xs
  else if p.val = 4 then 43::86::293::xs else 86::293::xs

def gs : List ℕ := [0,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,23,24,25]
def bs : List (Fin 4) := [0,1,2,3]
def ls (b : Fin 4) : List ℕ :=
  ![[165,166,167,168,169,170],[140,141,142,143,144,171],
    [39,43,52,54,76,80,92,96,172],[117,118,119,174]] b

theorem gm : ∀ g ∈ bigRows, g ∈ gs := by decide +kernel
theorem bm : ∀ b : Fin 4, b ∈ bs := by decide +kernel
theorem lm : ∀ b : Fin 4, ∀ l ∈ leaves b, l ∈ ls b := by decide +kernel

def read (v i : ℕ) : ℕ := (v >>> (26*i)) % 2^26
def cglTest (v : ℕ) : Bool :=
  bs.all fun b => (ls b).all fun l =>
    gs.all fun g => decide (read v (root b) + read v l ≠ read v g + 2^25)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
theorem cgl_table (p : Fin 5) :
    ((anchorRows p).all fun x => cglTest (coordWord p x)) = true := by
  fin_cases p <;> decide +kernel

theorem cgl_nonzero {p : Fin 5} {x g l : ℕ} {b : Fin 4} (hx : x ∈ anchorRows p)
    (hg : g ∈ bigRows) (hl : l ∈ leaves b) : eval (coef p x) (root b,l,g) ≠ 0 := by
  have h := List.all_eq_true.mp (cgl_table p) x hx
  unfold cglTest at h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h b (bm b)) l
    (lm b l hl)) g (gm g hg)
  have hn := of_decide_eq_true ht
  have hc := mem_range.mp (roots_sub (root_mem b))
  have hl' := mem_range.mp (leaf_sub (leaf_mem hl))
  have hg' : g < 175 := (mem_range.mp (mem_sdiff.mp hg).1).trans (by decide)
  simp only [eval,value,hc,hl',hg',ite_true,coef]
  unfold read at hn
  omega

end F.PH5Support.LeafCase
end

/- PH5LeafCases -/
section
/-! Detect all singular free-column positions at once, using a 64-bit
lane per column. Positions in the same leaf block never cross. -/
namespace F.PH5Support.LeafCase
open Finset Packed

variable {p : Fin 5} {i j k x y z a b : ℕ} {c : Fin 4}

def freeMap : ℕ := 0x201ffffe0fffff1ffffeeffeefffffaff77ffc000000
theorem free_map : ∀ i ∈ freeRows, freeMap.testBit i = true := by decide +kernel

def lane (i : ℕ) := 64*i+63
def flags (f : ℕ → Bool) (u : List ℕ) : ℕ :=
  u.foldr (fun i r => if f i then 2^(lane i) ||| r else r) 0

lemma flag_true (f : ℕ → Bool) {u : List ℕ} (hi : i ∈ u) (hf : f i = true) :
    (flags f u).testBit (lane i) = true := by
  induction u with
  | nil => simp at hi
  | cons j u ih =>
    change (if f j then 2^(lane j) ||| flags f u else flags f u).testBit (lane i) = true
    rcases List.mem_cons.mp hi with rfl | hm
    · rw [ite_eq_left hf,Nat.testBit_or,Nat.testBit_two_pow_self,Bool.true_or]
    · split
      · rw [Nat.testBit_or,ih hm,Bool.or_true]
      · exact ih hm

def seen (p : Fin 5) (j : ℕ) := flags
  (fun i => freeMap.testBit i && TQuad.adj (atMask p i) (atMask p j)) (List.range 175)

lemma seen_true (hi : i ∈ freeRows) (he : EdgeAt p i j) :
    (seen p j).testBit (lane i) = true := by
  apply flag_true _ (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1))
  simp only [Bool.and_eq_true]
  exact ⟨free_map i hi,he⟩

def side (p : Fin 5) (x j : ℕ) : ℕ :=
  if TQuad.adj (atMask p j) (atMask p (175+x)) then seen p j else 0

def tri (p : Fin 5) (x j k : ℕ) : ℕ :=
  seen p (175+x) &&& (side p x j ||| side p x k)

def risk (p : Fin 5) (a b j k : ℕ) : ℕ :=
  if a = 0 then seen p j ||| seen p k else tri p a j k ||| tri p b j k

lemma no_cross (p : Fin 5) (hj : j ∈ leaves c) (hk : k ∈ leaves c) :
    ¬ EdgeAt p j k := by
  have he := separated p c j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
  unfold EdgeAt
  rw [atMask,atMask,ite_eq_left (mem_range.mp (leaf_sub (leaf_mem hj))),
    ite_eq_left (mem_range.mp (leaf_sub (leaf_mem hk))),he]
  decide

lemma side_true (hi : i ∈ freeRows) (h : TriangleAt p i j (175+x)) :
    (side p x j).testBit (lane i) = true := by
  have hj : TQuad.adj (atMask p j) (atMask p (175+x)) = true := h.2.2
  rw [side,ite_eq_left hj]
  exact seen_true hi h.1

lemma tri_true (hi : i ∈ freeRows) (hj : j ∈ leaves c) (hk : k ∈ leaves c)
    (h : OneTriangle p i j k (175+x)) : (tri p x j k).testBit (lane i) = true := by
  rw [tri,Nat.testBit_and,Nat.testBit_or]
  rcases h with h|h|h|h
  · exact (no_cross p hj hk h.2.2).elim
  · rw [seen_true hi h.2.1,side_true hi h,Bool.true_or,Bool.true_and]
  · rw [seen_true hi h.2.1,side_true hi h,Bool.or_true,Bool.true_and]
  · exact (no_cross p hj hk h.1).elim

def Active (p : Fin 5) (a b i j k : ℕ) : Prop :=
  (a = 0 ∧ OneEdge p i j k) ∨ OneTriangle p i j k (175+a) ∨ OneTriangle p i j k (175+b)

lemma Active.swap (h : Active p a b i j k) (hj : j ∈ leaves c) (hk : k ∈ leaves c) :
    Active p a b i k j := by
  have hn := no_cross p hj hk
  have swapT {u : ℕ} (ht : OneTriangle p i j k u) : OneTriangle p i k j u := by
    rcases ht with e|e|e|e
    · exact (hn e.2.2).elim
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl e)
    · exact (hn e.1).elim
  rcases h with ⟨ha,he⟩|ht|ht
  · refine .inl ⟨ha,?_⟩
    rcases he with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact (hn e).elim
  · exact .inr (.inl (swapT ht))
  · exact .inr (.inr (swapT ht))

lemma risk_true (hi : i ∈ freeRows) (hj : j ∈ leaves c) (hk : k ∈ leaves c)
    (h : Active p a b i j k) : (risk p a b j k).testBit (lane i) = true := by
  unfold risk
  split
  · have hh : OneEdge p i j k := h.elim And.right (fun e => e.elim OneTriangle.edge OneTriangle.edge)
    rw [Nat.testBit_or]
    rcases hh with he|he|he
    · rw [seen_true hi he,Bool.true_or]
    · rw [seen_true hi he,Bool.or_true]
    · exact (no_cross p hj hk he).elim
  · rename_i hne
    rw [Nat.testBit_or]
    rcases h with h|h|h
    · exact (hne h.1).elim
    · rw [tri_true hi hj hk h,Bool.true_or]
    · rw [tri_true hi hj hk h,Bool.or_true]

def term (v i : ℕ) : ℤ := (read v i : ℤ)-2^25
def wide (v : ℕ) : ℤ := ((List.range 175).map fun i => (2 : ℤ)^(64*i) * term v i).sum
def contrast (v j k : ℕ) : ℤ := term v j-term v k

theorem term_bound (v i : ℕ) : |term v i| ≤ 2^25 := by
  have := Nat.mod_lt (v >>> (26*i)) (by decide : 0 < 2^26)
  rw [term,read,abs_le]
  omega

theorem contrast_bound (v j k : ℕ) : |contrast v j k| ≤ 2^26 := by
  have hj := abs_le.mp (term_bound v j)
  have hk := abs_le.mp (term_bound v k)
  rw [contrast,abs_le]
  omega

theorem wide_eq (v : ℕ) : wide v = pack 64 175 (term v) := by
  rw [pack,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

def subtest (p : Fin 5) (a b u v : ℕ) (U V : ℤ) (j k : ℕ) : Bool :=
  decide ((diff 64 175 (det2 (contrast u j k) (contrast v j k) U V) &&& risk p a b j k) = 0)

def test (p : Fin 5) (a b u v : ℕ) : Bool :=
  let U := wide u
  let V := wide v
  bs.all fun c => (ls c).all fun j => (ls c).all fun k =>
    if j < k then subtest p a b u v U V j k else true

lemma test_sound_lt {u v : ℕ} (ht : test p a b u v = true)
    (hi : i ∈ freeRows) (hj : j ∈ leaves c) (hk : k ∈ leaves c)
    (hjk : j < k) (h : Active p a b i j k) :
    det2 (term u i) (term v i) (contrast u j k) (contrast v j k) ≠ 0 := by
  have hc := List.all_eq_true.mp ht c (bm c)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hc j (lm c j hj)) k (lm c k hk)
  simp only [ite_eq_left hjk,subtest,decide_eq_true_eq,wide_eq] at hh
  have hh' := congrArg (fun z : ℕ => z.testBit (lane i)) hh
  simp only [Nat.testBit_and,risk_true hi hj hk h,Bool.and_true,Nat.zero_testBit] at hh'
  have hv := check2 (W := 64) (N := 175) (B := 2^26)
    (c := term u) (d := term v) (by decide) (mem_range.mp (mem_sdiff.mp hi).1)
    (by decide) (contrast_bound u j k) (contrast_bound v j k)
    (fun t _ => (term_bound u t).trans (by decide))
    (fun t _ => (term_bound v t).trans (by decide)) rfl hh'
  unfold det2 at hv ⊢
  intro he
  apply hv
  linarith only [he]

lemma test_sound {u v : ℕ} (ht : test p a b u v = true)
    (hi : i ∈ freeRows) (hj : j ∈ leaves c) (hk : k ∈ leaves c)
    (hjk : j ≠ k) (h : Active p a b i j k) :
    det2 (term u i) (term v i) (contrast u j k) (contrast v j k) ≠ 0 := by
  rcases lt_or_gt_of_ne hjk with hlt|hgt
  · exact test_sound_lt ht hi hj hk hlt h
  have hn := test_sound_lt ht hi hk hj hgt (h.swap hj hk)
  intro he
  unfold contrast det2 at hn he
  apply hn
  linarith only [he]

end F.PH5Support.LeafCase



namespace F.PH5Support.LeafCase
open Finset Packed

def item (bank i : ℕ) := (bank >>> (52*i)) % 2^52
def route (routes i : ℕ) := (routes >>> (10*i)) % 1024
def slot (p : Fin 5) (w : ℕ) : Bool :=
  decide (field w 0 ∈ anchorRows p) &&
    test p (field w 2) (field w 3) (coordWord p (field w 0)) (coordWord p (field w 1))
def member (q x : ℕ) : Prop :=
  x = field q 0 ∨ x = field q 1 ∨ x = field q 2 ∨ x = field q 3
instance (q x : ℕ) : Decidable (member q x) := by unfold member; infer_instance

def link (q u v : ℕ) : Prop :=
  field u 2 = 0 ∧
  (field v 2 = 0 ∨ (field v 2 = field u 0 ∧ field v 3 = field u 1)) ∧
  field u 0 ≠ field v 0 ∧ field u 0 ≠ field v 1 ∧
  field u 1 ≠ field v 0 ∧ field u 1 ≠ field v 1 ∧
  member q (field u 0) ∧ member q (field u 1) ∧
  member q (field v 0) ∧ member q (field v 1)
instance (q u v : ℕ) : Decidable (link q u v) := by unfold link; infer_instance

def plan (p : Fin 5) (N bank routes n : ℕ) : Bool :=
  let l := route routes (2*n)
  let r := route routes (2*n+1)
  decide (l < N ∧ r < N ∧ link (entry p n) (item bank l) (item bank r))

def page (N width i : ℕ) (f : ℕ → Bool) :=
  (List.range width).all fun j => if j + width*i < N then f (j+width*i) else true

def Verified (N width : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ i < N/width+1, page N width i f = true

theorem Verified.get {N w n : ℕ} {f : ℕ → Bool} (h : Verified N w f)
    (hw : 0 < w) (hn : n < N) : f n = true := by
  have hpage := h (n/w) (Nat.lt_succ_of_le (Nat.div_le_div_right hn.le))
  have htest := List.all_eq_true.mp hpage (n % w) (List.mem_range.mpr (Nat.mod_lt _ hw))
  rw [Nat.mod_add_div,ite_eq_left hn] at htest
  exact htest

def Board (p : Fin 5) : Prop :=
  ∃ N bank routes, Verified N 80 (fun i => slot p (item bank i)) ∧
    Verified (keyCount p) 400 (plan p N bank routes)

variable {p : Fin 5} {n i j k u v : ℕ} {c : Fin 4} {s t : Finset ℕ} {y : ℕ → ℝ}

theorem Board.witness (hc : Board p) (hn : n < keyCount p) :
    ∃ u v, slot p u = true ∧ slot p v = true ∧ link (entry p n) u v := by
  obtain ⟨N,bank,routes,hb,hq⟩ := hc
  have hp := hq.get (by decide) hn
  simp only [plan,decide_eq_true_eq] at hp
  exact ⟨_,_,hb.get (by decide) hp.1,hb.get (by decide) hp.2.1,hp.2.2⟩

theorem member.get (hm : member (entry p n) i) : i ∈ keySet p n := by
  simpa only [member,keySet,mem_insert,mem_singleton] using hm

theorem use_slot (hu : slot p u = true) (hi : i ∈ freeRows) (hj : j ∈ leaves c)
    (hk : k ∈ leaves c) (hjk : j ≠ k)
    (ha : Active p (field u 2) (field u 3) i j k)
    (hx : rowGood y (coef p (field u 0))) (hy : rowGood y (coef p (field u 1))) :
    Minor y {(i,175,175),(j,175,k)} := by
  apply Minor.two (Subset.refl _) hx hy
  simp only [slot,Bool.and_eq_true] at hu
  have ht := test_sound hu.2 hi hj hk hjk ha
  have hi' := mem_range.mp (mem_sdiff.mp hi).1
  have hj' := mem_range.mp (leaf_sub (leaf_mem hj))
  have hk' := mem_range.mp (leaf_sub (leaf_mem hk))
  simp only [eval,value,hi',hj',hk',ite_true,lt_self_iff_false,ite_false,add_zero,sub_zero]
  exact ht

theorem Board.cgl (hc : Board p) (hn : n < keyCount p)
    (h : Pattern p (keySet p n) s t)
    (hr : ∀ x ∈ keySet p n, x ∉ t → rowGood y (coef p x)) :
    ∀ b : Fin 4, ∀ g ∈ bigRows, ∀ l ∈ leaves b, s = {root b,g,l} →
      Minor y {(root b,l,g)} := by
  intro b g hg l hl he
  obtain ⟨u,v,hu,hv,_,_,huv,_,_,_,hux,_,hvx,_⟩ := hc.witness hn
  simp only [slot,Bool.and_eq_true,decide_eq_true_eq] at hu hv
  have hcg : root b ≠ g := fun h => (mem_sdiff.mp hg).2 (h ▸ root_mem b)
  have hcl := (lt_of_lt_of_le (root_below (root_mem b)) (leaf_above (leaf_mem hl))).ne
  have hgl := (lt_of_lt_of_le (mem_range.mp (mem_sdiff.mp hg).1)
    (leaf_above (leaf_mem hl))).ne
  have hcard := card_eq_three.mpr ⟨_,_,_,hcg,hcl,hgl,he⟩
  have hsize := h.size
  have ht : t.card ≤ 1 := by omega
  by_cases hx : field u 0 ∈ t
  · have hne : field v 0 ∉ t := fun hm => huv (card_le_one_iff.mp ht hx hm)
    exact .one (Subset.refl _) (hr _ hvx.get hne)
      (cgl_nonzero hv.1 hg hl)
  · exact .one (Subset.refl _) (hr _ hux.get hx)
      (cgl_nonzero hu.1 hg hl)

theorem Board.fll (hc : Board p) (hn : n < keyCount p)
    (h : Pattern p (keySet p n) s t)
    (hr : ∀ x ∈ keySet p n, x ∉ t → rowGood y (coef p x)) :
    ∀ b : Fin 4, ∀ i ∈ freeRows, ∀ j ∈ leaves b, ∀ k ∈ leaves b,
    i ≠ j → i ≠ k → j ≠ k → s = {i,j,k} → Minor y {(i,175,175),(j,175,k)} := by
  intro b i hi j hj k hk hij hik hjk he
  obtain ⟨u,v,hu,hv,h0,hguard,h00,h01,h10,h11,hu0,hu1,hv0,hv1⟩ := hc.witness hn
  cases h.outside3 hij hik hjk he with
  | none ht hedge =>
    subst t
    exact use_slot hu hi hj hk hjk (.inl ⟨h0,hedge⟩)
      (hr _ hu0.get (notMem_empty _)) (hr _ hu1.get (notMem_empty _))
  | @single x _ ht htri =>
    subst t
    by_cases hhit : x = field u 0 ∨ x = field u 1
    · have hactive : Active p (field v 2) (field v 3) i j k := by
        rcases hguard with hfree|⟨ha,hb⟩
        · exact .inl ⟨hfree,htri.edge⟩
        rw [ha,hb]
        rcases hhit with hhit|hhit
        · rw [hhit] at htri
          exact .inr (.inl htri)
        · rw [hhit] at htri
          exact .inr (.inr htri)
      exact use_slot hv hi hj hk hjk hactive
        (hr _ hv0.get (by rw [mem_singleton]; omega))
        (hr _ hv1.get (by rw [mem_singleton]; omega))
    · exact use_slot hu hi hj hk hjk (.inl ⟨h0,htri.edge⟩)
        (hr _ hu0.get (by rw [mem_singleton]; omega))
        (hr _ hu1.get (by rw [mem_singleton]; omega))

end F.PH5Support.LeafCase
end
