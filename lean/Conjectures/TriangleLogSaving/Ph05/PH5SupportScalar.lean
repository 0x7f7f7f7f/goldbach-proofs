import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5FFGeo
import Conjectures.TriangleLogSaving.Ph05.PH5Points
import Conjectures.TriangleLogSaving.Ph05.PH5Recovery

/-! Test all second free columns in one integer determinant. The table
    is only needed to remove the diagonal and record true exceptions. -/
namespace F.PH5Support.FreePair
open Finset Packed

theorem tag_comm (p : Fin 5) (x y : ℕ) : tag p x y = tag p y x := by
  rw [tag,tag,min_comm x y,max_comm x y]

theorem faults_comm (p : Fin 5) (x y : ℕ) : faults p x y = faults p y x := by
  rw [faults,faults,tag_comm p x y]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem bits : ∀ i ∈ freeRows, i ∈ indices ∧ high.testBit (56*i+(56-1)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem rows_eq : ∀ p : Fin 5, rows p = avail p := by decide +kernel

def Exc (l : List (ℕ × ℕ)) (i j : ℕ) : Prop := (i,j) ∈ l ∨ (j,i) ∈ l

theorem marks_off {i j : ℕ} {l : List (ℕ × ℕ)} (hne : i ≠ j) (h : ¬ Exc l i j) :
    (marks i l).testBit (56*j+(56-1)) = false := by
  induction l with
  | nil => exact hi_off (w:=56) (by decide) hne
  | cons r l ih =>
    obtain ⟨a,b⟩ := r
    have ht : ¬ Exc l i j := by
      rintro (h₁|h₁)
      · exact h (Or.inl (List.mem_cons_of_mem _ h₁))
      · exact h (Or.inr (List.mem_cons_of_mem _ h₁))
    rw [marks,Nat.testBit_or,ih ht,Bool.or_false]
    split
    · next ha =>
        apply hi_off (w:=56) (i:=j) (j:=b) (by decide)
        intro hb
        exact h (.inl (by simp [ha,hb]))
    · split
      · next hb =>
          apply hi_off (w:=56) (i:=j) (j:=a) (by decide)
          intro ha
          exact h (.inr (by simp [ha,hb]))
      · simp

theorem joined_eq (p : Fin 5) (x n : ℕ) :
    joined p x n = pack 56 n (coef p x) := by
  induction n with
  | zero => simp [joined,pack]
  | succ n ih =>
    rw [joined,ih,pack,pack,sum_range_succ]
    change _ + ((2^(56*n) : ℕ) : ℤ) * coef p x n = _
    simp only [Nat.cast_pow,Nat.cast_ofNat]

def Checked : Prop := ∀ p : Fin 5, sweep p (rows p) = true

theorem bound (p : Fin 5) (x i : ℕ) : |coef p x i| ≤ (2:ℤ)^25 := by
  have hm := Nat.mod_lt (coordWord p x >>> (26*i)) (by decide : 0 < 2^26)
  unfold coef
  rw [abs_le]
  omega

variable {p : Fin 5} {x y i j : ℕ}

theorem eval_free (p : Fin 5) (x : ℕ) (hi : i ∈ freeRows) :
    eval (coef p x) (i,175,175) = coef p x i := by
  have hl := mem_range.mp (mem_sdiff.mp hi).1
  simp [eval,value,hl]

theorem raw_eq (p : Fin 5) (x i : ℕ) : raw p x i = coef p x i := rfl

theorem cast_eq (n : ℕ) : Int.ofNat n = (n : ℤ) := rfl

theorem low_eq : low 56 175 = lowBias := by decide +kernel
theorem mid_eq : mid 56 175 = midBias := by decide +kernel

set_option maxRecDepth 8192 in
theorem zeros_eq (p : Fin 5) (x y i : ℕ) :
    diff 56 175 (det2 (coef p x i) (coef p y i) (pack 56 175 (coef p x))
      (pack 56 175 (coef p y))) = zeros p x y i := by
  simp only [zeros,joined_eq,raw_eq,det2,diff,low_eq,mid_eq,cast_eq]

theorem det_ne (check : Checked) (hx : x ∈ avail p) (hy : y ∈ avail p)
    (hxy : x < y) (ht : tag p x y ≠ 0) (hi : i ∈ freeRows) (hj : j ∈ freeRows)
    (hne : i ≠ j) (he : ¬ Exc (faults p x y) i j) :
    det2 (coef p x i) (coef p y i) (coef p x j) (coef p y j) ≠ 0 := by
  rw [← rows_eq] at hx hy
  have h := List.all_eq_true.mp (List.all_eq_true.mp (check p) x hx) y hy
  simp only [probe,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,ht,not_le.mpr hxy,
    false_or] at h
  have hm := beq_iff_eq.mp (List.all_eq_true.mp h i (bits i hi).1)
  have hb := congrArg (fun n : ℕ => n.testBit (56*j+(56-1))) hm
  change (zeros p x y i &&& high).testBit _ = (marks i (faults p x y)).testBit _ at hb
  rw [Nat.testBit_and,(bits j hj).2,Bool.and_true,marks_off hne he] at hb
  refine check2 (W:=56) (N:=175) (B:=(2:ℤ)^25) (skip:=zeros p x y i)
    (by decide) (mem_range.mp (mem_sdiff.mp hj).1) (by decide)
    (bound p x i) (bound p y i) (fun t _ => bound p x t) (fun t _ => bound p y t) ?_ hb
  exact zeros_eq p x y i

theorem minor_or_exc {z : ℕ → ℝ} (check : Checked) (hx : x ∈ avail p) (hy : y ∈ avail p)
    (hxy : x ≠ y) (ht : tag p x y ≠ 0) (hi : i ∈ freeRows) (hj : j ∈ freeRows)
    (hne : i ≠ j) (hrx : rowGood z (coef p x)) (hry : rowGood z (coef p y)) :
    Minor z {(i,175,175),(j,175,175)} ∨ Exc (faults p x y) i j := by
  by_cases he : Exc (faults p x y) i j
  · exact Or.inr he
  left
  rcases lt_or_gt_of_ne hxy with h|h
  · refine .two (Subset.refl _) hrx hry ?_
    rw [eval_free p x hi,eval_free p y hi,eval_free p x hj,eval_free p y hj]
    exact det_ne check hx hy h ht hi hj hne he
  · refine .two (Subset.refl _) hry hrx ?_
    rw [eval_free p x hi,eval_free p y hi,eval_free p x hj,eval_free p y hj]
    rw [tag_comm] at ht
    rw [faults_comm] at he
    exact det_ne check hy hx h ht hi hj hne he

end F.PH5Support.FreePair

/-! Single-column certificates for the F, LL and GG shapes.  Every
    available row works, except for the two companion labels 86 and 293
    in the last test; the key menu never contains both companions. -/
namespace F.PH5Support.Scalar
open Finset

def largeIndices : List ℕ :=
  [0,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,23,24,25]
def groups : List (List ℕ) :=
  [[165,166,167,168,169,170],[140,141,142,143,144,171],
   [39,43,52,54,76,80,92,96,172],[117,118,119,174]]

set_option maxRecDepth 4096 in
theorem grouped : (∀ b : Fin 4, ∃ l ∈ groups, ∀ i ∈ leaves b, i ∈ l ∧ i < 175) ∧
    (∀ i ∈ bigRows, i ∈ largeIndices ∧ i < 175) := by
  constructor
  · intro b
    fin_cases b
    · exact ⟨[165,166,167,168,169,170], by decide +kernel, by decide +kernel⟩
    · exact ⟨[140,141,142,143,144,171], by decide +kernel, by decide +kernel⟩
    · exact ⟨[39,43,52,54,76,80,92,96,172], by decide +kernel, by decide +kernel⟩
    · exact ⟨[117,118,119,174], by decide +kernel, by decide +kernel⟩
  · decide +kernel

def digit (a i : ℕ) := (a >>> (26*i)) % 2^26
def distinctDigits (a : ℕ) (l : List ℕ) : Bool :=
  l.all fun i => l.all fun j => (i == j) || (digit a i != digit a j)
def batch (p : Fin 5) : Bool :=
  (avail p).all fun x =>
    let a := coordWord p x
    (FreePair.indices.all fun i => digit a i != 2^25) &&
    (groups.all (distinctDigits a)) &&
    (x == 86 || x == 293 || distinctDigits a largeIndices)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem batch0 : batch 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem batch1 : batch 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem batch2 : batch 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem batch3 : batch 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem batch4 : batch 4 = true := by decide +kernel

theorem checked (p : Fin 5) : batch p = true := by
  fin_cases p
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4

theorem neq {p : Fin 5} {x i j : ℕ} {l : List ℕ}
    (h : distinctDigits (coordWord p x) l = true)
    (hi : i ∈ l ∧ i < 175) (hj : j ∈ l ∧ j < 175)
    (hij : i ≠ j) : eval (coef p x) (i,175,j) ≠ 0 := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h i hi.1) j hj.1
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,hij,false_or,digit] at h'
  simp only [eval,value,ite_eq_left hi.2,ite_eq_left hj.2,lt_self_iff_false,ite_false,coef]
  omega

theorem check : ∀ p : Fin 5, ∀ x ∈ avail p,
    (∀ i ∈ freeRows, eval (coef p x) (i,175,175) ≠ 0) ∧
    (∀ b : Fin 4, ∀ i ∈ leaves b, ∀ j ∈ leaves b,
      i ≠ j → eval (coef p x) (i,175,j) ≠ 0) ∧
    (x ≠ 86 → x ≠ 293 → ∀ i ∈ bigRows, ∀ j ∈ bigRows,
      i ≠ j → eval (coef p x) (j,175,i) ≠ 0) := by
  intro p x hx
  have h := List.all_eq_true.mp (checked p) x hx
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have h' := List.all_eq_true.mp h.1.1 i (FreePair.bits i hi).1
    simp only [bne_iff_ne,digit] at h'
    have hi' := mem_range.mp (mem_sdiff.mp hi).1
    simp only [eval,value,ite_eq_left hi',lt_self_iff_false,ite_false,coef]
    omega
  · intro b i hi j hj hij
    obtain ⟨l,hl,hmem⟩ := grouped.1 b
    exact neq (List.all_eq_true.mp h.1.2 l hl) (hmem i hi) (hmem j hj) hij
  · intro h86 h293 i hi j hj hij
    exact neq (h.2.resolve_left (not_or.mpr ⟨h86,h293⟩))
      (grouped.2 j hj) (grouped.2 i hi) hij.symm

variable {p : Fin 5} {q t : Finset ℕ} {y : ℕ → ℝ}

theorem spare (hq : q.card = 4) (ht : t ⊆ q) (hs : t.card ≤ 3) :
    ∃ x ∈ q, x ∉ t := by
  have hn : (q \ t).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset ht,hq]
    omega
  obtain ⟨x,hx⟩ := hn
  exact ⟨x,mem_sdiff.mp hx⟩

theorem spare_big (hq : q.card = 4) (hn : 86 ∈ q → 293 ∈ q → False)
    (ht : t ⊆ q) (hs : t.card ≤ 2) : ∃ x ∈ q, x ∉ t ∧ x ≠ 86 ∧ x ≠ 293 := by
  have h2 : 1 < (q \ t).card := by
    rw [card_sdiff_of_subset ht,hq]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h2
  obtain ⟨ha1,ha2⟩ := mem_sdiff.mp ha
  obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
  by_cases h : a ≠ 86 ∧ a ≠ 293
  · exact ⟨a,ha1,ha2,h⟩
  refine ⟨b,hb1,hb2,?_⟩
  grind

theorem free {i : ℕ} (hq : q.card = 4) (hv : ∀ x ∈ q, x ∈ avail p)
    (h : Pattern p q {i} t) (hr : ∀ x ∈ q, x ∉ t → rowGood y (coef p x))
    (hi : i ∈ freeRows) : Minor y {(i,175,175)} := by
  have hs := h.size
  rw [card_singleton] at hs
  obtain ⟨x,hx,hxt⟩ := spare hq h.extras (by omega)
  exact .one (Subset.refl _) (hr x hx hxt) ((check p x (hv x hx)).1 i hi)

theorem leaf {i j : ℕ} {b : Fin 4} (hq : q.card = 4) (hv : ∀ x ∈ q, x ∈ avail p)
    (h : Pattern p q {i,j} t) (hr : ∀ x ∈ q, x ∉ t → rowGood y (coef p x))
    (hi : i ∈ leaves b) (hj : j ∈ leaves b) (hij : i ≠ j) : Minor y {(i,175,j)} := by
  have hs := h.size
  rw [card_pair hij] at hs
  obtain ⟨x,hx,hxt⟩ := spare hq h.extras (by omega)
  exact .one (Subset.refl _) (hr x hx hxt) ((check p x (hv x hx)).2.1 b i hi j hj hij)

theorem big {i j : ℕ} (hq : q.card = 4) (hv : ∀ x ∈ q, x ∈ avail p)
    (hn : 86 ∈ q → 293 ∈ q → False)
    (h : Pattern p q {i,j} t) (hr : ∀ x ∈ q, x ∉ t → rowGood y (coef p x))
    (hi : i ∈ bigRows) (hj : j ∈ bigRows) (hij : i ≠ j) : Minor y {(j,175,i)} := by
  have hs := h.size
  rw [card_pair hij] at hs
  obtain ⟨x,hx,hxt,ha,hb⟩ := spare_big hq hn h.extras (by omega)
  exact .one (Subset.refl _) (hr x hx hxt)
    ((check p x (hv x hx)).2.2 ha hb i hi j hj hij)

end F.PH5Support.Scalar

/-! Two free columns must leave two independent rows. If the first
    pair of surviving rows is singular, the numerical table constrains
    the remaining two rows. A required edge or triangle rules out the
    erasures that would make the surviving matrix singular. -/
namespace F.PH5Support.FreePair
open Finset

def Geometric : Prop := ∀ p : Fin 5, geometry p 0 (count p) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem masks :
    ∀ p : Fin 5, (∀ i ∈ indices, fixed p i = mask p i) ∧
      (∀ x ∈ avail p, extra x = em x) := by
  decide +kernel

theorem codes_eq (p : Fin 5) : codes p = keyWord p := by fin_cases p <;> rfl
theorem count_eq (p : Fin 5) : count p = keyCount p := by fin_cases p <;> rfl

variable {p : Fin 5} {q s t : Finset ℕ} {i j k l x y z w : ℕ}

theorem at_free (p : Fin 5) (hi : i ∈ freeRows) : fixed p i = atMask p i := by
  rw [atMask,ite_eq_left (mem_range.mp (mem_sdiff.mp hi).1)]
  exact (masks p).1 i (bits i hi).1

theorem at_extra (hx : x ∈ avail p) : extra x = atMask p (175+x) := by
  rw [atMask,ite_eq_right (show ¬175+x < 175 by omega),Nat.add_sub_cancel_left]
  exact (masks p).2 x hx

theorem edge_of_pattern (h : Pattern p q s t)
    (hi : i ∈ positions s t) (hj : j ∈ positions s t) (hk : k ∈ positions s t)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    edge (atMask p i) (atMask p j) (atMask p k) = true := by
  obtain ⟨e,hc⟩ := h.clique
  simp only [edge,Bool.or_eq_true]
  by_cases a : i = e
  · subst e
    exact Or.inr (Or.inr (hc j hj k hk hij.symm hik.symm hjk))
  by_cases b : j = e
  · subst e
    exact Or.inr (Or.inl (hc i hi k hk hij hjk.symm hik))
  exact Or.inl (hc i hi j hj a b hij)

theorem triangle_of_pattern (h : Pattern p q s t)
    (hi : i ∈ positions s t) (hj : j ∈ positions s t)
    (hk : k ∈ positions s t) (hl : l ∈ positions s t)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    triangle (atMask p i) (atMask p j) (atMask p k) (atMask p l) = true := by
  obtain ⟨e,hc⟩ := h.clique
  have aux {a b c : ℕ} (ha : a ∈ positions s t) (hb : b ∈ positions s t)
      (hd : c ∈ positions s t) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e) :
      tri (atMask p a) (atMask p b) (atMask p c) = true := by
    simp only [tri,Bool.and_eq_true]
    exact ⟨hc a ha b hb hae hbe hab,hc a ha c hd hae hce hac,hc b hb c hd hbe hce hbc⟩
  simp only [triangle,Bool.or_eq_true]
  by_cases a : i = e
  · subst e
    exact .inr (.inr (.inr (aux hj hk hl hjk hjl hkl hij.symm hik.symm hil.symm)))
  by_cases b : j = e
  · subst e
    exact .inr (.inr (.inl (aux hi hk hl hik hil hkl hij hjk.symm hjl.symm)))
  by_cases c : k = e
  · subst e
    exact .inr (.inl (aux hi hj hl hij hil hjl hik hjk hkl.symm))
  exact .inl (aux hi hj hk hij hik hjk a b c)

theorem extra_mem (s : Finset ℕ) (hz : z ∈ t) : 175+z ∈ positions s t :=
  mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩)

theorem hit_iff (a : List (ℕ × ℕ)) : hit a i j = true ↔ Exc a i j := by
  simp [hit,Exc]

theorem incompatible (h : Pattern p q s t) (hi : i ∈ freeRows) (hj : j ∈ freeRows)
    (hij : i ≠ j) (his : i ∈ s) (hjs : j ∈ s)
    (hz : z ∈ avail p) (hw : w ∈ avail p) (hzw : z ≠ w)
    (az : z ∉ t → Exc (faults p x z) i j)
    (aw : w ∉ t → Exc (faults p x w) i j)
    (ht : localTest p x z w (i,j) = true) : False := by
  have mi : i ∈ positions s t := mem_union_left _ his
  have mj : j ∈ positions s t := mem_union_left _ hjs
  have li := mem_range.mp (h.fixed his)
  have lj := mem_range.mp (h.fixed hjs)
  simp only [localTest,Bool.and_eq_true,at_free p hi,at_free p hj,at_extra hz,at_extra hw] at ht
  by_cases zt : z ∈ t
  · by_cases wt : w ∈ t
    · have he := triangle_of_pattern h mi mj (extra_mem s zt) (extra_mem s wt)
        hij (by omega) (by omega) (by omega) (by omega) (by omega)
      have hn := ht.2.2.2
      simp [he] at hn
    · have he := edge_of_pattern h mi mj (extra_mem s zt) hij (by omega) (by omega)
      have hn := ht.2.2.1
      have hw' := (hit_iff _).mpr (aw wt)
      simp [hw',he] at hn
  · have hz' := (hit_iff _).mpr (az zt)
    by_cases wt : w ∈ t
    · have he := edge_of_pattern h mi mj (extra_mem s wt) hij (by omega) (by omega)
      have hn := ht.2.1
      simp [hz',he] at hn
    · have hw' := (hit_iff _).mpr (aw wt)
      have hn := ht.1
      simp [hz',hw'] at hn

theorem pair_minor {b : ℕ → ℝ} (check : Checked) (hv : ∀ u ∈ q, u ∈ avail p)
    (h : Pattern p q {i,j} t) (hr : ∀ u ∈ q, u ∉ t → rowGood b (coef p u))
    (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hij : i ≠ j)
    (hx : x ∈ q) (hy : y ∈ q) (hz : z ∈ q) (hw : w ∈ q)
    (xt : x ∉ t) (yt : y ∉ t) (test : pairTest p x y z w = true) :
    Minor b {(i,175,175),(j,175,175)} := by
  by_contra bad
  have singular {u : ℕ} (hu : u ∈ q) (hxu : x ≠ u) (tagged : tag p x u ≠ 0)
      (ut : u ∉ t) : Exc (faults p x u) i j :=
    (minor_or_exc check (hv x hx) (hv u hu) hxu tagged hi hj hij
      (hr x hx xt) (hr u hu ut)).resolve_left bad
  simp only [pairTest,Bool.and_eq_true,bne_iff_ne] at test
  obtain ⟨⟨⟨⟨⟨xy,xz⟩,xw⟩,zw⟩,⟨⟨txy,txz⟩,txw⟩⟩,all⟩ := test
  have az := singular hz xz txz
  have aw := singular hw xw txw
  rcases singular hy xy txy yt with a|a
  · exact incompatible h hi hj hij (by simp) (by simp) (hv z hz) (hv w hw) zw
      az aw (List.all_eq_true.mp all (i,j) a)
  · exact incompatible h hj hi hij.symm (by simp) (by simp) (hv z hz) (hv w hw) zw
      (fun hzt => Or.symm (az hzt)) (fun hwt => Or.symm (aw hwt))
      (List.all_eq_true.mp all (j,i) a)

theorem choose {a b c d : ℕ} (hq : q = {a,b,c,d})
    (hs : 1 < (q \ t).card) (ht : keyTest p a b c d = true) :
    ∃ x ∈ q, ∃ y ∈ q, ∃ z ∈ q, ∃ w ∈ q, x ∉ t ∧ y ∉ t ∧ pairTest p x y z w = true := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hs
  obtain ⟨huq,hut⟩ := mem_sdiff.mp hu
  obtain ⟨hvq,hvt⟩ := mem_sdiff.mp hv
  have ha : a ∈ q := by simp [hq]
  have hb : b ∈ q := by simp [hq]
  have hc : c ∈ q := by simp [hq]
  have hd : d ∈ q := by simp [hq]
  simp only [keyTest,Bool.and_eq_true] at ht
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := ht
  simp only [hq,mem_insert,mem_singleton] at huq hvq
  rcases huq with rfl|rfl|rfl|rfl <;> rcases hvq with rfl|rfl|rfl|rfl
  · exact (huv rfl).elim
  · exact ⟨_,ha,_,hb,_,hc,_,hd,hut,hvt,ab⟩
  · exact ⟨_,ha,_,hc,_,hb,_,hd,hut,hvt,ac⟩
  · exact ⟨_,ha,_,hd,_,hb,_,hc,hut,hvt,ad⟩
  · exact ⟨_,ha,_,hb,_,hc,_,hd,hvt,hut,ab⟩
  · exact (huv rfl).elim
  · exact ⟨_,hb,_,hc,_,ha,_,hd,hut,hvt,bc⟩
  · exact ⟨_,hb,_,hd,_,ha,_,hc,hut,hvt,bd⟩
  · exact ⟨_,ha,_,hc,_,hb,_,hd,hvt,hut,ac⟩
  · exact ⟨_,hb,_,hc,_,ha,_,hd,hvt,hut,bc⟩
  · exact (huv rfl).elim
  · exact ⟨_,hc,_,hd,_,ha,_,hb,hut,hvt,cd⟩
  · exact ⟨_,ha,_,hd,_,hb,_,hc,hvt,hut,ad⟩
  · exact ⟨_,hb,_,hd,_,ha,_,hc,hvt,hut,bd⟩
  · exact ⟨_,hc,_,hd,_,ha,_,hb,hvt,hut,cd⟩
  · exact (huv rfl).elim

theorem from_checks {n : ℕ} {b : ℕ → ℝ}
    (check : Checked) (geo : Geometric) (hn : n < keyCount p)
    (h : Pattern p (keySet p n) {i,j} t)
    (hr : ∀ u ∈ keySet p n, u ∉ t → rowGood b (coef p u))
    (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hij : i ≠ j) :
    Minor b {(i,175,175),(j,175,175)} := by
  have hs : 1 < (keySet p n \ t).card := by
    rw [card_sdiff_of_subset h.extras,key_card hn]
    have size := h.size
    rw [card_pair hij] at size
    omega
  have hidx : n ∈ List.range' 0 (count p) := by
    rw [List.mem_range'_1,count_eq]
    omega
  have test := List.all_eq_true.mp (geo p) n hidx
  rw [readKey,codes_eq] at test
  have test' : keyTest p (field (entry p n) 0) (field (entry p n) 1)
      (field (entry p n) 2) (field (entry p n) 3) = true := by
    simpa only [field,entry,Nat.mul_zero,Nat.shiftRight_zero,Nat.mul_one,
      show (13:ℕ)*2 = 26 by decide,show (13:ℕ)*3 = 39 by decide] using test
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xt,yt,hxy⟩ := choose rfl hs test'
  exact pair_minor check (extra_available hn) h hr hi hj hij hx hy hz hw xt yt hxy

end F.PH5Support.FreePair
