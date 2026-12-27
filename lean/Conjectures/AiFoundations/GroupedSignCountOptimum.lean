import Mathlib

noncomputable section
namespace ContrastAdverse
open Finset
open scoped Classical
variable {E : Type}
theorem split_budget (u : Finset E) (r : ℕ) (hu : u.card ≤ 2*r) :
    ∃ x y : Finset E, x.card ≤ r ∧ y.card ≤ r ∧ x ∪ y = u := by
  obtain ⟨x,hx,he⟩ := exists_subset_card_eq (min_le_left u.card r)
  refine ⟨x,u \ x,he.le.trans (min_le_right _ _),?_,union_sdiff_of_subset hx⟩
  rw [card_sdiff_of_subset hx,he]
  omega

end ContrastAdverse
end
/-!
按每组的正负计数压缩读数。共同排序时，同一组的两个方向缺口同时达到最小。
任意排列的两种解释若读数相同，则其计数缺口不超过两边改写次数之和。
-/
noncomputable section
namespace ContrastCounts

open Finset
open scoped Classical

def first {n : ℕ} (o : Equiv.Perm (Fin n)) (k : ℕ) :=
  univ.filter (fun i => (o i).val < k)

theorem first_size {n k : ℕ} (o : Equiv.Perm (Fin n)) (hk : k ≤ n) :
    (first o k).card = k := by
  rw [← card_range k]
  refine card_bij (fun i _ => (o i).val) ?_ ?_ ?_
  · intro i h
    simpa [first] using h
  · intro i _ j _ h
    exact o.injective (Fin.ext h)
  · intro i hi
    have ik := mem_range.mp hi
    let x : Fin n := ⟨i,lt_of_lt_of_le ik hk⟩
    refine ⟨o.symm x,?_,by simp [x]⟩
    simpa [first,x] using ik

def hole {n : ℕ} (o v : Equiv.Perm (Fin n)) (a b : ℕ) :=
  first o (n-a) \ first v b

theorem hole_mem {n a b : ℕ} (o v : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ hole o v a b ↔ (o i).val < n-a ∧ b ≤ (v i).val := by
  simp [hole, first]

theorem lower {n a b : ℕ} (o v : Equiv.Perm (Fin n)) (hb : b ≤ n) :
    n-a-b ≤ (hole o v a b).card := by
  have h : first o (n-a) ⊆ hole o v a b ∪ first v b := by
    intro i hi
    by_cases e : i ∈ first v b
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩)
  have t := (card_le_card h).trans (card_union_le _ _)
  rw [first_size o (Nat.sub_le n a), first_size v hb] at t
  omega

theorem tight {n a b : ℕ} (o : Equiv.Perm (Fin n)) :
    (hole o o a b).card = n-a-b := by
  by_cases h : b ≤ n-a
  · have s : first o b ⊆ first o (n-a) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩
    rw [hole,card_sdiff_of_subset s,first_size o (Nat.sub_le n a),first_size o (by omega)]
  have e : hole o o a b = ∅ := by
    ext i
    rw [hole_mem]
    simp only [notMem_empty,iff_false]
    omega
  rw [e,card_empty]
  omega

variable {G : Type} {m : G → ℕ}

structure Counts (m : G → ℕ) where
  pos : G → ℕ
  neg : G → ℕ
  valid : ∀ g, pos g + neg g ≤ m g

abbrev Order (m : G → ℕ) := (g : G) → Equiv.Perm (Fin (m g))
abbrev Slot (m : G → ℕ) := (g : G) × Fin (m g)

def permits (a b : Prop) (x s u : ℝ) := (a → x-u ≤ s) ∧ (b → u-x ≤ s)

/-- 无改写时，正负标签只解除一侧的不等式。 -/
def allowed (z : Counts m) (o : Order m) (x s : G → ℝ) (i : Slot m) (u : ℝ) :=
  permits ((o i.1 i.2).val < m i.1-z.neg i.1) (z.pos i.1 ≤ (o i.1 i.2).val)
    (x i.1) (s i.1) u

def fits (r : ℕ) (z : Counts m) (o : Order m) (x s : G → ℝ) (u : Slot m → ℝ) :=
  ∃ e : Finset (Slot m), e.card ≤ r ∧ ∀ i, i ∉ e → allowed z o x s i (u i)

variable [Fintype G]

def gap (z w : Counts m) (x y s : G → ℝ) : ℕ :=
  ∑ g, if s g < x g - y g then m g - z.neg g - w.pos g
       else if s g < y g - x g then m g - w.neg g - z.pos g else 0

def blocked (z w : Counts m) (o v : Order m) (x y s : G → ℝ) : Finset (Slot m) :=
  univ.sigma fun g =>
    if s g < x g - y g then hole (o g) (v g) (z.neg g) (w.pos g)
    else if s g < y g - x g then hole (v g) (o g) (w.neg g) (z.pos g) else ∅

theorem gap_le (z w : Counts m) (o v : Order m) (x y s : G → ℝ) :
    gap z w x y s ≤ (blocked z w o v x y s).card := by
  rw [blocked,card_sigma]
  unfold gap
  refine sum_le_sum fun g _ => ?_
  split_ifs
  · exact lower _ _ ((Nat.le_add_right _ _).trans (w.valid g))
  · exact lower _ _ ((Nat.le_add_right _ _).trans (z.valid g))
  exact Nat.zero_le _

theorem gap_eq (z w : Counts m) (o : Order m) (x y s : G → ℝ) :
    (blocked z w o o x y s).card = gap z w x y s := by
  rw [blocked,card_sigma]
  unfold gap
  refine sum_congr rfl fun g _ => ?_
  split_ifs <;> simp only [tight,card_empty]

theorem scalar {a b c d : Prop} {x y s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : a → d → x-y ≤ s+t) (k : c → b → y-x ≤ s+t) :
    ∃ u, permits a b x s u ∧ permits c d y t u := by
  by_cases ha : a
  · by_cases hc : c
    · refine ⟨max (x-s) (y-t),⟨fun _ => ?_,fun hb => ?_⟩,⟨fun _ => ?_,fun hd => ?_⟩⟩
      · linarith only [le_max_left (x-s) (y-t)]
      · rw [sub_le_iff_le_add, max_le_iff]
        constructor <;> linarith [k hc hb]
      · linarith only [le_max_right (x-s) (y-t)]
      · rw [sub_le_iff_le_add, max_le_iff]
        constructor <;> linarith [h ha hd]
    exact ⟨x-s,⟨fun _ => by linarith,fun _ => by linarith⟩,
      ⟨fun h' => (hc h').elim,fun hd => by linarith [h ha hd]⟩⟩
  by_cases hc : c
  · exact ⟨y-t,⟨fun h' => (ha h').elim,fun hb => by linarith [k hc hb]⟩,
      ⟨fun _ => by linarith,fun _ => by linarith⟩⟩
  refine ⟨min (x+s) (y+t),⟨fun h' => (ha h').elim,fun _ => ?_⟩,
    ⟨fun h' => (hc h').elim,fun _ => ?_⟩⟩
  · linarith only [min_le_left (x+s) (y+t)]
  linarith only [min_le_right (x+s) (y+t)]

variable {z w : Counts m} {o v : Order m} {x y s t : G → ℝ} {r : ℕ} {u : Slot m → ℝ}

/-- 任意两种排列一旦能给出同一组读数，缺口总数不超过两个改写预算。 -/
theorem necessary (a : fits r z o x s u) (b : fits r w v y t u) :
    gap z w x y (s+t) ≤ 2*r := by
  obtain ⟨e,ea,h⟩ := a
  obtain ⟨f,fb,k⟩ := b
  have sub : blocked z w o v x y (s+t) ⊆ e ∪ f := by
    rintro ⟨g,i⟩ hi
    by_contra hh
    rw [mem_union,not_or] at hh
    have ah := h _ hh.1
    have bh := k _ hh.2
    simp only [allowed, permits] at ah bh
    simp only [blocked,mem_sigma,mem_univ,true_and,Pi.add_apply] at hi
    split_ifs at hi with ex ey
    · rw [hole_mem] at hi
      linarith only [ex, ah.1 hi.1, bh.2 hi.2]
    · rw [hole_mem] at hi
      linarith only [ey, bh.1 hi.1, ah.2 hi.2]
    exact notMem_empty _ hi
  exact (gap_le _ _ _ _ _ _ _).trans
    ((card_le_card sub).trans ((card_union_le e f).trans (by omega)))

/-- 共同排序总能达到这个最低改写费用。各组的两侧连续噪声限额可以不同。 -/
theorem realize (hs : ∀ g, 0 ≤ s g) (ht : ∀ g, 0 ≤ t g)
    (budget : gap z w x y (s+t) ≤ 2*r) (o : Order m) :
    ∃ y' : Slot m → ℝ, fits r z o x s y' ∧ fits r w o y t y' := by
  let _ : DecidableEq (Slot m) := Classical.decEq _
  rw [← gap_eq z w o] at budget
  obtain ⟨e,f,he,hf,split⟩ := ContrastAdverse.split_budget _ r budget
  have point : ∀ i : Slot m, ∃ a,
      (i ∉ e → allowed z o x s i a) ∧ (i ∉ f → allowed w o y t i a) := by
    rintro ⟨g,i⟩
    by_cases l : (⟨g,i⟩ : Slot m) ∈ e
    · exact ⟨y g,fun h => (h l).elim,fun _ =>
        ⟨fun _ => by simpa only [sub_self] using ht g,fun _ => by simpa only [sub_self] using ht g⟩⟩
    by_cases k : (⟨g,i⟩ : Slot m) ∈ f
    · exact ⟨x g,fun _ => ⟨fun _ => by simpa only [sub_self] using hs g,
        fun _ => by simpa only [sub_self] using hs g⟩,fun h => (h k).elim⟩
    have free : (⟨g,i⟩ : Slot m) ∉ blocked z w o o x y (s+t) := by
      rw [← split,mem_union]
      exact not_or.mpr ⟨l,k⟩
    simp only [blocked,mem_sigma,mem_univ,true_and,Pi.add_apply] at free
    have h : (o g i).val < m g - z.neg g → w.pos g ≤ (o g i).val →
        x g - y g ≤ s g + t g := by
      intro p q
      by_contra! hx
      rw [ite_eq_left hx,hole_mem] at free
      exact free ⟨p,q⟩
    have h' : (o g i).val < m g - w.neg g → z.pos g ≤ (o g i).val →
        y g - x g ≤ s g + t g := by
      intro p q
      by_contra! hy
      have hx : ¬ s g + t g < x g - y g := by linarith only [hy,hs g,ht g]
      rw [ite_eq_right hx, ite_eq_left hy, hole_mem] at free
      exact free ⟨p,q⟩
    obtain ⟨a,ha,hb⟩ := scalar (hs g) (ht g) h h'
    exact ⟨a,fun _ => ha,fun _ => hb⟩
  choose val proof using point
  exact ⟨val,⟨e,he,fun i => (proof i).1⟩,⟨f,hf,fun i => (proof i).2⟩⟩

theorem collision (hs : ∀ g, 0 ≤ s g) (ht : ∀ g, 0 ≤ t g) (o : Order m) :
    (∃ y' : Slot m → ℝ, fits r z o x s y' ∧ fits r w o y t y') ↔
      gap z w x y (s+t) ≤ 2*r :=
  ⟨fun ⟨_,a,b⟩ => necessary a b,fun h => realize hs ht h o⟩


def scaled (k : ℕ) (z : Counts m) : Counts (fun g => k * m g) where
  pos g := k * z.pos g
  neg g := k * z.neg g
  valid g := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left k (z.valid g)

/-- 同时放大所有计数和长度，最少改写次数严格按整数倍放大。 -/
theorem gap_scale (k : ℕ) (z w : Counts m) (x y s : G → ℝ) :
    gap (scaled k z) (scaled k w) x y s = k * gap z w x y s := by
  unfold gap
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [scaled]
  split_ifs <;> simp only [Nat.mul_sub, Nat.mul_zero]

theorem same_budget {k : ℕ} (hk : 0 < k) :
    gap (scaled k z) (scaled k w) x y s ≤ 2 * (k*r) ↔ gap z w x y s ≤ 2*r := by
  rw [gap_scale, mul_left_comm 2, Nat.mul_le_mul_left_iff hk]

end ContrastCounts
end
/-!
一张计数表允许任意排列。共享排序能同时给出每一对计数的最坏情形。
由区间相交构造统一解码器，容许非线性背景、多个目标、未知连续噪声和任意改写。
-/
noncomputable section
namespace ContrastCountFamily

open Finset ContrastCounts
open scoped Classical

variable {G X K Z : Type} {m : G → ℕ} [Fintype G]
variable (A : X → G → ℝ) (T : X → K → ℝ) (σ : G → ℝ) (r : ℕ) (L : ℝ)
  (word : Z → Counts m)

def noise (σ : G → ℝ) (a : ℝ) : G → ℝ := fun g => σ g * a

abbrev Decoder (m : G → ℕ) (K : Type) := (Slot m → ℝ) → K → ℝ

def success (f : Decoder m K) (z : Z) (o : Order m) :=
  ∀ x a u, 0 ≤ a → fits r (word z) o (A x) (noise σ a) u → ∀ k, |T x k - f u k| ≤ L*a

def pair (z w : Z) :=
  ∀ x y a b, 0 ≤ a → 0 ≤ b →
    gap (word z) (word w) (A x) (A y) (noise σ a + noise σ b) ≤ 2*r →
    ∀ k, T x k - T y k ≤ L*(a+b)

def feasible (s : Finset Z) := ∀ z ∈ s, ∀ w ∈ s, pair A T σ r L word z w

variable {A T σ r L word} {s : Finset Z}

/-- 固定任一共同顺序，所有同时成功的计数类都满足同一个缺口判据。 -/
theorem upper (hs : ∀ g, 0 ≤ σ g) (f : Decoder m K) (o : Order m)
    (ok : ∀ z ∈ s, success A T σ r L word f z o) : feasible A T σ r L word s := by
  intro z hz w hw x y a b ha hb cost k
  obtain ⟨u,hx,hy⟩ := realize (fun g => mul_nonneg (hs g) ha)
    (fun g => mul_nonneg (hs g) hb) cost o
  have e := (abs_le.mp (ok z hz x a u ha hx k)).2
  have d := (abs_le.mp (ok w hw y b u hb hy k)).1
  linarith only [e,d]

/-- 按坐标取所有相容解释的下端点上确界。没有解释的读数可任意处理。 -/
theorem attain (h : feasible A T σ r L word s) :
    ∃ f : Decoder m K, ∀ z ∈ s, ∀ o, success A T σ r L word f z o := by
  let B (u : Slot m → ℝ) (k : K) : Set ℝ :=
    {t | ∃ z ∈ s, ∃ o x a, 0 ≤ a ∧ fits r (word z) o (A x) (noise σ a) u ∧
      t = T x k - L*a}
  refine ⟨fun u k => sSup (B u k),?_⟩
  intro z hz o x a u ha hu k
  have point : T x k - L*a ∈ B u k := ⟨z,hz,o,x,a,ha,hu,rfl⟩
  have bound : ∀ t ∈ B u k, t ≤ T x k + L*a := by
    rintro _ ⟨w,hw,v,y,b,hb,hy,rfl⟩
    have p := h w hw z hz y x b a hb ha (necessary hy hu) k
    linarith only [p]
  have e := csSup_le (s := B u k) ⟨_,point⟩ bound
  have d := le_csSup (s := B u k) ⟨_,bound⟩ point
  change |T x k - sSup (B u k)| ≤ L*a
  exact abs_le.mpr ⟨by linarith only [e],by linarith only [d]⟩

theorem criterion (hs : ∀ g, 0 ≤ σ g) (o : Order m) :
    (∃ f : Decoder m K, ∀ z ∈ s, success A T σ r L word f z o) ↔
      (∃ f : Decoder m K, ∀ z ∈ s, ∀ v, success A T σ r L word f z v) := by
  constructor
  · rintro ⟨f,h⟩
    exact attain (upper hs f o h)
  rintro ⟨f,h⟩
  exact ⟨f,fun z hz => h z hz o⟩

variable [Fintype Z]

def total (w : Z → ℝ) (s : Finset Z) := ∑ z ∈ s, w z

def covered (A : X → G → ℝ) (T : X → K → ℝ) (σ : G → ℝ) (r : ℕ) (L : ℝ)
    (word : Z → Counts m) (f : Decoder m K) (o : Order m) :=
  univ.filter (fun z => success A T σ r L word f z o)

/-- 达到最优的类型集合和解码器都无需知道顺序。上界对每一个共同顺序逐点成立。 -/
theorem optimal (hs : ∀ g, 0 ≤ σ g) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ (s : Finset Z) (f : Decoder m K),
      feasible A T σ r L word s ∧
      (∀ z ∈ s, ∀ o, success A T σ r L word f z o) ∧
      (∀ h o, total w (covered A T σ r L word h o) ≤ total w s) ∧
      (∀ o, total w (covered A T σ r L word f o) = total w s) := by
  let sets := (univ : Finset Z).powerset.filter (feasible A T σ r L word)
  have e : sets.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro z hz
    exact (notMem_empty z hz).elim
  obtain ⟨s,h,top⟩ := exists_max_image sets (total w) e
  have ok := (mem_filter.mp h).2
  obtain ⟨f,hf⟩ := attain ok
  have bound (v : Decoder m K) (o : Order m) :
      total w (covered A T σ r L word v o) ≤ total w s := by
    refine top _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),upper hs v o ?_⟩)
    exact fun _ hz => (mem_filter.mp hz).2
  refine ⟨s,f,ok,hf,bound,fun o => le_antisymm (bound f o) ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun z hz => mem_filter.mpr ⟨mem_univ _,hf z hz o⟩) (fun z _ _ => hw z)


/-- 排列分布可以不均匀，也不要求不同组之间独立。计数权重与共同顺序权重分开给出。 -/
theorem common_order (hs : ∀ g, 0 ≤ σ g) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z)
    {I : Type} [Fintype I] (o : I → Order m) (mass : I → ℝ)
    (hp : ∀ i, 0 ≤ mass i) (unit : ∑ i, mass i = 1) :
    ∃ (s : Finset Z) (f : Decoder m K),
      feasible A T σ r L word s ∧
      (∀ z ∈ s, ∀ v, success A T σ r L word f z v) ∧
      (∀ h, ∑ i, mass i * total w (covered A T σ r L word h (o i)) ≤ total w s) ∧
      (∑ i, mass i * total w (covered A T σ r L word f (o i))) = total w s := by
  obtain ⟨s,f,ok,good,high,exactly⟩ := optimal (A := A) (T := T) (word := word)
    (r := r) (L := L) hs w hw
  refine ⟨s,f,ok,good,?_,?_⟩
  · intro h
    have h1 := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (high h (o i)) (hp i)
    rwa [← Finset.sum_mul,unit,one_mul] at h1
  simp_rw [exactly]
  rw [← Finset.sum_mul,unit,one_mul]


omit [Fintype Z] in
/-- 任意背景和目标下，同时按比例复制计数与改写预算后可行的类型族完全相同。 -/
theorem scaled_family {k : ℕ} (hk : 0 < k) :
    feasible A T σ (k*r) L (fun z => scaled k (word z)) s ↔ feasible A T σ r L word s := by
  simp only [feasible, pair, same_budget hk]

end ContrastCountFamily
end

theorem Conjectures.AiFoundations.GroupedSignCountOptimum : (by
  classical
  exact
    ∀ (G X K Z : Type) [Fintype G] [Fintype Z] (m : G → ℕ)
      (A : X → G → ℝ) (T : X → K → ℝ) (σ : G → ℝ) (r : ℕ) (L : ℝ)
      (P N : Z → G → ℕ) (w : Z → ℝ),
    (∀ z g, P z g + N z g ≤ m g) → (∀ g, 0 ≤ σ g) → (∀ z, 0 ≤ w z) →
    let Slot := (g : G) × Fin (m g)
    let Order := (g : G) → Equiv.Perm (Fin (m g))
    let Decoder := (Slot → ℝ) → K → ℝ
    let fits := fun (z : Z) (o : Order) (x : X) (a : ℝ) (u : Slot → ℝ) =>
      ∃ e : Finset Slot, e.card ≤ r ∧ ∀ i, i ∉ e →
        ((o i.1 i.2).val < m i.1-N z i.1 → A x i.1-u i ≤ σ i.1*a) ∧
        (P z i.1 ≤ (o i.1 i.2).val → u i-A x i.1 ≤ σ i.1*a)
    let ok := fun (f : Decoder) (z : Z) (o : Order) =>
      ∀ x a u, 0 ≤ a → fits z o x a u → ∀ k, |T x k - f u k| ≤ L*a
    let gap := fun (z v : Z) (x y : X) (a b : ℝ) =>
      ∑ g, if σ g*a + σ g*b < A x g - A y g then m g - N z g - P v g
           else if σ g*a + σ g*b < A y g - A x g then m g - N v g - P z g else 0
    let total := fun (s : Finset Z) => ∑ z ∈ s, w z
    let covered := fun (f : Decoder) (o : Order) => Finset.univ.filter (fun z => ok f z o)
    ∃ (s : Finset Z) (f : Decoder),
      (∀ z ∈ s, ∀ v ∈ s, ∀ x y a b, 0 ≤ a → 0 ≤ b → gap z v x y a b ≤ 2*r →
        ∀ k, T x k - T y k ≤ L*(a+b)) ∧
      (∀ z ∈ s, ∀ o, ok f z o) ∧
      (∀ h o, total (covered h o) ≤ total s) ∧
      (∀ o, total (covered f o) = total s)) := by
  intro G X K Z iG iZ m A T σ r L P N w valid hs hw
  exact ContrastCountFamily.optimal (m := m) (A := A) (T := T) (r := r) (L := L)
    (word := fun z => ⟨P z,N z,valid z⟩) hs w hw
