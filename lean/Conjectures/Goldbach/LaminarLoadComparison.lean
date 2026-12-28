import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset
namespace ProfileMix

variable {I : Type} [LinearOrder I] (s : Finset I)

def Forward (a b : I → ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≤ j → b i * a j ≤ a i * b j

def dot (a b : I → ℤ) := ∑ i ∈ s, a i * b i

theorem minor (a b c d : I → ℤ) (hab : Forward s a b) (hdc : Forward s d c) :
    dot s a c * dot s b d ≤ dot s a d * dot s b c := by
  let T (i j : I) := a i * c i * (b j * d j) - a i * d i * (b j * c j)
  have order (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) (h : i ≤ j) :
      T i j + T j i ≤ 0 := by
    have e : T i j + T j i = (a i*b j-b i*a j)*(c i*d j-d i*c j) := by
      unfold T
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hab i hi j hj h))
      (sub_nonpos.mpr (hdc i hi j hj h))
  have paired : (∑ i ∈ s, ∑ j ∈ s, (T i j + T j i)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    apply sum_nonpos
    intro j hj
    rcases le_total i j with h | h
    · exact order i hi j hj h
    rw [add_comm]
    exact order j hj i hi h
  have equal : (∑ i ∈ s, ∑ j ∈ s, T j i) = ∑ i ∈ s, ∑ j ∈ s, T i j := sum_comm
  simp only [sum_add_distrib] at paired
  rw [equal] at paired
  have nonpos : (∑ i ∈ s, ∑ j ∈ s, T i j) ≤ 0 := by omega
  apply sub_nonpos.mp
  rw [sum_comm] at nonpos
  simpa only [dot,T,sum_sub_distrib,sum_mul,mul_sum] using nonpos

def Reverse (K : I → I → ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≤ j → Forward s (K j) (K i)

def pair (K : I → I → ℤ) (u v : I → ℤ) := dot s u (fun i => dot s v (K i))

theorem adjacent (u v : I → ℤ) (K : I → I → ℤ) (rev : Reverse s K) (h : Forward s u v) :
    Forward s (fun i => dot s v (K i)) (fun i => dot s u (K i)) := by
  intro i hi j hj le
  have m := minor s u v (K i) (K j) h (rev i hi j hj le)
  simpa only [mul_comm] using m

theorem mixed (u v : I → ℤ) (K : I → I → ℤ)
    (symm : ∀ i j, K i j = K j i)
    (rev : Reverse s K) (h : Forward s u v) :
    pair s K u u * pair s K v v ≤ pair s K u v ^ 2 := by
  have r : pair s K v u = pair s K u v := by
    simp only [pair,dot,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [symm j i]
    ring
  have m : pair s K u u * pair s K v v ≤ pair s K u v * pair s K v u :=
    minor s u v _ _ h (adjacent s u v K rev h)
  rwa [r,← pow_two] at m

end ProfileMix

open Finset ProfileMix
namespace LoadWeights

def LC (p : ℕ → ℤ) : Prop :=
  ∀ s a b, p s * p (s+a+b) ≤ p (s+a) * p (s+b)

def delay (p : ℕ → ℤ) (t i : ℕ) : ℤ := if t ≤ i then p (i-t) else 0

def addGroup (n : ℕ) (p w : ℕ → ℤ) (s : ℕ) :=
  ∑ i ∈ range n, p i * w (s+i)

theorem delayed {p : ℕ → ℤ} (nn : ∀ i, 0 ≤ p i) (lc : LC p) (t n : ℕ) :
    Forward (range n) p (delay p t) := by
  intro i _ j _ hi
  by_cases h : t ≤ i
  · simp only [delay,ite_eq_left h,ite_eq_left (h.trans hi)]
    have r := lc (i-t) t (j-i)
    rw [show i-t+t = i by omega,show i+(j-i) = j by omega,
      show i-t+(j-i) = j-t by omega] at r
    exact r
  rw [delay,ite_eq_right h,zero_mul]
  apply mul_nonneg (nn _)
  unfold delay
  split
  · exact nn _
  exact le_rfl

theorem hankel {w : ℕ → ℤ} (lc : LC w) (s : Finset ℕ) :
    Reverse s (fun i j => w (i+j)) := by
  intro i _ j _ h k _ l _ g
  have r := lc (i+k) (j-i) (l-k)
  rw [show i+k+(j-i)+(l-k) = j+l by omega,
    show i+k+(j-i) = j+k by omega, show i+k+(l-k) = i+l by omega] at r
  exact r

theorem extend {n : ℕ} {p : ℕ → ℤ} (stop : ∀ j, n ≤ j → p j = 0) (w : ℕ → ℤ) (s t : ℕ) :
    dot (range (t+n)) p (fun i => w (s+i)) = addGroup n p w s := by
  unfold dot addGroup
  symm
  apply sum_subset (range_mono (by omega))
  intro x _ h
  rw [stop x (by simp at h; omega),zero_mul]

theorem advance (n : ℕ) (p w : ℕ → ℤ) (s t : ℕ) :
    dot (range (t+n)) (delay p t) (fun i => w (s+i)) = addGroup n p w (s+t) := by
  unfold dot addGroup
  rw [sum_range_add]
  have z : ∑ i ∈ range t, delay p t i * w (s+i) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [delay,not_le.mpr (mem_range.mp hi)]
  rw [z,zero_add]
  apply sum_congr rfl
  intro i _
  simp [delay,add_assoc]

theorem preserve {n : ℕ} {p w : ℕ → ℤ} (stop : ∀ j, n ≤ j → p j = 0)
    (nn : ∀ i, 0 ≤ p i) (hp : LC p) (hw : LC w) : LC (addGroup n p w) := by
  intro s a b
  have k := minor (range (b+n)) p (delay p b) (fun i => w (s+i)) (fun i => w (s+a+i))
    (delayed nn hp b _) (by
      intro i _ j _ h
      have r := hw (s+i) a (j-i)
      rw [show s+i+a+(j-i) = s+a+j by omega,show s+i+a = s+a+i by omega,
        show s+i+(j-i) = s+j by omega] at r
      exact r)
  rw [extend stop,advance,extend stop,advance] at k
  exact k

theorem copies {w u v : ℕ → ℤ} (hw : LC w) (s : Finset ℕ) (order : Forward s u v) :
    pair s (fun i j => w (i+j)) u u * pair s (fun i j => w (i+j)) v v ≤
      pair s (fun i j => w (i+j)) u v ^ 2 :=
  mixed s u v _ (fun i j => by rw [add_comm]) (hankel hw s) order

end LoadWeights

open Finset ProfileMix LoadWeights
namespace LoadMinor

theorem cross {n : ℕ} {w u v a b : ℕ → ℤ} (hw : LC w)
    (uv : Forward (range n) u v) (ab : Forward (range n) a b) :
    let K := fun i j => w (i+j)
    pair (range n) K u a * pair (range n) K v b ≤
      pair (range n) K u b * pair (range n) K v a :=
  minor _ _ _ _ _ uv (adjacent _ a b _ (hankel hw _) ab)

def Ordered (w v : ℕ → ℤ) := ∀ i j, i ≤ j → v i * w j ≤ w i * v j

theorem move {n : ℕ} {p w v : ℕ → ℤ} (stop : ∀ j, n ≤ j → p j = 0)
    (nn : ∀ i, 0 ≤ p i) (hp : LC p) (wv : Ordered w v) :
    Ordered (addGroup n p w) (addGroup n p v) := by
  intro i j ij
  have order : Forward (range (j-i+n)) (fun k => w (i+k)) (fun k => v (i+k)) := by
    intro a _ b _ h
    exact wv _ _ (Nat.add_le_add_left h _)
  have e := minor _ _ _ _ _ (delayed nn hp (j-i) (j-i+n)) order
  rw [extend stop,advance,extend stop,advance,show i+(j-i) = j by omega] at e
  exact e

theorem twoPrices {n : ℕ} {u v w z : ℕ → ℤ}
    (uv : Forward (range n) u v) (wz : Ordered w z) :
    addGroup n v w 0 * addGroup n u z 0 ≤ addGroup n v z 0 * addGroup n u w 0 := by
  have a : Forward (range n) w z := fun i _ j _ le => wz i j le
  have e := minor _ _ _ _ _ uv a
  simpa only [dot, addGroup,zero_add,mul_comm] using e

theorem capacity (k l : ℕ) (kl : k ≤ l) :
    Ordered (fun i => if i ≤ k then 1 else 0) (fun i => if i ≤ l then 1 else 0) := by
  intro i j ij
  dsimp only
  split_ifs <;> omega

theorem later {x y u v : ℤ} (pos : 0 < v) (nx : 0 ≤ x)
    (low : x < y) (high : v ≤ u) (sign : y*u ≤ v*x) : False := by
  have lhs := mul_lt_mul_of_pos_right low pos
  have rhs := mul_le_mul_of_nonneg_left high (lt_of_le_of_lt nx low).le
  rw [mul_comm v x] at sign
  exact (not_lt_of_ge (rhs.trans sign)) lhs

theorem monotone {x y u v : ℤ} (pos : 0 < x) (nu : 0 ≤ u)
    (low : y ≤ x) (high : u < v) (sign : x*v ≤ y*u) : False := by
  have a := mul_lt_mul_of_pos_left high pos
  have b := mul_le_mul_of_nonneg_right low nu
  exact (not_lt_of_ge (sign.trans b)) a

end LoadMinor

open Finset ProfileMix LoadWeights LoadMinor
namespace TreeLoads

abbrev Row := ℕ → ℤ

def NN (p : Row) := ∀ i, 0 ≤ p i

def conv (n : ℕ) (p q : Row) (s : ℕ) :=
  dot (range n) p (fun i => delay q i s)

def mask (w p : Row) (i : ℕ) := w i * p i

theorem delayed_nonneg {q : Row} (nq : NN q) (i s : ℕ) : 0 ≤ delay q i s := by
  unfold delay
  split
  · exact nq _
  exact le_rfl

theorem conv_nonneg {p q : Row} (np : NN p) (nq : NN q) (n : ℕ) : NN (conv n p q) := by
  intro s
  unfold conv dot
  exact sum_nonneg fun i _ => mul_nonneg (np i) (delayed_nonneg nq i s)

theorem kernel {q : Row} (nq : NN q) (lq : LC q) {i j : ℕ} (ij : i ≤ j) :
    Ordered (fun k => delay q k i) (fun k => delay q k j) := by
  intro k l kl
  dsimp only
  by_cases h : l ≤ i
  · have aux := lq (i-l) (l-k) (j-i)
    rw [show i-l+(l-k)+(j-i) = j-k by omega, show i-l+(l-k) = i-k by omega,
        show i-l+(j-i) = j-l by omega] at aux
    simp only [delay, ite_eq_left h, ite_eq_left (kl.trans h), ite_eq_left (h.trans ij),
      ite_eq_left (kl.trans (h.trans ij))]
    rwa [mul_comm (q (j-k))]
  rw [show delay q l i = 0 by simp [delay,h], mul_zero]
  exact mul_nonneg (delayed_nonneg nq _ _) (delayed_nonneg nq _ _)

theorem through {p r q : Row} (pr : Ordered p r) (nq : NN q) (lq : LC q) (n : ℕ) :
    Ordered (conv n p q) (conv n r q) := by
  intro i j ij
  have z := minor (range n) p r (fun k => delay q k j) (fun k => delay q k i)
    (fun a _ b _ le => pr a b le) (fun a _ b _ le => kernel nq lq ij a b le)
  simpa only [conv, mul_comm] using z

theorem through_left {p q v : Row} (np : NN p) (lp : LC p) (qv : Ordered q v)
    (n : ℕ) (stop : ∀ i, n ≤ i → p i = 0) : Ordered (conv n p q) (conv n p v) := by
  intro i j ij
  have symm (r : Row) (s : ℕ) (hs : s ≤ j) :
      conv n p r s = conv (j+1) r p s := by
    have cut : conv n p r s = conv (s+1) p r s := by
      have same (m : ℕ) (mn : n ≤ m) (ms : s < m) :
          conv n p r s = conv m p r s ∧ conv (s+1) p r s = conv m p r s := by
        constructor
        · apply sum_subset (range_mono mn)
          intro k _ h
          rw [stop k (by simp at h; omega),zero_mul]
        apply sum_subset (range_mono ms)
        intro k _ h
        simp [delay, show ¬ k ≤ s by simp at h; omega]
      obtain ⟨a,b⟩ := same (n+s+1) (by omega) (by omega)
      exact a.trans b.symm
    have tail : conv (s+1) r p s = conv (j+1) r p s := by
      apply sum_subset (range_mono (by omega))
      intro k _ h
      simp [delay, show ¬ k ≤ s by simp at h; omega]
    rw [cut,← tail]
    unfold conv dot
    apply sum_bij' (fun k _ => s-k) (fun k _ => s-k)
    · intro k _
      exact mem_range.mpr (by omega)
    · intro k _
      exact mem_range.mpr (by omega)
    · intro k hk
      have := mem_range.mp hk
      omega
    · intro k hk
      have := mem_range.mp hk
      omega
    intro k hk
    have h := mem_range.mp hk
    simp [delay, show k ≤ s by omega, show s-(s-k) = k by omega, mul_comm]
  rw [symm v i ij, symm q j le_rfl, symm q i ij, symm v j le_rfl]
  exact through qv np lp (j+1) i j ij

theorem widen {p : Row} {n : ℕ} (hp : ∀ i, n ≤ i → p i = 0) (t : ℕ) (q : Row) :
    conv (t+n) p q = conv n p q := by
  funext s
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ h
  rw [hp i (by simp at h; omega),zero_mul]

theorem shift (p q : Row) (n t : ℕ) :
    conv (t+n) (delay p t) q = delay (conv n p q) t := by
  funext s
  unfold conv dot
  rw [sum_range_add]
  have z : ∑ i ∈ range t, delay p t i * delay q i s = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [delay,not_le.mpr (mem_range.mp hi)]
  rw [z,zero_add]
  by_cases h : t ≤ s
  · rw [delay,ite_eq_left h]
    apply sum_congr rfl
    intro k _
    simp [delay, show t+k ≤ s ↔ k ≤ s-t by omega, show s-(t+k) = s-t-k by omega]
  rw [delay,ite_eq_right h]
  apply sum_eq_zero
  intro i _
  simp [delay, show ¬t+i ≤ s by omega]

theorem conv_lc {p q : Row} {n : ℕ} (hp : ∀ i, n ≤ i → p i = 0)
    (np : NN p) (lp : LC p) (nq : NN q) (lq : LC q) : LC (conv n p q) := by
  intro s a b
  have ord : Ordered p (delay p a) :=
    fun i j ij => delayed np lp a (j+1) i (mem_range.mpr (by omega)) j
      (mem_range.mpr (by omega)) ij
  have z := through ord nq lq (a+n)
  rw [shift,widen hp] at z
  have g := z (s+a) (s+a+b) (by omega)
  simpa only [delay, ite_eq_left (show a ≤ s+a by omega), ite_eq_left (show a ≤ s+a+b by omega),
    Nat.add_sub_cancel, show s+a+b-a = s+b by omega] using g

theorem mask_order {p r w : Row} (nw : NN w) (pr : Ordered p r) :
    Ordered (mask w p) (mask w r) := by
  intro i j ij
  have z := mul_le_mul_of_nonneg_left (pr i j ij) (mul_nonneg (nw i) (nw j))
  unfold mask
  simpa only [mul_mul_mul_comm (w i) (w j)] using z

theorem mask_lc {p w : Row} (nw : NN w) (lw : LC w) (np : NN p) (lp : LC p) :
    LC (mask w p) := by
  intro s a b
  have z := mul_le_mul (lw s a b) (lp s a b) (mul_nonneg (np _) (np _))
    (mul_nonneg (nw _) (nw _))
  unfold mask
  simpa only [mul_mul_mul_comm (w s) (w (s+a+b)), mul_mul_mul_comm (w (s+a)) (w (s+b))] using z

end TreeLoads

open Finset ProfileMix LoadWeights LoadMinor TreeLoads
namespace TreePaths

structure Good (p : Row) : Prop where
  nn : NN p
  lc : LC p

structure Layer where
  n : ℕ
  sibling : Row
  ends : ∀ i, n ≤ i → sibling i = 0
  good : Good sibling
  weight : Row
  accept : Good weight

def ascend (b : Layer) (p : Row) := mask b.weight (conv b.n b.sibling p)

def descend (b : Layer) (w : Row) := mask b.weight (addGroup b.n b.sibling w)

theorem keep {w p : Row} (hw : Good w) (hp : Good p) : Good (mask w p) :=
  ⟨fun i => mul_nonneg (hw.nn i) (hp.nn i), mask_lc hw.nn hw.lc hp.nn hp.lc⟩

theorem ascend_good (b : Layer) {p : Row} (hp : Good p) : Good (ascend b p) :=
  keep b.accept ⟨conv_nonneg b.good.nn hp.nn b.n,
    conv_lc b.ends b.good.nn b.good.lc hp.nn hp.lc⟩

theorem descend_good (b : Layer) {w : Row} (hw : Good w) : Good (descend b w) := by
  apply keep b.accept
  refine ⟨?_,preserve b.ends b.good.nn b.good.lc hw.lc⟩
  intro i
  unfold addGroup
  exact sum_nonneg fun j _ => mul_nonneg (b.good.nn j) (hw.nn _)

theorem ascend_order (b : Layer) {p q : Row} (pq : Ordered p q) :
    Ordered (ascend b p) (ascend b q) :=
  mask_order b.accept.nn (through_left b.good.nn b.good.lc pq b.n b.ends)

theorem descend_order (b : Layer) {w v : Row} (wv : Ordered w v) :
    Ordered (descend b w) (descend b v) :=
  mask_order b.accept.nn (move b.ends b.good.nn b.good.lc wv)

def up (xs : List Layer) (p : Row) := xs.foldl (fun row b => ascend b row) p

def down (xs : List Layer) (w : Row) := xs.foldl (fun row b => descend b row) w

theorem up_good (xs : List Layer) {p : Row} (hp : Good p) : Good (up xs p) := by
  induction xs generalizing p with
  | nil => exact hp
  | cons b xs ih => exact ih (ascend_good b hp)

theorem down_good (xs : List Layer) {w : Row} (hw : Good w) : Good (down xs w) := by
  induction xs generalizing w with
  | nil => exact hw
  | cons b xs ih => exact ih (descend_good b hw)

theorem up_order (xs : List Layer) {p q : Row} (pq : Ordered p q) :
    Ordered (up xs p) (up xs q) := by
  induction xs generalizing p q with
  | nil => exact pq
  | cons b xs ih => exact ih (ascend_order b pq)

theorem down_order (xs : List Layer) {w v : Row} (wv : Ordered w v) :
    Ordered (down xs w) (down xs v) := by
  induction xs generalizing w v with
  | nil => exact wv
  | cons b xs ih => exact ih (descend_order b wv)

def count (n : ℕ) (left right above : List Layer) (w p q : Row) :=
  pair (range n) (fun i j => down above w (i+j)) (up left p) (up right q)

theorem split (n : ℕ) (left right above : List Layer) {w p p' q q' : Row}
    (hw : Good w) (hp : Ordered p p') (hq : Ordered q q') :
    let f := count n left right above w
    f p q * f p' q' ≤ f p q' * f p' q :=
  cross (n := n) (down_good above hw).lc
    (u := up left p) (v := up left p') (a := up right q) (b := up right q')
    (fun i _ j _ le => up_order left hp i j le)
    (fun i _ j _ le => up_order right hq i j le)

theorem root_shift (n : ℕ) (xs : List Layer) {w v p q : Row}
    (hw : Ordered w v) (hp : Ordered p q) :
    let f := fun r s => addGroup n s (down xs r) 0
    f w q * f v p ≤ f v q * f w p :=
  twoPrices (n := n) (u := p) (v := q) (fun i _ j _ le => hp i j le) (down_order xs hw)

end TreePaths

theorem Conjectures.Goldbach.LaminarLoadComparison :
  (by
  classical
  exact ∀ (I : Type) (m : I → ℕ) (a b : I → ℕ → ℤ) (L R U : List I) (n : ℕ)
    (w p p₁ q q₁ : ℕ → ℤ),
    let good := fun z : ℕ → ℤ => (∀ i, 0 ≤ z i) ∧
      (∀ s h k, z s * z (s+h+k) ≤ z (s+h) * z (s+k))
    let ord := fun y z : ℕ → ℤ => ∀ i j, i ≤ j → z i * y j ≤ y i * z j
    let up := fun (xs : List I) (z : ℕ → ℤ) =>
      xs.foldl (fun y t s => b t s * ∑ i ∈ Finset.range (m t),
        a t i * (if i ≤ s then y (s-i) else 0)) z
    let down := U.foldl (fun y t s => b t s * ∑ i ∈ Finset.range (m t), a t i * y (s+i)) w
    let F := fun y z : ℕ → ℤ => ∑ i ∈ Finset.range n, up L y i *
      ∑ j ∈ Finset.range n, up R z j * down (i+j)
    (∀ t i, m t ≤ i → a t i = 0) → (∀ t, good (a t)) → (∀ t, good (b t)) →
    good w → ord p p₁ → ord q q₁ → F p q * F p₁ q₁ ≤ F p q₁ * F p₁ q) := by
  intro I m a b L R U n w p p₁ q q₁
  dsimp only
  intro ends ga gb gw hp hq
  let layer := fun i => TreePaths.Layer.mk (m i) (a i) (ends i)
    ⟨(ga i).1,(ga i).2⟩ (b i) ⟨(gb i).1,(gb i).2⟩
  have h := TreePaths.split n (L.map layer) (R.map layer) (U.map layer)
    (w:=w) (p:=p) (p':=p₁) (q:=q) (q':=q₁) ⟨gw.1,gw.2⟩ hp hq
  simp only [TreePaths.count, TreePaths.up, TreePaths.down, List.foldl_map] at h
  exact h
