import Mathlib.Tactic

section
namespace PartitionCuts.Edit

open Finset
noncomputable section
variable {X I : Type} [Fintype X]

def tr (m : X → X → ℝ) := ∑ x, m x x

def energy (m : X → X → ℝ) := ∑ x, ∑ y, (m x y)^2

lemma energy_nonneg (m : X → X → ℝ) : 0 ≤ energy m :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma energy_add {v : X → ℝ} {m : X → X → ℝ}
    (ortho : ∀ y, ∑ x, v x * m x y = 0) (w : X → ℝ) :
    energy (fun x y => v x * w y + m x y) =
      (∑ x, v x ^ 2)*(∑ y, w y ^ 2) + energy m := by
  have cross : (∑ x, ∑ y, 2 * (v x * w y) * m x y) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    calc
      _ = 2 * w y * ∑ x, v x * m x y := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [ortho, mul_zero]
  unfold energy
  simp only [add_sq, mul_pow, sum_add_distrib]
  rw [cross, add_zero, sum_mul_sum]

lemma combine_energy {a b e f n : ℝ} (ha : a^2 ≤ e) (hb : b^2 ≤ n*f)
    (hn : 0 ≤ n) (hf : 0 ≤ f) : (a+b)^2 ≤ (n+1)*(e+f) := by
  by_cases h : n = 0
  · have z : b = 0 := by rw [h,zero_mul] at hb; nlinarith
    rw [z,h]
    linarith
  have hp : 0 < n := lt_of_le_of_ne hn (Ne.symm h)
  apply le_of_mul_le_mul_left _ hp
  have a1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ n*(n+1) by positivity)
  have b1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ n+1 by positivity)
  linarith [sq_nonneg (n*a-b)]

theorem trace_rank (s : Finset I) (u w : I → X → ℝ) (m : X → X → ℝ)
    (form : ∀ x y, m x y = ∑ i ∈ s, u i x * w i y) :
    tr m ^ 2 ≤ (s.card : ℝ) * energy m := by
  classical
  induction s using Finset.induction_on generalizing u w m with
  | empty =>
    simp [tr,form]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    by_cases z : ∀ x, u i x = 0
    · have red : ∀ x y, m x y = ∑ j ∈ s, u j x * w j y := by
        intro x y
        rw [form,sum_insert hi,z,zero_mul,zero_add]
      have e := energy_nonneg m
      linarith [ih u w m red]
    let d := ∑ x, u i x ^ 2
    have hd : 0 < d := by
      obtain ⟨x,hx⟩ := not_forall.mp z
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero hx⟩
    let c (j : I) := (∑ x, u i x * u j x) / d
    let b (y : X) := ∑ j ∈ insert i s, c j * w j y
    let r (x y : X) := m x y - u i x * b y
    let v (j : I) (x : X) := u j x - u i x * c j
    have diag : c i = 1 := by
      simp only [c, ← sq]
      exact div_self hd.ne'
    have red (x y : X) : r x y = ∑ j ∈ s, v j x * w j y := by
      have h : r x y = ∑ j ∈ insert i s, v j x * w j y := by
        unfold r b v
        rw [form,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [h,sum_insert hi,show v i x = 0 by simp [v,diag],zero_mul,zero_add]
    have orth (y : X) : ∑ x, u i x * r x y = 0 := by
      simp_rw [red, mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      have hv : (∑ x, u i x * v j x) = 0 := by
        simp only [v, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, ← sq]
        change (∑ x, u i x * u j x) - d * ((∑ x, u i x * u j x)/d) = 0
        rw [mul_div_cancel₀ _ hd.ne',sub_self]
      simp_rw [← mul_assoc, ← sum_mul, hv, zero_mul]
    have split : m = fun x y => u i x * b y + r x y := by
      funext x y
      simp only [r]
      ring
    have mass : energy m = (∑ x, u i x ^ 2) * (∑ y, b y ^ 2) + energy r :=
      (congrArg energy split).trans (energy_add orth b)
    have traces : tr m = (∑ x, u i x * b x) + tr r := by
      exact (congrArg tr split).trans (sum_add_distrib)
    rw [mass,traces]
    exact combine_energy (sum_mul_sq_le_sq_mul_sq univ (u i) b) (ih v w r red)
      (Nat.cast_nonneg _) (energy_nonneg r)

variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]

def agree (f : V → X → K) (v : V) (x y : X) : ℝ := if f v x = f v y then 1 else 0

def deviation (f : V → X → K) (s : ℝ) (x y : X) : ℝ :=
  (∑ v, agree f v x y) - (Fintype.card V - s)

def discrepancy (f : V → X → K) (y : V → X → X → ℝ) : ℝ :=
  ∑ x, ∑ z, ∑ v, (agree f v x z - y v x z)^2

theorem deviation_trace (f : V → X → K) (s : ℝ) :
    ((Fintype.card X : ℝ) * s)^2 ≤
      ((Fintype.card V : ℝ) * Fintype.card K + 1) * energy (deviation f s) := by
  let u : Option (V × K) → X → ℝ
    | none, _ => 1
    | some (v,b), x => if f v x = b then 1 else 0
  let w : Option (V × K) → X → ℝ
    | none, _ => s - Fintype.card V
    | some (v,b), x => if b = f v x then 1 else 0
  have form (x y : X) : deviation f s x y = ∑ j, u j x * w j y := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    have h (v : V) : (∑ b, u (some (v,b)) x * w (some (v,b)) y) = agree f v x y := by
      simp only [u,w,ite_mul,one_mul,zero_mul]
      rw [sum_ite_eq]
      simp [agree]
    simp_rw [h]
    simp only [deviation,u,w]
    ring
  have eq : tr (deviation f s) = Fintype.card X * s := by
    simp [tr, deviation,agree]
  have ineq := trace_rank univ u w _ form
  simpa only [eq,card_univ,Fintype.card_option,Fintype.card_prod,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul] using ineq

omit [Fintype K] in

theorem deviation_energy (f : V → X → K) (y : V → X → X → ℝ) (s : ℝ)
    (balance : ∀ x z, x ≠ z → ∑ v, y v x z = Fintype.card V - s) :
    energy (deviation f s) ≤ Fintype.card X * s^2 + Fintype.card V * discrepancy f y := by
  classical
  have local_bound (x z : X) :
      (deviation f s x z)^2 ≤
        (if x = z then s^2 else 0) +
          Fintype.card V * ∑ v, (agree f v x z - y v x z)^2 := by
    by_cases h : x = z
    · subst z
      have diag : deviation f s x x = s := by simp [deviation,agree]
      rw [diag, ite_eq_left rfl]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _))
    · have e := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℝ))
        (fun v => agree f v x z - y v x z)
      rw [ite_eq_right h,zero_add]
      simpa only [one_mul,sum_sub_distrib,balance x z h,one_pow,sum_const,card_univ,
        nsmul_eq_mul,mul_one,deviation] using e
  have b := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun z _ => local_bound x z
  simpa [sum_add_distrib,← mul_sum,discrepancy,energy] using b

theorem edited_bound (f : V → X → K) (y : V → X → X → ℝ) (s : ℝ)
    (balance : ∀ x z, x ≠ z → ∑ v, y v x z = Fintype.card V - s) :
    ((Fintype.card X : ℝ) * s)^2 ≤ ((Fintype.card V : ℝ) * Fintype.card K + 1) *
      (Fintype.card X * s^2 + Fintype.card V * discrepancy f y) := by
  exact (deviation_trace f s).trans (mul_le_mul_of_nonneg_left
    (deviation_energy f y s balance) (by positivity))

theorem edited_linear (f : V → X → K) (y : V → X → X → ℝ) (s c : ℝ)
    (balance : ∀ x z, x ≠ z → ∑ v, y v x z = Fintype.card V - s)
    (hs : 0 < s) (hc : 0 ≤ c) (half : (Fintype.card V : ℝ) ≤ 2*s)
    (cost : discrepancy f y ≤ c * Fintype.card V * Fintype.card X) :
    (Fintype.card X : ℝ) ≤ ((Fintype.card V : ℝ) * Fintype.card K + 1) * (1+4*c) := by
  let n : ℝ := Fintype.card X
  let r : ℝ := Fintype.card V
  let m : ℝ := r * Fintype.card K + 1
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hm : 0 ≤ m := by unfold m; positivity
  change n ≤ m * (1+4*c)
  rcases hn.eq_or_lt with h|h
  · rw [← h]
    positivity
  have step : r * discrepancy f y ≤ (c*n) * (2*s)^2 := by
    calc
      _ ≤ r * (c*r*n) := mul_le_mul_of_nonneg_left cost hr
      _ = (c*n)*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr half 2) (mul_nonneg hc hn)
  apply le_of_mul_le_mul_right _ (show 0 < n*s^2 by positivity)
  calc
    _ = (n*s)^2 := by ring
    _ ≤ m * (n*s^2+r*discrepancy f y) := edited_bound f y s balance
    _ ≤ m * (n*s^2+c*n*(2*s)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl step) hm
    _ = _ := by ring

end
end PartitionCuts.Edit
end

section
namespace PartitionCuts.Star

open Finset
noncomputable section

lemma three_squares {a b d c : ℝ} (hc : 0 ≤ c)
    (ha : -c ≤ a) (hb : -c ≤ b) (hd : -c ≤ d)
    (hab : a + b ≤ 0) (had : a + d ≤ 0) (hbd : b + d ≤ 0) :
    a^2 + b^2 + d^2 + 3*c*(a+b+d) ≤ 0 := by
  have neg (x : ℝ) (h : -c ≤ x) (hx : x ≤ 0) : x^2 ≤ -c*x := by
    nlinarith [mul_nonneg (show 0 ≤ x+c by linarith) (neg_nonneg.mpr hx)]
  have pos (x : ℝ) (hx : 0 ≤ x) (u : x ≤ c) : x^2 ≤ c*x := by
    nlinarith [mul_le_mul_of_nonneg_right u hx]
  by_cases pa : 0 ≤ a
  · linarith [pos a pa (by linarith), neg b hb (by linarith), neg d hd (by linarith),
      mul_nonpos_of_nonneg_of_nonpos hc hab, mul_nonpos_of_nonneg_of_nonpos hc had]
  by_cases pb : 0 ≤ b
  · linarith [pos b pb (by linarith), neg a ha (by linarith), neg d hd (by linarith),
      mul_nonpos_of_nonneg_of_nonpos hc hab, mul_nonpos_of_nonneg_of_nonpos hc hbd]
  by_cases pd : 0 ≤ d
  · linarith [pos d pd (by linarith), neg a ha (by linarith), neg b hb (by linarith),
      mul_nonpos_of_nonneg_of_nonpos hc had, mul_nonpos_of_nonneg_of_nonpos hc hbd]
  linarith [neg a ha (by linarith), neg b hb (by linarith), neg d hd (by linarith),
    mul_nonpos_of_nonneg_of_nonpos hc hab, mul_nonpos_of_nonneg_of_nonpos hc hbd,
    mul_nonpos_of_nonneg_of_nonpos hc had]

variable {X I : Type} [DecidableEq I] [DecidableEq X]

structure Family (B : X → X → Finset I) (b c : ℝ) : Prop where
  symm : ∀ x y, B x y = B y x
  size : ∀ x y, x ≠ y → ((B x y).card : ℝ) = b
  triple : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    3*b-2*c ≤ ((B x y ∪ B x z ∪ B y z).card : ℝ)

def err (B : X → X → Finset I) (c : ℝ) (x y z : X) : ℝ :=
  if x = y ∨ x = z then 0 else ((B x y ∩ B x z).card : ℝ) - c

def bill (B : X → X → Finset I) (b c : ℝ) (x y z : X) : ℝ :=
  err B c x y z ^ 2 + 3*c*err B c x y z -
    (if y = z ∧ x ≠ y then (b-c)*(b+2*c) else 0)

variable {B : X → X → Finset I} {b c : ℝ}

omit [DecidableEq X] in
lemma union_pair (s t u : Finset I) :
    (s ∪ t ∪ u).card + (s ∩ t).card + (s ∩ u).card ≤ s.card + t.card + u.card := by
  have h := card_le_card (show s ∩ u ⊆ (s ∪ t) ∩ u from
    inter_subset_inter (subset_union_left) (Subset.refl _))
  have h1 := card_union_add_card_inter (s ∪ t) u
  have h2 := card_union_add_card_inter s t
  omega

lemma Family.pair (h : Family B b c) {x y z : X} (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) : err B c x y z + err B c y z x ≤ 0 := by
  have u : ((B x y ∪ B x z ∪ B y z).card : ℝ) + (B x y ∩ B x z).card +
      (B x y ∩ B y z).card ≤ ((B x y).card : ℝ) + (B x z).card + (B y z).card := by
    exact_mod_cast union_pair (B x y) (B x z) (B y z)
  rw [h.size x y xy,h.size x z xz,h.size y z yz] at u
  simp only [err,xy,xz,yz,Ne.symm xy,or_self,ite_false]
  rw [h.symm y x,inter_comm (B y z)]
  linarith [h.triple x y z xy xz yz]

lemma err_ge (B : X → X → Finset I) {c : ℝ} (hc : 0 ≤ c) (x y z : X) :
    -c ≤ err B c x y z := by
  unfold err
  split
  · linarith
  · linarith [Nat.cast_nonneg (α := ℝ) (B x y ∩ B x z).card]

lemma Family.diag (h : Family B b c) (x y : X) :
    err B c x y y = if x = y then 0 else b-c := by
  by_cases xy : x = y
  · simp [err,xy]
  simp [err,xy,h.size x y xy]

lemma Family.repeated (h : Family B b c) (x y : X) : bill B b c x y y = 0 := by
  unfold bill
  rw [h.diag]
  by_cases xy : x = y <;> simp [xy]
  ring

lemma Family.cycle (h : Family B b c) (hc : 0 ≤ c) (x y z : X) :
    bill B b c x y z + bill B b c y z x + bill B b c z x y ≤ 0 := by
  by_cases xy : x = y
  · subst y
    rw [h.repeated]
    simp [bill,err,eq_comm]
  by_cases xz : x = z
  · subst z
    rw [h.repeated]
    simp [bill,err,eq_comm]
  by_cases yz : y = z
  · subst z
    rw [h.repeated]
    simp [bill,err,eq_comm]
  have p := three_squares hc (err_ge B hc x y z) (err_ge B hc y z x) (err_ge B hc z x y)
    (h.pair xy xz yz) (by rw [add_comm]; exact h.pair (Ne.symm xz) (Ne.symm yz) xy)
    (h.pair yz (Ne.symm xy) (Ne.symm xz))
  simp only [bill,xy,yz,Ne.symm xz,false_and,ite_false]
  linarith

variable [Fintype X]

omit [DecidableEq I] [DecidableEq X] in
lemma rotate (f : X → X → X → ℝ) :
    (∑ x, ∑ y, ∑ z, f y z x) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma Family.total (h : Family B b c) (hc : 0 ≤ c) :
    (∑ x, ∑ y, ∑ z, bill B b c x y z) ≤ 0 := by
  have ineq : (∑ x, ∑ y, ∑ z,
      (bill B b c x y z + bill B b c y z x + bill B b c z x y)) ≤ 0 := by
    exact sum_nonpos fun x _ => sum_nonpos fun y _ => sum_nonpos fun z _ => h.cycle hc x y z
  simp only [sum_add_distrib] at ineq
  rw [rotate (fun x y z => bill B b c y z x),rotate (bill B b c)] at ineq
  linarith

def live (x y : X) : ℝ := if x = y then 0 else 1

omit [DecidableEq I] in
lemma live_sum (x : X) : ∑ y, live x y = (Fintype.card X : ℝ)-1 := by
  have step (y : X) : live x y = 1 - if x = y then 1 else 0 := by
    by_cases xy : x = y <;> simp [live,xy]
  simp [step,sum_sub_distrib]

lemma Family.trace (h : Family B b c) (x : X) :
    Edit.tr (err B c x) = ((Fintype.card X : ℝ)-1)*(b-c) := by
  have step (y : X) : err B c x y y = live x y * (b-c) := by
    rw [h.diag]
    by_cases xy : x = y <;> simp [live,xy]
  rw [Edit.tr]
  simp_rw [step]
  rw [← sum_mul,live_sum]

lemma bill_sum (B : X → X → Finset I) (b c : ℝ) (x : X) :
    (∑ y, ∑ z, bill B b c x y z) = Edit.energy (err B c x) +
      3*c*(∑ y, ∑ z, err B c x y z) - ((Fintype.card X : ℝ)-1)*((b-c)*(b+2*c)) := by
  have cost (y : X) :
      (∑ z : X, if y = z ∧ x ≠ y then (b-c)*(b+2*c) else 0) =
      live x y * ((b-c)*(b+2*c)) := by
    by_cases xy : x = y <;> simp [live,xy]
  unfold bill Edit.energy
  simp only [sum_sub_distrib,sum_add_distrib,cost,← mul_sum,← sum_mul,live_sum]

variable [Fintype I]

def bit (B : X → X → Finset I) (x : X) (i : I) (y : X) : ℝ :=
  if x ≠ y ∧ i ∈ B x y then 1 else 0

omit [Fintype X] in
lemma Family.weight (h : Family B b c) (x y : X) :
    (∑ i, bit B x i y) = b*live x y := by
  by_cases xy : x = y
  · simp [bit,live,xy]
  simp [bit,live,xy,h.size x y xy]

omit [Fintype X] in
lemma inner (B : X → X → Finset I) (x y z : X) (c : ℝ) :
    err B c x y z = (∑ i, bit B x i y * bit B x i z) - c*live x y*live x z := by
  by_cases xy : x = y
  · simp [bit,live,xy,err]
  by_cases xz : x = z
  · simp [bit,live,xz,err]
  have step (i : I) : bit B x i y * bit B x i z = if i ∈ B x y ∩ B x z then 1 else 0 := by
    by_cases a : i ∈ B x y <;> by_cases d : i ∈ B x z <;> simp [bit,xy,xz,a,d]
  simp [err,live,xy,xz,step]
  congr 1
  ext i
  simp

omit [Fintype X] in
lemma Family.form (h : Family B b c) (hb : 0 < b) (x y z : X) :
    err B c x y z = ∑ i, bit B x i y * (bit B x i z - c/b * live x z) := by
  rw [inner]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.weight]
  field_simp

lemma Family.rank (h : Family B b c) (hb : 0 < b) (x : X) :
    (((Fintype.card X : ℝ)-1)*(b-c))^2 ≤ (Fintype.card I : ℝ)*Edit.energy (err B c x) := by
  have ineq := Edit.trace_rank univ (bit B x) (fun i z => bit B x i z - c/b * live x z)
    _ (h.form hb x)
  rw [card_univ,h.trace] at ineq
  exact ineq

lemma Family.center (h : Family B b c) (x : X) :
    (((Fintype.card X : ℝ)-1)*b)^2 ≤ (Fintype.card I : ℝ)*
      ((∑ y, ∑ z, err B c x y z) + c*((Fintype.card X : ℝ)-1)^2) := by
  have totals : (∑ i, ∑ y, bit B x i y) = ((Fintype.card X : ℝ)-1)*b := by
    rw [sum_comm]
    simp_rw [h.weight]
    rw [← mul_sum,live_sum,mul_comm]
  have eq : (∑ y, ∑ z, err B c x y z) = (∑ i, (∑ y, bit B x i y)^2) -
      c*((Fintype.card X : ℝ)-1)^2 := by
    simp_rw [inner B]
    simp only [sum_sub_distrib]
    congr 1
    · simp_rw [sq,sum_mul_sum]
      symm
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    · simp only [← mul_sum,live_sum,← sum_mul]
      ring
  rw [eq,sub_add_cancel]
  simpa [totals] using sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun _ => (1 : ℝ)) (fun i => ∑ y, bit B x i y)

omit [Fintype I] in

lemma Family.choose [Nonempty X] (h : Family B b c) (hc : 0 ≤ c) :
    ∃ x, Edit.energy (err B c x) + 3*c*(∑ y, ∑ z, err B c x y z) ≤
      ((Fintype.card X : ℝ)-1)*((b-c)*(b+2*c)) := by
  by_contra! ha
  have pos : 0 < ∑ x, ∑ y, ∑ z, bill B b c x y z := by
    apply sum_pos _ univ_nonempty
    intro x _
    rw [bill_sum]
    exact sub_pos.mpr (ha x)
  exact not_lt.mpr (h.total hc) pos

theorem Family.finite (h : Family B b c) (hb : 0 < b) (hc : 0 ≤ c)
    (hn : 1 < (Fintype.card X : ℝ)) :
    ((Fintype.card X : ℝ)-1)*((b-c)^2 + 3*c*(b^2-Fintype.card I*c)) ≤
      Fintype.card I*((b-c)*(b+2*c)) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by exact_mod_cast
    (show (0 : ℝ) < Fintype.card X by linarith))
  obtain ⟨x,l⟩ := h.choose hc
  have l1 := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  have l2 := mul_le_mul_of_nonneg_left (h.center x) (show 0 ≤ 3*c by positivity)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
  linarith only [h.rank hb x,l1,l2]

lemma Family.rank_drop (h : Family B b c) (hb : 0 < b)
    (he : b^2 = (Fintype.card I : ℝ)*c) (i : I) (x : X) :
    (((Fintype.card X : ℝ)-1)*(b-c))^2 ≤
    ((Fintype.card I : ℝ)-1)*Edit.energy (err B c x) := by
  let w (j : I) (z : X) := bit B x j z - c/b * live x z
  have zero (z : X) : ∑ j, w j z = 0 := by
    simp only [w,sum_sub_distrib,h.weight,sum_const,card_univ,nsmul_eq_mul]
    field_simp
    nlinarith [congrArg (fun t : ℝ => t*live x z) he]
  have form (y z : X) : err B c x y z =
      ∑ j ∈ univ.erase i, (bit B x j y - bit B x i y)*w j z := by
    have full : (∑ j, (bit B x j y - bit B x i y)*w j z) = err B c x y z := by
      simp only [sub_mul,sum_sub_distrib,← mul_sum,zero,mul_zero,sub_zero]
      exact (h.form hb x y z).symm
    rw [← add_sum_erase _ _ (mem_univ i),sub_self,zero_mul,zero_add] at full
    exact full.symm
  have ineq := Edit.trace_rank (univ.erase i) (fun j y => bit B x j y - bit B x i y) w _ form
  have pos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [h.trace,card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub pos,Nat.cast_one] at ineq
  exact ineq

theorem Family.breakpoint (h : Family B b c) (hb : 0 < b) (hc : 0 ≤ c) (lt : c < b)
    (he : b^2 = (Fintype.card I : ℝ)*c)
    (hn : 1 < (Fintype.card X : ℝ)) :
    ((Fintype.card X : ℝ)-1)*(b-c) ≤ ((Fintype.card I : ℝ)-1)*(b+2*c) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by exact_mod_cast
    (show (0 : ℝ) < Fintype.card X by linarith))
  have hp : 0 < (Fintype.card I : ℝ) := by
    by_contra! le
    nlinarith [mul_nonpos_of_nonpos_of_nonneg le hc,sq_pos_of_pos hb]
  have pi : 0 < Fintype.card I := by exact_mod_cast hp
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pi
  obtain ⟨x,l⟩ := h.choose hc
  have sign : 0 ≤ ∑ y, ∑ z, err B c x y z := by
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [h.center x,congrArg (fun t : ℝ => ((Fintype.card X : ℝ)-1)^2*t) he]
  have bound : Edit.energy (err B c x) ≤ ((Fintype.card X : ℝ)-1)*((b-c)*(b+2*c)) :=
    le_trans (le_add_of_nonneg_right (by positivity)) l
  have pr : 0 ≤ (Fintype.card I : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast
    (show 1 ≤ Fintype.card I from pi))
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hn) (sub_pos.mpr lt))
  linarith only [h.rank_drop hb he i x,mul_le_mul_of_nonneg_left bound pr]

omit [DecidableEq X] [Fintype X] in

lemma of_colors (C : X → X → Finset I) (sym : ∀ x y, C x y = C y x)
    (size : ∀ x y, x ≠ y → ((C x y).card : ℝ) = (Fintype.card I : ℝ)-b)
    (common : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      ((C x y ∩ C x z ∩ C y z).card : ℝ) ≤ (Fintype.card I : ℝ)-3*b+2*c) :
    Family (fun x y => (C x y)ᶜ) b c := by
  have comp (s : Finset I) : ((sᶜ.card : ℕ) : ℝ) = (Fintype.card I : ℝ) - s.card := by
    rw [card_compl,Nat.cast_sub (card_le_univ _)]
  constructor
  · intro x y
    rw [sym]
  · intro x y ne
    rw [comp,size x y ne]
    ring
  · intro x y z xy xz yz
    rw [← compl_inter,← compl_inter,comp]
    linarith [common x y z xy xz yz]

theorem colors_bound (C : X → X → Finset I) (sym : ∀ x y, C x y = C y x)
    (size : ∀ x y, x ≠ y → ((C x y).card : ℝ) = (Fintype.card I : ℝ)-b)
    (common : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      ((C x y ∩ C x z ∩ C y z).card : ℝ) ≤
        (Fintype.card I : ℝ)-3*b+2*(b^2/Fintype.card I))
    (hb : 0 < b) (lt : b < Fintype.card I) (hn : 1 < (Fintype.card X : ℝ)) :
    ((Fintype.card X : ℝ)-1)*(Fintype.card I-b) ≤
      ((Fintype.card I : ℝ)-1)*(Fintype.card I+2*b) := by
  have hp := hb.trans lt
  have eq : b^2 = (Fintype.card I : ℝ)*(b^2/Fintype.card I) := by
    field_simp
  have upper : b^2/(Fintype.card I : ℝ) < b := by
    rw [div_lt_iff₀ hp]
    nlinarith
  have h := (of_colors C sym size common).breakpoint hb (by positivity) upper eq hn
  apply le_of_mul_le_mul_left _ hb
  have step := mul_le_mul_of_nonneg_left h hp.le
  calc
    _ = (Fintype.card I : ℝ)*(((Fintype.card X : ℝ)-1)*(b-b^2/Fintype.card I)) := by
      field_simp
    _ ≤ _ := step.trans_eq (by
      field_simp)

end
end PartitionCuts.Star
end

theorem Conjectures.ArxivProblems.CommonPaletteRankBound :
  (by
  classical
  exact ∀ (X I : Type) [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    (C : X → X → Finset I) (b : ℝ),
    let m := (Fintype.card I : ℝ)
    let n := (Fintype.card X : ℝ)
    (∀ x y, C x y = C y x) → (∀ x y, x ≠ y → ((C x y).card : ℝ) = m-b) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      ((C x y ∩ C x z ∩ C y z).card : ℝ) ≤ m-3*b+2*(b^2/m)) →
    0 < b → b < m → 1 < n → (n-1)*(m-b) ≤ (m-1)*(m+2*b)) := by
  intro X I _ _ _ _ C b
  exact PartitionCuts.Star.colors_bound (b:=b) C
