import Conjectures.TriangleLogSaving.Pf06Tail.Part37
import Conjectures.TriangleLogSaving.Pf06Tail.Part42

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k d i X : ℕ} {κ : ℝ}

def tested (b : Table) (f : Draw k d) : Table := fun q j =>
  if h : j < d then response b q (f ⟨j,h⟩).val else false

def initialError (X : ℕ) (f : Draw k d) (i : ℕ) :=
  |4*(2:ℝ)^i * peak (row (tested primeTable f) i) (primes X) (cuts X) / (size X:ℝ)^2 - 1|

theorem tested_row (b : Table) (f : Draw k d) (h : i ≤ d) :
    row (tested b f) i = reportBits b (fun j : Fin i => f (Fin.castLE h j)) := by
  funext q j
  simp only [row,tested,reportBits,dite_eq_left (j.isLt.trans_le h)]
  rfl

theorem initial_append (X : ℕ) (f : Draw k i) (g : Draw k d) :
    initialError X (Fin.append f g) i = relativeError X f := by
  have u : i ≤ i+d := Nat.le_add_right _ _
  have a : (fun j : Fin i => Fin.append f g (Fin.castLE u j)) = f :=
    funext fun j => Fin.append_left _ _ j
  rw [initialError,tested_row _ _ u,a,relativeError]

theorem mean_initial (h : i ≤ d) {v : ℝ}
    (e : (∑ f : Draw k i, relativeError X f) ≤ Fintype.card (Draw k i) * v) :
    (∑ f : Draw k d, initialError X f i) ≤ Fintype.card (Draw k d) * v := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  let u : (Draw k i × Draw k j) ≃ Draw k (i+j) := Fin.appendEquiv i j
  rw [← u.sum_comp (fun f => initialError X f i),Fintype.sum_prod_type_right,
    ← Fintype.card_congr u,Fintype.card_prod,Nat.cast_mul]
  calc
    _ = ∑ _ : Draw k j, ∑ f : Draw k i, relativeError X f :=
      sum_congr rfl fun g _ => sum_congr rfl fun f _ => initial_append X f g
    _ ≤ ∑ _ : Draw k j, Fintype.card (Draw k i) * v := sum_le_sum fun _ _ => e
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

theorem reciprocal_powers (a d : ℕ) :
    (∑ i ∈ Icc a d, 1/(2:ℝ)^i) ≤ 2/(2:ℝ)^a := by
  by_cases u : a ≤ d
  · suffices w : (∑ i ∈ Icc a d, 1/(2:ℝ)^i) = 2/(2:ℝ)^a - 1/(2:ℝ)^d from
      w.le.trans (sub_le_self _ (by positivity))
    induction d, u using Nat.le_induction with
    | base => simp; ring
    | succ t b ih =>
      rw [show Icc a (t+1) = insert (t+1) (Icc a t) by ext i; simp; omega,
        sum_insert (by simp),ih,pow_succ]
      ring
  · rw [Icc_eq_empty_of_lt (not_le.mp u),sum_empty]
    positivity

def totalError (X a : ℕ) (f : Draw k d) := ∑ i ∈ Icc a d, initialError X f i

theorem mean_prefixes (p : exp (-2)/2 < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k → ∀ d : ℕ, (2:ℝ)^d ≤ size X*L X^2 →
      ∀ a : ℕ, (∑ f : Draw k d, totalError X a f) ≤
        Fintype.card (Draw k d) * (70*size X/(2:ℝ)^a) := by
  filter_upwards [mean_relative p] with X g
  intro k h d y a
  unfold totalError
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ Icc a d, Fintype.card (Draw k d) * (35*size X/(2:ℝ)^i) := by
      refine sum_le_sum fun i j => ?_
      have v := (mem_Icc.mp j).2
      exact mean_initial v (g k h i ((pow_le_pow_right₀ (by norm_num) v).trans y))
    _ = Fintype.card (Draw k d) * (35*size X) * (∑ i ∈ Icc a d, 1/(2:ℝ)^i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ Fintype.card (Draw k d) * (35*size X) * (2/(2:ℝ)^a) :=
      mul_le_mul_of_nonneg_left (reciprocal_powers a d) (by positivity)
    _ = _ := by ring

def badPrefix (X k d a : ℕ) (η : ℝ) := (univ : Finset (Draw k d)).filter fun f =>
  ¬∀ i ∈ Icc a d, initialError X f i < η

theorem badPrefix_bound (X k d a : ℕ) (η : ℝ) :
    (badPrefix X k d a η).card * η ≤ ∑ f : Draw k d, totalError X a f := by
  have h (f : Draw k d) (i : f ∈ badPrefix X k d a η) : η ≤ totalError X a f := by
    have r := (mem_filter.mp i).2
    push Not at r
    obtain ⟨j,v,g⟩ := r
    exact g.trans (single_le_sum (f := initialError X f) (fun _ _ => abs_nonneg _) v)
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _))

theorem columns_mono (p : 0 ≤ F X) : Monotone (cols X) := by
  intro t u a
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right a p) _) (by linarith [log_two_gt_d9]))

theorem simultaneous_profiles (p : exp (-2)/2 < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k → ∀ τ : ℝ, 0 ≤ τ → ∀ η : ℝ,
      (badPrefix X k (cols X 2) (cols X τ) η).card * η * L X^τ ≤
        140 * (Fintype.card (Draw k (cols X 2)):ℝ) := by
  filter_upwards [mean_prefixes p,n_scale] with X g v
  intro k o τ b η
  have u := (column_bounds v.1 v.2.2 (by norm_num : (0:ℝ) ≤ 2)).1
  rw [Real.rpow_two] at u
  have x := (badPrefix_bound X k (cols X 2) (cols X τ) η).trans (g k o _ u _)
  have i := (column_bounds v.1 v.2.2 b).2
  have l : 0 < L X := zero_lt_one.trans_le v.1
  apply (mul_le_mul_of_nonneg_right x (Real.rpow_pos_of_pos l τ).le).trans
  rw [mul_assoc,mul_comm (140:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold L
  linarith only [i]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k d i X : ℕ} {b : Table}

def startRank (X : ℕ) := cols X 1 - 3

def Transition (X : ℕ) (b : Table) :=
  ∀ i ≤ cols X 2,
    8*(2:ℝ)^i * maximumGap b (primes X) (cuts X) (quota X) i ≤ 3*(size X:ℝ)^2 ∧
    (8*(2:ℝ)^i ≤ size X * L X →
      quota X ≤ maximumGap b (primes X) (cuts X) (quota X) i)

theorem start_bounds : ∀ᶠ X : ℕ in atTop,
    startRank X ≤ cols X 2 ∧
    8*(2:ℝ)^startRank X ≤ size X * L X ∧ size X * L X < 16*(2:ℝ)^startRank X := by
  filter_upwards [n_scale,good_logs,critical_size,L_top.eventually (eventually_ge_atTop 3)]
    with X v g h l
  have t : (3:ℝ) ≤ cols X 1 := l.trans (h 1 zero_le_one)
  have u : 3 ≤ cols X 1 := by exact_mod_cast t
  have y := column_bounds v.1 v.2.2 (t := 1) zero_le_one
  rw [Real.rpow_one,show cols X 1 = startRank X + 3 from (Nat.sub_add_cancel u).symm,pow_add] at y
  refine ⟨(Nat.sub_le _ _).trans (columns_mono g.2.2.le (by norm_num : (1:ℝ) ≤ 2)),?_⟩
  unfold L
  constructor <;> linarith only [y.1,y.2]

theorem quota_low (l : 0 < L X) (r : 8*(2:ℝ)^i ≤ size X * L X) :
    8*(2:ℝ)^i * quota X ≤ (size X:ℝ)^2 := by
  have h : (quota X:ℝ) * L X ≤ size X :=
    (le_div_iff₀ l).mp (Nat.floor_le (by positivity))
  exact (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _)).trans (by
    rw [mul_assoc,sq,mul_comm (L X)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem initial_bounds {f : Draw k d} (p : 0 < size X) (u : initialError X f i < 1/2) :
    (size X:ℝ)^2 ≤ 8*(2:ℝ)^i * peak (row (tested primeTable f) i) (primes X) (cuts X) ∧
    8*(2:ℝ)^i * peak (row (tested primeTable f) i) (primes X) (cuts X) ≤ 3*(size X:ℝ)^2 := by
  rw [initialError,abs_lt] at u
  obtain ⟨l,r⟩ := u
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)] at l
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)] at r
  constructor <;> linarith only [l,r]

theorem transition_of_errors (f : Draw k (cols X 2)) (p : 0 < size X)
    (q : 2*quota X ≤ size X) (l : 0 < L X)
    (a : startRank X ≤ cols X 2) (s : 8*(2:ℝ)^startRank X ≤ size X * L X)
    (u : f ∉ badPrefix X k (cols X 2) (startRank X) (1/2)) :
    Transition X (tested primeTable f) := by
  have e : ∀ j ∈ Icc (startRank X) (cols X 2), initialError X f j < 1/2 := by
    simpa [badPrefix] using u
  intro i j
  have m : quota X ≤ (primes X).card := by change quota X ≤ size X;omega
  constructor
  · unfold maximumGap
    by_cases v : startRank X ≤ i
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _))
        (by positivity)).trans (initial_bounds p (e i (mem_Icc.mpr ⟨v,j⟩))).2
    · have r : 8*(2:ℝ)^i ≤ size X * L X :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_ge v))
          (by norm_num)).trans s
      exact (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((min_le_left _ _).trans (min_le_left _ _))) (by positivity)).trans
          ((quota_low l r).trans (by linarith [sq_nonneg (size X:ℝ)]))
  · intro w
    let r := max i (startRank X)
    have v := (initial_bounds p (e r (mem_Icc.mpr ⟨le_max_right _ _,max_le j a⟩))).1
    have c : 8*(2:ℝ)^r ≤ size X * L X := by
      unfold r
      rcases max_choice i (startRank X) with z|z
      · rw [z]; exact w
      · rw [z]; exact s
    have y := le_of_mul_le_mul_left ((quota_low l c).trans v) (by positivity)
    apply le_trans _ (maximum_antitone _ _ _ m (cuts_ne X) (le_max_left i (startRank X)))
    exact le_min (le_min le_rfl (by unfold size at q;omega)) (Nat.cast_le.mp y)

def missedTransition (X k : ℕ) :=
  (univ : Finset (Draw k (cols X 2))).filter fun f => ¬ Transition X (tested primeTable f)

theorem most_transitions {κ : ℝ} (p : exp (-2)/2 < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (missedTransition X k).card * L X ≤
        2240 * (Fintype.card (Draw k (cols X 2)):ℝ) := by
  filter_upwards [mean_prefixes p,n_scale,good_logs,eventually_quota,start_bounds]
    with X g l i q z
  intro k h
  let B := badPrefix X k (cols X 2) (startRank X) (1/2)
  have s : missedTransition X k ⊆ B := by
    intro f a
    by_contra v
    exact (mem_filter.mp a).2 (transition_of_errors f l.2.2 q.2 i.2.1 z.1 z.2.1 v)
  have n := (column_bounds l.1 l.2.2 (by norm_num : (0:ℝ) ≤ 2)).1
  rw [Real.rpow_two] at n
  have t := (badPrefix_bound X k (cols X 2) (startRank X) (1/2)).trans (g k h _ n _)
  have u : (B.card:ℝ) * (1/2) * L X ≤
      Fintype.card (Draw k (cols X 2)) * (70*16:ℝ) := by
    apply (mul_le_mul_of_nonneg_right t i.2.1.le).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [z.2.2]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card s)) i.2.1.le).trans
    (by linarith only [u])

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k X : ℕ} {b : Table} {δ κ : ℝ}

def ExactBand (X : ℕ) (b : Table) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 8 ≤ L X^δ →
    (∀ R ∈ (primes X).powersetCard (quota X), ∀ S ∈ (primes X).powersetCard (quota X),
      Agree b R S (cols X (1+δ)) →
      ∀ z ∈ cuts X, L X^δ * |count R z - count S z| ≤ 3/2 * quota X) ∧
    ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
      Agree b R S (cols X (1-δ)) ∧ ∃ z ∈ cuts X, |count R z - count S z| = quota X

theorem low_rank (l : 1 ≤ L X) (n : 1 ≤ size X) (d : δ ≤ 1) (v : 8 ≤ L X^δ) :
    8*(2:ℝ)^cols X (1-δ) ≤ size X * L X := by
  have u := (column_bounds l n (sub_nonneg.mpr d)).1
  have w : 0 < L X := zero_lt_one.trans_le l
  calc
    _ ≤ L X^δ * (size X * L X^(1-δ)) :=
      mul_le_mul v u (by positivity) (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add w,add_sub_cancel,Real.rpow_one]

theorem high_rank {G : ℝ} (p : 0 ≤ G) (l : 1 ≤ L X) (n : 1 ≤ size X)
    (q : (size X:ℝ) ≤ 2*L X*quota X) (d : 0 < δ)
    (s : 8*(2:ℝ)^cols X (1+δ) * G ≤ 3*(size X:ℝ)^2) :
    L X^δ * G ≤ 3/2 * quota X := by
  have t : 0 < size X := n
  have w : 0 < L X := zero_lt_one.trans_le l
  have u : size X * L X^(1+δ) ≤ 2*(2:ℝ)^cols X (1+δ) :=
    (column_bounds l n (by linarith : 0 ≤ 1+δ)).2.le
  rw [Real.rpow_add w,Real.rpow_one] at u
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*size X*L X by positivity)
  linarith only [s,mul_le_mul_of_nonneg_right u p,
    mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) (size X))]

theorem Transition.band (h : Transition X b) (l : 1 ≤ L X) (g : 0 < F X)
    (n : 1 ≤ size X) (a : quota X ≤ size X) (q : (size X:ℝ) ≤ 2*L X*quota X) :
    ExactBand X b := by
  intro δ p t v
  have j := columns_mono g.le
  have y := (h _ (j (by linarith : 1+δ ≤ 2))).1
  have i := (h _ (j (by linarith : 1-δ ≤ 2))).2 (low_rank l n t v)
  refine ⟨?_,gap_reached b _ _ a (cuts_ne X) i⟩
  intro R r S s w z m
  have u := gap_le r s w m
  exact (mul_le_mul_of_nonneg_left u
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le l) δ).le).trans
    (high_rank (Nat.cast_nonneg _) l n q p y)

def bandFailures (X k : ℕ) :=
  (univ : Finset (Draw k (cols X 2))).filter fun f => ¬ExactBand X (tested primeTable f)

theorem most_exact (p : exp (-2)/2 < κ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ k : ℕ, Eligible κ X k →
      (bandFailures X k).card * L X ≤
        2240 * (Fintype.card (Draw k (cols X 2)):ℝ) := by
  filter_upwards [most_transitions p,quota_factor,good_logs,n_scale,eventually_quota]
    with X u q g v a
  refine ⟨a.1,?_⟩
  intro k h
  have s : bandFailures X k ⊆ missedTransition X k := by
    intro f i
    exact mem_filter.mpr ⟨mem_univ _,fun t => (mem_filter.mp i).2
      (t.band v.1 g.2.2 v.2.2 (by omega) q)⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card s)) g.2.1.le).trans (u k h)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

abbrev Trial (T : Finset ℕ) (d : ℕ) := Fin d → T

variable {T : Finset ℕ} {d : ℕ} {e g : Edge}

def columnTable (f : Trial T d) : Table := fun q j =>
  if h : j < d then decide (jacobiSym ((f ⟨j,h⟩).val:ℤ) q = -1) else false

def colWeight (e : Edge) (p : ℕ) :=
  if decide (jacobiSym (p:ℤ) e.2 = -1) = decide (jacobiSym (p:ℤ) e.1 = -1)
  then (2:ℝ) else 0

def keptWeight (e : Edge) (f : Trial T d) :=
  if row (columnTable f) d e.2 = row (columnTable f) d e.1 then (2:ℝ)^d else 0

def edgeBias (T : Finset ℕ) (e : Edge) := sync T 1 e

def jointBias (T : Finset ℕ) (e g : Edge) := edgeBias T e + edgeBias T g + sync T (signsOf e) g

def trials (T : Finset ℕ) (d : ℕ) := (Fintype.card (Trial T d):ℝ)

theorem trials_eq (T : Finset ℕ) (d : ℕ) : trials T d = (T.card:ℝ)^d := by
  rw [trials,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]

theorem colWeight_eq (e : Edge) (p : ℕ) : colWeight e p = 1 + signsOf e p := by
  simp only [colWeight,signsOf,corr,columns]
  split_ifs <;> simp_all <;> norm_num

theorem kept_prod (e : Edge) (f : Trial T d) : keptWeight e f = ∏ i, colWeight e (f i).val := by
  simp only [keptWeight,colWeight,Fintype.prod_ite_zero,prod_const,card_univ,Fintype.card_fin,
    funext_iff (f := row (columnTable f) d e.2) (g := row (columnTable f) d e.1)]
  simp only [row,columnTable,Fin.isLt,dite_eq_left]

theorem sync_numerator (T : Finset ℕ) (w : Pattern) (e : Edge) :
    (T.card:ℝ) * sync T w e = ∑ p ∈ T, w p*signsOf e p := by
  by_cases t : T.card = 0
  · simp [card_eq_zero.mp t]
  exact mul_div_cancel₀ _ (by exact_mod_cast t)

theorem edgeBias_numerator (T : Finset ℕ) (e : Edge) :
    (T.card:ℝ) * edgeBias T e = ∑ p ∈ T, signsOf e p := by
  simp only [edgeBias,sync_numerator,Pi.one_apply,one_mul]

theorem column_sum (T : Finset ℕ) (e : Edge) :
    (∑ p : T, colWeight e p.val) = T.card * (1+edgeBias T e) := by
  change (∑ p ∈ T.attach, colWeight e p.val) = _
  rw [sum_attach T (colWeight e),mul_add,edgeBias_numerator]
  simp [colWeight_eq,sum_add_distrib]

theorem column_joint (T : Finset ℕ) (e g : Edge) :
    (∑ p : T, colWeight e p.val * colWeight g p.val) = T.card * (1+jointBias T e g) := by
  change (∑ p ∈ T.attach, colWeight e p.val * colWeight g p.val) = _
  rw [sum_attach T (fun p => colWeight e p * colWeight g p)]
  simp only [colWeight_eq,add_mul,one_mul,mul_add,mul_one,sum_add_distrib,sum_const,
    nsmul_eq_mul,jointBias,edgeBias_numerator,sync_numerator]
  ring

theorem kept_sum (T : Finset ℕ) (d : ℕ) (e : Edge) :
    (∑ f : Trial T d, keptWeight e f) = trials T d * (1+edgeBias T e)^d := by
  simp_rw [kept_prod]
  rw [← Fintype.prod_sum (fun _ : Fin d => fun p : T => colWeight e p.val)]
  simp only [column_sum,prod_const,card_univ,Fintype.card_fin,mul_pow,trials_eq]

theorem kept_joint (T : Finset ℕ) (d : ℕ) (e g : Edge) :
    (∑ f : Trial T d, keptWeight e f * keptWeight g f) =
      trials T d * (1+jointBias T e g)^d := by
  simp_rw [kept_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin d => fun p : T => colWeight e p.val * colWeight g p.val)]
  simp only [column_joint,prod_const,card_univ,Fintype.card_fin,mul_pow,trials_eq]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {l W x y z : ℝ} {d : ℕ}

theorem power_abs_gap (x : ℝ) (d : ℕ) :
    |(1+x)^d - 1| ≤ (1+|x|)^d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have a := (abs_add_le (1:ℝ) x).trans_eq (by rw [abs_one] : |(1:ℝ)|+|x| = 1+|x|)
    calc
      _ = |((1+x)^d-1)*(1+x) + x| := by congr 1;ring
      _ ≤ |((1+x)^d-1)*(1+x)| + |x| := abs_add_le _ _
      _ ≤ ((1+|x|)^d-1)*(1+|x|)+|x| := by
        rw [abs_mul]
        exact add_le_add_left (mul_le_mul ih a (abs_nonneg _) ((abs_nonneg _).trans ih)) _
      _ = _ := by ring

theorem power_exp_gap (x : ℝ) (d : ℕ) :
    |(1+x)^d - 1| ≤ exp (d*|x|)-1 := by
  rw [Real.exp_nat_mul]
  have e : 1+|x| ≤ exp |x| := by simpa [add_comm] using add_one_le_exp |x|
  exact (power_abs_gap x d).trans (sub_le_sub_right
    (pow_le_pow_left₀ (by positivity) e d) _)

theorem single_cost (u : (d:ℝ) ≤ 4*l) (a : |x| * W ≤ 1) :
    |(1+x)^d-1| ≤ biasCost l W x := by
  rw [biasCost,ite_eq_left a]
  refine (power_exp_gap x d).trans ?_
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem joint_cost (u : (d:ℝ) ≤ 4*l) (p : 0 ≤ l)
    (a : |x| *W ≤ 1) (b : |y| *W ≤ 1) (c : |z| *W ≤ 1) :
    |(1+(x+y+z))^d-1| ≤ biasCost l W x + biasCost l W y + biasCost l W z := by
  let M := max (max |x| |y|) |z|
  have h : |x+y+z| ≤ 6*M := by
    have v : |x| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have w : |y| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have q : |z| ≤ M := le_max_right _ _
    linarith [abs_add_le (x+y) z,abs_add_le x y,abs_nonneg z]
  have m : (d:ℝ)*|x+y+z| ≤ 24*l*M := by
    linarith only [mul_le_mul_of_nonneg_right u (abs_nonneg (x+y+z)),
      mul_le_mul_of_nonneg_left h p]
  have v := biasCost_nonneg p W x
  have w := biasCost_nonneg p W y
  have q := biasCost_nonneg p W z
  apply (power_exp_gap _ _).trans
  apply (sub_le_sub_right (exp_le_exp.mpr m) 1).trans
  unfold M
  rcases max_choice (max |x| |y|) |z| with i|i <;> rw [i]
  · rcases max_choice |x| |y| with j|j <;> rw [j]
    · rw [biasCost,ite_eq_left a]
      linarith only [w,q]
    · rw [show biasCost l W y = exp (24*l*|y|)-1 by rw [biasCost,ite_eq_left b]]
      linarith only [v,q]
  · rw [show biasCost l W z = exp (24*l*|z|)-1 by rw [biasCost,ite_eq_left c]]
    linarith only [v,w]

theorem power_rare (u : (d:ℝ) ≤ 4*l) (r : 0 < W) (a : |x| *W ≤ 1) :
    (1+x)^d ≤ exp (4*l/W) := by
  have z := (le_abs_self _).trans (power_exp_gap x d)
  have c : (d:ℝ)*|x| ≤ 4*l/W := (le_div_iff₀ r).mpr (by
    linarith only [u,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) d)])
  linarith only [z,exp_le_exp.mpr c]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T : Finset ℕ} {d : ℕ} {e g : Edge} {l W : ℝ}

def rareFee (l W : ℝ) (d : ℕ) (t : ℝ) :=
  if 1 < |t| *W then (2:ℝ)^d * exp (4*l/W) else 0

theorem trials_nonneg (T : Finset ℕ) (d : ℕ) : 0 ≤ trials T d := Nat.cast_nonneg _

theorem kept_range (e : Edge) (f : Trial T d) : 0 ≤ keptWeight e f ∧ keptWeight e f ≤ (2:ℝ)^d := by
  unfold keptWeight
  split <;> constructor <;> first | exact le_rfl | positivity

theorem kept_lower (u : (d:ℝ) ≤ 4*l) (a : |edgeBias T e| *W ≤ 1) :
    trials T d * (1-biasCost l W (edgeBias T e)) ≤ ∑ f : Trial T d, keptWeight e f := by
  rw [kept_sum]
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (single_cost u a)).1])
    (trials_nonneg T d)

theorem kept_upper (u : (d:ℝ) ≤ 4*l) (p : 0 ≤ l) (r : 0 < W)
    (a : |edgeBias T e| *W ≤ 1) (b : |edgeBias T g| *W ≤ 1) :
    (∑ f : Trial T d, keptWeight e f * keptWeight g f) ≤
      trials T d * (1 + (biasCost l W (edgeBias T e) + biasCost l W (edgeBias T g) +
        biasCost l W (sync T (signsOf e) g)) + rareFee l W d (sync T (signsOf e) g)) := by
  unfold rareFee
  split
  · have t : (∑ f : Trial T d, keptWeight e f * keptWeight g f) ≤
        (∑ f : Trial T d, keptWeight e f) * (2:ℝ)^d := by
      rw [sum_mul]
      exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (kept_range g f).2 (kept_range e f).1
    rw [kept_sum,mul_assoc] at t
    apply t.trans
    apply mul_le_mul_of_nonneg_left _ (trials_nonneg _ _)
    exact (mul_le_mul_of_nonneg_right (power_rare u r a) (by positivity : (0:ℝ) ≤ 2^d)).trans
      ((mul_comm _ _).le.trans (le_add_of_nonneg_left (by
        have h (t : ℝ) := biasCost_nonneg p W t
        exact add_nonneg zero_le_one (add_nonneg (add_nonneg (h _) (h _)) (h _)))))
  · rename_i h
    rw [kept_joint,jointBias,add_zero]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [(abs_le.mp (joint_cost u p a b (not_lt.mp h))).2]) (trials_nonneg _ _)

theorem trial_mixed (u : (d:ℝ) ≤ 4*l) (p : 0 ≤ l) (r : 0 < W)
    (a : |edgeBias T e| *W ≤ 1) (b : |edgeBias T g| *W ≤ 1) :
    (∑ f : Trial T d, (keptWeight e f-1)*(keptWeight g f-1)) ≤
      trials T d * (2*biasCost l W (edgeBias T e) + 2*biasCost l W (edgeBias T g) +
        biasCost l W (sync T (signsOf e) g) + rareFee l W d (sync T (signsOf e) g)) := by
  simp only [sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    show (Fintype.card (Trial T d):ℝ) = trials T d from rfl]
  linarith only [kept_upper u p r a b,kept_lower u a,kept_lower u b]

theorem PoolControl.exceptional {X : ℕ} {B : ℝ} {E : Edges}
    (v : PoolControl X T W B) (o : E ⊆ links (primes X)) (d : ℕ) (e : Edge) :
    (∑ g ∈ E, rareFee (L X) W d (sync T (signsOf e) g)) ≤ B * ((2:ℝ)^d * exp (4*L X/W)) := by
  simp only [rareFee,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card (filter_subset_filter _ o))).trans
      (v.rare (signsOf e) (fun _ _ => signs_sq _ _))) (by positivity)

theorem Pruned.unit {X : ℕ} {B : ℝ} {Q : Finset ℕ} (v : Pruned X T Q W B)
    {e : Edge} (i : e ∈ links Q) : |edgeBias T e| *W ≤ 1 := v.2.2 e i

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X d : ℕ} {T Q : Finset ℕ} {W B : ℝ} {E : Edges}

def directError (E : Edges) (f : Trial T d) :=
  (2:ℝ)^d*retained (row (columnTable f) d) E - E.card

theorem direct_sum (E : Edges) (f : Trial T d) :
    directError E f = ∑ e ∈ E, (keptWeight e f-1) := by
  simp only [directError,keptWeight,retained,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one]
  rw [mul_comm]

def boundedRare (X d : ℕ) (W B : ℝ) :=
  B * ((2:ℝ)^d * exp (4*L X/W)) ≤ (size X:ℝ)^2/W

theorem PoolControl.row_error (v : PoolControl X T W B) (m : boundedRare X d W B)
    (s : Pruned X T Q W B) (a : E ⊆ links Q) (u : (d:ℝ) ≤ 4*L X)
    (e : Edge) (i : e ∈ E) :
    (∑ g ∈ E, ∑ f : Trial T d, (keptWeight e f-1)*(keptWeight g f-1)) ≤
      trials T d * (E.card * (2*biasCost (L X) W (edgeBias T e)) + 220*(size X:ℝ)^2/W) := by
  have h := a.trans (links_mono s.1)
  have r := v.subcost h (signedOn.ones T)
  have t := v.subcost h (show signedOn T (signsOf e) from fun _ _ => signs_sq _ _)
  have x := (v.exceptional h d e).trans m
  apply (sum_le_sum (fun g j => trial_mixed u v.room.lp.le v.room.wp
    (s.unit (a i)) (s.unit (a j)))).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (trials_nonneg _ _)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,edgeBias]
  simp only [div_eq_mul_inv] at r t x ⊢
  linarith only [r,t,x]

theorem PoolControl.variance (v : PoolControl X T W B) (m : boundedRare X d W B)
    (s : Pruned X T Q W B) (a : E ⊆ links Q) (u : (d:ℝ) ≤ 4*L X) :
    (∑ f : Trial T d, (directError E f)^2) ≤
      trials T d * (366*(size X:ℝ)^4/W) := by
  have h := a.trans (links_mono s.1)
  have r := v.subcost h (signedOn.ones T)
  have i : (E.card:ℝ) ≤ (size X:ℝ)^2 := by
    exact_mod_cast (card_le_card h).trans (links_le (primes X))
  have b : (∑ f : Trial T d, (directError E f)^2) =
      ∑ e ∈ E, ∑ g ∈ E, ∑ f : Trial T d, (keptWeight e f-1)*(keptWeight g f-1) := by
    simp only [direct_sum,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [b]
  apply (sum_le_sum (fun e j => v.row_error m s a u e j)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (trials_nonneg _ _)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
  have p := v.room.wp
  have t := mul_le_mul_of_nonneg_right i (by positivity : 0 ≤ (size X:ℝ)^2/W)
  unfold edgeBias
  simp only [div_eq_mul_inv] at r t ⊢
  linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) E.card),t]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X d q r t : ℕ} {T Q A B : Finset ℕ} {W D : ℝ}

def linkCost (X : ℕ) (T : Finset ℕ) (W : ℝ) (q r : ℕ) :=
  biasCost (L X) W (edgeBias T (q,r))

theorem common_sign (T : Finset ℕ) (q r t : ℕ) :
    sync T (signsOf (q,r)) (q,t) = edgeBias T (r,t) := by
  rw [edgeBias,sync,sync]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  have v : columns p q ^ 2 = 1 := by unfold columns;split <;> norm_num
  simp only [signsOf,corr,Pi.one_apply,one_mul]
  linear_combination (columns p r * columns p t) * v

theorem diagonal_cost (v : PoolControl X T W D) (q : ℕ) : linkCost X T W q q = 0 := by
  have n : 0 < (T.card:ℝ) := by
    have a := v.room.lp
    have b := v.room.wp
    exact (by positivity : 0 < L X^2*W^6).trans_le v.room.many
  have i (p : ℕ) : signsOf (q,q) p = 1 := by
    rw [signsOf,corr]
    simp only [← sq]
    unfold columns
    split <;> norm_num
  have u : edgeBias T (q,q) = 1 := by
    simp [edgeBias,sync,i,div_self n.ne']
  rw [linkCost,u,biasCost,abs_one,one_mul,ite_eq_right (by linarith [v.room.wide] : ¬W ≤ 1)]

theorem linkCost_sum (v : PoolControl X T W D) (a : A ⊆ primes X) (b : B ⊆ primes X) :
    (∑ q ∈ A, ∑ r ∈ B, linkCost X T W q r) ≤ (size X:ℝ)^2 := by
  let E := (A ×ˢ B).filter fun e => e.1 ≠ e.2
  have h : E ⊆ links (primes X) := by
    intro e u
    obtain ⟨m,c⟩ := mem_filter.mp u
    exact mem_links.mpr ⟨a (mem_product.mp m).1,b (mem_product.mp m).2,c⟩
  rw [← sum_product' (f := fun q r => linkCost X T W q r)]
  apply le_trans (b := ∑ e ∈ E, linkCost X T W e.1 e.2)
  · apply le_of_eq
    symm
    exact sum_subset (filter_subset _ _) fun e u r => by
      have y : e.1 = e.2 := of_not_not (fun c => r (mem_filter.mpr ⟨u,c⟩))
      rw [y,diagonal_cost v]
  · apply (v.subcost h (signedOn.ones T)).trans
    rw [div_le_iff₀ v.room.wp,mul_comm (73:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [v.room.wide]) (sq_nonneg _)

theorem fan_joint (v : PoolControl X T W D) (u : (d:ℝ) ≤ 4*L X)
    (s : Pruned X T Q W D) (x : (q,r) ∈ links Q) (y : (q,t) ∈ links Q)
    (z : (r,t) ∈ links Q) :
    (∑ f : Trial T d, keptWeight (q,r) f * keptWeight (q,t) f) ≤
      trials T d * (1 + (linkCost X T W q r + linkCost X T W q t + linkCost X T W r t)) := by
  rw [kept_joint,jointBias,common_sign]
  exact mul_le_mul_of_nonneg_left (by
    unfold linkCost
    linarith only [(abs_le.mp (joint_cost u v.room.lp.le (s.unit x) (s.unit y) (s.unit z))).2])
    (trials_nonneg _ _)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X d q r : ℕ} {T Q A B : Finset ℕ} {W D : ℝ}

theorem trial_star (f : Trial T d) (q : ℕ) (B : Finset ℕ) :
    (∑ r ∈ B, keptWeight (q,r) f) =
      (2:ℝ)^d * freq (row (columnTable f) d) B (row (columnTable f) d q) := by
  simp only [keptWeight,← sum_filter,sum_const,nsmul_eq_mul,freq]
  ring

theorem fan_decompose (f : Trial T d) (q : ℕ) (B : Finset ℕ) :
    let n := freq (row (columnTable f) d) B (row (columnTable f) d q)
    ((2:ℝ)^d)^2 * ((n * (n-1):ℕ):ℝ) =
      ∑ r ∈ B, ∑ t ∈ B.erase r, keptWeight (q,r) f * keptWeight (q,t) f := by
  have a (r : ℕ) (i : r ∈ B) :
      (∑ t ∈ B.erase r, keptWeight (q,r) f * keptWeight (q,t) f) =
        (∑ t ∈ B, keptWeight (q,r) f * keptWeight (q,t) f) - (2:ℝ)^d * keptWeight (q,r) f := by
    rw [← add_sum_erase _ _ i]
    unfold keptWeight
    split <;> simp
  dsimp only
  rw [sum_congr rfl a,sum_sub_distrib,← mul_sum,← sum_mul_sum,trial_star]
  generalize freq (row (columnTable f) d) B (row (columnTable f) d q) = n
  rcases Nat.eq_zero_or_pos n with rfl|p
  · simp
  rw [Nat.cast_mul,Nat.cast_sub p,Nat.cast_one]
  ring

theorem direct_fan_sum (T A B : Finset ℕ) (d : ℕ) :
    (∑ f : Trial T d, ((2:ℝ)^d)^2 * fanCount (row (columnTable f) d) A B) =
      ∑ q ∈ A, ∑ r ∈ B, ∑ t ∈ B.erase r, ∑ f : Trial T d,
        keptWeight (q,r) f * keptWeight (q,t) f := by
  simp only [fan_fiber,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [fan_decompose]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_comm

def fanCost (X : ℕ) (T : Finset ℕ) (W : ℝ) (q r t : ℕ) :=
  1 + (linkCost X T W q r + linkCost X T W q t + linkCost X T W r t)

theorem fan_row_sum (v : PoolControl X T W D) (u : (d:ℝ) ≤ 4*L X)
    (s : Pruned X T Q W D) (a : A ⊆ Q) (b : B ⊆ Q) (z : Disjoint A B)
    (i : q ∈ A) (j : r ∈ B) :
    (∑ t ∈ B.erase r, ∑ f : Trial T d, keptWeight (q,r) f * keptWeight (q,t) f) ≤
      ∑ t ∈ B, trials T d * fanCost X T W q r t := by
  have h (t : ℕ) (k : t ∈ B) : (q,t) ∈ links Q :=
    mem_links.mpr ⟨a i,b k,fun (eq : q = t) => disjoint_left.mp z i (eq.symm ▸ k)⟩
  apply le_trans (b := ∑ t ∈ B.erase r, trials T d * fanCost X T W q r t)
  · refine sum_le_sum fun t k => ?_
    exact fan_joint v u s (h r j) (h t (mem_of_mem_erase k)) (mem_links.mpr
      ⟨b j,b (mem_of_mem_erase k),(ne_of_mem_erase k).symm⟩)
  · refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun t _ _ =>
      mul_nonneg (trials_nonneg T d) ?_)
    exact add_nonneg zero_le_one (add_nonneg (add_nonneg (biasCost_nonneg v.room.lp.le _ _)
      (biasCost_nonneg v.room.lp.le _ _)) (biasCost_nonneg v.room.lp.le _ _))

theorem fan_cost_sum (v : PoolControl X T W D) (a : A ⊆ primes X) (b : B ⊆ primes X) :
    (∑ q ∈ A, ∑ r ∈ B, ∑ t ∈ B, fanCost X T W q r t) ≤ 4*(size X:ℝ)^3 := by
  have h := linkCost_sum v a b
  have i := linkCost_sum v b b
  have y := Nat.cast_le (α := ℝ) |>.mpr (card_le_card a)
  have z := Nat.cast_le (α := ℝ) |>.mpr (card_le_card b)
  have w : (A.card:ℝ) * (B.card * (B.card:ℝ)) ≤ (size X:ℝ)^3 := by
    rw [← sq,show (size X:ℝ)^3 = size X * (size X:ℝ)^2 by ring]
    unfold size
    gcongr
  have c := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) B.card)).trans
    (mul_le_mul_of_nonneg_right z (sq_nonneg _))
  have t := (mul_le_mul_of_nonneg_left i (Nat.cast_nonneg (α := ℝ) A.card)).trans
    (mul_le_mul_of_nonneg_right y (sq_nonneg _))
  simp only [fanCost,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  unfold size at c t w ⊢
  linarith only [w,c,t]

theorem fan_total (v : PoolControl X T W D) (u : (d:ℝ) ≤ 4*L X)
    (s : Pruned X T Q W D) (a : A ⊆ Q) (b : B ⊆ Q) (z : Disjoint A B) :
    (∑ f : Trial T d, ((2:ℝ)^d)^2 * fanCount (row (columnTable f) d) A B) ≤
      trials T d * (4*(size X:ℝ)^3) := by
  rw [direct_fan_sum]
  apply (sum_le_sum fun q i => sum_le_sum fun r j => fan_row_sum v u s a b z i j).trans
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (fan_cost_sum v (a.trans s.1) (b.trans s.1)) (trials_nonneg T d)

theorem trial_extra (v : PoolControl X T W D) (u : (d:ℝ) ≤ 4*L X)
    (s : Pruned X T Q W D) (a : A ⊆ Q) (b : B ⊆ Q) (z : Disjoint A B) :
    (∑ f : Trial T d, ((2:ℝ)^d)^2 * extra (row (columnTable f) d) A B) ≤
      trials T d * (8*(size X:ℝ)^3) := by
  simp only [fan_extra,Nat.cast_add,mul_add,sum_add_distrib]
  linarith only [fan_total v u s a b z,fan_total v u s b a z.symm]

end
end GoldbachResearchTail.PF06.Balance
