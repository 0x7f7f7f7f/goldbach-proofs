import Conjectures.TriangleLogSaving.Pf06Tail.Part46
import Conjectures.TriangleLogSaving.Pf06Tail.Part40
import Conjectures.TriangleLogSaving.Pf06Tail.Part44

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {P Q R T : Finset ℕ} {X k d z : ℕ} {D U B M W : ℝ}

theorem limit_rows (a : Q ⊆ P) (k : ℕ) (h : 0 ≤ U) :
    ∃ R ⊆ Q, Limited k R U ∧ ((Q \ R).card:ℝ)*U ≤ edges (row primeTable k) P P := by
  let g := row primeTable k
  let R := Q.filter fun q => (freq g P (g q):ℝ) ≤ U
  have b : R ⊆ Q := filter_subset _ _
  refine ⟨R,b,fun q => ?_,?_⟩
  · rcases (selected k R q).eq_empty_or_nonempty with i|⟨t,i⟩
    · simpa only [i,card_empty,Nat.cast_zero]
    · obtain ⟨j,e⟩ := mem_filter.mp i
      have u : (freq g P (g t):ℝ) ≤ U := (mem_filter.mp j).2
      change g t = g q at e
      rw [e] at u
      exact (Nat.cast_le.mpr (freq_mono g (b.trans a) (g q))).trans u
  · rw [edges_fiber,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ q ∈ Q \ R, (freq g P (g q):ℝ)) (sum_le_sum fun q i => ?_)
      (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans a) (by intros; positivity))
    obtain ⟨j,e⟩ := mem_sdiff.mp i
    exact le_of_not_ge fun t => e (mem_filter.mpr ⟨j,t⟩)

theorem Shape.edge (h : Shape X k D) : EdgeBound X k (D*pairScale X k) := by
  rw [EdgeBound,pairScale,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact h.pairs

def groupLimit (X k : ℕ) (D : ℝ) := D^3*(size X:ℝ)/(2:ℝ)^k

theorem trim_rows (h : Shape X k D) (i : 0 < size X) (s : Pruned X T Q W B)
    (e : B*D^2 ≤ size X) :
    ∃ R ⊆ Q, Limited k R (groupLimit X k D) ∧ ((primes X \ R).card:ℝ)*D^2 ≤ 2*size X := by
  have p : 0 < D := lt_of_lt_of_le one_pos h.positive
  obtain ⟨R,a,b,t⟩ := limit_rows s.1 k
    (show 0 ≤ groupLimit X k D by unfold groupLimit; positivity)
  refine ⟨R,a,b,?_⟩
  have w : ((Q \ R).card:ℝ)*D^2 ≤ size X := by
    have y : ((Q \ R).card:ℝ)*groupLimit X k D ≤ D*pairScale X k := t.trans h.edge
    rw [groupLimit,pairScale,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right
      (by positivity)] at y
    apply le_of_mul_le_mul_right _ (by positivity : 0 < D*(size X:ℝ))
    linarith only [y]
  have z : (primes X \ R).card = (primes X \ Q).card + (Q \ R).card := by
    rw [card_sdiff_of_subset (a.trans s.1),card_sdiff_of_subset s.1,card_sdiff_of_subset a]
    have := card_le_card s.1
    have := card_le_card a
    omega
  rw [z,Nat.cast_add,add_mul]
  linarith only [w,(mul_le_mul_of_nonneg_right s.2.1 (sq_nonneg D)).trans e]

theorem cut_survives (h : Shape X k D) (l : 8 ≤ D) (a : R ⊆ primes X)
    (t : ((primes X \ R).card:ℝ)*D^2 ≤ 2*size X) :
    ∃ z ∈ cuts X, D*pairScale X k ≤ 4*D^3*((batch k (lo R z) (hi R z)).card:ℝ) := by
  obtain ⟨z,i,e⟩ := exists_mem_eq_sup _ (cuts_ne X) (cap (row primeTable k) (primes X))
  have u := h.across
  rw [capacity,peak,e] at u
  have v : (size X:ℝ) ≤ 2*D*cap (row primeTable k) R z := by
    have w : (cap (row primeTable k) (primes X) z:ℝ) ≤
        cap (row primeTable k) R z + ((primes X \ R).card:ℝ) := by
      exact_mod_cast cap_delete _ a z
    have p : 4 ≤ D := by linarith
    have y := mul_le_mul_of_nonneg_left p
      (by positivity : 0 ≤ D*((primes X \ R).card:ℝ))
    linarith only [u,t,y,mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ D)]
  refine ⟨z,i,?_⟩
  rw [batch_card,pairScale,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have g := pow_le_pow_left₀ (Nat.cast_nonneg _) v 2
  rw [mul_pow] at g
  have p := g.trans (mul_le_mul_of_nonneg_left
    (cross_square (row primeTable k) R z) (sq_nonneg (2*D)))
  linarith only [mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ D)]

theorem continued_lower (a : R ⊆ primes X) (i : z ∈ cuts X) (k : ℕ) (f : Trial T d) :
    ((batch k (lo R z) (hi R z)).card:ℝ) ≤
      (2:ℝ)^d * peak (row (continued k f) (k+d)) (primes X) (cuts X) +
      |directError (batch k (lo R z) (hi R z)) f| +
      (2:ℝ)^d * extra (row (continued k f) (k+d)) (lo R z) (hi R z) := by
  let g := row (continued k f) (k+d)
  have b : cap g R z ≤ peak g (primes X) (cuts X) :=
    (cap_subset g a z).trans (le_sup (f := cap g (primes X)) i)
  have y : (edges g (lo R z) (hi R z):ℝ) ≤ peak g (primes X) (cuts X) +
      (extra g (lo R z) (hi R z):ℝ) := by
    have := edges_le_cap_extra g R z
    exact_mod_cast (by omega : edges g (lo R z) (hi R z) ≤ peak g (primes X) (cuts X) +
      extra g (lo R z) (hi R z))
  have w := neg_le_abs (directError (batch k (lo R z) (hi R z)) f)
  rw [directError,continued_edges] at w ⊢
  unfold g at y
  linarith only [w,mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (2:ℝ)^d)]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k d : ℕ} {D W B η : ℝ} {T Q : Finset ℕ}

structure TailScale (X k d : ℕ) (W B D : ℝ) : Prop where
  npos : 0 < size X
  wide : 8 ≤ D
  small : (D^6)^2 ≤ W
  loss : B*D^2 ≤ size X
  cost : (2:ℝ)^d*B ≤ D*pairScale X k
  sparse : groupLimit X k D * D^6 ≤ (2:ℝ)^d
  budget : LinkBudget X k d W B (D*pairScale X k)

theorem tail_scale (h : 8 ≤ D) (p : 0 < size X) (u : D^12 ≤ W) (l : 1 ≤ L X)
    (b : 0 ≤ B) (e : B*L X^2*W*exp (4*L X/W) ≤ size X) (v : (d:ℝ) ≤ 4*L X)
    (i : (size X:ℝ)*D^12 ≤ 2*(2:ℝ)^(k+d))
    (r : (2:ℝ)^(k+d) ≤ (size X:ℝ)*L X^2) : TailScale X k d W B D := by
  have a : 1 ≤ D := by linarith
  have y : 1 ≤ W := (one_le_pow₀ a).trans u
  have g : 1 ≤ exp (4*L X/W) := Real.one_le_exp_iff.mpr (by positivity)
  have j : pairScale X k ≤ D*pairScale X k :=
    le_mul_of_one_le_left (by unfold pairScale; positivity) a
  have m : B*((2:ℝ)^d*exp (4*L X/W)) ≤ pairScale X k/W := by
    rw [pairScale,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    rw [pow_add] at r
    have t := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ B*W*exp (4*L X/W))
    linarith only [t,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (size X))]
  refine ⟨p,h,by rw [← pow_mul]; exact u,?_,?_,?_,j,v,
    m.trans (div_le_div_of_nonneg_right j (by positivity))⟩
  · have f : D^2 ≤ W := (pow_le_pow_right₀ a (by decide : 2 ≤ 12)).trans u
    refine le_trans (b := B*W) (by gcongr) (le_trans ?_ e)
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right b (one_le_pow₀ l))
      (by positivity : 0 ≤ W)).trans (le_mul_of_one_le_right (by positivity) g)
  · rw [mul_comm]
    refine le_trans (b := B*((2:ℝ)^d*exp (4*L X/W))) ?_ ?_
    · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) g) b
    · exact m.trans ((div_le_self (by unfold pairScale; positivity) y).trans j)
  · rw [groupLimit,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have q : 2*D^9 ≤ D^12 := by
      rw [show (12:ℕ)=3+9 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by linarith : (2:ℝ) ≤ D) (le_self_pow₀ a (by decide : 3 ≠ 0))) (by positivity)
    rw [pow_add] at i
    linarith only [i,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) (size X))]

theorem tail_scales (p : 0 < η) (a₀ : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ k d : ℕ, cols X (1/2) ≤ k+d → k+d ≤ cols X 2 →
      TailScale X k d (saving (columnPower η) X) ((X:ℝ)^(1-columnPower η)) (F X^17) := by
  have a : columnPower η ≤ 1 := by linarith [columnPower_small p]
  filter_upwards [n_scale,F_top.eventually (eventually_ge_atTop 8),logdom 408,
    power_over_log (columnPower_pos p) 204 1,absorbed (columnPower_pos p) a,samples]
    with X q i l u e g
  intro k d t j
  have y : 1 ≤ F X := by linarith
  have b := (column_bounds q.1 q.2.2 (by norm_num : (0:ℝ) ≤ 2)).1
  rw [Real.rpow_two] at b
  have r := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) j).trans b
  have v := (Nat.cast_le (α := ℝ) |>.mpr ((Nat.le_add_left d k).trans j)).trans
    (g 2 (by norm_num) le_rfl).right
  have w : 8 ≤ F X^17 := i.trans (le_self_pow₀ y (by decide : 17 ≠ 0))
  rw [one_mul] at u
  refine tail_scale w q.2.2 (by rw [← pow_mul]; exact u) q.1 (by positivity) e v ?_ r
  have s := (column_bounds q.1 q.2.2 (by norm_num : (0:ℝ) ≤ 1/2)).2
  apply le_trans _ (s.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) t) (by norm_num)))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by exact zero_le_one.trans q.1),
    ← pow_mul,← pow_mul]
  exact l

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k d z : ℕ} {D W B η : ℝ} {T Q R : Finset ℕ}

def tailFee (k : ℕ) (Q R : Finset ℕ) (z : ℕ) (f : Trial T d) :=
  |directError (front k (links Q)) f| +
  |directError (batch k (lo R z) (hi R z)) f| +
  (2:ℝ)^d * extra (row (continued k f) (k+d)) (lo R z) (hi R z)

theorem fee_pos (k : ℕ) (Q R : Finset ℕ) (z : ℕ) (f : Trial T d) :
    0 ≤ tailFee k Q R z f := by unfold tailFee; positivity

theorem fee_mean (v : Conditioned X k T W B) (h : Shape X k D)
    (u : TailScale X k d W B D) (s : Pruned X T Q W B) (a : R ⊆ Q)
    (b : Limited k R (groupLimit X k D)) (z : ℕ) :
    (∑ f : Trial T d, tailFee k Q R z f) ≤ trials T d * (48*(D*pairScale X k)/D^6) := by
  have p : 0 < D := by linarith [u.wide]
  have j : lo R z ⊆ R := filter_subset _ _
  have l : hi R z ⊆ R := filter_subset _ _
  have t := j.trans a
  have e := l.trans a
  have c := v.mean u.budget s (filter_subset _ _) (front_preserved k _)
    (h.edge.diagonal s.1) (by positivity) u.small
  have y := v.mean u.budget s (batch_links k t e (cut_disjoint R z))
    (front_preserved k _) (h.edge.batch (t.trans s.1) (e.trans s.1)) (by positivity) u.small
  have g := v.extra h.edge u.budget s t e (cut_disjoint R z) (b.mono j) (b.mono l)
  have w : (∑ f : Trial T d, (2:ℝ)^d * extra (row (continued k f) (k+d)) (lo R z) (hi R z))
      ≤ trials T d * (8*(D*pairScale X k)/D^6) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
    rw [mul_sum]
    simp_rw [← mul_assoc,← sq]
    apply g.trans
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have q := trials_nonneg T d
    have r : 0 ≤ D*pairScale X k := by unfold pairScale; positivity
    linarith only [mul_le_mul_of_nonneg_right u.sparse (show 0 ≤ trials T d*(D*pairScale X k)
      from mul_nonneg q r)]
  simp only [tailFee,sum_add_distrib]
  refine (add_le_add (add_le_add c y) w).trans_eq ?_
  ring

def PeakRange (X j : ℕ) (D : ℝ) (b : Table) : Prop :=
  let y := (2:ℝ)^j * peak (row b j) (primes X) (cuts X)
  y ≤ 3*D*(size X:ℝ)^2 ∧ (size X:ℝ)^2 ≤ 8*D^2*y

theorem fee_suffices (h : Shape X k D) (u : TailScale X k d W B D) (s : Pruned X T Q W B)
    (a : R ⊆ Q) (i : z ∈ cuts X) (q : D*pairScale X k ≤ 4*D^3*((batch k (lo R z) (hi R z)).card:ℝ))
    (f : Trial T d) (j : 8*D^3*tailFee k Q R z f ≤ D*pairScale X k) :
    PeakRange X (k+d) D (continued k f) := by
  have p : 1 ≤ D := h.positive
  have m := continued_upper s.1 k f
  have r := continued_lower (a.trans s.1) i k f
  have b := (mul_le_mul_of_nonneg_left s.2.1 (by positivity : 0 ≤ (2:ℝ)^d)).trans u.cost
  have l := h.edge.diagonal s.1
  have y : tailFee k Q R z f ≤ D*pairScale X k := by
    have w : 1 ≤ 8*D^3 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p)
    exact (le_mul_of_one_le_left (fee_pos _ _ _ _ _) w).trans j
  unfold tailFee at y j
  have t := abs_nonneg (directError (front k (links Q)) f)
  unfold PeakRange
  dsimp only
  rw [pow_add]
  constructor
  · have g := abs_nonneg (directError (batch k (lo R z) (hi R z)) f)
    have w : (2:ℝ)^d * peak (row (continued k f) (k+d)) (primes X) (cuts X) ≤
        3*(D*pairScale X k) := by
      have a' : 0 ≤ (2:ℝ)^d * extra (row (continued k f) (k+d)) (lo R z) (hi R z) := by positivity
      linarith only [g,y,a',m,b,l]
    rw [pairScale,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)] at w
    linarith only [w]
  · have g : D*pairScale X k ≤
        8*D^3*((2:ℝ)^d * peak (row (continued k f) (k+d)) (primes X) (cuts X)) := by
      linarith only [q,j,mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ D^3),
        mul_nonneg (by positivity : 0 ≤ D^3) t]
    rw [pairScale,← mul_div_assoc,div_le_iff₀ (by positivity)] at g
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le p)
    linarith only [g]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k d l j : ℕ} {D W B : ℝ} {T : Finset ℕ}

def tailMiss (X k j : ℕ) (D : ℝ) (f : Trial T d) : ℝ :=
  if PeakRange X j D (continued k f) then 0 else 1

theorem miss_pos (X k j : ℕ) (D : ℝ) (f : Trial T d) : 0 ≤ tailMiss X k j D f := by
  unfold tailMiss
  split <;> norm_num

theorem miss_mean (v : Conditioned X k T W B) (h : Shape X k D)
    (u : TailScale X k d W B D) :
    (∑ f : Trial T d, tailMiss X k (k+d) D f)*D^3 ≤ trials T d * 384 := by
  obtain ⟨Q,s⟩ := v.prune
  obtain ⟨R,a,b,t⟩ := trim_rows h u.npos s u.loss
  obtain ⟨z,i,q⟩ := cut_survives h u.wide (a.trans s.1) t
  have p : 0 < D := zero_lt_one.trans_le h.positive
  have g := u.npos
  have m : 0 < D*pairScale X k := by unfold pairScale; positivity
  have w (f : Trial T d) : tailMiss X k (k+d) D f * (D*pairScale X k) ≤ 8*D^3*tailFee k Q R z f := by
    unfold tailMiss
    split
    · rw [zero_mul]
      exact mul_nonneg (by positivity) (fee_pos _ _ _ _ _)
    · rename_i e
      rw [one_mul]
      exact le_of_not_ge fun j => e (fee_suffices h u s a i q f j)
  have y := sum_le_sum (s := univ) fun f _ => w f
  rw [← sum_mul,← mul_sum] at y
  have r := fee_mean v h u s a b z
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at r
  apply le_of_mul_le_mul_right _ m
  apply le_of_mul_le_mul_right _ (by positivity : 0 < D^3)
  linarith only [mul_le_mul_of_nonneg_right y (show 0 ≤ D^6 by positivity),
    mul_le_mul_of_nonneg_right r (show 0 ≤ D^3 by positivity)]

theorem miss_initial (f : Trial T d) (g : Trial T l) (X k : ℕ) (D : ℝ) :
    tailMiss X k (k+d) D (Fin.append f g) = tailMiss X k (k+d) D f := by
  have h : row (continued k (Fin.append f g)) (k+d) = row (continued k f) (k+d) := by
    funext q j
    simp only [row,continued]
    split
    · rfl
    · have c : j.val-k < d := by omega
      have e : j.val-k < d+l := by omega
      simp only [columnTable,dite_eq_left c,dite_eq_left e]
      rw [show Fin.append f g ⟨j.val-k,e⟩ = f ⟨j.val-k,c⟩ from Fin.append_left _ _ ⟨j.val-k,c⟩]
  simp only [tailMiss,PeakRange,h]
  split
  · rename_i e
    exact (ite_eq_left e).symm
  · rename_i e
    exact (ite_eq_right e).symm

theorem miss_lift (w : d ≤ l) (v : Conditioned X k T W B) (h : Shape X k D)
    (u : TailScale X k d W B D) :
    (∑ f : Trial T l, tailMiss X k (k+d) D f)*D^3 ≤ trials T l * 384 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le w
  let i : (Trial T d × Trial T j) ≃ Trial T (d+j) := Fin.appendEquiv d j
  rw [← i.sum_comp (tailMiss X k (k+d) D),Fintype.sum_prod_type_right]
  calc
    _ = (∑ _ : Trial T j, ∑ f : Trial T d, tailMiss X k (k+d) D f)*D^3 :=
      congrArg (· *D^3) (sum_congr rfl fun g _ => sum_congr rfl fun f _ => miss_initial f g X k D)
    _ ≤ ∑ _ : Trial T j, trials T d * 384 := by
      rw [sum_mul]
      exact sum_le_sum fun _ _ => miss_mean v h u
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,show (Fintype.card (Trial T j):ℝ) = trials T j from rfl,
        trials_eq,trials_eq,trials_eq,pow_add]
      ring

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k : ℕ} {T : Finset ℕ} {W B : ℝ}

def tailRanks (X : ℕ) := Icc (cols X (1/2)) (cols X 2)
def tailLength (X k : ℕ) := cols X 2-k

def tailFailures (X k : ℕ) (T : Finset ℕ) :=
  (freshTrials T (tailLength X k)).filter fun f =>
    ¬∀ j ∈ tailRanks X, PeakRange X j (F X^17) (continued k f)

theorem tail_card : ∀ᶠ X : ℕ in atTop, ((tailRanks X).card:ℝ) ≤ 8*F X := by
  filter_upwards [F_top.eventually (eventually_ge_atTop 1),n_scale] with X u b
  have p : 0 < log 2 := by linarith [log_two_gt_d9]
  have v : 0 ≤ log (size X) := log_nonneg (by exact_mod_cast b.2.2)
  have s : ((cols X 2:ℝ)) ≤ (log (size X)+2*F X)/log 2 :=
    Nat.floor_le (a := (log (size X)+2*F X)/log 2) (div_nonneg (by linarith) p.le)
  have t : (log (size X)+1/2*F X)/log 2 < (cols X (1/2):ℝ)+1 := Nat.lt_floor_add_one _
  have y := columns_mono (zero_le_one.trans u) (show (1:ℝ)/2 ≤ 2 by norm_num)
  rw [tailRanks,Nat.card_Icc,Nat.cast_sub (y.trans (Nat.le_succ _)),Nat.cast_succ]
  apply le_of_mul_le_mul_right _ p
  linarith only [(le_div_iff₀ p).mp s,(div_lt_iff₀ p).mp t,
    mul_le_mul_of_nonneg_right log_two_gt_d9.le (by linarith : 0 ≤ F X),log_two_lt_d9,u]

theorem tail_total (v : Conditioned X k T W B) (h : Shape X k (F X^17))
    (c : k ≤ cols X (1/2)) (p : 0 < F X)
    (e : ((tailRanks X).card:ℝ) ≤ 8*F X)
    (u : ∀ d : ℕ, cols X (1/2) ≤ k+d → k+d ≤ cols X 2 → TailScale X k d W B (F X^17)) :
    (∑ f : Trial T (tailLength X k), ∑ j ∈ tailRanks X, tailMiss X k j (F X^17) f)*F X^50 ≤
    trials T (tailLength X k)*3072 := by
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,← pow_succ,show F X^51 = (F X^17)^3 by rw [← pow_mul],sum_comm,sum_mul]
  apply le_trans (b := ∑ _ ∈ tailRanks X, trials T (tailLength X k)*384)
  · refine sum_le_sum fun j i => ?_
    obtain ⟨x,y⟩ := mem_Icc.mp i
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (c.trans x)
    exact miss_lift (by unfold tailLength;omega) v h (u d x y)
  · rw [sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right e (trials_nonneg T (tailLength X k))]

theorem tail_together (v : Conditioned X k T W B) (h : Shape X k (F X^17))
    (c : k ≤ cols X (1/2)) (p : 0 < F X)
    (e : ((tailRanks X).card:ℝ) ≤ 8*F X) (r : (cols X 2:ℝ) ≤ 4*L X)
    (u : ∀ d : ℕ, cols X (1/2) ≤ k+d → k+d ≤ cols X 2 → TailScale X k d W B (F X^17)) :
    0 < (freshTrials T (tailLength X k)).card ∧
    (tailFailures X k T).card * F X^50 ≤ (freshTrials T (tailLength X k)).card * (6144:ℝ) := by
  have l : (tailLength X k:ℝ) ≤ 4*L X :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans r
  obtain ⟨z,w⟩ := v.room.fresh l
  have t := tail_total v h c p e u
  have b : ((tailFailures X k T).card:ℝ) ≤
      ∑ f : Trial T (tailLength X k), ∑ j ∈ tailRanks X, tailMiss X k j (F X^17) f := by
    rw [← mul_one ((tailFailures X k T).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ f ∈ tailFailures X k T, ∑ j ∈ tailRanks X, tailMiss X k j (F X^17) f)
      (sum_le_sum fun f i => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun f _ _ => sum_nonneg fun j _ => miss_pos _ _ _ _ _))
    have m := (mem_filter.mp i).2
    push Not at m
    obtain ⟨j,g,q⟩ := m
    have y := single_le_sum (f := fun j => tailMiss X k j (F X^17) f) (fun j _ => miss_pos _ _ _ _ _) g
    simpa only [tailMiss,ite_eq_right q] using y
  refine ⟨?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < (freshTrials T (tailLength X k)).card by linarith only [z,w])
  · linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ F X^50 by positivity),t,w]

theorem most_tails {c η : ℝ} (p : 0 < η) (a : η ≤ 1) (b : c < 2/log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → k*F X ≤ c*L X*triple X →
      let T := suffixPool η X k
      0 < (freshTrials T (tailLength X k)).card ∧
      (tailFailures X k T).card * F X^50 ≤ (freshTrials T (tailLength X k)).card * (6144:ℝ) := by
  filter_upwards [suffix_control p a b,prefix_shape b,flexible_range b,critical_size,height_eventually,
    good_logs,tail_card,samples,tail_scales p a] with X v h q g y u e s w
  intro k i z
  have t : k ≤ cols X (1/2) := by
    exact_mod_cast (show (k:ℝ) ≤ cols X (1/2) from (y.limits (q k z)).1.trans (g _ (by norm_num)))
  exact tail_together (v k z) (h k i z) t u.2.2 e (s 2 (by norm_num) le_rfl).right (w k)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X : ℕ} {D δ c η : ℝ} {b : Table}

def ControlledBand (X : ℕ) (D : ℝ) (b : Table) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 8*D^2 ≤ L X^δ →
    (∀ R ∈ (primes X).powersetCard (quota X), ∀ S ∈ (primes X).powersetCard (quota X),
      Agree b R S (cols X (1+δ)) →
      ∀ z ∈ cuts X, L X^δ * |count R z - count S z| ≤ 12*D * quota X) ∧
    ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
      Agree b R S (cols X (1-δ)) ∧ ∃ z ∈ cuts X, |count R z - count S z| = quota X

theorem peak_high (p : 0 < D) (l : 1 ≤ L X) (n : 1 ≤ size X)
    (q : (size X:ℝ) ≤ 2*L X*quota X) (d : 0 < δ) (s : PeakRange X (cols X (1+δ)) D b) :
    L X^δ * peak (row b (cols X (1+δ))) (primes X) (cuts X) ≤ 12*D * quota X := by
  have t : 0 < size X := n
  have w : 0 < L X := zero_lt_one.trans_le l
  have u : size X * L X^(1+δ) ≤ 2*(2:ℝ)^cols X (1+δ) :=
    (column_bounds l n (by linarith : 0 ≤ 1+δ)).2.le
  rw [Real.rpow_add w,Real.rpow_one] at u
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < size X*L X by positivity)
  linarith only [s.1,mul_le_mul_of_nonneg_right u
    (Nat.cast_nonneg (α := ℝ) (peak (row b (cols X (1+δ))) (primes X) (cuts X))),
    mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ D*size X)]

theorem peak_low (p : 0 < D) (l : 1 ≤ L X) (n : 1 ≤ size X) (a : 2*quota X ≤ size X)
    (d : δ ≤ 1) (w : 8*D^2 ≤ L X^δ) (s : PeakRange X (cols X (1-δ)) D b) :
    quota X ≤ maximumGap b (primes X) (cuts X) (quota X) (cols X (1-δ)) := by
  have y := (column_bounds l n (sub_nonneg.mpr d)).1
  have e := zero_lt_one.trans_le l
  have h : 8*D^2*(2:ℝ)^cols X (1-δ) ≤ size X * L X := by
    calc
      _ ≤ L X^δ * (size X * L X^(1-δ)) := mul_le_mul w y (by positivity) (by positivity)
      _ = _ := by rw [mul_left_comm,← Real.rpow_add e,add_sub_cancel,Real.rpow_one]
  have g : (quota X:ℝ) * L X ≤ size X := (le_div_iff₀ e).mp (Nat.floor_le (by positivity))
  have m : 8*D^2*(2:ℝ)^cols X (1-δ)*quota X ≤ (size X:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (by
      rw [mul_assoc,sq,mul_comm (L X)]
      exact mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
  have r := m.trans s.2
  rw [← mul_assoc] at r
  exact le_min (le_min le_rfl (by unfold size at a;omega)) (Nat.cast_le.mp
    (le_of_mul_le_mul_left r (by positivity)))

theorem controlled_band (p : 0 < D) (l : 1 ≤ L X) (g : 0 < F X)
    (n : 1 ≤ size X) (a : 2*quota X ≤ size X) (q : (size X:ℝ) ≤ 2*L X*quota X)
    (v : 8*D^2 ≤ L X^((1:ℝ)/2)) (s : ∀ j ∈ tailRanks X, PeakRange X j D b) :
    ControlledBand X D b := by
  intro δ d t w
  have y := columns_mono g.le
  have r := peak_high p l n q d (b := b) (s _ (mem_Icc.mpr
    ⟨y (by linarith : 1/2 ≤ 1+δ),y (by linarith : 1+δ ≤ 2)⟩))
  have m : quota X ≤ (primes X).card := by change quota X ≤ size X; omega
  refine ⟨?_,gap_reached b _ _ m (cuts_ne X) ?_⟩
  · intro R i S j u z h
    apply le_trans _ r
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le l) _).le
    exact (gap_le i j u h).trans (Nat.cast_le.mpr (min_le_right _ _))
  · let γ := min δ (1/2)
    have e : 8*D^2 ≤ L X^γ := by
      rcases min_choice δ (1/2) with u|u <;> unfold γ <;> rw [u] <;> assumption
    have i : γ ≤ 1/2 := min_le_right _ _
    have z : γ ≤ δ := min_le_left _ _
    have j : 0 < γ := lt_min d (by norm_num)
    apply le_trans _ (maximum_antitone _ _ _ m (cuts_ne X) (y (by linarith : 1-δ ≤ 1-γ)))
    exact peak_low p l n a (by linarith) e (s _ (mem_Icc.mpr
      ⟨y (by linarith : 1/2 ≤ 1-γ),y (by linarith : 1-γ ≤ 2)⟩))

def failedTails (X k : ℕ) (T : Finset ℕ) :=
  (freshTrials T (tailLength X k)).filter fun f => ¬ControlledBand X (F X^17) (continued k f)

theorem continued_band (p : 0 < η) (a : η ≤ 1) (b : c < 2/log 2) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
    ∀ k : ℕ, 0 < k → k*F X ≤ c*L X*triple X →
      let T := suffixPool η X k
      0 < (freshTrials T (tailLength X k)).card ∧
      (failedTails X k T).card * F X^50 ≤ (freshTrials T (tailLength X k)).card * (6144:ℝ) := by
  filter_upwards [most_tails p a b,n_scale,quota_factor,eventually_quota,good_logs,
    F_top.eventually (eventually_ge_atTop 8),logdom 70] with X w g q u h v y
  have t : 8*(F X^17)^2 ≤ L X^((1:ℝ)/2) := by
    have i := h.2.2
    rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) h.2.1.le]
    calc
      _ ≤ (F X*(F X^17)^2)^2 := by gcongr
      _ = F X^70 := by ring
      _ ≤ L X := y
  refine ⟨u.1,?_⟩
  intro k j z
  let T := suffixPool η X k
  have m : failedTails X k T ⊆ tailFailures X k T := by
    intro f i
    obtain ⟨r,e⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨r,fun s => e
      (controlled_band (pow_pos h.2.2 _) g.1 h.2.2 g.2.2 u.2 q t s)⟩
  obtain ⟨i,e⟩ := w k j z
  exact ⟨i,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card m))
    (by positivity : 0 ≤ F X^50)).trans e⟩

theorem almost_continued (p : 0 < η) (a : η ≤ 1) (b : c < 2/log 2) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
    ∀ k : ℕ, 0 < k → k*F X ≤ c*L X*triple X →
      let T := suffixPool η X k
      ((failedTails X k T).card:ℝ) < (freshTrials T (tailLength X k)).card * ε := by
  filter_upwards [continued_band p a b,F_top.eventually (eventually_gt_atTop (6144/ε)),
    F_top.eventually (eventually_ge_atTop 1)] with X g i t
  refine ⟨g.1,?_⟩
  intro k j z
  obtain ⟨v,r⟩ := g.2 k j z
  have u := (div_lt_iff₀ h).mp (i.trans_le (le_self_pow₀ t (by decide : 50 ≠ 0)))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ F X^50)
  exact r.trans_lt (by rw [mul_assoc,mul_comm ε];gcongr)

end
end GoldbachResearchTail.PF06.Balance
