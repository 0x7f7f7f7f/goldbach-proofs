import Conjectures.TriangleLogSaving.Pf06Tail.Part45

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k d : ℕ} {T P Q A R : Finset ℕ} {W B M : ℝ}

def EdgeBound (X k : ℕ) (M : ℝ) :=
  (edges (row primeTable k) (primes X) (primes X):ℝ) ≤ M

theorem batch_sub (k : ℕ) (a : A ⊆ P) (b : R ⊆ Q) :
    batch k A R ⊆ batch k P Q := filter_subset_filter _ (product_subset_product a b)

theorem EdgeBound.batch (u : EdgeBound X k M) (a : A ⊆ primes X) (b : R ⊆ primes X) :
    ((batch k A R).card:ℝ) ≤ M := by
  apply (Nat.cast_le.mpr (card_le_card (batch_sub k a b))).trans
  rw [batch_card]
  exact u

theorem EdgeBound.diagonal (u : EdgeBound X k M) (a : Q ⊆ primes X) :
    ((front k (links Q)).card:ℝ) ≤ M :=
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show links Q ⊆ Q ×ˢ Q
    from filter_subset _ _)))).trans (u.batch a a)

theorem continued_upper (a : Q ⊆ primes X) (k : ℕ) (f : Trial T d) :
    (2:ℝ)^d * peak (row (continued k f) (k+d)) (primes X) (cuts X) ≤
      (2:ℝ)^d*(primes X \ Q).card + (front k (links Q)).card +
        |directError (front k (links Q)) f| := by
  let g := row (continued k f) (k+d)
  obtain ⟨z,_,e⟩ := exists_mem_eq_sup _ (cuts_ne X) (cap g (primes X))
  have b : cap g Q z ≤ retained g (links Q) := by
    apply (cap_le_edges _ _ _).trans
    rw [← retained_product]
    exact card_le_card (filter_subset_filter _ (cut_links Q z))
  have y : (peak g (primes X) (cuts X):ℝ) ≤ retained g (links Q) + ((primes X \ Q).card:ℝ) := by
    unfold peak
    rw [e]
    exact_mod_cast (cap_delete g a z).trans (Nat.add_le_add_right b _)
  have t := le_abs_self (directError (front k (links Q)) f)
  rw [directError,retained_front] at t ⊢
  unfold g at y
  linarith only [mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (2:ℝ)^d),t]

theorem batch_cost (v : Conditioned X k T W B) (u : EdgeBound X k M)
    (z : pairScale X k ≤ M) (a : A ⊆ primes X) (b : R ⊆ primes X) :
    (∑ q ∈ A, ∑ r ∈ selected k R q, linkCost X T W q r) ≤ M := by
  let E := (batch k A R).filter fun e => e.1 ≠ e.2
  have p : E ⊆ batch k A R := filter_subset _ _
  have h : E ⊆ links (primes X) := by
    intro e i
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp (p i)).1
    exact mem_links.mpr ⟨a l,b r,(mem_filter.mp i).2⟩
  rw [← batch_sum k A R (fun q r => linkCost X T W q r)]
  apply le_trans (b := ∑ e ∈ E, linkCost X T W e.1 e.2)
  · apply le_of_eq
    symm
    exact sum_subset p fun e i j => by
      have t : e.1 = e.2 := of_not_not (fun y => j (mem_filter.mpr ⟨i,y⟩))
      rw [t,diagonal_cost v.toPoolControl]
  · have r := (Nat.cast_le.mpr (card_le_card p)).trans (u.batch a b)
    apply (v.short z h ((front_preserved k _).mono p) r (signedOn.ones T)).trans
    rw [div_le_iff₀ v.room.wp,mul_comm (73:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [v.room.wide]) ((Nat.cast_nonneg _).trans r)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {A R Q T : Finset ℕ} {X k : ℕ} {M B W U : ℝ}

def Limited (k : ℕ) (P : Finset ℕ) (U : ℝ) :=
  ∀ q : ℕ, ((selected k P q).card:ℝ) ≤ U

theorem Limited.mono (h : Limited k Q U) (a : A ⊆ Q) : Limited k A U :=
  fun q => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ a))).trans (h q)

theorem Limited.nonneg (h : Limited k Q U) : 0 ≤ U :=
  (Nat.cast_nonneg _).trans (h 0)

theorem selected_sum (k : ℕ) (A R : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ q ∈ A, ∑ r ∈ selected k R q, g q r) = ∑ r ∈ R, ∑ q ∈ selected k A r, g q r := by
  simp only [selected,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun q _ => by simp only [eq_comm (a := row primeTable k r)]

theorem first_fee (h : Limited k R U) (g : ℕ → ℕ → ℝ) (p : ∀ q r, 0 ≤ g q r)
    (s : (∑ q ∈ A, ∑ r ∈ selected k R q, g q r) ≤ M) :
    (∑ q ∈ A, ∑ r ∈ selected k R q, ∑ _ ∈ selected k R q, g q r) ≤ U*M := by
  apply le_trans _ (mul_le_mul_of_nonneg_left s h.nonneg)
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h q) (p q r)

theorem last_fee (h : Limited k A U) (g : ℕ → ℕ → ℝ) (p : ∀ q r, 0 ≤ g q r)
    (s : (∑ r ∈ R, ∑ t ∈ selected k R r, g r t) ≤ M) :
    (∑ q ∈ A, ∑ r ∈ selected k R q, ∑ t ∈ selected k R q, g r t) ≤ U*M := by
  rw [selected_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left s h.nonneg)
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  have v (q : ℕ) (j : q ∈ selected k A r) :
      ∑ t ∈ selected k R q, g r t = ∑ t ∈ selected k R r, g r t := by
    simp only [selected,(mem_filter.mp j).2]
  rw [sum_congr rfl v,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h r) (sum_nonneg fun t _ => p r t)

theorem selected_charge (v : Conditioned X k T W B) (u : EdgeBound X k M)
    (z : pairScale X k ≤ M) (a : A ⊆ primes X) (b : R ⊆ primes X)
    (l : Limited k A U) (r : Limited k R U) :
    (∑ q ∈ A, ∑ i ∈ selected k R q, ∑ t ∈ selected k R q, fanCost X T W q i t) ≤ 4*U*M := by
  let c := linkCost X T W
  have p (q i : ℕ) : 0 ≤ c q i := biasCost_nonneg v.room.lp.le _ _
  have x := batch_cost v u z a b
  have y := batch_cost v u z b b
  have h : (∑ q ∈ A, ∑ _ ∈ selected k R q, (1:ℝ)) ≤ M := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (batch_sum k A R (fun _ _ => (1:ℝ))).symm.le.trans (by
        simpa using u.batch a b : (∑ _ ∈ batch k A R, (1:ℝ)) ≤ M)
  have d := first_fee r (fun _ _ => (1:ℝ)) (fun _ _ => zero_le_one) h
  have f := first_fee r c p x
  have g := last_fee l c p y
  have m : (∑ q ∈ A, ∑ _ ∈ selected k R q, ∑ t ∈ selected k R q, c q t) ≤ U*M := by
    refine le_trans ?_ f
    exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
  simp only [fanCost,sum_add_distrib]
  unfold c at f g m
  linarith only [d,f,m,g]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k d : ℕ} {T Q A R : Finset ℕ} {U W B M : ℝ}

theorem continued_fan (k d : ℕ) (T A R : Finset ℕ) :
    (∑ f : Trial T d, ((2:ℝ)^d)^2 * fanCount (row (continued k f) (k+d)) A R) =
      ∑ q ∈ A, ∑ r ∈ selected k R q, ∑ t ∈ (selected k R q).erase r, ∑ f : Trial T d,
        keptWeight (q,r) f * keptWeight (q,t) f := by
  simp only [fan_fiber,selected_freq,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [fan_decompose]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Conditioned.fan (v : Conditioned X k T W B) (u : EdgeBound X k M)
    (g : LinkBudget X k d W B M) (s : Pruned X T Q W B)
    (a : A ⊆ Q) (b : R ⊆ Q) (z : Disjoint A R) (l : Limited k A U) (r : Limited k R U) :
    (∑ f : Trial T d, ((2:ℝ)^d)^2 * fanCount (row (continued k f) (k+d)) A R) ≤
      trials T d * (4*U*M) := by
  rw [continued_fan]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (selected_charge v u g.size (a.trans s.1) (b.trans s.1) l r) (trials_nonneg T d))
  rw [mul_sum]
  refine sum_le_sum fun q i => ?_
  have h : selected k R q ⊆ R := filter_subset _ _
  rw [mul_sum]
  refine sum_le_sum fun t j => ?_
  rw [mul_sum]
  exact fan_row_sum v.toPoolControl g.length s a (h.trans b) (z.mono_right h) i j

theorem Conditioned.extra (v : Conditioned X k T W B) (u : EdgeBound X k M)
    (g : LinkBudget X k d W B M) (s : Pruned X T Q W B)
    (a : A ⊆ Q) (b : R ⊆ Q) (z : Disjoint A R) (l : Limited k A U) (r : Limited k R U) :
    (∑ f : Trial T d, ((2:ℝ)^d)^2 * extra (row (continued k f) (k+d)) A R) ≤
      trials T d * (8*U*M) := by
  simp only [fan_extra,Nat.cast_add,mul_add,sum_add_distrib]
  linarith only [v.fan u g s a b z l r,v.fan u g s b a z.symm r l]

theorem Conditioned.mean {E : Edges} {H : ℝ} (v : Conditioned X k T W B)
    (m : LinkBudget X k d W B M) (s : Pruned X T Q W B) (a : E ⊆ links Q)
    (g : Preserved k E) (p : (E.card:ℝ) ≤ M) (r : 0 < H) (u : H^2 ≤ W) :
    (∑ f : Trial T d, |directError E f|) ≤ trials T d * (20*M/H) := by
  have w := sum_mul_sq_le_sq_mul_sq (univ : Finset (Trial T d)) (fun _ => (1:ℝ))
    (fun f => |directError E f|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at w
  have b := (Nat.cast_nonneg _).trans p
  have z := trials_nonneg T d
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (trials T d),mul_assoc]
  refine w.trans (mul_le_mul_of_nonneg_left ((v.variance m s a g p).trans ?_) z)
  apply mul_le_mul_of_nonneg_left _ z
  rw [div_pow,mul_pow]
  gcongr
  norm_num

end
end GoldbachResearchTail.PF06.Balance
