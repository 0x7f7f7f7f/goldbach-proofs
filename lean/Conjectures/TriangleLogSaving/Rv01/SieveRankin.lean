import Conjectures.TriangleLogSaving.Rv01.SieveWeights

noncomputable section
namespace TriangleRv01.Sieve
open Finset Real PrimeRows
open scoped Classical
variable {c : Case} {s : Finset ℕ} {p l n m K : ℕ}

/-- Removing a multiple of a fixed prime, without extending the integer range. -/
lemma multiples {E : Type} [AddCommMonoid E] (K : ℕ) (hl : 0 < l) (f : ℕ → E) :
    (∑ n ∈ (Icc 1 K).filter (l ∣ ·), f n) =
    ∑ m ∈ Icc 1 (K/l), f (l*m) := by
  symm
  refine sum_bij (fun m _ => l*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl h1,
      (Nat.le_div_iff_mul_le hl).mp h2 |>.trans_eq' (Nat.mul_comm _ _)⟩,dvd_mul_right _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hl he
  intro n hn
  obtain ⟨hn,m,rfl⟩ := mem_filter.mp hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  refine ⟨m, mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hl).mpr ?_⟩,rfl⟩
  · exact Nat.pos_of_mul_pos_left h1
  rwa [Nat.mul_comm]

def logPart (s : Finset ℕ) (n : ℕ) :=
  ∑ l ∈ s, (n.factorization l : ℝ) * log l

def vol (δ : ℝ) (s : Finset ℕ) (n : ℕ) := exp (δ * logPart s n) * (n:ℝ)⁻¹
def moment (δ : ℝ) (s : Finset ℕ) (K : ℕ) := ∑ n ∈ Icc 1 K, vol δ s n

lemma vol_nn (δ : ℝ) (s : Finset ℕ) (n : ℕ) : 0 ≤ vol δ s n := by unfold vol; positivity
lemma logPart_nn (s : Finset ℕ) (n : ℕ) : 0 ≤ logPart s n :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)

lemma part_smooth (p n : ℕ) : log (smooth p n) = logPart (P p) n := by
  have hn (l) (hl : l ∈ P p) : (↑(l ^ n.factorization l):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (memP.mp hl).1.ne_zero)
  rw [smooth,Nat.cast_prod,log_prod hn]
  simp only [logPart,Nat.cast_pow,log_pow]

lemma part_sub (s : Finset ℕ) (hs : s ⊆ P p) (n : ℕ) : logPart s n ≤ logPart (P p) n :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

lemma lost_large (hc : c.Legal) (hn : n ∈ c.lost) : c.Z < logPart (P c.p) n := by
  by_contra! he
  apply (mem_filter.mp hn).2
  constructor
  · rw [part_smooth]
    exact (part_sub _ (fun l hl => memP.mpr
      ⟨(memP.mp hl).1,(memP.mp hl).2.trans (Nat.sub_le _ _)⟩) n).trans he
  exact le_trans (single_le_sum (f := fun l => (n.factorization l:ℝ)*log l)
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
    (memP.mpr ⟨hc.prime,le_rfl⟩)) he

lemma part_mul (hp : l.Prime) (hl : l ∈ s) (hm : 0 < m) :
    logPart s (l*m) = log l + logPart s m := by
  unfold logPart
  simp only [Nat.factorization_mul hp.ne_zero hm.ne',Finsupp.add_apply,Nat.cast_add, add_mul,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem l hl]
  · simp [hp.factorization]
  intro q hq hne
  simp [hp.factorization,hne]

lemma vol_mul (hp : l.Prime) (hl : l ∈ s) (hm : 0 < m) (δ : ℝ) :
    vol δ s (l*m) = ratio δ l * vol δ s m := by
  rw [vol,part_mul hp hl hm,mul_add,exp_add,Nat.cast_mul,mul_inv,ratio,vol]
  ring

lemma vol_other (hl : l ∉ s) (hn : ¬l ∣ n) (δ : ℝ) :
    vol δ (insert l s) n = vol δ s n := by
  simp only [vol,logPart,sum_insert hl,Nat.factorization_eq_zero_of_not_dvd hn,Nat.cast_zero,
    zero_mul,zero_add]

lemma moment_pos (δ : ℝ) (s : Finset ℕ) (K : ℕ) : 0 ≤ moment δ s K :=
  sum_nonneg fun _ _ => vol_nn ..

lemma moment_step (hp : l.Prime) (hl : l ∉ s) (δ : ℝ) (K : ℕ) :
    moment δ (insert l s) K ≤ moment δ s K + ratio δ l * moment δ (insert l s) K := by
  have hd : ∑ n ∈ (Icc 1 K).filter (l ∣ ·), vol δ (insert l s) n ≤
      ratio δ l * moment δ (insert l s) K := by
    rw [multiples K hp.pos]
    have he : (∑ m ∈ Icc 1 (K/l), vol δ (insert l s) (l*m)) =
        ratio δ l * moment δ (insert l s) (K/l) := by
      rw [moment,mul_sum]
      exact sum_congr rfl fun m hm => vol_mul hp (mem_insert_self ..) (mem_Icc.mp hm).1 δ
    rw [he]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc le_rfl (Nat.div_le_self K l)) (fun _ _ _ => vol_nn ..)) (ratio_nn ..)
  apply le_trans _ (add_le_add le_rfl hd)
  rw [sum_filter,moment,moment,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  by_cases hv : l ∣ n
  · rw [if_pos hv]
    exact le_add_of_nonneg_left (vol_nn ..)
  rw [if_neg hv,add_zero,vol_other hl hv]

lemma moment_le (h : Stage c) (hs : s ⊆ P c.p) :
    moment (delta c) s c.K ≤ (1+c.H)*price s := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [moment,vol,logPart,price,Case.H] using harmonic_sum c.K
  | @insert l s hl ih =>
    have hp := hs (mem_insert_self l s)
    have hm := moment_step (memP.mp hp).1 hl (delta c) c.K
    have hx := ih ((subset_insert _ _).trans hs)
    have ht : 0 < 1 - ratio (delta c) l := by linarith [h.ratio_two hp]
    apply le_of_mul_le_mul_left _ ht
    rw [price, prod_insert hl]
    calc
      _ ≤ moment (delta c) s c.K := by linarith
      _ ≤ (1+c.H)*price s := hx
      _ ≤ ((1+c.H)*price s)*((1-ratio (delta c) l)*exp (8*(l:ℝ)⁻¹)) :=
        le_mul_of_one_le_right ((moment_pos ..).trans hx) (h.ratio_gap hp)
      _ = _ := by unfold price; ring

lemma lost_moment (h : Stage c) :
    (∑ n ∈ c.lost, (n:ℝ)⁻¹) ≤ exp (-(delta c*c.Z))*((1+c.H)*price (P c.p)) := by
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_sum]
  refine le_trans ?_ (moment_le h (Subset.refl _))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n => ¬c.keep n) _)
    (fun n _ _ => vol_nn ..))
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (lost_large h.toLegal hn).le h.delta_pos.le)) (by positivity)

end TriangleRv01.Sieve
end
