import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchFrontSingle

/-! The two front weights. In the off-diagonal part the inverse level
cancels the three complementary divisors in the relative indices. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical
noncomputable section

variable {t : Stage} {u : Rig} {X Y A B ρ Z ε : ℝ} {k : ℕ} {g : Rule} {i : TripleKey}
  {q : Duo} {a b c h : ℕ}

def entryFee (Y : ℝ) := Y^2 * frontFee (3*Y)

theorem fee_entry : Fee entryFee :=
  (fee_id.pow 2).mul (fee_front.compose
    ((fee_const (show (1:ℝ) ≤ 3 by norm_num)).mul fee_id))

def entryMain (t : Stage) (g : Rule) (i : TripleKey) (q : Duo) (Y : ℝ) :=
  form (component 1 (q.1*q.2)) (t.head g i q) (t.head g i q) + entryFee Y*t.energy

def entryOther (t : Stage) (Y : ℝ) := entryFee Y * (t.mass^2*Real.sqrt t.Y/t.Q)

lemma entryMain_nn (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (hg : KernelRule g A B ε k) (hi : i ∈ g.triples) (q : Duo) :
    0 ≤ t.entryMain g i q Y := add_nonneg (form_layer_nn (head_packet ht hg hi q).seed one_ne_zero _)
    (mul_nonneg (zero_le_one.trans (fee_entry.one r.toll)) t.energy_nn)

lemma entryOther_nn (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) :
    0 ≤ t.entryOther Y :=
  mul_nonneg (zero_le_one.trans (fee_entry.one r.toll))
    (div_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) ht.qp.le)

private lemma frontFee_at (r : u.Ready X Y) (ha : 1 ≤ A) (ha' : A ≤ Y)
    (hg : KernelRule g A B ε k) (hb : B ≤ Y) :
    frontFee (A+B+Y) ≤ frontFee (3*Y) := by
  unfold frontFee
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [r.toll,hg.cost])
    (by linarith) 6) (by positivity)

theorem entry_sum (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (ha : 1 ≤ A) (ha' : A ≤ Y) (hg : KernelRule g A B ε k)
    (hi : i ∈ g.triples) (hb : B ≤ Y) :
    (∑ q ∈ t.pairs, t.entryMain g i q Y) ≤
      8*entryFee Y*t.Q*(t.energy*(1+t.Y/t.Q^2)) := by
  let D := entryFee Y*t.Q*(t.energy*(1+t.Y/t.Q^2))
  have hq := ht.qp
  have he := t.energy_nn
  have hy := ht.yp
  have hf : 0 ≤ entryFee Y := zero_le_one.trans (fee_entry.one r.toll)
  have hD : 0 ≤ D := by unfold D; positivity
  have h₁ : (∑ q ∈ t.pairs, form (component 1 (q.1*q.2)) (t.head g i q) (t.head g i q)) ≤ D := by
    by_cases hn : t.pairs.Nonempty
    · have hc : frontFee (A+B+Y) ≤ entryFee Y :=
        (frontFee_at r ha ha' hg hb).trans
          (le_mul_of_one_le_left (zero_le_one.trans (fee_front.one (by linarith [r.toll])))
            (one_le_pow₀ r.toll))
      apply (head_average ht r.large ha r.toll r.divs r.estimate r.cost hg hi hn).trans
      rw [mul_assoc (frontFee _ * t.Q)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hq.le) (by positivity)
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      exact hD
  have h₂ : (t.pairs.card:ℝ) * (entryFee Y*t.energy) ≤ 4*D := by
    apply (mul_le_mul_of_nonneg_right ht.pair_count (mul_nonneg hf he)).trans
    calc
      _ = 4*(entryFee Y*t.Q)*t.energy := by ring
      _ ≤ 4*(entryFee Y*t.Q)*(t.energy*(1+t.Y/t.Q^2)) :=
        mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right he (le_add_of_nonneg_right (by positivity))) (by positivity)
      _ = 4*D := mul_assoc _ _ _
  unfold entryMain
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply (add_le_add h₁ h₂).trans
  calc
    _ ≤ 8*D := by linarith only [hD]
    _ = _ := by unfold D; ring

private lemma prime_subsets {n : ℕ} (hn : n ≠ 0) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have he (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) :
      (f s).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  rw [← card_powerset]
  apply card_le_card_of_injOn f
  · intro s hs
    have hd : f s ∣ ∏ p ∈ n.primeFactors, p :=
      prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)
    exact Nat.mem_divisors.mpr ⟨dvd_trans hd n.prod_primeFactors_dvd,hn⟩
  · intro s hs t ht h
    exact (he s hs).symm.trans ((congrArg Nat.primeFactors h).trans (he t ht))

lemma entry_gain (r : u.Ready X Y) (hh : h ≠ 0) (hle : (h:ℝ) ≤ X^100) :
    gain h ≤ Y^2/Real.sqrt h := by
  have h₁ : (2:ℝ)^h.primeFactors.card ≤ (h.divisors.card:ℝ) := by
    exact_mod_cast prime_subsets hh
  unfold gain
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h₂ := pow_le_pow_left₀ (by positivity) (h₁.trans (r.divs h hle)) 2
  rw [← pow_mul,mul_comm _ 2,pow_mul] at h₂
  norm_num at h₂
  exact h₂

lemma Part.entry_rel (p : t.Part q a b c h) :
    rel (tier q a b) (a*b) * rel (level q a b c h) h ≤ 1/((a:ℝ)*b*h) := by
  rw [mul_comm,← p.factor_step,← rel_mul]
  apply ((rel_ratio _).le _).trans
  simp only [invN,Nat.cast_mul,one_div,mul_comm (h:ℝ)]
  exact le_rfl

private lemma entry_expand {α β γ τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hτ : 0 < τ) (d z e m : ℝ) :
    1/(α*β*γ) * (d/Real.sqrt γ * (z*(e+m/τ))) =
      (d*z*e/(α*Real.sqrt γ))/(β*γ) +
        d*z*(m/(τ*(α*β*γ)))/Real.sqrt γ := by
  have hs := Real.sqrt_pos_of_pos hγ
  field_simp <;> ring

theorem Part.entry (p : t.Part q a b c h) (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (ha : 1 ≤ A) (ha' : A ≤ Y) (hg : KernelRule g A B ε k)
    (hi : i ∈ g.triples) (hb : B ≤ Y) :
    rel (tier q a b) (a*b) * rel (level q a b c h) h *
        (gain h * form (tag (level q a b c h)) (t.head g i q) (t.head g i q)) ≤
      t.entryMain g i q Y/((b:ℝ)*h) + t.entryOther Y/Real.sqrt h := by
  have hq := (ht.pair q p.mem).square.ne_zero
  have hT : level q a b c h ∣ q.1*q.2 := ⟨a*b*h,p.total.symm⟩
  have hp := Nat.pos_of_dvd_of_pos hT (Nat.pos_of_ne_zero hq)
  have ht₀ : 0 < (level q a b c h:ℝ) := by exact_mod_cast hp
  have ha₁ : 1 ≤ (a:ℝ) := by exact_mod_cast p.ap ht
  have ha₀ := zero_lt_one.trans_le ha₁
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast p.bp ht
  have hh₁ : 1 ≤ (h:ℝ) := by exact_mod_cast p.hp ht
  have hh₀ := zero_lt_one.trans_le hh₁
  have hm : (h:ℝ) ≤ X^100 := by
    have hd : h ∣ tier q a b := ⟨level q a b c h,by rw [mul_comm,p.factor_step]⟩
    apply (Nat.cast_le.mpr (Nat.le_of_dvd (p.pos ht) hd)).trans
    apply (p.ceiling ht).trans
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) (sq_nonneg X)).trans
      ((front_floor_small r.large).trans (Nat.floor_le (by positivity)))
  have hQ : t.Q ≤ (level q a b c h:ℝ)*((a:ℝ)*b*h) := by
    have hq' := (ht.front_q p.mem).1
    rw [← p.total,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hq'
    exact hq'
  have hf : Seed (t.head g i q) := (head_packet ht hg hi q).seed
  have hn := form_class_nn hf hp.ne'
  have hc := frontFee_at r ha ha' hg hb
  have hfc := (head_full ht r.large ha r.toll r.divs hg hi p.mem hT).trans
    (mul_le_mul_of_nonneg_right hc (add_nonneg t.energy_nn (by positivity)))
  have hg' := mul_le_mul (entry_gain r (p.hp ht).ne' hm) hfc hn (by positivity)
  apply (mul_le_mul p.entry_rel hg' (mul_nonneg (gain_nn _) hn) (by positivity)).trans
  rw [entry_expand ha₀ hb₀ hh₀ ht₀]
  have hfee : 0 ≤ entryFee Y := zero_le_one.trans (fee_entry.one r.toll)
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (mul_nonneg hb₀.le hh₀.le)
    exact le_trans (div_le_self (mul_nonneg hfee t.energy_nn)
      (one_le_mul_of_one_le_of_one_le ha₁ (Real.one_le_sqrt.mpr hh₁)))
      (le_add_of_nonneg_left (form_layer_nn hf one_ne_zero _))
  · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) ht.qp hQ) hfee

end
end AdjacentPair.Projective.Stage
