import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwBlemishExactCostCover


open OAI.NumberTheory.RankCircuits.Assembly

private theorem layoutTaxBound (q : Strip) (d : Recipe) : Real.log 200 ≤ q.taxLog d := by
  apply Real.log_le_log (by norm_num)
  apply (le_div_iff₀ (mul_pos d.jitter q.pos)).mpr
  have hh := mul_le_mul d.small q.short q.pos.le (by norm_num)
  linarith only [hh, d.casts]

private theorem layoutCostBound (q : Strip) (d : Recipe) : 0 ≤ q.cost d := by
  have hx := q.pos
  have hm := q.weight
  have hb := zero_lt_one.trans_le q.bank_one
  have ht := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 200)).trans (layoutTaxBound q d)
  have hf : 0 ≤ d.fee := by unfold Recipe.fee; split <;> positivity
  unfold Strip.cost Strip.diag Strip.lin Strip.tail
  positivity

private theorem slotCharge (q : Strip) (d : Recipe) :
    (d.N : ℝ) * q.diag d ≤ q.cost d ∧
    q.ℓ * q.m * q.b^2 ≤ (d.N : ℝ) * q.cost d ∧
    Real.sqrt d.η * (q.ℓ * (q.b*q.m)) ≤ q.cost d ∧
    d.η^2 ≤ q.cost d ∧ d.fee ≤ q.cost d := by
  have hx := q.pos
  have hm := q.weight
  have hb := zero_lt_one.trans_le q.bank_one
  have hn := zero_lt_one.trans_le d.casts
  have hj := d.jitter
  have ht := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 200)).trans (layoutTaxBound q d)
  have hf : d.η^2 ≤ d.fee := by
    unfold Recipe.fee
    split
    · exact le_rfl
    · nlinarith [d.small]
  have hf0 := (sq_nonneg _).trans hf
  have hp : 0 ≤ (d.N : ℝ) * q.diag d := by unfold Strip.diag; positivity
  have ht0 : 0 ≤ q.tail := by unfold Strip.tail; positivity
  have hl : 0 ≤ q.lin d := by unfold Strip.lin; positivity
  have hc : q.lin d ≤ q.cost d := by unfold Strip.cost; linarith
  refine ⟨by unfold Strip.cost; linarith,?_,?_,by unfold Strip.cost; linarith,by unfold Strip.cost; linarith⟩
  · have h : q.ℓ * q.m * q.b * (q.b / (d.N : ℝ)) ≤ q.lin d := by
      unfold Strip.lin
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg d.η]) (by positivity)
    calc
      _ = (d.N : ℝ) * (q.ℓ * q.m * q.b * (q.b / (d.N : ℝ))) := by
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans hc) hn.le
  · apply le_trans _ hc
    unfold Strip.lin
    rw [show Real.sqrt d.η * (q.ℓ * (q.b*q.m)) = q.ℓ*q.m*q.b*Real.sqrt d.η by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.ClosureHwLayoutCostCoverChargingExtended : ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (δ : ℝ), 0 < δ → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → 0 ≤ L.cost ∧ ((L.d.N : ℝ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2 * (L.slot j).taxLog L.d) ≤ L.cost ∧ Real.log 200 * δ * (L.d.N : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cost ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ (L.d.N : ℝ) * L.cost ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ L.cost ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2 ≤ L.cost ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ (∀ j : I × Bool, Real.log 200 * δ * (L.d.N : ℝ) * ((L.slot j).b * (L.slot j).m)^2 ≤ L.cost) ∧ 2 * (∑ j, ((L.slot j).b * (L.slot j).m)) ≤ (∑ j, ((L.slot j).b * (L.slot j).m)^2) + ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (1 - Real.exp (-δ)) * δ * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover ∧ (1 - Real.exp (-δ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover ∧ 0 ≤ L.cover ∧ 1000000 * Real.log 200 * (L.d.N : ℝ) * (∑ j, (L.slot j).ℓ * (L.slot j).m^2) ≤ L.cost ∧ 1000000 * Real.log 200 * δ * (L.d.N : ℝ) * (∑ j, (L.slot j).m^2) ≤ L.cost ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ L.cost ∧ L.d.η^2 ≤ L.d.fee ∧ 0 < L.d.fee ∧ (Nonempty I → 0 < L.cost) ∧ (∀ j : I × Bool, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2 ≤ (L.d.N : ℝ) * L.cost ∧ Real.sqrt L.d.η * ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ L.cost))) := by
  intro I E _ _ L δ hd h
  have h0 (j : I × Bool) := layoutCostBound (L.slot j) L.d
  have h1 (j : I × Bool) := slotCharge (L.slot j) L.d
  have h2 (j : I × Bool) : Real.log 200 * δ * (L.d.N : ℝ) *
      ((L.slot j).b * (L.slot j).m)^2 ≤ (L.slot j).cost L.d := by
    apply le_trans _ (h1 j).1
    have hb := mul_le_mul (layoutTaxBound (L.slot j) L.d) (h j) hd.le
      ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 200)).trans (layoutTaxBound (L.slot j) L.d))
    unfold Strip.diag
    linarith only [mul_le_mul_of_nonneg_right hb
      (show 0 ≤ (L.d.N : ℝ) * ((L.slot j).b * (L.slot j).m)^2 by positivity)]
  have hd0 : 0 ≤ 1 - Real.exp (-δ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hcov : (1 - Real.exp (-δ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ L.cover := by
    apply le_trans _ (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2 L).2.2.1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hs := (L.slot j).pos
    have he : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-(L.slot j).ℓ) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (h j))) _
    linarith only [mul_le_mul_of_nonneg_right he
      (show 0 ≤ (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2 by positivity)]
  have hlog : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
  have hm (j : I × Bool) : 1000000 * Real.log 200 * (L.d.N : ℝ) *
      ((L.slot j).ℓ * (L.slot j).m^2) ≤ (L.slot j).cost L.d := by
    let q := L.slot j
    have hb : 1000 ≤ q.b := by linarith only [q.bank,q.clip]
    have hs : 1000000 ≤ q.b^2 := by nlinarith
    have hh := mul_le_mul hs (layoutTaxBound q L.d) hlog (sq_nonneg _)
    have hx := q.pos
    apply le_trans _ (h1 j).1
    change 1000000 * Real.log 200 * (L.d.N : ℝ) * (q.ℓ * q.m^2) ≤ (L.d.N : ℝ) * q.diag L.d
    unfold Strip.diag
    linarith only [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ (L.d.N : ℝ) * q.ℓ * q.m^2 by positivity)]
  have hfee : L.d.η^2 ≤ L.d.fee := by
    have hj := L.d.jitter
    unfold Recipe.fee
    split
    · exact le_rfl
    · nlinarith [L.d.small]
  have hfp := lt_of_lt_of_le (pow_pos L.d.jitter 2) hfee
  have hj (j : I × Bool) : (L.slot j).cost L.d ≤ L.cost :=
    Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)
  unfold Layout.cost
  refine ⟨Finset.sum_nonneg (fun j _ => h0 j),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h1 j).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h2 j
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h1 j).2.1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h1 j).2.2.1
  · simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h1 j).2.2.2.1))
  · intro j
    have hj := L.d.jitter
    have hn := zero_lt_one.trans_le L.d.casts
    have hl := (L.slot j).pos
    unfold Strip.taxLog
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (h j) hj.le)
  · intro j
    exact (h2 j).trans (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j))
  · rw [Finset.mul_sum]
    have a (j : I × Bool) : 2 * ((L.slot j).b * (L.slot j).m) ≤
        ((L.slot j).b * (L.slot j).m)^2 + 1 := by
      linarith [sq_nonneg ((L.slot j).b * (L.slot j).m - 1)]
    simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => a j))
  · apply le_trans _ hcov
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)) hd0
  · exact hcov
  · apply le_trans _ hcov
    exact mul_nonneg hd0 (Finset.sum_nonneg (fun j _ => mul_nonneg (L.slot j).pos.le (sq_nonneg _)))
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hm j
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply le_trans _ (hm j)
    linarith only [mul_le_mul_of_nonneg_right (h j)
      (show 0 ≤ 1000000 * Real.log 200 * (L.d.N : ℝ) * (L.slot j).m^2 by positivity)]
  · simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h1 j).2.2.2.2))
  · exact hfee
  · exact hfp
  · rintro ⟨i⟩
    exact hfp.trans_le (((h1 (i,false)).2.2.2.2).trans (hj (i,false)))
  · intro j
    exact ⟨(h1 j).2.1.trans (mul_le_mul_of_nonneg_left (hj j) (by positivity)),
      (h1 j).2.2.1.trans (hj j)⟩
