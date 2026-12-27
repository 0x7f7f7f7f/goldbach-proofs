import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

-- Adapted from our ClosureHwLayoutCostCoverCharging proof.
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
    d.η^2 ≤ q.cost d := by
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
  refine ⟨by unfold Strip.cost; linarith,?_,?_,by unfold Strip.cost; linarith⟩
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
private theorem totalCharges : (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (δ : ℝ), 0 < δ → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → 0 ≤ L.cost ∧ ((L.d.N : ℝ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2 * (L.slot j).taxLog L.d) ≤ L.cost ∧ Real.log 200 * δ * (L.d.N : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ L.cost ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ (L.d.N : ℝ) * L.cost ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ L.cost ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2 ≤ L.cost ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ (∀ j : I × Bool, Real.log 200 * δ * (L.d.N : ℝ) * ((L.slot j).b * (L.slot j).m)^2 ≤ L.cost) ∧ 2 * (∑ j, ((L.slot j).b * (L.slot j).m)) ≤ (∑ j, ((L.slot j).b * (L.slot j).m)^2) + ((Finset.univ : Finset (I × Bool)).card : ℝ)) := by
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
  unfold Layout.cost
  refine ⟨Finset.sum_nonneg (fun j _ => h0 j),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h1 j).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h2 j
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h1 j).2.1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h1 j).2.2.1
  · simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h1 j).2.2.2))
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

theorem Conjectures.Bsd.ClosureHwLayoutCostBoundAggregateCaps : ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (δ C : ℝ), 0 < δ → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → (∑ j, ((L.slot j).b * (L.slot j).m)^2) ≤ C / (Real.log 200 * δ) ∧ (∀ j : I × Bool, ((L.slot j).b * (L.slot j).m)^2 ≤ C / (Real.log 200 * δ)) ∧ 2 * (∑ j, ((L.slot j).b * (L.slot j).m)) ≤ C / (Real.log 200 * δ) + ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ C * (L.d.N : ℝ) / L.d.η^2 ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) ≤ C * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ C * (L.d.N : ℝ)^2 ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ 0 ≤ C)) := by
  intro I E _ _ L δ C hd h hc
  obtain ⟨h0,_,hq,hl,hs,hf,ht,hj,ha⟩ := totalCharges L δ hd h
  have hn : 0 < (L.d.N : ℝ) := zero_lt_one.trans_le L.d.casts
  have hp : 0 < Real.log 200 * δ := mul_pos (Real.log_pos (by norm_num)) hd
  have bound (x : ℝ) (hx : Real.log 200 * δ * (L.d.N : ℝ) * x ≤ L.cost) :
      x ≤ C / (Real.log 200 * δ) := by
    apply (le_div_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ hn
    linarith only [hx,hc]
  refine ⟨bound _ hq,fun j => bound _ (hj j),ha.trans (add_le_add (bound _ hq) le_rfl),
    (le_div_iff₀ (pow_pos L.d.jitter 2)).mpr (hf.trans hc),hs.trans hc,?_,ht,?_⟩
  · apply hl.trans
    linarith only [mul_le_mul_of_nonneg_left hc hn.le]
  · apply le_of_mul_le_mul_right _ hn
    rw [zero_mul]
    exact h0.trans hc
