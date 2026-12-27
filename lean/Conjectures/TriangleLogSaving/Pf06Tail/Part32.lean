import Conjectures.TriangleLogSaving.Pf06Tail.Part31

namespace GoldbachResearchTail.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

theorem Plan.count {δ κ : ℝ} (P : Plan δ κ) (h : Density δ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (span P.a P.J P.d X:ℝ)^order P.a P.J P.d X *
      (P.q*exp P.α)^(order P.a P.J P.d X * P.J) ≤ Strata.volume X k := by
  have u := order_top P.a P.many P.level
  filter_upwards [P.columns,P.enough h,order_bounds P.a P.many P.level,
    u.eventually (factorial_bound P.slack),u.eventually (eventually_gt_atTop 0)]
      with X cols enough spanBounds fac ro
  intro k hk
  have s := mul_pos P.ratio (exp_pos P.α)
  obtain ⟨U,hU,z⟩ := strata_products (r := order P.a P.J P.d X) s enough (fun i _ =>
    select_lower P.ratio (show 1 ≤ index P.a i from Nat.succ_pos _) ro fac
      (Nat.le_ceil _))
  refine z.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro w hw
  exact mem_filter.mpr ⟨mem_powerset.mpr ((hU w hw).1.trans (range_mono (cols k hk))),
    (hU w hw).2.trans (Nat.pow_le_pow_left spanBounds.1 _)⟩

theorem mask_growth {κ c : ℝ} (p : 0 < κ) (h : c < gainRate κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      X * exp (c*L X/F X) ≤ (volume X k:ℝ) := by
  obtain ⟨δ,u,v,w⟩ := choose_density (below_rate p h) (exp_pos _)
  obtain ⟨P,ch⟩ := plan_rate u w
  filter_upwards [P.count (prime_lower v),P.volume ch] with X t b
  exact fun k hk => b.trans (t k hk)

theorem mask_lower {κ c : ℝ} (p : 0 < κ) (h : c < gainRate κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k → c < deviation X k := by
  obtain ⟨b,u,v⟩ := exists_between h
  filter_upwards [mask_growth p v,good_logs] with X r g
  intro k hk
  have n : 0 < X := by linarith [g.1]
  have z := log_le_log (by positivity) (r k hk)
  rw [log_mul (by positivity) (by positivity),log_exp,show log X = L X from rfl] at z
  rw [deviation,lt_div_iff₀ g.2.1]
  have t := (div_le_iff₀ g.2.2).mp ((le_sub_iff_add_le').mpr z)
  exact (mul_lt_mul_of_pos_right u g.2.1).trans_le t

theorem above_rate {κ c : ℝ} (p : 0 < κ) :
    gainRate κ < c ↔ κ < exp (2*c-2)/2 := by
  rw [lt_div_iff₀ (by norm_num),mul_comm κ,← log_lt_iff_lt_exp (by positivity)]
  unfold gainRate
  constructor <;> intro h <;> linarith

theorem mask_limit {κ : ℝ} (p : 0 < κ) {k : ℕ → ℕ}
    (h : Tendsto (fun X => (k X:ℝ)*F X/L X^2) atTop (𝓝 κ)) :
    Tendsto (fun X => deviation X (k X)) atTop (𝓝 (gainRate κ)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨b,u,v⟩ := exists_between (below_rate p hc)
    have z := (show 0 < exp (2*c-2)/2 by positivity).trans u
    have e : c < gainRate b := by
      rw [div_lt_iff₀ (by norm_num),mul_comm b,← lt_log_iff_exp_lt (by positivity)] at u
      unfold gainRate
      linarith
    filter_upwards [good_logs,h.eventually (lt_mem_nhds v),mask_lower z e] with X g t w
    exact w (k X) ((lt_div_iff₀ (pow_pos g.2.1 2)).mp t).le
  · intro c hc
    obtain ⟨b,u,v⟩ := exists_between ((above_rate p).mp hc)
    filter_upwards [good_logs,h.eventually (gt_mem_nhds u),
      mask_upper (p.trans u) ((above_rate (p.trans u)).mpr v)] with X g t w
    exact w (k X) ((div_lt_iff₀ (pow_pos g.2.1 2)).mp t).le

theorem planned_columns {κ : ℝ} (p : 0 < κ) :
    Tendsto (fun X => (⌊κ*(L X)^2/F X⌋₊:ℝ) * F X/(L X)^2) atTop (𝓝 κ) := by
  have t : Tendsto (fun X => κ*(L X)^2/F X) atTop atTop := by
    refine ((L_top.atTop_mul_atTop₀ saving_top).const_mul_atTop p).congr' ?_
    exact Eventually.of_forall fun _ => by ring
  have z := (tendsto_nat_floor_div_atTop.comp t).mul_const κ
  rw [one_mul] at z
  refine z.congr' ?_
  filter_upwards [good_logs] with X h
  have l := h.2.1
  have f := h.2.2
  simp only [Function.comp_apply]
  field_simp

theorem mask_floor_limit {κ : ℝ} (p : 0 < κ) :
    Tendsto (fun X => deviation X ⌊κ*(L X)^2/F X⌋₊) atTop (𝓝 (gainRate κ)) :=
  mask_limit p (planned_columns p)

theorem mask_loss {κ : ℝ} (p : 0 < κ) (h : κ < exp (-2)/2) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (k:ℝ)*F X ≤ κ*(L X)^2 →
      (volume X k:ℝ) * (L X)^A < X := by
  have a : gainRate κ < 0 := (above_rate p).mpr (by simpa using h)
  obtain ⟨c,u,v⟩ := exists_between a
  filter_upwards [mask_upper p u,dominates_power (neg_pos.mpr v) A,good_logs] with X e b g
  intro k hk
  have x : 0 < X := by linarith [g.1]
  have m := volume_pos x k
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) ?_
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,show log X = L X from rfl]
  have l := e k hk
  rw [deviation,div_lt_iff₀ g.2.1,← lt_div_iff₀ g.2.2] at l
  rw [neg_mul,neg_div]
  linarith

theorem mask_barrier {κ B : ℝ} (p : 0 < κ) (h : κ < exp (-2)/2) (b : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (k:ℝ)*F X ≤ κ*(L X)^2 →
      (size X:ℝ) * volume X k < B * (X:ℝ)^2 := by
  filter_upwards [mask_loss p h 1,good_logs,
    (L_top.const_mul_atTop b).eventually (eventually_gt_atTop 1)] with X e g s
  intro k hk
  have a := e k hk
  rw [pow_one] at a
  have x : 0 < X := by linarith [g.1]
  have w := mul_lt_mul_of_pos_left a b
  have z : (volume X k:ℝ) < B*X := by
    linarith [mul_le_mul_of_nonneg_left s.le (Nat.cast_nonneg (α := ℝ) (volume X k))]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size_le _))
    (Nat.cast_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left z (by positivity : (0:ℝ)<X)).trans_eq
    (by ring))

end
end GoldbachResearchTail.PF06.Strata
