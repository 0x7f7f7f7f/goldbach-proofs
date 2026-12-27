import Conjectures.TriangleLogSaving.Pf06Tail.Part10
import Conjectures.TriangleLogSaving.Pf06Tail.Part07

namespace GoldbachResearchTail.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

def L (X : ℕ) := log X
def F (X : ℕ) := log (L X)
def height (d : ℝ) (X : ℕ) := ⌊d*L X⌋₊
def span (a J : ℕ) (d : ℝ) (X : ℕ) := reach a (height d X) J
def order (a J : ℕ) (d : ℝ) (X : ℕ) := ⌊L X / log (span a J d X)⌋₊
def length (a J : ℕ) (d q : ℝ) (X : ℕ) :=
  ⌈(q*height d X+1)*order a J d X⌉₊

theorem L_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem F_top : Tendsto F atTop atTop := Real.tendsto_log_atTop.comp L_top

theorem good_logs : ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ 0 < L X ∧ 0 < F X :=
  (eventually_ge_atTop 2).and
    ((L_top.eventually (eventually_gt_atTop 0)).and (F_top.eventually (eventually_gt_atTop 0)))

theorem F_small : Tendsto (fun X => F X/L X) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp L_top

theorem F_square_small : Tendsto (fun X => (F X)^2/L X) atTop (𝓝 0) := by
  have v := (isLittleO_log_rpow_rpow_atTop (2:ℕ) (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast,Real.rpow_one] at v
  exact v.comp L_top

theorem saving_top : Tendsto (fun X => L X/F X) atTop atTop := by
  have v : Tendsto (fun X => F X/L X) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨F_small,?_⟩
    filter_upwards [good_logs] with X h
    exact div_pos h.2.2 h.2.1
  simpa only [Pi.inv_def,inv_div] using v.inv_tendsto_nhdsGT_zero

variable {a J : ℕ} {d q : ℝ}

theorem height_top (hd : 0 < d) : Tendsto (height d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (L_top.const_mul_atTop hd)

theorem height_ratio (hd : 0 < d) :
    Tendsto (fun X => (height d X:ℝ)/L X) atTop (𝓝 d) :=
  (tendsto_nat_floor_mul_div_atTop hd.le).comp L_top

theorem height_log (hd : 0 < d) :
    Tendsto (fun X => log (height d X)/F X) atTop (𝓝 1) := by
  have u := ((height_ratio hd).log hd.ne').div_atTop F_top
  have t := u.add_const 1
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [good_logs,(height_top hd).eventually (eventually_gt_atTop 0)] with X h v
  have l := h.2.1
  have f := h.2.2
  rw [log_div (by positivity) l.ne',show log (L X) = F X from rfl]
  field_simp
  ring

theorem span_ratio (a J : ℕ) (hd : 0 < d) :
    Tendsto (fun X => log (span a J d X)/F X) atTop (𝓝 (J:ℝ)) := by
  let g := ∏ i ∈ range J, index a i
  have p : 0 < g := prod_pos fun i _ => Nat.succ_pos _
  have t := (F_top.const_div_atTop (log g)).add ((height_log hd).const_mul (J:ℝ))
  rw [mul_one,zero_add] at t
  refine t.congr' ?_
  filter_upwards [(height_top hd).eventually (eventually_gt_atTop 0)] with X h
  rw [span,reach_eq,Nat.cast_mul,Nat.cast_pow,log_mul (by exact_mod_cast p.ne') (by positivity),
    log_pow,add_div,mul_div_assoc]

theorem span_pos (a : ℕ) (hj : 0 < J) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, 1 < (span a J d X:ℝ) ∧ 0 < log (span a J d X) := by
  have t : (0:ℝ) < J := by exact_mod_cast hj
  filter_upwards [good_logs,(span_ratio a J hd).eventually (lt_mem_nhds t)] with X h s
  have p : 0 < log (span a J d X) := by simpa using (lt_div_iff₀ h.2.2).mp s
  exact ⟨lt_of_not_ge (fun v => p.not_ge (Real.log_nonpos (Nat.cast_nonneg _) v)),p⟩

theorem order_raw_top (a : ℕ) (hj : 0 < J) (hd : 0 < d) :
    Tendsto (fun X => L X/log (span a J d X)) atTop atTop := by
  have p : (0:ℝ) < J := by exact_mod_cast hj
  have t := saving_top.atTop_mul_pos (inv_pos.mpr p) ((span_ratio a J hd).inv₀ p.ne')
  refine t.congr' ?_
  filter_upwards [good_logs] with X h
  have f := h.2.2
  simp only [inv_div]
  rw [div_mul_div_cancel₀ f.ne']

theorem order_top (a : ℕ) (hj : 0 < J) (hd : 0 < d) :
    Tendsto (order a J d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (order_raw_top a hj hd)

theorem order_ratio (a : ℕ) (hj : 0 < J) (hd : 0 < d) :
    Tendsto (fun X => (order a J d X:ℝ)*F X/L X) atTop (𝓝 (1/(J:ℝ))) := by
  have p : (0:ℝ) < J := by exact_mod_cast hj
  have z := tendsto_nat_floor_div_atTop.comp (order_raw_top a hj hd)
  have t := z.div (span_ratio a J hd) p.ne'
  refine t.congr' ?_
  filter_upwards [good_logs,span_pos a hj hd] with X h v
  have l := h.2.1
  have f := h.2.2
  have b := v.2
  simp only [Pi.div_apply,Function.comp_apply,order]
  field_simp

theorem length_ratio (a : ℕ) (hj : 0 < J) (hd : 0 < d) (hq : 0 < q) :
    Tendsto (fun X => (length a J d q X:ℝ)*F X/(L X)^2) atTop (𝓝 (q*d/J)) := by
  have v : Tendsto (fun X => (height d X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (height_top hd)
  have z : Tendsto (fun X => (order a J d X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (order_top a hj hd)
  have w := (tendsto_atTop_add_const_right _ 1 (v.const_mul_atTop hq)).atTop_mul_atTop₀ z
  have u := tendsto_nat_ceil_div_atTop.comp w
  have p := ((height_ratio hd).const_mul q).add (L_top.const_div_atTop 1)
  have t := u.mul (p.mul (order_ratio a hj hd))
  rw [one_mul,add_zero,mul_one_div] at t
  refine t.congr' ?_
  filter_upwards [good_logs,(order_top a hj hd).eventually (eventually_gt_atTop 0)] with X h r
  have l := h.2.1
  have e : 0 < q*height d X + 1 := by positivity
  simp only [Function.comp_apply,length]
  field_simp

theorem max_log (hd : 0 < d) {I : ℕ} (p : 0 < I) :
    Tendsto (fun X => log ((I:ℝ)*height d X)/F X) atTop (𝓝 1) := by
  have t := (F_top.const_div_atTop (log I)).add (height_log hd)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [(height_top hd).eventually (eventually_gt_atTop 0)] with X h
  rw [log_mul (by positivity) (by positivity),add_div]

end
end GoldbachResearchTail.PF06.Strata

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def drift (m : ℕ) := log (2 / fraction m)
def saving (γ : ℝ) (X : ℕ) := exp (γ*F X)
def width (c : ℝ) (X : ℕ) := ⌊c * (L X/F X)⌋₊
def ceiling (X : ℕ) := F X + log (F X) + 5

structure Layout (ρ γ : ℝ) where
  m : ℕ
  fine : 3 ≤ m
  a : ℝ
  b : ℝ
  τ : ℝ
  small : 0 < a
  longer : a ≤ b
  level : 0 < τ
  room : 3*τ+(a+b) < 1
  speed : γ+ρ/b*drift m < 1

variable {ρ γ c : ℝ}

theorem drift_pos {m : ℕ} (h : 3 ≤ m) : 0 < drift m := by
  obtain ⟨a,b⟩ := fraction_range h
  exact log_pos ((one_lt_div a).mpr (by linarith))

theorem drift_limit : Tendsto drift atTop (𝓝 (log 2)) := by
  have t := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2
  have v := t.const_sub 1
  rw [sub_zero] at v
  have w := ((tendsto_const_nhds (x := (2:ℝ))).div v (by norm_num)).log (by norm_num)
  rw [div_one] at w
  exact w

theorem layout_exists (p : 0 < ρ) (h : γ+ρ*log 2 < 1) :
    Nonempty (Layout ρ γ) := by
  have g := (drift_limit.const_mul ρ).const_add γ
  obtain ⟨m,hm,u⟩ := ((eventually_ge_atTop 3).and (g.eventually (gt_mem_nhds h))).exists
  have s : γ + ρ*drift m < 1 := u
  have a := mul_pos p (drift_pos hm)
  have v : 0 < 1-γ := by linarith
  have t : ρ*drift m/(1-γ) < 1 := (div_lt_iff₀ v).mpr (by linarith)
  obtain ⟨b,hb,b1⟩ := exists_between (max_lt t (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp hb
  have z : 0 < b := by linarith
  refine ⟨⟨m,hm,(1-b)/8,b,(1-b)/8,by linarith,by linarith,by linarith,by linarith,?_⟩⟩
  rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ z]
  linarith [(div_lt_iff₀ v).mp lo]

theorem width_top (w : 0 < c) : Tendsto (width c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (saving_top.const_mul_atTop w)

theorem width_limit (w : 0 < c) :
    Tendsto (fun X => (width c X:ℝ) * F X / L X) atTop (𝓝 c) := by
  refine ((tendsto_nat_floor_mul_div_atTop w.le).comp saving_top).congr' ?_
  filter_upwards [good_logs] with X h
  have l := h.2.1
  have f := h.2.2
  simp only [Function.comp_apply,width]
  field_simp

theorem ceiling_limit : Tendsto (fun X => ceiling X / F X) atTop (𝓝 1) := by
  have z : Tendsto (fun X => log (F X)/F X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp F_top
  have t := (z.const_add 1).add (F_top.const_div_atTop 5)
  rw [add_zero,add_zero] at t
  refine t.congr' ?_
  filter_upwards [good_logs] with X h
  rw [ceiling,add_div,add_div,div_self h.2.2.ne']

theorem width_log (w : 0 < c) :
    Tendsto (fun X => log (width c X)/F X) atTop (𝓝 1) := by
  have y := ((width_limit w).log w.ne').div_atTop F_top
  have z : Tendsto (fun X => log (F X)/F X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp F_top
  have v := (y.sub z).add_const 1
  rw [sub_zero,zero_add] at v
  refine v.congr' ?_
  filter_upwards [good_logs,(width_top w).eventually (eventually_gt_atTop 0)] with X h u
  have f := h.2.2
  rw [log_div (by positivity) h.2.1.ne',log_mul (by positivity) f.ne',
    show log (L X) = F X from rfl]
  field_simp
  ring

theorem saving_small (w : γ < 1) :
    Tendsto (fun X => saving γ X / L X) atTop (𝓝 0) := by
  have u := (Real.tendsto_exp_atBot.comp (F_top.const_mul_atTop_of_neg (sub_neg.mpr w)))
  refine u.congr' ?_
  filter_upwards [good_logs] with X h
  rw [Function.comp_apply,sub_mul,one_mul,exp_sub]
  simp [saving,F,exp_log h.2.1]

theorem saving_large (g : 0 < γ) : Tendsto (saving γ) atTop atTop :=
  Real.tendsto_exp_atTop.comp (F_top.const_mul_atTop g)

theorem Layout.bpos (D : Layout ρ γ) : 0 < D.b := D.small.trans_le D.longer

theorem Layout.power (D : Layout ρ γ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : ℕ, (s:ℝ) * width D.b X ≤ ρ*L X + width D.b X →
      (2:ℝ)^s * saving γ X * 4*D.m^2 ≤ width D.a X * fraction D.m ^ s := by
  have t := (width_limit D.bpos).inv₀ D.bpos.ne'
  have v := ((((t.const_mul ρ).add (F_top.const_div_atTop 1)).mul_const
    (drift D.m)).const_add γ).add (F_top.const_div_atTop (log (4*(D.m:ℝ)^2)))
  rw [add_zero,add_zero,← div_eq_mul_inv] at v
  obtain ⟨c,hc,hc'⟩ := exists_between D.speed
  filter_upwards [good_logs,(width_top D.small).eventually (eventually_gt_atTop 0),
    (width_top D.bpos).eventually (eventually_gt_atTop 0),
    v.eventually (gt_mem_nhds hc),(width_log D.small).eventually (lt_mem_nhds hc')] with X h a b e₁ e₂
  have e := e₁.trans e₂
  intro s hs
  have f := h.2.2
  have l := h.2.1
  have y : (0:ℝ) < width D.b X := by exact_mod_cast b
  have z : (0:ℝ) < D.m := by exact_mod_cast (show 0 < D.m by have := D.fine;omega)
  have r := (fraction_range D.fine).1
  have c : (s:ℝ)/F X ≤ ρ*((width D.b X:ℝ)*F X/L X)⁻¹ + 1/F X := by
    field_simp
    linarith only [hs]
  have u := mul_le_mul_of_nonneg_right c (drift_pos D.fine).le
  have g : γ+(s:ℝ)/F X*drift D.m+log (4*(D.m:ℝ)^2)/F X <
      log (width D.a X)/F X := by
    exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl u) le_rfl) e
  rw [drift,log_div (by norm_num) r.ne'] at g
  field_simp at g
  rw [mul_assoc (_ * saving γ X),saving,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (Nat.cast_ne_zero.mpr a.ne') (by positivity),log_pow,log_exp,log_pow]
  linarith only [g]

theorem Layout.fits (D : Layout ρ γ) (g : γ < 1) :
    ∀ᶠ X : ℕ in atTop, 3*D.τ*L X+((width D.a X:ℝ)+width D.b X)*ceiling X+
      saving γ X ≤ L X := by
  have t := (width_limit D.small).add (width_limit D.bpos)
  have w := ((t.mul ceiling_limit).const_add (3*D.τ)).add (saving_small g)
  rw [mul_one,add_zero] at w
  filter_upwards [good_logs,w.eventually (gt_mem_nhds D.room)] with X h u
  rw [← div_le_one h.2.1]
  refine le_trans ?_ u.le
  have l := h.2.1
  have f := h.2.2
  apply le_of_eq
  field_simp

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {ρ γ : ℝ} {D : Layout ρ γ} {X d : ℕ}

def allowed (D : Layout ρ γ) (X d : ℕ) := 1 ≤ d ∧ (d:ℝ) ≤ exp (D.τ*L X)

structure Ready (D : Layout ρ γ) (X : ℕ) : Prop where
  logs : 2 ≤ X ∧ 0 < L X ∧ 0 < F X
  cost : 0 < ceiling X
  gap : log 3 ≤ saving γ X
  large : D.m ≤ width D.a X
  order : width D.a X ≤ width D.b X
  fit : 3*D.τ*L X + ((width D.a X:ℝ) + width D.b X) * ceiling X + saving γ X ≤ L X
  force : ∀ s : ℕ, (s:ℝ) * width D.b X ≤ ρ*L X + width D.b X →
      (2:ℝ)^s * saving γ X * 4*D.m^2 ≤ width D.a X * fraction D.m ^ s

theorem ready_eventually (D : Layout ρ γ) (g : 0 < γ) (u : γ < 1) :
    ∀ᶠ X : ℕ in atTop, Ready D X := by
  filter_upwards [good_logs,F_top.eventually (eventually_ge_atTop 1),
    (saving_large g).eventually (eventually_ge_atTop (log 3)),
    (width_top D.small).eventually (eventually_ge_atTop D.m),D.fits u,D.power]
      with X h t z a b v
  have e : width D.a X ≤ width D.b X :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right D.longer (div_nonneg h.2.1.le h.2.2.le))
  exact ⟨h,by unfold ceiling; linarith [log_nonneg t],z,a,e,b,v⟩

theorem Ready.bpos (w : Ready D X) : 0 < width D.b X :=
  lt_of_lt_of_le (by have := D.fine;omega : 0 < D.m) (w.large.trans w.order)

theorem Ready.budget (w : Ready D X) (hd : allowed D X d) :
    (d:ℝ)^3 * exp (((width D.a X:ℝ) + width D.b X) * ceiling X) * exp (saving γ X) ≤ X := by
  have x : 0 < X := by linarith [w.logs.1]
  have e := Real.exp_le_exp.mpr w.fit
  rw [show 3*D.τ*L X = ((3:ℕ):ℝ)*(D.τ*L X) by push_cast;ring,
    exp_add,exp_add,exp_nat_mul,show exp (L X) = X from exp_log (by positivity)] at e
  refine le_trans ?_ e
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd.2 3)
      (exp_pos _).le) (exp_pos _).le

theorem Ready.spent (w : Ready D X) (hd : allowed D X d) :
    (d:ℝ)^3 ≤ X * exp (-(saving γ X)) := by
  have t := w.budget hd
  have v : 1 ≤ exp (((width D.a X:ℝ) + width D.b X) * ceiling X) :=
    one_le_exp (mul_nonneg (by positivity) w.cost.le)
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) v)
    (exp_pos _).le) t

theorem Ready.room (w : Ready D X) (hd : allowed D X d) :
    exp (((width D.a X:ℝ) + width D.b X) * ceiling X) * (d:ℝ)^2 ≤ X := by
  have v := one_le_exp (exp_pos (γ*F X)).le
  have y : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  have z : (d:ℝ)^2 ≤ (d:ℝ)^3 := pow_le_pow_right₀ y (by decide)
  apply le_trans _ (w.budget hd)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) v)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right z (exp_pos _).le

theorem Ready.period (w : Ready D X) (hd : allowed D X d) {T : Finset ℕ}
    (t : Tame (F X) T) (h : T.card ≤ 2 * width D.a X) :
    (PF.modP T:ℝ) * (d:ℝ)^2 ≤ X * exp (-(saving γ X)) := by
  have c : (T.card:ℝ) ≤ (width D.a X:ℝ) + width D.b X := by
    exact_mod_cast (by have := w.order;omega : T.card ≤ width D.a X + width D.b X)
  have z := (tame_product_exact t).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right c w.cost.le))
  have y : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (w.budget hd)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ y (by decide)) z (Nat.cast_nonneg _) (by positivity)

theorem Ready.factors (w : Ready D X) (hd : allowed D X d)
    {P A : Finset ℕ} (p : Tame (F X) P) (a : Tame (F X) A)
    (cp : P.card = width D.a X) (ca : A.card ≤ width D.b X) :
    PF.modP P * PF.modP A ≤ 2*X/d^2 := by
  have z := mul_le_mul (tame_product_exact p) (tame_product_exact a)
    (Nat.cast_nonneg _) (exp_pos _).le
  rw [← exp_add,← add_mul,cp] at z
  have t := z.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (Nat.cast_le.mpr ca)) w.cost.le))
  have y := (mul_le_mul_of_nonneg_right t (sq_nonneg (d:ℝ))).trans (w.room hd)
  rw [Nat.le_div_iff_mul_le (by have := hd.1; positivity)]
  exact le_trans (by exact_mod_cast y : PF.modP P * PF.modP A * d^2 ≤ X) (by omega)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {ρ γ : ℝ} {D : Layout ρ γ} {X d s n : ℕ} {T P : Finset ℕ}

theorem Ready.core (w : Ready D X) (h : 2 * width D.a X ≤ T.card) :
    ∃ P ⊆ T, P.card = width D.a X ∧ ∀ p ∈ P, D.m ≤ p := by
  let U := T.filter fun p => p < D.m
  have t : U ⊆ range D.m := fun p e => mem_range.mpr (mem_filter.mp e).2
  have a := card_le_card t
  rw [card_range] at a
  have c : width D.a X ≤ (T \ U).card := by
    have := card_sdiff_add_card_eq_card (show U ⊆ T from filter_subset _ _)
    have := w.large
    omega
  obtain ⟨P,hp,e⟩ := exists_subset_card_eq c
  refine ⟨P,hp.trans sdiff_subset,e,?_⟩
  intro p z
  obtain ⟨u,v⟩ := mem_sdiff.mp (hp z)
  exact le_of_not_gt fun l => v (mem_filter.mpr ⟨u,l⟩)

theorem modP_lower (hp : ∀ p ∈ P, p.Prime) :
    exp ((P.card:ℝ)/2) ≤ (PF.modP P:ℝ) := by
  have a : (2:ℕ)^P.card ≤ PF.modP P := by
    rw [← prod_const]
    exact prod_le_prod fun p e => (hp p e).two_le
  have v : (P.card:ℝ)/2 ≤ P.card*log 2 := by
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) P.card]
  apply (exp_le_exp.mpr v).trans
  rw [exp_nat_mul,exp_log (by norm_num)]
  exact_mod_cast a

theorem Ready.exponent (w : Ready D X)
    (hs : (s:ℝ) * width D.b X ≤ ρ*L X + width D.b X) :
    2 * (2:ℝ)^s * saving γ X ≤ width D.a X * fraction D.m^s / (2*(D.m:ℝ)^2) ∧
    width D.a X * fraction D.m^s / (2*(D.m:ℝ)^2) ≤ width D.a X / (2:ℝ) := by
  have z : (3:ℝ) ≤ D.m := by exact_mod_cast D.fine
  have v : 0 < (D.m:ℝ) := by linarith
  obtain ⟨f,g⟩ := fraction_range D.fine
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [w.force s hs]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have a : fraction D.m ^ s ≤ (D.m:ℝ)^2 := (pow_le_one₀ f.le g).trans (by nlinarith)
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (width D.a X))]

theorem Ready.drop (w : Ready D X) {Y : ℕ} (yy : PF.modP P * PF.modP P ≤ Y)
    (hp : ∀ p ∈ P, p.Prime) (cp : P.card = width D.a X)
    (hs : (s:ℝ) * width D.b X ≤ ρ*L X + width D.b X) :
    1/(PF.modP P:ℝ) + (PF.modP P:ℝ)/Y +
      exp (-(P.card * fraction D.m ^ s / (2*(D.m:ℝ)^2))) ≤
        exp (-(saving γ X)) ^ (2^s:ℕ) := by
  have i := modP_pos hp
  have z : 0 < Y := lt_of_lt_of_le (by positivity) yy
  have t : (PF.modP P:ℝ)/Y ≤ 1/(PF.modP P:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast yy
  let R := width D.a X * fraction D.m ^ s / (2*(D.m:ℝ)^2)
  obtain ⟨a,b⟩ := w.exponent hs
  have u : 1/(PF.modP P:ℝ) ≤ exp (-R) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos R) ((exp_le_exp.mpr b).trans (by
      simpa only [cp] using modP_lower hp))
  have h : 3 * exp (-R) ≤ exp (-(saving γ X)) ^ (2^s:ℕ) := by
    rw [← exp_nat_mul,← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_exp,log_exp]
    push_cast
    have v := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s))
      (show 0 ≤ saving γ X from (exp_pos _).le)
    dsimp only [R]
    linarith only [v,a,w.gap]
  rw [cp]
  exact le_trans (by change _ + exp (-R) ≤ _;linarith only [t,u]) h

theorem Ready.long_sum (w : Ready D X) (hd : allowed D X d) (t : Tame (F X) T)
    (h : 2 * width D.a X ≤ T.card) (ht : (T.card:ℝ) ≤ ρ*L X)
    (hn : n ≤ 2*X/d^2) (u : RootFamily) :
    |∑ x ∈ range n, signal (shifted u) T x| ≤ exp (-(saving γ X)) * (48*(↑(2*X/d^2:ℕ):ℝ)) := by
  obtain ⟨P,sub,e,l⟩ := w.core h
  have a := t.subset sub
  obtain ⟨s,v,b⟩ := make_blocks w.bpos sub (fun _ y q =>
    w.factors hd a (t.subset y) e q)
  have z : (s:ℝ) * width D.b X ≤ ρ*L X + width D.b X :=
    le_trans (by exact_mod_cast v : (s:ℝ)*width D.b X ≤ (T.card:ℝ)+width D.b X)
      (add_le_add ht le_rfl)
  have pp (p : ℕ) (y : p ∈ P) := (a p y).1
  have k := w.factors hd a a e (e.le.trans w.order)
  have y := modP_pos pp
  have i := lt_of_lt_of_le (Nat.mul_pos y y) k
  have j := natural_bound i y (dvd_refl _) D.fine b (fun p c => (t p c).1) l
    (hn.trans (by omega)) u
  have o := le_of_pow_le_pow_left₀ (by positivity) (exp_pos _).le
    (j.trans (w.drop k pp e z))
  exact (div_le_iff₀ (by positivity)).mp o

theorem Ready.approx (w : Ready D X) (hd : allowed D X d) (t : Tame (F X) T)
    (ht : (T.card:ℝ) ≤ ρ*L X) (hn : n ≤ 2*X/d^2) (u : RootFamily) :
    |(∑ x ∈ range n, signal (shifted u) T x) - (n:ℝ)/PF.modP T| * (d:ℝ)^2 ≤
      98*X * exp (-(saving γ X)) := by
  have a : ((↑(2*X/d^2:ℕ):ℝ)*(d:ℝ)^2) ≤ 2*X := by exact_mod_cast Nat.div_mul_le_self (2*X) (d^2)
  have b := modP_pos (P := T) fun p e => (t p e).1
  rcases le_total T.card (2 * width D.a X) with h|h
  · have j := periodic_prefix b (field_period u T) (signal_abs (shifted_binary u T) (Subset.refl _))
      (signal_sum t u) n
    apply le_trans (mul_le_mul_of_nonneg_right j (sq_nonneg _))
    linarith only [w.period hd t h,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (exp_pos (-(saving γ X))).le]
  have c : (PF.modP T:ℝ)⁻¹ ≤ exp (-(saving γ X)) := by
    have h0 : 0 ≤ ρ*L X := (Nat.cast_nonneg _).trans ht
    obtain ⟨g₁,g₂⟩ := w.exponent (s := 0) (by
      simp only [Nat.cast_zero,zero_mul]
      positivity)
    have g := g₁.trans g₂
    rw [pow_zero] at g
    rw [exp_neg]
    rw [← one_div,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    refine (exp_le_exp.mpr ?_).trans (modP_lower (fun p e => (t p e).1))
    have r : 2*(width D.a X:ℝ) ≤ (T.card:ℝ) := by exact_mod_cast h
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _))
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/PF.modP T),div_eq_mul_inv]
  refine le_trans (mul_le_mul_of_nonneg_right
    (add_le_add (w.long_sum hd t h ht hn u)
      (mul_le_mul (Nat.cast_le.mpr hn) c (by positivity) (by positivity))) (sq_nonneg _)) ?_
  linarith only [mul_le_mul_of_nonneg_left a (exp_pos (-(saving γ X))).le]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06
open Finset Real
noncomputable section

theorem rootBit_sq {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) (z : ZMod p) :
    rootBit p (a^2*z) = rootBit p z := by
  rw [rootBit_value,rootBit_value,map_mul,map_pow,quadraticChar_sq_one ha,one_mul]
  simp [ha]

def residueRoot (d c : ℕ) : RootFamily := fun p => -((d*c:ℕ) : ZMod p) * ((d:ZMod p)^2)⁻¹

theorem signal_square_step {T : Finset ℕ} {d : ℕ} (hp : ∀ p ∈ T, p.Prime)
    (hd : ∀ p ∈ T, ¬ p ∣ d) (c n : ℕ) :
    signal (shifted 0) T (d^2*n + d*c) = signal (shifted (residueRoot d c)) T n := by
  apply prod_congr rfl
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  have a : (d:ZMod p) ≠ 0 := fun e => hd p h ((ZMod.natCast_eq_zero_iff d p).mp e)
  unfold shifted
  rw [← rootBit_sq a (residueRoot d c p - n)]
  congr 1
  simp only [Pi.zero_apply,zero_sub,residueRoot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  field_simp
  ring

def onMultiples (d : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := if d ∣ x then f x else 0

theorem sum_on_multiples (f : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ x ∈ range (d*n), onMultiples d f x = ∑ y ∈ range n, f (d*y) := by
  unfold onMultiples
  rw [← sum_filter]
  symm
  apply sum_bij (fun y _ => d*y)
  · intro y hy
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hy) hd),
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  · intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    obtain ⟨y,rfl⟩ := v
    exact ⟨y,mem_range.mpr (lt_of_mul_lt_mul_left (mem_range.mp u) hd.le),rfl⟩
  · exact fun _ _ => rfl

theorem sum_grid (f : ℕ → ℝ) (d n : ℕ) :
    ∑ x ∈ range (d*n), f x = ∑ y ∈ range n, ∑ c ∈ range d, f (d*y+c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem square_split {T : Finset ℕ} {d : ℕ} (hp : ∀ p ∈ T, p.Prime)
    (hd : 0 < d) (cop : ∀ p ∈ T, ¬ p ∣ d) (n : ℕ) :
    ∑ x ∈ range (d^2*n), onMultiples d (signal (shifted 0) T) x =
      ∑ c ∈ range d, ∑ y ∈ range n, signal (shifted (residueRoot d c)) T y := by
  rw [sq,mul_assoc,sum_on_multiples _ hd,sum_grid,sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun y _ => ?_
  rw [show d*(d*y+c) = d^2*y+d*c by ring,signal_square_step hp cop]

theorem square_main {X a b m n d : ℕ} {F : ℝ} {T : Finset ℕ}
    (h : Room (log X) F a b m) (ht : Tame F T) (hx : 0 < X)
    (limit : T.card ≤ m) (hd : 0 < d) (cop : ∀ p ∈ T, ¬ p ∣ d) (hn : n ≤ 2*X) :
    |(∑ x ∈ range (d^2*n), onMultiples d (signal (shifted 0) T) x) -
       (↑(d^2*n : ℕ):ℝ) / d / PF.modP T| ≤ d * (50 * noise X F m) := by
  rw [square_split (fun p a => (ht p a).1) hd cop]
  have eq : (↑(d^2*n : ℕ):ℝ) / d / PF.modP T =
      ∑ _c ∈ range d, (n:ℝ) / PF.modP T := by
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    have : 0 < PF.modP T := modP_pos fun _ a => (ht _ a).1
    field_simp
  rw [eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have u := sum_le_card_nsmul (range d) _ (50 * noise X F m)
    (fun c _ => prefix_approx h ht hx limit (residueRoot d c) hn)
  rwa [card_range,nsmul_eq_mul] at u

theorem trim_prefix {f : ℕ → ℝ} {c : ℝ} (hc : |c| ≤ 1)
    (hf : ∀ x, |f x| ≤ 1) {A N : ℕ} (h : A ≤ N) :
    |(∑ x ∈ range N, f x) - N*c| ≤
      |(∑ x ∈ range A, f x) - A*c| + 2 * (↑(N-A:ℕ) : ℝ) := by
  have r : (N:ℝ)*c = A*c + ((N-A : ℕ):ℝ)*c := by rw [Nat.cast_sub h]; ring
  have u := sum_le_card_nsmul (Ico A N) (fun i => |f i|) (1:ℝ) (fun i _ => hf i)
  rw [Nat.card_Ico,nsmul_eq_mul,mul_one] at u
  rw [← sum_range_add_sum_Ico f h,r,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add (le_refl _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N-A)),two_mul]
  exact add_le_add ((abs_sum_le_sum_abs _ _).trans u) (mul_le_of_le_one_right (Nat.cast_nonneg _) hc)

theorem square_prefix {X a b m N d : ℕ} {F : ℝ} {T : Finset ℕ}
    (h : Room (log X) F a b m) (ht : Tame F T) (hx : 0 < X)
    (limit : T.card ≤ m) (hd : 0 < d) (cop : ∀ p ∈ T, ¬ p ∣ d) (hn : N ≤ 2*X) :
    |(∑ x ∈ range N, onMultiples d (signal (shifted 0) T) x) -
       (N:ℝ) / d / PF.modP T| ≤ 52 * (d:ℝ)^2 * noise X F m := by
  let n := N / d^2
  let A := d^2*n
  let f := onMultiples d (signal (shifted 0) T)
  let c := (d:ℝ)⁻¹ * (PF.modP T:ℝ)⁻¹
  have c1 : |c| ≤ 1 := by
    have l : (1:ℝ) ≤ d := by exact_mod_cast hd
    have t : (1:ℝ) ≤ PF.modP T := by exact_mod_cast modP_pos (P := T) (fun _ h => (ht _ h).1)
    rw [abs_of_nonneg (by unfold c; positivity)]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ t)).trans
      (inv_le_one_of_one_le₀ l)
  have hf (x : ℕ) : |f x| ≤ 1 := by
    unfold f onMultiples
    split
    · exact (signal_abs (shifted_binary 0 T) (Subset.refl _) x).le
    · norm_num
  have ha : A ≤ N := Nat.mul_div_le _ _
  have r : N-A < d^2 := by
    have t := Nat.mod_add_div N (d^2)
    have dz : 0 < d^2 := by positivity
    have z := Nat.mod_lt N dz
    unfold A n
    omega
  have r' : ((N-A : ℕ):ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast r.le
  have a1 := trim_prefix c1 hf ha
  have b1 := square_main h ht hx limit hd cop ((Nat.div_le_self N (d^2)).trans hn)
  simp only [div_eq_mul_inv,mul_assoc] at b1 ⊢
  unfold c at a1
  apply a1.trans
  have u : 1 ≤ noise X F m :=
    le_trans (Real.one_le_exp (by linarith [h.big])) (noise_lower h hx)
  have v : (d:ℝ) ≤ (d:ℝ)^2 := by
    have t : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  change |(∑ x ∈ range A, f x) - (A:ℝ) * ((d:ℝ)⁻¹ * (PF.modP T:ℝ)⁻¹)| ≤ _ at b1
  nlinarith [mul_le_mul_of_nonneg_right v (show 0 ≤ noise X F m by linarith),
    mul_le_mul_of_nonneg_left u (sq_nonneg (d:ℝ))]

theorem square_interval {X a b m l r d : ℕ} {F : ℝ} {T : Finset ℕ}
    (h : Room (log X) F a b m) (ht : Tame F T) (hx : 0 < X)
    (limit : T.card ≤ m) (hd : 0 < d) (cop : ∀ p ∈ T, ¬ p ∣ d)
    (hl : l ≤ r) (hr : r ≤ 2*X) :
    |(∑ x ∈ Ico l r, onMultiples d (signal (shifted 0) T) x) -
       (↑(r-l:ℕ):ℝ) / d / PF.modP T| ≤ 104 * (d:ℝ)^2 * noise X F m := by
  have a1 := square_prefix h ht hx limit hd cop hr
  have a2 := square_prefix h ht hx limit hd cop (hl.trans hr)
  rw [sum_Ico_eq_sub _ hl,Nat.cast_sub hl,sub_div,sub_div,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  linarith

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {ρ γ : ℝ} {D : Layout ρ γ} {X d n l r : ℕ} {T : Finset ℕ}

theorem Ready.grid (w : Ready D X) (hd : allowed D X d) (t : Tame (F X) T)
    (ht : (T.card:ℝ) ≤ ρ*L X) (hn : n ≤ 2*X/d^2) (cop : ∀ p ∈ T, ¬ p ∣ d) :
    |(∑ x ∈ range (d^2*n), onMultiples d (signal (shifted 0) T) x) -
       (↑(d^2*n:ℕ):ℝ)/d/PF.modP T| * d ≤ 98*X * exp (-(saving γ X)) := by
  have dp := hd.1
  have dv : (0:ℝ) < d := Nat.cast_pos.mpr dp
  rw [square_split (fun _ e => (t _ e).1) dp cop]
  have eq : (↑(d^2*n:ℕ):ℝ)/d/PF.modP T =
      ∑ _c ∈ range d, (n:ℝ)/PF.modP T := by
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    have i : 0 < PF.modP T := modP_pos fun _ e => (t _ e).1
    field_simp
  rw [eq,← sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) dv.le)
  apply le_of_mul_le_mul_right _ dv
  rw [mul_assoc,← sq,sum_mul]
  exact (sum_le_card_nsmul _ _ _ (fun c _ => w.approx hd t ht hn (residueRoot d c))).trans_eq
    (by rw [card_range,nsmul_eq_mul,mul_comm])

theorem Ready.prefixBound (w : Ready D X) (hd : allowed D X d) (t : Tame (F X) T)
    (ht : (T.card:ℝ) ≤ ρ*L X) (hn : n ≤ 2*X) (cop : ∀ p ∈ T, ¬ p ∣ d) :
    |(∑ x ∈ range n, onMultiples d (signal (shifted 0) T) x) -
       (n:ℝ)/d/PF.modP T| * d ≤ 100*X * exp (-(saving γ X)) := by
  let A := d^2*(n/d^2)
  let f := onMultiples d (signal (shifted 0) T)
  let c := (d:ℝ)⁻¹ * (PF.modP T:ℝ)⁻¹
  have dp := hd.1
  have i : 0 < PF.modP T := modP_pos fun _ e => (t _ e).1
  have q : |c| ≤ 1 := by
    have a : 1 ≤ (d:ℝ) := by exact_mod_cast dp
    have b : 1 ≤ (PF.modP T:ℝ) := by exact_mod_cast (show 1 ≤ PF.modP T from i)
    rw [abs_of_nonneg (by unfold c; positivity)]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ b)).trans
      (inv_le_one_of_one_le₀ a)
  have hf (x : ℕ) : |f x| ≤ 1 := by
    unfold f onMultiples
    split
    · exact (signal_abs (shifted_binary 0 T) (Subset.refl _) x).le
    · norm_num
  have h : n-A < d^2 := by
    have dz : 0 < d^2 := by positivity
    have z := Nat.mod_lt n dz
    have a := Nat.mod_add_div n (d^2)
    unfold A
    omega
  have error : ((↑(n-A:ℕ):ℝ))*d ≤ X * exp (-(saving γ X)) := by
    apply le_trans _ (w.spent hd)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) (Nat.cast_nonneg _)
  have u := w.grid hd t ht (Nat.div_le_div_right (c := d^2) hn) cop
  have e := trim_prefix q hf (Nat.mul_div_le n (d^2))
  simp only [div_eq_mul_inv,mul_assoc] at u ⊢
  unfold c at e
  refine le_trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) d)) ?_
  change |(∑ x ∈ range A, f x) - (A:ℝ)*((d:ℝ)⁻¹*(PF.modP T:ℝ)⁻¹)| * d ≤ _ at u
  linarith only [u,error]

theorem Ready.interval (w : Ready D X) (hd : allowed D X d) (t : Tame (F X) T)
    (ht : (T.card:ℝ) ≤ ρ*L X) (hl : l ≤ r) (hr : r ≤ 2*X) (cop : ∀ p ∈ T, ¬ p ∣ d) :
    |(∑ x ∈ Ico l r, onMultiples d (signal (shifted 0) T) x) -
       (↑(r-l:ℕ):ℝ)/d/PF.modP T| ≤ 200*X * exp (-(saving γ X))/d := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd.1),sum_Ico_eq_sub _ hl,Nat.cast_sub hl,
    sub_div,sub_div,sub_sub_sub_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg _))
  linarith only [w.prefixBound hd t ht hr cop,w.prefixBound hd t ht (hl.trans hr) cop]

end
end GoldbachResearchTail.PF06.Balance
