import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part03

-- Dy03Rates
/-! 两段都用固定正幂。参数 j 规定最多同时按多少个大模数取公倍数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter
noncomputable section

def spanLevel (X : ℕ) := level X (1/128)
def reach (j : ℕ) := (j:ℝ) + 2*exp 800000 + 2
def exponent (j : ℕ) := 1 / (256 * reach j)
def powerLevel (j X : ℕ) := level X (exponent j)

variable {X R D j : ℕ} {c A : ℝ}

theorem reach_lower (j : ℕ) : 2 ≤ reach j := by
  exact le_add_of_nonneg_left (by positivity)

theorem reach_pos (j : ℕ) : 0 < reach j := lt_of_lt_of_le (by norm_num) (reach_lower _)

theorem exponent_range (j : ℕ) : 0 < exponent j ∧ exponent j < 1/2 := by
  have h1 := reach_pos j
  rw [exponent]
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [reach_lower j]

theorem fixed_top {θ : ℝ} (h : 0 < θ) : Tendsto (fun X : ℕ => level X θ) atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_level h) cutoff_top

theorem span_top : Tendsto spanLevel atTop atTop := fixed_top (by norm_num : (0:ℝ) < 1/128)

theorem power_top (j : ℕ) : Tendsto (powerLevel j) atTop atTop :=
  fixed_top (exponent_range j).1

theorem span_bounds : ∀ᶠ X : ℕ in atTop, (spanLevel X)^128 ≤ X ∧ X ≤ (spanLevel X)^256 := by
  filter_upwards [span_top.eventually_ge_atTop 2,eventually_ge_atTop 1] with X h hx
  have hR : (2:ℝ) ≤ spanLevel X := by exact_mod_cast h
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have h1 : (spanLevel X:ℝ) ≤ (X:ℝ)^((1:ℝ)/128) := Nat.floor_le (by positivity)
  have h2 : (X:ℝ)^((1:ℝ)/128) < (spanLevel X:ℝ)+1 := Nat.lt_floor_add_one _
  have he : ((X:ℝ)^((1:ℝ)/128))^128 = X := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  constructor
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 128
    rw [he] at hh
    exact_mod_cast hh
  · have h3 : (X:ℝ)^((1:ℝ)/128) ≤ (spanLevel X:ℝ)^2 := h2.le.trans (by nlinarith only [hR])
    have hh := pow_le_pow_left₀ (by positivity) h3 128
    rw [he,← pow_mul,show 2*128 = 256 by decide] at hh
    exact_mod_cast hh

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve in
theorem WheelLimit.horizon (hw : WheelLimit c) (hc : 0 < c) (ha : 1 ≤ A) :
    ∀ᶠ X : ℕ in atTop, Horizon X (spanLevel X) A := by
  have hA : ∀ᶠ X : ℕ in atTop, A ≤ (spanLevel X:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp span_top).eventually_ge_atTop A
  have ht := natLog_top.comp height_top
  filter_upwards [span_top.eventually_ge_atTop 16,span_bounds,
    height_below_power (by norm_num : (0:ℝ) < 1/128),hA,span_top.eventually
      (natLog_top.eventually_ge_atTop 2),log_le_height,cutoff_top.eventually_ge_atTop 4,
    cutoff_height,height_top.eventually_ge_atTop 4,ht.eventually_ge_atTop 2,
    height_cost,height_top.eventually (hw.harmonic hc),
    ht.eventually (log_sqrt_small (by norm_num : (0:ℝ) < 1/4)),
    height_top.eventually (hw.saving hc)]
    with X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  change sieveHeight X < spanLevel X at h3
  refine ⟨h1,h2.1,h2.2,h3.le,ha,h4,h5,h6.trans (Nat.cast_le.mpr h3.le),h7,h8,h9,
    lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) h10,h11,h12,?_,h14 _ h8⟩
  change log (log (sieveHeight X)) ≤ 1/4 * sqrt (log (sieveHeight X)) at h13
  linarith only [h13]

theorem separation (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, reach j * log (powerLevel j X) ≤ log (spanLevel X) := by
  filter_upwards [span_bounds,eventually_ge_atTop 1,power_top j |>.eventually_ge_atTop 2]
    with X hs hx hd
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hd' : (0:ℝ) < powerLevel j X := by exact_mod_cast (show 0 < powerLevel j X by omega)
  have hr := reach_pos j
  have h1 := log_le_log hx' (show (X:ℝ) ≤ (spanLevel X:ℝ)^256 by exact_mod_cast hs.2)
  rw [Real.log_pow,Nat.cast_ofNat] at h1
  have h2 := log_le_log hd' (show (powerLevel j X:ℝ) ≤ (X:ℝ)^(exponent j) from
    Nat.floor_le (by positivity))
  rw [Real.log_rpow hx',exponent,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h2
  linarith only [h1,h2]

theorem separation_pow (h : reach j * log D ≤ log R) (hd : 1 < D) (hr : 0 < R) :
    D^(j+1) ≤ R := by
  have hd1 : (1:ℝ) < D := by exact_mod_cast hd
  have hd' := zero_lt_one.trans hd1
  have h1 : ((j:ℝ)+1) ≤ reach j := by unfold reach; linarith [exp_pos 800000]
  have he : (D:ℝ)^(j+1) ≤ R := by
    rw [← Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr hr),Real.log_pow,
      Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right h1 (log_pos hd1).le).trans h
  exact_mod_cast he

structure Regime (X : ℕ) [SieveScale X] (D R j : ℕ) (A : ℝ) : Prop extends Horizon X R A where
  inside : sieveHeight X ≤ D
  available : D^(j+1) ≤ R
  ample : 1024 * logMass X ≤ principal X D R

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem WheelLimit.regime (hw : WheelLimit c) (hc : 0 < c) (ha : 1 ≤ A) (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, Regime X (powerLevel j X) (spanLevel X) j A := by
  filter_upwards [hw.horizon hc ha,height_below_power (exponent_range j).1,
    power_top j |>.eventually_ge_atTop 2,separation j,(power_top j).eventually (hw.bounds hc),
    span_top.eventually (hw.bounds hc),span_top.eventually (natSq_top.eventually (hw.bounds hc))]
    with X h h1 hd h2 h3 h4 h5
  have hh := separation_pow h2 hd h.rpos
  refine ⟨h,h1.le,hh,h.full ?_ ?_⟩
  · have hdr := (Nat.le_self_pow (n := j+1) (by omega) _).trans hh
    apply long_segment hc hd hdr h3 h4
    have hld : 0 ≤ log (powerLevel j X) :=
      log_nonneg (Nat.one_le_cast.mpr (by omega))
    apply le_trans _ h2
    apply mul_le_mul_of_nonneg_right _ hld
    unfold reach
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact last_segment hc (lt_of_lt_of_le (by decide : 1 < 16) h.large) h4 h5

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Design
/-! 在固定正幂范围上，同一非负权重近似配平许可余类。余量和误差都以每格自身的主项为单位。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Finset
noncomputable section

def arena (X : ℕ) [SieveScale X] (D R : ℕ) := marked X D ∪ basket X D R

def unitMass (X : ℕ) [SieveScale X] := logMass X * saving (cutoff X)
def ideal (X : ℕ) [SieveScale X] := model (cutoff X) (unitMass X)
def candidateWeight (X : ℕ) [SieveScale X] (D R q : ℕ) : ℝ :=
  2 * logMass X / principal X D R * tickets X D R q

variable {X D R j d q a N : ℕ} {A x y z δ : ℝ}

theorem Near.scale (h : Near δ x y) (hz : 0 ≤ z) : Near δ (z*x) (z*y) := by
  rw [Near,← mul_sub,abs_mul,abs_of_nonneg hz,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left h hz

theorem Near.lo (h : Near δ x y) : (1-δ)*y ≤ x := by
  linarith only [(abs_sub_le_iff.mp h).2]

theorem Near.hi (h : Near δ x y) : x ≤ (1+δ)*y := by
  linarith only [(abs_sub_le_iff.mp h).1]

theorem precision_nonneg (N : ℕ) : 0 ≤ precision N := by unfold precision; positivity

theorem precision_cost (h : 4 ≤ N) : 16 * (N:ℝ)^3 * precision N ≤ 1 := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast h
  have h0 : (0:ℝ) < N := by linarith
  have h6 := pow_le_pow_left₀ (by norm_num) hn 6
  unfold precision
  field_simp
  linarith

theorem precision_small (h : 4 ≤ N) : precision N ≤ 1/4 := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast h
  have h0 : (0:ℝ) < N := by linarith
  have he := pow_le_pow_left₀ (by norm_num) hn 9
  rw [precision,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem Regime.range [SieveScale X] (h : Regime X D R j A) : D ≤ R :=
  (Nat.le_self_pow (by omega : j+1 ≠ 0) _).trans h.available

theorem Regime.cut [SieveScale X] (h : Regime X D R j A) : cutoff X ≤ D := h.cover.trans h.inside

theorem Regime.source_pos [SieveScale X] (h : Regime X D R j A) : 0 < logMass X :=
  mass_pos (h.large.trans h.xlarge)

theorem Regime.ideal_pos [SieveScale X] (h : Regime X D R j A) (hd : 0 < d) : 0 < ideal X d :=
  model_pos _ (mul_pos h.source_pos (saving_pos _)) hd

theorem Regime.supply_pos [SieveScale X] (h : Regime X D R j A) : 0 < principal X D R :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.source_pos) h.ample

theorem Regime.weight_nonneg [SieveScale X] (h : Regime X D R j A) (q : ℕ) : 0 ≤ candidateWeight X D R q :=
  mul_nonneg (div_nonneg (mul_nonneg (by norm_num) h.source_pos.le) h.supply_pos.le)
    (tickets_nonneg _ _ _ _)

theorem Regime.weight_limit [SieveScale X] (h : Regime X D R j A) (q : ℕ) :
    2 * candidateWeight X D R q ≤ if q ∈ basket X D R then 1 else 0 := by
  unfold candidateWeight
  split
  · rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_one h.supply_pos]
    have ht := h.tickets_limit D q
    linarith only [h.ample,mul_le_mul_of_nonneg_left ht h.source_pos.le]
  · next hh => simp only [tickets_zero hh,mul_zero,le_refl]

theorem Regime.safe [SieveScale X] (h : Regime X D R j A) (hq : q ∈ arena X D R) :
    Safe X (cutoff X) D q := by
  have hd := (Nat.pow_le_pow_left h.range 2).trans_lt h.interior
  exact (mem_union.mp hq).elim (safe_prime (fun _ => prime_above hd)) h.basket_safe

theorem Regime.left [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hd : 0 < d) (hd' : d ≤ R) (ha : Permit X (cutoff X) D d a) :
    Near (precision (sieveHeight X)) (2 * (cell (marked X D) d a).card) (ideal X d) := by
  have h1 := h.source_estimate hp hx h.cut hd
    (hd'.trans (Nat.le_self_pow (by decide) _)) ha
  rw [ideal,model,unitMass,mul_div_assoc]
  exact h1.scale (by norm_num : (0:ℝ) ≤ 2)

theorem Regime.right [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hd : 0 < d) (hd' : d ≤ R) (ha : Permit X (cutoff X) D d a) :
    Near (precision (sieveHeight X)) (∑ q ∈ cell (arena X D R) d a, candidateWeight X D R q)
      (ideal X d) := by
  have h1 := h.tickets_estimate hp hx h.cut (show basket X D R ⊆ arena X D R from
    subset_union_right) hd hd' ha
  have h2 : 0 ≤ 2 * logMass X / principal X D R :=
    div_nonneg (mul_nonneg (by norm_num) h.source_pos.le) h.supply_pos.le
  simp only [candidateWeight,← mul_sum]
  convert h1.scale h2 using 1
  unfold ideal model unitMass
  rw [← mul_div_assoc,← mul_assoc (2 * logMass X / _),div_mul_cancel₀ _ h.supply_pos.ne']
  ring

theorem Regime.allowed [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hq : Safe X (cutoff X) D q) :
    Allowed D (marked X D) q := by
  intro d hd
  have hd' := mem_Icc.mp hd
  have ht := h.left hp hx hd'.1 (hd'.2.trans h.range) (hq.permit hd)
  have hv := precision_small h.growth
  have hh : 0 < (cell (marked X D) d q).card := by
    have h2 := mul_pos (by linarith only [hv] : 0 < 1-precision (sieveHeight X))
      (h.ideal_pos hd'.1)
    have h3 : (0:ℝ) < (cell (marked X D) d q).card := by linarith only [h2,ht.lo]
    exact Nat.cast_pos.mp h3
  obtain ⟨v,hv⟩ := card_pos.mp hh
  exact ⟨v,mem_cell.mp hv⟩

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Mirror
/-! 可用余类的精确识别。固定正幂时，反射区间内的所有安全点都满足原题的逐模数条件。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def trueWeight (X : ℕ) [SieveScale X] (D R m : ℕ) := candidateWeight X D R (X-m)

variable {X R D j m q d a : ℕ} {A : ℝ} {S : Finset ℕ}

theorem Regime.source_eq [SieveScale X] (h : Regime X D R j A) (hx : pure X) :
    mirror X (marked X D) = source X :=
  marked_eq hx (h.sieve.trans h.cut) h.cut
    ((Nat.pow_le_pow_left h.range 2).trans_lt h.interior)

theorem Regime.safe_iff [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hq : q ∈ interval X) :
    Safe X (cutoff X) D q ↔ Allowed D (source X) (X-q) := by
  rw [← h.source_eq hx]
  have h0 := (interval_spec hq).1
  constructor
  · intro hs d hd
    obtain ⟨n,hn,he⟩ := h.allowed hp hx hs d hd
    exact ⟨X-n,mem_image.mpr ⟨n,hn,rfl⟩,Nat.ModEq.sub_left
      (interval_spec (marked_subset _ _ hn)).1 h0 he⟩
  · intro ha p hp'
    obtain ⟨hpr,hle⟩ := mem_primes.mp hp'
    obtain ⟨n,hn,hmod⟩ := ha p (mem_Icc.mpr ⟨hpr.pos,hle⟩)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    have he := Nat.ModEq.sub_left (Nat.sub_le X v) (Nat.sub_le X q) hmod
    rw [Nat.sub_sub_self (interval_spec (marked_subset _ _ hv)).1,Nat.sub_sub_self h0] at he
    rw [← show v % p = q % p from he]
    exact h.safe (mem_union_left _ hv) _ hp'

theorem Regime.pool_iff [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X) :
    m ∈ pool X D ↔ m ∈ window X ∧ ¬Nat.Prime m ∧ Safe X (cutoff X) D (X-m) := by
  simp only [pool,eligible,clean,mem_filter]
  constructor
  · rintro ⟨⟨⟨hw,_⟩,ha⟩,hn⟩
    obtain ⟨he,hq⟩ := window_spec hw
    refine ⟨hw,hn,(h.safe_iff hp hx hq).mpr ?_⟩
    rwa [Nat.sub_sub_self he]
  · rintro ⟨hw,hn,hs⟩
    obtain ⟨he,hq⟩ := window_spec hw
    have ha := (h.safe_iff hp hx hq).mp hs
    rw [Nat.sub_sub_self he] at ha
    have hx' := (show 12 ≤ 16 by decide).trans (h.large.trans h.xlarge)
    exact ⟨⟨⟨hw,rough_of_allowed hx' h.cut hw ha⟩,ha⟩,hn⟩

theorem Regime.basket_pool [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X) :
    mirror X (basket X D R) ⊆ pool X D := by
  intro m hm
  have he := mem_filter.mp (h.basket_supply D hm)
  rw [h.pool_iff hp hx]
  refine ⟨he.1,he.2,?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  rw [Nat.sub_sub_self (interval_spec (basket_interval X D R hq)).1]
  exact h.basket_safe hq

theorem mirror_cell (hs : S ⊆ interval X) (hx : a ≤ X) (d : ℕ) :
    cell (mirror X S) d a = mirror X (cell S d (X-a)) := by
  ext m
  rw [mem_cell,mirror,mirror,mem_image,mem_image]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hm⟩
    have ht := Nat.ModEq.sub_left (Nat.sub_le X q) hx hm
    rw [Nat.sub_sub_self (interval_spec (hs hq)).1] at ht
    exact ⟨q,mem_cell.mpr ⟨hq,ht⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨h1,h2⟩ := mem_cell.mp hq
    have ht := Nat.ModEq.sub_left (interval_spec (hs h1)).1 (Nat.sub_le X a) h2
    rw [Nat.sub_sub_self hx] at ht
    exact ⟨⟨q,h1,rfl⟩,ht⟩

theorem mirror_card (hs : S ⊆ interval X) (hx : a ≤ X) (d : ℕ) :
    (cell (mirror X S) d a).card = (cell S d (X-a)).card := by
  rw [mirror_cell hs hx]
  apply card_image_iff.mpr
  intro q hq v hv he
  have hq' := (interval_spec (hs (mem_cell.mp hq).1)).1
  have hv' := (interval_spec (hs (mem_cell.mp hv).1)).1
  change X-q = X-v at he
  omega

theorem Regime.weight_mirror [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (ha : a ≤ X) (d : ℕ) :
    (∑ m ∈ cell (pool X D) d a, trueWeight X D R m) =
      ∑ q ∈ cell (arena X D R) d (X-a), candidateWeight X D R q := by
  let B := basket X D R
  have hb : B ⊆ interval X := basket_interval X D R
  have h1 : (∑ m ∈ cell (mirror X B) d a, trueWeight X D R m) =
      ∑ m ∈ cell (pool X D) d a, trueWeight X D R m := by
    apply sum_subset (filter_subset_filter _ (h.basket_pool hp hx))
    intro m hm hn
    obtain ⟨hw,_,_⟩ := (h.pool_iff hp hx).mp (mem_cell.mp hm).1
    have hh : X-m ∉ B := fun hj =>
      hn (mem_cell.mpr ⟨mem_image.mpr ⟨_,hj,Nat.sub_sub_self (window_spec hw).1⟩,(mem_cell.mp hm).2⟩)
    rw [trueWeight,candidateWeight,tickets_zero hh,mul_zero]
  rw [← h1,mirror_cell hb ha,mirror_sum ((show cell B d (X-a) ⊆ B from filter_subset _ _).trans hb)]
  have h2 : (∑ q ∈ cell B d (X-a), candidateWeight X D R q) =
      ∑ q ∈ cell (arena X D R) d (X-a), candidateWeight X D R q := by
    apply sum_subset (filter_subset_filter _ (show B ⊆ arena X D R from subset_union_right))
    intro q hq hn
    have hh : q ∉ B := fun hj => hn (mem_cell.mpr ⟨hj,(mem_cell.mp hq).2⟩)
    rw [candidateWeight,tickets_zero hh,mul_zero]
  rw [← h2]
  apply sum_congr rfl
  intro q hq
  rw [trueWeight,Nat.sub_sub_self (interval_spec (hb (mem_cell.mp hq).1)).1]

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Approx
/-! 一个与检验表无关的近似权重。空余类精确为零，非空格的误差相对于该格的源计数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def ApproxGrid (D R : ℕ) (U W : Finset ℕ) (c ε : ℝ) (w : Mass) : Prop :=
  (∀ m ∈ W, 0 ≤ w m ∧ 2*w m ≤ 1) ∧
    ∀ d : ℕ, 0 < d → d ≤ R → SmoothAt D d → ∀ a : ℕ,
      |(∑ m ∈ cell W d a, w m) - c*(cell U d a).card| ≤ ε*(cell U d a).card

variable {X R D j d a q : ℕ} {A x y z δ c ε : ℝ} {S U W : Finset ℕ} {w : Mass}

theorem Near.compare (hx : Near δ (2*x) z) (hy : Near δ y z)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (hz : 0 ≤ z) : |y-2*x| ≤ 6*δ*x := by
  have h1 : z ≤ 3*x := by
    linarith only [hx.lo,mul_le_mul_of_nonneg_right hd' hz,hz]
  have h2 := abs_sub_le y z (2*x)
  rw [abs_sub_comm z] at h2
  unfold Near at *
  linarith only [h2,hx,hy,mul_le_mul_of_nonneg_left h1 hd]

theorem Safe.smooth [SieveScale X] (h : Safe X (cutoff X) D q) (hs : SmoothAt D d)
    (ha : q % d = a % d) : Permit X (cutoff X) D d a := by
  intro p hp hpd
  have h1 := hs p hp hpd
  rw [← show q % p = a % p from Nat.ModEq.of_dvd hpd ha]
  exact ⟨h1,h p (mem_primes.mpr ⟨hp,h1⟩)⟩

theorem empty_bad [SieveScale X] (hs : ∀ m ∈ S, Safe X (cutoff X) D m) (hd : SmoothAt D d)
    (ha : ¬Permit X (cutoff X) D d a) : cell S d a = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hm =>
    ha ((hs _ (mem_cell.mp hm).1).smooth hd (mem_cell.mp hm).2)

theorem Regime.compare [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hd : 0 < d) (hd' : d ≤ R) (hs : SmoothAt D d) (q : ℕ) :
    |(∑ v ∈ cell (arena X D R) d q, candidateWeight X D R v) -
      2*(cell (marked X D) d q).card| ≤
      6*precision (sieveHeight X)*(cell (marked X D) d q).card := by
  by_cases ha : Permit X (cutoff X) D d q
  · exact (h.left hp hx hd hd' ha).compare (h.right hp hx hd hd' ha)
      (precision_nonneg _) (precision_small h.growth) (h.ideal_pos hd).le
  · rw [empty_bad (fun _ hv => h.safe hv) hs ha,empty_bad
      (fun _ hv => h.safe (mem_union_left _ hv)) hs ha]
    simp

theorem Regime.grid [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X) :
    ApproxGrid D R (source X) (pool X D) 2 (6*precision (sieveHeight X)) (trueWeight X D R) := by
  constructor
  · intro m _
    exact ⟨h.weight_nonneg _,(h.weight_limit _).trans (by split <;> norm_num)⟩
  intro d hd hd' hs a
  have he (S : Finset ℕ) : cell S d a = cell S d (a % d) := by
    simp only [cell,Nat.mod_mod]
  have ha : a % d ≤ X := (Nat.mod_lt _ hd).le.trans (hd'.trans h.xlarge)
  rw [he (pool X D),he (source X),h.weight_mirror hp hx ha,← h.source_eq hx,
    mirror_card (marked_subset X D) ha]
  exact h.compare hp hx hd hd' hs _

theorem ApproxGrid.fiber (h : ApproxGrid D R U W c ε w)
    (hd : 0 < d) (hd' : d ≤ R) (hs : SmoothAt D d) (ha : a < d) :
    |(∑ m ∈ Dy03LowSieve.fiber W d a, w m) - c*(Dy03LowSieve.fiber U d a).card| ≤
      ε*(Dy03LowSieve.fiber U d a).card := by
  simpa only [cell,Nat.mod_eq_of_lt ha] using h.2 d hd hd' hs a

theorem ApproxGrid.bound (h : ApproxGrid D R U W c ε w)
    (hd : 0 < d) (hd' : d ≤ R) (hs : SmoothAt D d) (a : ℕ) :
    2*(c-ε)*(cell U d a).card ≤ (cell W d a).card := by
  have h1 := (abs_sub_le_iff.mp (h.2 d hd hd' hs a)).2
  have h2 : ∑ m ∈ cell W d a, 2*w m ≤ ∑ _m ∈ cell W d a, (1:ℝ) :=
    sum_le_sum fun _ hm => (h.1 _ (mem_cell.mp hm).1).2
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h2
  linarith only [h1,h2]

theorem ApproxGrid.test (h : ApproxGrid D R U W c ε w)
    (hd : 0 < d) (hd' : d ≤ R) (hs : SmoothAt D d) (u : ℕ → ℝ) :
    |(∑ m ∈ W, w m * u (m % d)) - c*(∑ m ∈ U, u (m % d))| ≤
      ε*(∑ m ∈ U, |u (m % d)|) := by
  have cover (S : Finset ℕ) : ∀ m ∈ S, m % d ∈ range d :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
  rw [← sum_fiberwise_of_maps_to (cover W),← sum_fiberwise_of_maps_to (cover U),
    ← sum_fiberwise_of_maps_to (cover U) (fun m => |u (m % d)|),
    mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a ha
  change |(∑ m ∈ Dy03LowSieve.fiber W d a, w m * u (m % d)) -
     c * (∑ m ∈ Dy03LowSieve.fiber U d a, u (m % d))| ≤ ε * ∑ m ∈ Dy03LowSieve.fiber U d a, |u (m % d)|
  have he (m : ℕ) (hm : m ∈ Dy03LowSieve.fiber U d a) : u (m % d) = u a :=
    congrArg u (mem_filter.mp hm).2
  have hw (m : ℕ) (hm : m ∈ Dy03LowSieve.fiber W d a) : w m * u (m % d) = w m * u a := by
    rw [(mem_filter.mp hm).2]
  rw [sum_congr (rfl : Dy03LowSieve.fiber W d a = _) hw,sum_congr (rfl : Dy03LowSieve.fiber U d a = _) he,
    sum_congr (rfl : Dy03LowSieve.fiber U d a = _) (fun m hm => congrArg abs (he m hm)),
    ← sum_mul,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc c,
    ← sub_mul,abs_mul,← mul_assoc ε]
  exact mul_le_mul_of_nonneg_right (h.fiber hd hd' hs (mem_range.mp ha)) (abs_nonneg _)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Signed
/-! 保持同一份候选权重，定量扣除符号抵消的影响。必要的抵消尺度随 X 增长。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def variation (D : ℕ) (u : Weights) (U : Finset ℕ) :=
  ∑ m ∈ U, ∑ d ∈ Icc 1 D, |u d (m % d)|

def testLoss (X : ℕ) [SieveScale X] := 6 * precision (sieveHeight X)

variable {X R D j d a N : ℕ} {A c ε : ℝ} {U W : Finset ℕ} {w : Mass}

theorem variation_nonneg (D : ℕ) (u : Weights) (U : Finset ℕ) :
    0 ≤ variation D u U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem ApproxGrid.score_error (h : ApproxGrid D R U W c ε w) (hdr : D ≤ R) (u : Weights) :
    |(∑ m ∈ W, w m * score D u m) - c*(∑ m ∈ U, score D u m)| ≤
      ε * variation D u U := by
  simp only [score,variation,Finset.mul_sum]
  rw [sum_comm,sum_comm (s := U),sum_comm (s := U),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro d hd
  have hh := mem_Icc.mp hd
  simpa only [mul_sum] using h.test hh.1 (hh.2.trans hdr) (smooth_of_le hh.1 hh.2) (u d)

theorem ApproxGrid.signed (h : ApproxGrid D R U W 2 ε w) (hdr : D ≤ R) (u : Weights) :
    4*(∑ m ∈ U, score D u m) ≤ (∑ m ∈ W, max (score D u m) 0) +
      2*ε * variation D u U := by
  have h1 := (abs_sub_le_iff.mp (h.score_error hdr u)).2
  have h2 : 2*(∑ m ∈ W, w m * score D u m) ≤ ∑ m ∈ W, max (score D u m) 0 := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    rw [← mul_assoc]
    exact mul_le_posPart (mul_nonneg (by norm_num) (h.1 m hm).1) (h.1 m hm).2
  linarith only [h1,h2]

theorem ApproxGrid.little_cancellation (h : ApproxGrid D R U W 2 ε w)
    (hdr : D ≤ R) (u : Weights) (hu : ε * variation D u U ≤ ∑ m ∈ U, score D u m) :
    2*(∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0 := by
  linarith only [h.signed hdr u,hu]

theorem ApproxGrid.failure (h : ApproxGrid D R U W 2 ε w) (hdr : D ≤ R)
    (u : Weights)
    (hu : (∑ m ∈ W, max (score D u m) 0) < 2*(∑ m ∈ U, score D u m)) :
    0 < (∑ m ∈ U, score D u m) ∧ (∑ m ∈ U, score D u m) < ε * variation D u U := by
  have h1 : 0 ≤ (∑ m ∈ W, max (score D u m) 0) := sum_nonneg fun _ _ => le_max_right _ _
  exact ⟨by linarith only [h1,hu],lt_of_not_ge (fun he =>
    hu.not_ge (h.little_cancellation hdr u he))⟩

theorem loss_small [SieveScale X] (hn : 4 ≤ sieveHeight X) : testLoss X ≤ 1/2 := by
  have h1 : (4:ℝ) ≤ sieveHeight X := by exact_mod_cast hn
  have h0 : (0:ℝ) < sieveHeight X := by linarith
  have hh := pow_le_pow_left₀ (by norm_num) h1 9
  rw [testLoss,precision,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hh]

theorem ApproxGrid.positive (h : ApproxGrid D R U W 2 ε w)
    (hdr : D ≤ R) (he : ε ≤ 1/2) (u : Weights)
    (hu : ∀ m ∈ U, ∀ d ∈ Icc 1 D, 0 ≤ u d (m % d)) :
    3*(∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0 := by
  have hv : variation D u U = ∑ m ∈ U, score D u m :=
    sum_congr rfl fun m hm => sum_congr rfl fun d hd => abs_of_nonneg (hu m hm d hd)
  linarith only [h.signed hdr u,hv,mul_le_mul_of_nonneg_right he (variation_nonneg D u U)]

theorem ApproxGrid.triple (h : ApproxGrid D R U W 2 ε w) (he : ε ≤ 1/2)
    (hd : 0 < d) (hd' : d ≤ R) (hs : SmoothAt D d) (a : ℕ) :
    3*(cell U d a).card ≤ (cell W d a).card := by
  have h1 := h.bound hd hd' hs a
  have h2 : (3:ℝ)*(cell U d a).card ≤ (cell W d a).card := by
    linarith only [h1,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ)
      (cell U d a).card)]
  exact_mod_cast h2

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem loss_limit : Filter.Tendsto (fun X => testLoss X) Filter.atTop (nhds 0) := by
  have ht : Filter.Tendsto (fun X : ℕ => (sieveHeight X:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp height_top
  change Filter.Tendsto (fun X : ℕ => 6 * ((sieveHeight X:ℝ)^9)⁻¹) Filter.atTop (nhds 0)
  have hp := ht.inv_tendsto_atTop.pow 9
  simpa only [Pi.inv_apply,inv_pow,zero_pow (by decide : 9 ≠ 0),mul_zero] using
    hp.const_mul (6:ℝ)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Frame
/-! 固定模 b 的一个余类后，整数 q 以 q/b 作新坐标，模 d 的读数对应旧坐标的模 bd 读数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def quotientFiber (S : Finset ℕ) (b a : ℕ) := (cell S b a).image fun q => q/b
def liftPoint (b a n : ℕ) := a % b + b*n

variable {S T : Finset ℕ} {b d a n m q : ℕ}

theorem lift_base (b a n : ℕ) : liftPoint b a n ≡ a [MOD b] := by
  simp only [liftPoint,Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem lift_div (hb : 0 < b) (a n : ℕ) : liftPoint b a n / b = n := by
  rw [liftPoint,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (Nat.mod_lt a hb),zero_add]

theorem lift_cell (h : q % b = a % b) : liftPoint b a (q/b) = q := by
  rw [liftPoint,← h,Nat.mod_add_div]

theorem lift_mod (h : n ≡ m [MOD d]) (b a : ℕ) :
    liftPoint b a n ≡ liftPoint b a m [MOD b*d] :=
  (h.mul_left' b).add_left _

theorem mem_layer (hb : 0 < b) :
    n ∈ quotientFiber S b a ↔ liftPoint b a n ∈ S := by
  constructor
  · intro hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    obtain ⟨hs,he⟩ := mem_cell.mp hq
    rwa [lift_cell he]
  · intro hn
    exact mem_image.mpr ⟨_,mem_cell.mpr ⟨hn,lift_base b a n⟩,lift_div hb a n⟩

theorem layer_mono (hb : 0 < b) (h : S ⊆ T) (a : ℕ) : quotientFiber S b a ⊆ quotientFiber T b a :=
  fun _ hm => (mem_layer hb).mpr (h ((mem_layer hb).mp hm))

theorem layer_sum (hb : 0 < b) (S : Finset ℕ) (a : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ quotientFiber S b a, f (liftPoint b a n)) = ∑ q ∈ cell S b a, f q := by
  refine sum_bij' (fun n _ => liftPoint b a n) (fun q _ => q/b)
    (fun n hn => mem_cell.mpr ⟨(mem_layer hb).mp hn,lift_base _ _ _⟩)
    (fun q hq => mem_image.mpr ⟨q,hq,rfl⟩)
    (fun n _ => lift_div hb a n) (fun q hq => lift_cell (mem_cell.mp hq).2) (fun _ _ => rfl)

theorem descend (hb : 0 < b) (h : q ≡ liftPoint b a n [MOD b*d]) :
    q % b = a % b ∧ q/b ≡ n [MOD d] := by
  have hm : q % b = a % b := (h.of_mul_right d).trans (lift_base _ _ _)
  have ht : liftPoint b a (q/b) ≡ liftPoint b a n [MOD b*d] := by rwa [lift_cell hm]
  exact ⟨hm,Nat.ModEq.mul_left_cancel' hb.ne' (Nat.ModEq.add_left_cancel' (a % b) ht)⟩

theorem layer_read (hb : 0 < b) (S : Finset ℕ) (a d n : ℕ) (w : Mass) :
    (∑ m ∈ cell (quotientFiber S b a) d n, w (liftPoint b a m)) =
      ∑ q ∈ cell S (b*d) (liftPoint b a n), w q := by
  refine sum_bij' (fun m _ => liftPoint b a m) (fun q _ => q/b) ?_ ?_
    (fun m _ => lift_div hb a m) ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hi,he⟩ := mem_cell.mp hm
    exact mem_cell.mpr ⟨(mem_layer hb).mp hi,lift_mod he b a⟩
  · intro q hq
    obtain ⟨hi,he⟩ := mem_cell.mp hq
    obtain ⟨h1,h2⟩ := descend hb he
    exact mem_cell.mpr ⟨mem_image.mpr ⟨q,mem_cell.mpr ⟨hi,h1⟩,rfl⟩,h2⟩
  · intro q hq
    exact lift_cell (descend hb (mem_cell.mp hq).2).1

theorem layer_card (hb : 0 < b) (S : Finset ℕ) (a d n : ℕ) :
    ((cell (quotientFiber S b a) d n).card:ℝ) = (cell S (b*d) (liftPoint b a n)).card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using layer_read hb S a d n (fun _ => 1)

theorem layer_total (hb : 0 < b) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ S, f q) = ∑ a ∈ range b, ∑ n ∈ quotientFiber S b a, f (liftPoint b a n) := by
  have hh : ∀ q ∈ S, q % b ∈ range b := fun _ _ => mem_range.mpr (Nat.mod_lt _ hb)
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun a ha => ?_
  rw [layer_sum hb,cell,Nat.mod_eq_of_lt (mem_range.mp ha)]
  rfl

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Weighted
/-! 加权交格的主项受包含它的单格控制，不需要逐个展开局部因子。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

structure WeightedFits (N : ℕ) (U S : Finset ℕ) (A v : Mass) (δ : ℝ) : Prop where
  subset : U ⊆ S
  pos : ∀ d ∈ Icc 1 N, 0 < A d
  nonneg : ∀ m ∈ S, 0 ≤ v m
  left : ∀ d ∈ Icc 1 N, ∀ m ∈ S,
    Near δ (2*(cell U d m).card) (A d)
  right : ∀ d ∈ Icc 1 N, ∀ m ∈ S,
    Near δ (∑ n ∈ cell S d m, v n) (A d)
  pairs : ∀ e ∈ Icc 1 N, ∀ m ∈ S, ∀ d ∈ Icc 1 N, ∀ n ∈ S,
    n % Nat.gcd e d = m % Nat.gcd e d →
    Near δ (∑ y ∈ joint S e m d n, v y) (A d / A (Nat.gcd e d) * A e)

variable {N : ℕ} {S U W : Finset ℕ} {A v : Mass} {δ t u x y : ℝ}

theorem Near.nested (ht : Near δ t x) (hu : Near δ u y)
    (h : t ≤ u) (hy : 0 ≤ y) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) :
    |t-x| ≤ 2*δ*y := by
  by_cases hx : 0 ≤ x
  · have h1 : x ≤ 2*y := by
      linarith only [ht.lo,h,hu.hi,mul_le_mul_of_nonneg_right hd' hx,
        mul_le_mul_of_nonneg_right hd' hy,hy]
    unfold Near at ht
    linarith only [ht,mul_le_mul_of_nonneg_left h1 hd]
  · exact le_trans ht (le_trans (mul_nonpos_of_nonneg_of_nonpos hd (not_le.mp hx).le)
      (by positivity))

theorem WeightedFits.read_error (h : WeightedFits N U S A v δ) :
    Small N S A (fun m => targetMass U 2 m - v m) (2*δ) := by
  intro d hd m hm
  rw [reading,sum_sub_distrib,target_cell h.subset,abs_div,
    abs_of_pos (h.pos d hd),div_le_iff₀ (h.pos d hd)]
  have h1 := h.left d hd m hm
  have h2 := h.right d hd m hm
  have h3 := abs_sub_le (2*(cell U d m).card:ℝ) (A d) (∑ n ∈ cell S d m, v n)
  rw [abs_sub_comm (A d)] at h3
  unfold Near at h1 h2
  linarith only [h1,h2,h3]

theorem WeightedFits.mix (h : WeightedFits N U S A v δ) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1/4) :
    Mixing N S A v (2*δ) := by
  intro e he m hm d hd n hn
  rw [gap,← sum_filter]
  change |(∑ y ∈ joint S e m d n, v y) / A e -
    (if n % Nat.gcd e d = m % Nat.gcd e d then A d / A (Nat.gcd e d) else 0)| ≤ _
  split
  · next hmn =>
      rw [div_sub' (h.pos e he).ne',abs_div,abs_of_pos (h.pos e he),div_le_iff₀ (h.pos e he),
        mul_comm (A e)]
      apply (h.pairs e he m hm d hd n hn hmn).nested
        (h.right e he m hm) _ (h.pos e he).le hd0 hd1
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ hy _ => h.nonneg _ (mem_cell.mp hy).1
  · next hmn =>
      rw [joint_empty hmn,sum_empty,zero_div,sub_zero,abs_zero]
      positivity

theorem WeightedFits.finish (h : WeightedFits N U S A v (precision N)) (hn : 4 ≤ N)
    (hv : ∀ m ∈ S, 2 * v m ≤ if m ∈ W then 1 else 0) : Slack N U W 2 := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h2 := precision_nonneg N
  have h3 := precision_cost hn
  have h4 := pow_le_pow_right₀ h1 (by decide : 2 ≤ 3)
  have hs := (h.mix h2 (precision_small hn)).stable (fun _ hd => (h.pos _ hd).ne')
    h.nonneg (by positivity) (by linarith only [h3])
  exact hs.direct h.subset (by positivity) h.read_error
    (by linarith only [h3,mul_le_mul_of_nonneg_right h4 h2]) hv

end
end GoldbachResearch.Dy03LowSieve

-- Dy03LayerFit
/-! 在每个固定大模数的余类中同时校正所有小模数。新坐标允许大模数与小模数共享素因子。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

variable {X D R j b a e d m n l : ℕ} {A : ℝ}

theorem SmoothAt.prod (hd : SmoothAt D d) (he : SmoothAt D e) : SmoothAt D (d*e) := by
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (hd _ hp) (he _ hp)

theorem Safe.all_smooth [SieveScale X] (h : Safe X (cutoff X) D m) (hd : SmoothAt D d) :
    Permit X (cutoff X) D d m := h.smooth hd rfl

theorem scaled_pair [SieveScale X] (h : Regime X D R j A) (hb : 0 < b) (he : 0 < e) (hd : 0 < d) :
    ideal X (b*d) / ideal X (b*Nat.gcd e d) * ideal X (b*e) =
      ideal X (b*Nat.lcm e d) := by
  have ht : 0 < unitMass X := mul_pos h.source_pos (saving_pos _)
  unfold ideal
  rw [← Nat.gcd_mul_left,← Nat.lcm_mul_left]
  exact model_joint _ ht (Nat.mul_pos hb he) (Nat.mul_pos hb hd)

theorem joint_permit [SieveScale X] (h : Regime X D R j A) (hb : 0 < b)
    (hs : SmoothAt D b) (he : e ∈ Icc 1 (sieveHeight X)) (hd : d ∈ Icc 1 (sieveHeight X))
    (hm : m ∈ quotientFiber (arena X D R) b a) (hn : n ∈ quotientFiber (arena X D R) b a)
    (h1 : l ≡ m [MOD e]) (h2 : l ≡ n [MOD d]) :
    Permit X (cutoff X) D (b*Nat.lcm e d) (liftPoint b a l) := by
  have sm {f : ℕ} (hf : f ∈ Icc 1 (sieveHeight X)) : SmoothAt D (b*f) :=
    hs.prod (smooth_of_le (mem_Icc.mp hf).1 ((mem_Icc.mp hf).2.trans h.inside))
  have p1 := (h.safe ((mem_layer hb).mp hm)).all_smooth (sm he)
  have p2 := (h.safe ((mem_layer hb).mp hn)).all_smooth (sm hd)
  rw [← Nat.lcm_mul_left]
  exact p1.join p2 (lift_mod h1 b a) (lift_mod h2 b a)

theorem Regime.layer_fit [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hb : 0 < b) (hs : SmoothAt D b) (hl : b*(sieveHeight X)^2 ≤ R) (a : ℕ) :
    WeightedFits (sieveHeight X) (quotientFiber (marked X D) b a) (quotientFiber (arena X D R) b a)
      (fun d => ideal X (b*d)) (fun n => candidateWeight X D R (liftPoint b a n))
      (precision (sieveHeight X)) := by
  have sm (d : ℕ) (hd : d ∈ Icc 1 (sieveHeight X)) (m : ℕ)
      (hm : m ∈ quotientFiber (arena X D R) b a) :
      Permit X (cutoff X) D (b*d) (liftPoint b a m) :=
    (h.safe ((mem_layer hb).mp hm)).all_smooth
      (hs.prod (smooth_of_le (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans h.inside)))
  have he (d : ℕ) (hd : d ∈ Icc 1 (sieveHeight X)) : 0 < b*d ∧ b*d ≤ R :=
    ⟨Nat.mul_pos hb (mem_Icc.mp hd).1,(Nat.mul_le_mul_left b ((mem_Icc.mp hd).2.trans
      (Nat.le_self_pow (by decide) _))).trans hl⟩
  refine ⟨layer_mono hb subset_union_left _,fun d hd => h.ideal_pos (he d hd).1,
    fun _ _ => h.weight_nonneg _,?_,?_,?_⟩
  · intro d hd m hm
    rw [layer_card hb]
    exact h.left hp hx (he d hd).1 (he d hd).2 (sm d hd m hm)
  · intro d hd m hm
    rw [layer_read hb]
    exact h.right hp hx (he d hd).1 (he d hd).2 (sm d hd m hm)
  · intro e he' m hm d hd n hn hmn
    obtain ⟨l,h1,h2⟩ := Nat.chineseRemainder' (show m ≡ n [MOD Nat.gcd e d] from hmn.symm)
    have hp' := joint_permit h hb hs he' hd hm hn h1 h2
    have he0 := (mem_Icc.mp he').1
    have hd0 := (mem_Icc.mp hd).1
    have hle : Nat.lcm e d ≤ (sieveHeight X)^2 := (Nat.lcm_le_mul he0 hd0).trans
      (by rw [sq]; exact Nat.mul_le_mul (mem_Icc.mp he').2 (mem_Icc.mp hd).2)
    rw [joint_lcm h1 h2,layer_read hb,scaled_pair h hb he0 hd0]
    exact h.right hp hx (Nat.mul_pos hb (Nat.lcm_pos he0 hd0))
      ((Nat.mul_le_mul_left _ hle).trans hl) hp'

theorem Regime.layer_slack [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hb : 0 < b) (hs : SmoothAt D b) (hl : b*(sieveHeight X)^2 ≤ R) (a : ℕ) :
    Slack (sieveHeight X) (quotientFiber (marked X D) b a) (quotientFiber (basket X D R) b a) 2 := by
  apply (h.layer_fit hp hx hb hs hl a).finish h.growth
  intro m _
  simpa only [mem_layer hb] using h.weight_limit (liftPoint b a m)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Anchored
/-! 表中每个非零模数允许有同一基数 b 的任意因子，再乘一个各自任选的小模数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def Anchored (D b N : ℕ) (u : Weights) : Prop :=
  ∀ d ∈ Icc 1 D, (∀ i : ℕ, u d i = 0) ∨ ∃ e ∈ Icc 1 N, d ∣ b*e

def PeriodicAt (e : ℕ) (f : Mass) := ∀ n : ℕ, f n = f (n % e)

variable {U W : Finset ℕ} {D b N X R j : ℕ} {A c : ℝ} {t f : Mass} {u : Weights}

theorem Matches.periodic (h : Matches N U W c t) {e : ℕ} (he : e ∈ Icc 1 N)
    (hp : PeriodicAt e f) :
    (∑ m ∈ W, t m * f m) = c * ∑ m ∈ U, f m := by
  let w : Weights := fun d a => if d = e then f a else 0
  have hu (m : ℕ) : score N w m = f m := by
    rw [score,sum_eq_single_of_mem e he]
    · simp only [w,ite_true]
      exact (hp m).symm
    · exact fun d _ hde => ite_eq_right hde
  simpa only [hu] using h.sum_eq w

theorem layer_period (_hb : 0 < b) (a e d : ℕ) (hd : d ∣ b*e) (u : Weights) :
    PeriodicAt e (fun n => u d (liftPoint b a n % d)) := by
  intro n
  have ht := (lift_mod (Nat.mod_modEq n e) b a).of_dvd hd
  exact congrArg (u d) ht.symm

theorem Matches.layer_score (h : Matches N U W c t) (hb : 0 < b) (a : ℕ)
    (hu : Anchored D b N u) :
    (∑ m ∈ W, t m * score D u (liftPoint b a m)) =
      c * ∑ m ∈ U, score D u (liftPoint b a m) := by
  simp only [score,mul_sum]
  rw [sum_comm,sum_comm (s := U)]
  refine sum_congr rfl ?_
  intro d hd
  rcases hu d hd with hz | ⟨e,he,hde⟩
  · simp [hz]
  · simpa only [mul_sum] using h.periodic he (layer_period hb a e d hde u)

theorem layer_transfer (hb : 0 < b)
    (ht : ∀ a : ℕ, Slack N (quotientFiber U b a) (quotientFiber W b a) c)
    (hu : Anchored D b N u) :
    c*(∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0 := by
  rw [layer_total hb U,layer_total hb W,mul_sum]
  refine sum_le_sum ?_
  intro a _
  obtain ⟨v,hv,h⟩ := (ht a).feasible
  rw [← h.layer_score hb a hu]
  exact sum_le_sum fun _ hm => mul_le_posPart (hv _ hm).1 (hv _ hm).2

theorem Anchored.reflect (h : Anchored D b N u) (X : ℕ) :
    Anchored D b N (reflectTable X u) := by
  intro d hd
  rcases h d hd with he | he
  · exact Or.inl fun _ => he _
  · exact Or.inr he

theorem Regime.anchor [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (hb : 0 < b) (hs : SmoothAt D b) (hl : b*(sieveHeight X)^2 ≤ R)
    (hu : Anchored D b (sieveHeight X) u) :
    2*(∑ m ∈ source X, score D u m) ≤ ∑ m ∈ pool X D, max (score D u m) 0 := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (h.basket_pool hp hx)
    (fun _ _ _ => le_max_right _ _))
  rw [← h.source_eq hx,mirror_sum (marked_subset X D),mirror_sum (basket_interval X D R)]
  have ht := layer_transfer hb (h.layer_slack hp hx hb hs hl) (hu.reflect X)
  have he (q : ℕ) (hq : q ∈ interval X) := score_reflect D u (interval_spec hq).1
  rw [sum_congr rfl (fun q hq => he q (marked_subset X D hq)),
    sum_congr (rfl : basket X D R = basket X D R)
      (fun q hq => congrArg (fun x : ℝ => max x 0) (he q (basket_interval X D R hq)))] at ht
  exact ht

theorem Regime.anchor_power [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (hb : 0 < b) (hs : SmoothAt D b) (hl : b ≤ D^j)
    (hu : Anchored D b (sieveHeight X) u) :
    2*(∑ m ∈ source X, score D u m) ≤ ∑ m ∈ pool X D, max (score D u m) 0 := by
  have hh : b*(sieveHeight X)^2 ≤ R := by
    apply (Nat.mul_le_mul hl (Nat.pow_le_pow_left h.inside 2)).trans
    rw [← pow_add]
    exact h.available
  exact h.anchor hp hx hb hs hh hu

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Test
/-! 把检验函数与具体表的表示分开。两个检验的积只需把模数上界相乘。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def Test (D : ℕ) (f : Mass) : Prop := ∃ u : Weights, ∀ m : ℕ, f m = score D u m

variable {D E d e a b : ℕ} {f g : Mass} {c : ℝ}

theorem test_score (D : ℕ) (u : Weights) : Test D (score D u) := ⟨u,fun _ => rfl⟩

theorem Test.period (hd : d ∈ Icc 1 D) (h : PeriodicAt d f) : Test D f := by
  refine ⟨fun e i => if e = d then f i else 0,fun m => ?_⟩
  rw [score,sum_eq_single_of_mem d hd]
  · simpa only [ite_true] using h m
  · exact fun e _ hed => ite_eq_right hed

theorem Test.zero (D : ℕ) : Test D (fun _ => 0) := by
  refine ⟨fun _ _ => 0,fun _ => ?_⟩
  simp only [score,sum_const_zero]

theorem Test.const (h : 1 ≤ D) (c : ℝ) : Test D (fun _ => c) :=
  Test.period (mem_Icc.mpr ⟨le_rfl,h⟩) (fun _ => rfl)

theorem Test.add (h : Test D f) (h' : Test D g) : Test D (fun n => f n + g n) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  refine ⟨fun d i => u d i + v d i,fun n => ?_⟩
  simp only [hu,hv,score,sum_add_distrib]

theorem Test.smul (h : Test D f) (c : ℝ) : Test D (fun n => c * f n) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun d i => c * u d i,fun n => ?_⟩
  simp only [hu,score,mul_sum]

theorem Test.congr (h : Test D f) (he : ∀ n, f n = g n) : Test D g :=
  (funext he : f = g) ▸ h

theorem test_sum {ι : Type} (P : Finset ι) (F : ι → Mass) (h : ∀ i ∈ P, Test D (F i)) :
    Test D (fun n => ∑ i ∈ P, F i n) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa only [sum_empty] using Test.zero D
  | @insert i P hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun _ hp => h _ (mem_insert_of_mem hp)))

theorem Test.mono (h : Test D f) (hd : D ≤ E) : Test E f := by
  obtain ⟨u,hu⟩ := h
  rw [funext hu]
  refine test_sum _ (fun d n => u d (n % d)) fun d hh => Test.period
    (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2.trans hd⟩) ?_
  intro n
  simp only [Nat.mod_mod]

theorem periodic_product (hd : PeriodicAt d f) (he : PeriodicAt e g) :
    PeriodicAt (d*e) (fun n => f n * g n) := by
  intro n
  dsimp only
  rw [hd n,he n,hd (n % (d*e)),he (n % (d*e)),Nat.mod_mod_of_dvd _ (dvd_mul_right d e),
    Nat.mod_mod_of_dvd _ (dvd_mul_left e d)]

theorem Test.mul (h : Test D f) (h' : Test E g) :
    Test (D*E) (fun n => f n * g n) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  simp only [funext hu,funext hv,score,sum_mul,mul_sum]
  refine test_sum (Icc 1 E) (fun e n => ∑ d ∈ Icc 1 D, u d (n % d) * v e (n % e)) fun e he => ?_
  refine test_sum (Icc 1 D) (fun d n => u d (n % d) * v e (n % e)) fun d hd => ?_
  exact Test.period (mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1,
    Nat.mul_le_mul (mem_Icc.mp hd).2 (mem_Icc.mp he).2⟩)
    (periodic_product (f := fun n => u d (n % d)) (g := fun n => v e (n % e))
      (fun n => by simp only [Nat.mod_mod]) (fun n => by simp only [Nat.mod_mod]))

theorem Test.sq (h : Test D f) : Test (D^2) (fun n => f n ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem Test.add_const (h : Test D f) (hd : 1 ≤ D) (c : ℝ) : Test D (fun n => f n+c) :=
  h.add (Test.const hd c)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Rotation
/-! 在一个素数上将坏类平移到给定的许可类，保持其他小素数及与它互素的全部指定模数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def UnitAt (D n : ℕ) := ∀ p ∈ primes D, ¬ p ∣ n
def odds (y : ℕ) := (primes y).filter (fun p => 2 < p)
def clearOf (X : ℕ) (P : Finset ℕ) (n : ℕ) := ∀ p ∈ P, n % p ≠ X % p
def exits (X p : ℕ) := (Icc 1 (p-1)).erase (X % p)
def stride (Q p : ℕ) := ∏ d ∈ (Icc 1 Q).filter (fun d => ¬p ∣ d), d
def jump (X Q p i : ℕ) := joinClass (stride Q p) p 0 (i+(p-X % p))

variable {X y D Q p r i n a d : ℕ} {P : Finset ℕ}

theorem mem_odds : p ∈ odds y ↔ Nat.Prime p ∧ p ≤ y ∧ 2 < p := by
  simp only [odds,mem_filter,mem_primes,and_assoc]

theorem UnitAt.coprime (h : UnitAt D n) (hd : SmoothAt D d) : n.Coprime d := by
  apply Nat.coprime_of_dvd'
  intro p hp hn hpd
  exfalso
  exact h _ (mem_primes.mpr ⟨hp,hd _ hp hpd⟩) hn

theorem unit_safe (hu : UnitAt D n) (hc : clearOf X (odds y) n) :
    Safe X y D n := by
  intro p hp
  obtain ⟨hpr,hle⟩ := mem_primes.mp hp
  rw [plainBad,ite_eq_left hle]
  intro h
  rcases mem_insert.mp h with h0|h1
  · exact hu _ hp (Nat.dvd_of_mod_eq_zero h0)
  · obtain ⟨h2,h3,h4⟩ := primeBad_spec.mp h1
    exact hc p (mem_odds.mpr ⟨hpr,h3,h2⟩) h4

theorem safe_unit (hs : Safe X y D n) : UnitAt D n := by
  intro p hp hpd
  have he := hs _ hp
  rw [plainBad,ite_eq_left (mem_primes.mp hp).2,Nat.mod_eq_zero_of_dvd hpd] at he
  exact he (mem_insert_self _ _)

theorem clear_iff : clearOf X (odds y) n ↔ ∀ p ∈ primes y, n % p ∉ primeBad X y p := by
  constructor
  · rintro h p hp hi
    obtain ⟨h2,hy,hh⟩ := primeBad_spec.mp hi
    exact h p (mem_odds.mpr ⟨(mem_primes.mp hp).1,hy,h2⟩) hh
  · intro h p hp he
    obtain ⟨hpr,hl,h2⟩ := mem_odds.mp hp
    exact h p (mem_primes.mpr ⟨hpr,hl⟩) (primeBad_spec.mpr ⟨h2,hl,he⟩)

theorem mem_exits : i ∈ exits X p ↔ i ≠ X % p ∧ 1 ≤ i ∧ i ≤ p-1 := by
  simp only [exits,mem_erase,mem_Icc]

theorem mod_in_range (hp : Nat.Prime p) (hn : ¬p ∣ n) : n % p ∈ Icc 1 (p-1) := by
  have h1 := Nat.mod_lt n hp.pos
  have h2 : n % p ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  exact mem_Icc.mpr (by omega)

theorem exit_count (hx : pure X) (hp : p ∈ odds y) : (exits X p).card = p-2 := by
  obtain ⟨hpr,_,h2⟩ := mem_odds.mp hp
  have hi := mod_in_range hpr (hx.2 p hpr h2)
  rw [exits,card_erase_of_mem hi,Nat.card_Icc]
  omega

theorem exit_pos (hx : pure X) (hp : p ∈ odds y) : 0 < ((exits X p).card : ℝ) := by
  rw [exit_count hx hp,Nat.cast_pos]
  have h2 := (mem_odds.mp hp).2.2
  omega

theorem stride_prime (Q : ℕ) (hp : Nat.Prime p) : (stride Q p).Coprime p := by
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,stride]
  exact fun h => by
    obtain ⟨d,hd,hpd⟩ := (hp.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp h
    exact (mem_filter.mp hd).2 hpd

theorem dvd_jump (hp : Nat.Prime p) (hd : 0 < d) (hle : d ≤ Q) (hc : ¬p ∣ d)
    (X i : ℕ) : d ∣ jump X Q p i := by
  have h1 : d ∣ stride Q p := dvd_prod_of_mem (fun n : ℕ => n)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hle⟩,hc⟩)
  have h2 : jump X Q p i ≡ 0 [MOD stride Q p] := join_left (stride_prime Q hp) _ _
  exact h1.trans (Nat.dvd_of_mod_eq_zero ((show jump X Q p i % stride Q p =
    0 % stride Q p from h2).trans (Nat.zero_mod _)))

theorem jump_fixed (hp : Nat.Prime p) (hr : Nat.Prime r) (hne : r ≠ p) (hle : r ≤ Q)
    (X n i : ℕ) : n+jump X Q p i ≡ n [MOD r] := by
  have hn : ¬p ∣ r := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm
  rw [Nat.ModEq,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_jump hp hr.pos hle hn X i),add_zero,Nat.mod_mod]

theorem jump_to (hp : Nat.Prime p) (hn : n % p = X % p) (hi : i ∈ exits X p) (Q : ℕ) :
    (n+jump X Q p i) % p = i := by
  have h1 : jump X Q p i ≡ i+(p-X % p) [MOD p] := join_right (stride_prime Q hp) _ _
  have h2 := Nat.mod_lt X hp.pos
  have h3 : i < p := by have := (mem_exits.mp hi).2.2; omega
  rw [Nat.add_mod,hn,show jump X Q p i % p = (i+(p-X % p)) % p from h1,Nat.add_mod_mod,
    show X % p+(i+(p-X % p)) = i+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h3]

theorem UnitAt.shifted (h : UnitAt D n) (hq : D ≤ Q) (hp : Nat.Prime p)
    (hn : n % p = X % p) (hi : i ∈ exits X p) : UnitAt D (n+jump X Q p i) := by
  intro r hr hr'
  have hm := Nat.mod_eq_zero_of_dvd hr'
  by_cases he : r = p
  · subst r
    rw [jump_to hp hn hi] at hm
    have hf := (mem_exits.mp hi).2.1
    omega
  · obtain ⟨hrp,hrl⟩ := mem_primes.mp hr
    exact h r hr (Nat.dvd_of_mod_eq_zero
      ((show n % r = (n+jump X Q p i) % r from
        (jump_fixed hp hrp he (hrl.trans hq) X n i).symm).trans hm))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Repair
/-! 局部平均只改动禁类，在全部许可点上保持原值。对任意已处理素数，平均恒等式在下一步仍成立。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def fillAt (X Q p : ℕ) (f : Mass) (n : ℕ) :=
  if n % p = X % p then ((exits X p).card:ℝ)⁻¹ * ∑ i ∈ exits X p, f (n+jump X Q p i) else f n

def Averaged (X Q p : ℕ) (f : Mass) :=
  ∀ n : ℕ, n % p = X % p → ((exits X p).card:ℝ) * f n =
    ∑ i ∈ exits X p, f (n+jump X Q p i)

variable {X y D Q p r n d i : ℕ} {P : Finset ℕ} {f : Mass}

theorem fill_at_exit (hp : Nat.Prime p) (hi : i ∈ exits X p) (hn : n % p = X % p)
    (Q : ℕ) (f : Mass) :
    fillAt X Q p f (n+jump X Q p i) = f (n+jump X Q p i) := by
  rw [fillAt,ite_eq_right (show (n+jump X Q p i) % p ≠ X % p by
    rw [jump_to hp hn hi]; exact (mem_exits.mp hi).1)]

theorem fill_average (hx : pure X) (hp : p ∈ odds y) (Q : ℕ) (f : Mass) :
    Averaged X Q p (fillAt X Q p f) := by
  intro n hn
  rw [fillAt,ite_eq_left hn,← mul_assoc,mul_inv_cancel₀ (exit_pos hx hp).ne',one_mul]
  exact sum_congr rfl fun i hi => (fill_at_exit (mem_odds.mp hp).1 hi hn Q f).symm

theorem fill_old (h : Averaged X Q r f) (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hne : p ≠ r) (hpq : p ≤ Q) (hrq : r ≤ Q) :
    Averaged X Q r (fillAt X Q p f) := by
  intro n hn
  have hs (j : ℕ) : (n+jump X Q r j) % p = n % p := jump_fixed hr hp hne hpq X n j
  by_cases he : n % p = X % p
  · simp only [fillAt,hs,he,ite_true]
    rw [mul_left_comm,← mul_sum (s := exits X r)]
    congr 1
    rw [mul_sum,sum_comm (s := exits X r)]
    refine sum_congr rfl fun i _ => ?_
    have hh : (n+jump X Q p i) % r = X % r :=
      (show (n+jump X Q p i) % r = n % r from jump_fixed hp hr hne.symm hrq X n i).trans hn
    rw [h _ hh]
    exact sum_congr rfl fun j _ => by rw [add_right_comm n]
  · simpa only [fillAt,hs,ite_eq_right he] using h n hn

theorem PeriodicAt.modEq (h : PeriodicAt d f) {m : ℕ} (he : n ≡ m [MOD d]) :
    f n = f m := by
  rw [h n,h m,show n % d = m % d from he]

theorem fill_period (h : PeriodicAt d f) (hd : 0 < d) (hle : d ≤ Q)
    (hx : pure X) (hp : p ∈ odds y) : PeriodicAt d (fillAt X Q p f) := by
  by_cases hpd : p ∣ d
  · intro n
    simp only [fillAt,Nat.mod_mod_of_dvd n hpd]
    split
    · congr 1
      exact sum_congr rfl fun i _ => h.modEq ((Nat.mod_modEq n d).symm.add_right _)
    · exact h n
  · have he (n : ℕ) : fillAt X Q p f n = f n := by
      rw [fillAt]
      split
      · have hh (i : ℕ) : f (n+jump X Q p i) = f n := by
          apply h.modEq
          rw [Nat.ModEq,Nat.add_mod,
            Nat.mod_eq_zero_of_dvd (dvd_jump (mem_odds.mp hp).1 hd hle hpd X i),add_zero,Nat.mod_mod]
        simp only [hh,sum_const,nsmul_eq_mul,← mul_assoc,
          inv_mul_cancel₀ (exit_pos hx hp).ne',one_mul]
      · rfl
    intro n
    rw [he,he,h n]

theorem Test.fill (h : Test D f) (hq : D ≤ Q) (hx : pure X) (hp : p ∈ odds y) :
    Test D (fillAt X Q p f) := by
  obtain ⟨u,hu⟩ := h
  let F (d : ℕ) := fillAt X Q p (fun n => u d (n % d))
  have hh : Test D (fun n => ∑ d ∈ Icc 1 D, F d n) := by
    refine test_sum _ F fun d hd => Test.period hd ?_
    exact fill_period (f := fun n => u d (n % d)) (fun n => by simp only [Nat.mod_mod])
      (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hq) hx hp
  apply hh.congr
  intro n
  by_cases hn : n % p = X % p
  · simp only [F,fillAt,ite_eq_left hn,hu,score,← mul_sum]
    rw [sum_comm]
  · simp only [F,fillAt,ite_eq_right hn,hu,score]

theorem clear_after_jump (hc : clearOf X (P \ {p}) n) (hn : n % p = X % p)
    (hp : Nat.Prime p) (hi : i ∈ exits X p) (hs : P ⊆ primes Q) :
    clearOf X P (n+jump X Q p i) := by
  intro r hr
  by_cases he : r = p
  · subst r
    rw [jump_to hp hn hi]
    exact (mem_exits.mp hi).1
  · obtain ⟨hpr,hle⟩ := mem_primes.mp (hs hr)
    rw [show (n+jump X Q p i) % r = n % r from jump_fixed hp hpr he hle X n i]
    exact hc _ (mem_sdiff.mpr ⟨hr,fun h => he (mem_singleton.mp h)⟩)

theorem Test.extend_part (h : Test D f) (hy : y ≤ D) (hq : D ≤ Q) (hx : pure X)
    (hn : ∀ n : ℕ, Safe X y D n → 0 ≤ f n) (hs : P ⊆ odds y) :
    ∃ g : Mass, Test D g ∧ (∀ n, clearOf X (odds y) n → g n = f n) ∧
      (∀ p ∈ P, Averaged X Q p g) ∧
      ∀ n, UnitAt D n → clearOf X (odds y \ P) n → 0 ≤ g n := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨f,h,fun _ _ => rfl,by simp,fun n hu hc => hn n (unit_safe hu ?_)⟩
    simpa only [sdiff_empty] using hc
  | @insert p P hp ih =>
    obtain ⟨g,hg,he,ha,hg0⟩ := ih ((subset_insert p P).trans hs)
    have hpo := hs (mem_insert_self _ _)
    obtain ⟨hpr,hpl,_⟩ := mem_odds.mp hpo
    refine ⟨fillAt X Q p g,hg.fill hq hx hpo,?_,?_,?_⟩
    · intro n hc
      rw [fillAt,ite_eq_right (hc p hpo),he n hc]
    · intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact fill_average hx hpo _ _
      · obtain ⟨hrr,hrl,_⟩ := mem_odds.mp (hs (mem_insert_of_mem hr))
        exact fill_old (ha _ hr) hpr hrr (fun he => hp (he.symm ▸ hr))
          (hpl.trans (hy.trans hq)) (hrl.trans (hy.trans hq))
    · intro n hu hc
      have hcp : clearOf X ((odds y \ P) \ {p}) n := by
        intro r hr
        simp only [mem_sdiff,mem_singleton] at hr
        exact hc r (mem_sdiff.mpr ⟨hr.1.1,fun hi =>
          (mem_insert.mp hi).elim hr.2 hr.1.2⟩)
      rw [fillAt]
      split
      · next hbad =>
        apply mul_nonneg (by positivity)
        refine sum_nonneg fun i hi => hg0 _ (hu.shifted hq hpr hbad hi) ?_
        apply clear_after_jump hcp hbad hpr hi
        exact fun _ hr => primes_mono (hy.trans hq) (mem_filter.mp (mem_sdiff.mp hr).1).1
      · next hgood =>
        apply hg0 n hu
        intro r hr
        by_cases heq : r = p
        · exact heq.symm ▸ hgood
        · exact hcp _ (mem_sdiff.mpr ⟨hr,fun hi => heq (mem_singleton.mp hi)⟩)

theorem Test.extend_clean (h : Test D f) (hy : y ≤ D) (hq : D ≤ Q) (hx : pure X)
    (hn : ∀ n : ℕ, Safe X y D n → 0 ≤ f n) :
    ∃ g : Mass, Test D g ∧ (∀ n, clearOf X (odds y) n → g n = f n) ∧
      (∀ p ∈ odds y, Averaged X Q p g) ∧ ∀ n, UnitAt D n → 0 ≤ g n := by
  obtain ⟨g,hg,he,ha,hg0⟩ := h.extend_part hy hq hx hn (Subset.refl (odds y))
  exact ⟨g,hg,he,ha,fun n hu => hg0 _ hu (by simp [clearOf])⟩

end
end GoldbachResearch.Dy03LowSieve
