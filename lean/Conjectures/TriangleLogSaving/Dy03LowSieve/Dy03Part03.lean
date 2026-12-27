import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part02

-- Dy03Scale
/-! 显式取整后的模数界以及与两端筛限的相对大小。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

def sublevel (X : ℕ) := ⌊exp (sqrt (log X * log (log X)) / 20)⌋₊

variable {X D : ℕ} {t : ℝ}

theorem cutoff_top : Tendsto (fun X => cutoff X) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    (tendsto_sqrt_atTop.comp natLog_top))

theorem cutoff_sublevel : ∀ᶠ X : ℕ in atTop, cutoff X ≤ sublevel X := by
  filter_upwards [natLog_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp natLog_top).eventually_ge_atTop 400] with X hl h2
  have hp := zero_lt_one.trans_le hl
  change 400 ≤ log (log X) at h2
  apply Nat.floor_mono
  rw [Real.exp_le_exp,le_div_iff₀ (by norm_num : (0:ℝ) < 20)]
  rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp.le]
  linarith only [mul_le_mul_of_nonneg_left h2 hp.le]

theorem sublevel_top : Tendsto sublevel atTop atTop :=
  tendsto_atTop_mono' atTop cutoff_sublevel cutoff_top

theorem sublevel_bound (X : ℕ) :
    log (sublevel X) ≤ sqrt (log X * log (log X)) / 20 := by
  have hn : 0 < sublevel X :=
    Nat.floor_pos.mpr (one_le_exp_iff.mpr (by positivity))
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (by positivity))

theorem log_sqrt_small (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, log x ≤ t * sqrt x := by
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound ht,
    eventually_ge_atTop (1:ℝ)] with x h hx
  rwa [← Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (Real.sqrt_nonneg _)] at h

theorem log_sublevel_small (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, log (sublevel X) ≤ t * log X := by
  have h := natLog_top.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1)).bound (by positivity : (0:ℝ) < 400*t^2))
  filter_upwards [h,natLog_top.eventually_ge_atTop 1] with X h1 hl
  rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hl),
    abs_of_nonneg (zero_le_one.trans hl)] at h1
  apply (sublevel_bound X).trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 20),Real.sqrt_le_iff]
  have hp := zero_lt_one.trans_le hl
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h1 hp.le]⟩

theorem sublevel_square : ∀ᶠ X : ℕ in atTop,
    400 * (log (sublevel X))^2 ≤ log X * log (log X) := by
  filter_upwards [sublevel_top.eventually_ge_atTop 1,natLog_top.eventually_ge_atTop 1]
    with X hs hl
  have hh := log_nonneg (Nat.one_le_cast.mpr hs : (1:ℝ) ≤ sublevel X)
  have h1 := pow_le_pow_left₀ hh (sublevel_bound X) 2
  rw [div_pow,Real.sq_sqrt (mul_nonneg (zero_le_one.trans hl) (log_nonneg hl))] at h1
  linarith only [h1]

theorem lower_log_level (hd : cutoff X ≤ D) (hl : 4 ≤ log D) :
    sqrt (log X) ≤ 2 * log D := by
  have hd1 : 1 < (D:ℝ) := (Real.log_pos_iff (Nat.cast_nonneg _)).mp (by linarith)
  have h1 : exp (sqrt (log X)) < (D:ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left (Nat.cast_le.mpr hd) 1)
  have h2 := Real.log_le_log (exp_pos _) (h1.le.trans
    (show (D:ℝ) + 1 ≤ 2 * D by linarith))
  rw [Real.log_exp,Real.log_mul (by norm_num) (zero_lt_one.trans hd1).ne'] at h2
  linarith only [h2,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem relative_logs (hd : cutoff X ≤ D) (hx : 0 < log X)
    (hl : 4 ≤ log D) (hl' : 4 ≤ log (log D)) :
    2 * log (log X) ≤ 5 * log (log D) := by
  have h1 := log_le_log (sqrt_pos.mpr hx) (lower_log_level hd hl)
  rw [Real.log_sqrt hx.le,Real.log_mul (by norm_num) (by linarith)] at h1
  linarith only [h1,hl',log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_le_sublevel :
    ∀ᶠ X : ℕ in atTop, log X ≤ (sublevel X:ℝ) := by
  filter_upwards [cutoff_sublevel,natLog_top.eventually_ge_atTop 1,
    sublevel_top.eventually (natLog_top.eventually_ge_atTop 4),
    natLog_top.eventually (log_sqrt_small (by norm_num : (0:ℝ) < 1/2))] with X hd hx hl h
  have hp : (0:ℝ) < sublevel X := zero_lt_one.trans
    ((Real.log_pos_iff (Nat.cast_nonneg _)).mp (by linarith : 0 < log (sublevel X)))
  rw [← Real.log_le_log_iff (zero_lt_one.trans_le hx) hp]
  linarith only [h,lower_log_level hd hl]

theorem sublevel_power : ∀ᶠ X : ℕ in atTop, (sublevel X)^(6*depth (sublevel X)+28) ≤ X := by
  filter_upwards [cutoff_sublevel,eventually_ge_atTop 1,sublevel_top.eventually_ge_atTop 4,
    natLog_top.eventually_ge_atTop 1,sublevel_top.eventually (natLog_top.eventually_ge_atTop 4),
    sublevel_top.eventually ((tendsto_log_atTop.comp natLog_top).eventually_ge_atTop 4),
    log_sublevel_small (by norm_num : (0:ℝ) < 1/448),sublevel_square]
    with X hd hx hd4 h1 h2 h3 h4 h5
  apply length_power hx hd4
  exact length_cost (by linarith) (by linarith only [h4])
    (relative_logs hd (zero_lt_one.trans_le h1) h2 h3) h5

theorem level_below (hd : 4 ≤ D) (h : D^(6*depth D+28) ≤ X) :
    D^2 < 3*X/8 := by
  have hh : D^4 ≤ X :=
    (Nat.pow_le_pow_right (show 0 < D by omega) (by omega : 4 ≤ 6*depth D+28)).trans h
  have h1 : 16 ≤ D^2 := Nat.pow_le_pow_left hd 2
  rw [show D^4 = D^2*D^2 by ring] at hh
  have h2 := (Nat.mul_le_mul_right (D^2) h1).trans hh
  omega

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Subpower
/-! 组合各项估计。在有上界的全部模数上同时给出严格余量。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter Finset
noncomputable section

variable {X D d : ℕ} {c A : ℝ}

theorem pool_mono (hd : d ≤ D) (X : ℕ) [SieveScale X] : pool X D ⊆ pool X d := by
  intro m hm
  simp only [pool,eligible,mem_filter] at hm ⊢
  exact ⟨⟨hm.1.1,fun e he => hm.1.2 e (Icc_subset_Icc_right hd he)⟩,hm.2⟩

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem all_levels (h : Slack D (source X) (pool X D) c) :
    ∀ d ≤ D, Slack d (source X) (pool X d) c :=
  fun _ hd => (h.lower_level hd).enlarge (pool_mono hd X)

theorem WheelLimit.room (hw : WheelLimit c) (hc : 0 < c) (ha : 1 ≤ A) :
    ∀ᶠ X : ℕ in atTop, Room (sublevel X) X (A*scale X) X
      (tolerance X (sublevel X)) (depth (sublevel X)) (tiltParam (sublevel X)) := by
  have ht := natLog_top.comp sublevel_top
  have hd : ∀ᶠ X : ℕ in atTop, A ≤ (sublevel X:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp sublevel_top).eventually_ge_atTop A
  filter_upwards [eventually_ge_atTop 1,sublevel_top.eventually_ge_atTop 4,ht.eventually_ge_atTop 2,
    sublevel_power,hd,natLog_top.eventually_ge_atTop 0,log_le_sublevel,
    sublevel_top.eventually (hw.harmonic hc),
    ht.eventually (log_sqrt_small (by norm_num : (0:ℝ) < 1/4))]
    with X hx hs h2 hp hd' hl hl' hz h
  exact volume_room hx hs (by change 2 ≤ log (sublevel X) at h2; linarith)
    hp (zero_le_one.trans ha) hd' hl hl' hz (by
      change log (log (sublevel X)) ≤ 1/4 * sqrt (log (sublevel X)) at h
      linarith only [h])

theorem WheelLimit.abundant (hw : WheelLimit c) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, 8 ≤ log X * Dy03LowSieve.surplus (sublevel X) := by
  filter_upwards [sublevel_top.eventually (hw.surplus hc),
    sublevel_top.eventually (natLog_top.eventually_ge_atTop 1),
    log_sublevel_small (by positivity : (0:ℝ) < c/40),natLog_top.eventually_ge_atTop 0]
    with X h1 h2 h3 hl
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h2)
  linarith only [mul_le_mul_of_nonneg_left h1 hl,h3]

theorem scale_large (hx : 16 ≤ X) (hl : 2 ≤ log X) (ha : 1 ≤ A) :
    1 ≤ A * scale X := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have h2 : 1 ≤ sqrt X := by simpa using sqrt_le_sqrt h1
  exact one_le_mul_of_one_le_of_one_le ha
    (one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ (by linarith : 1 ≤ log X)))

theorem subpower_general {C : ℝ} (hp : Progression C) (hc : 0 < C)
    (hw : WheelLimit c) (hc' : 0 < c) :
    ∀ᶠ X : ℕ in atTop, pure X → ∀ D ≤ sublevel X, Slack D (source X) (pool X D) 2 := by
  obtain ⟨A,ha,est⟩ := hp.unweighted hc
  filter_upwards [eventually_ge_atTop 16,sublevel_top.eventually_ge_atTop 4,cutoff_sublevel,
    natLog_top.eventually_ge_atTop 2,sublevel_power,log_le_sublevel,
    hw.room hc' ha,hw.abundant hc',sublevel_top.eventually (hw.saving hc')]
    with X hx hd hy hl hpow hlog hr hs hv hX
  have hd' := level_below hd hpow
  have h1 : 1 ≤ log (lower X) := by linarith only [hl,log_lower hx]
  have h2 : 1 ≤ log X := by linarith only [hl]
  have h3 := est X (lower_size hx).1 h1 h2
  have h4 := plain_estimate X X (scale_large hx hl ha)
  have ht := hr.matching h3 h4 (fun _ => prime_above hd') hX hy
    (mass_pos hx) (mass_le hx hl) (Nat.cast_nonneg _) (interval_size hx).2 (enough_stock hx hs)
    (by unfold tolerance; positivity) (enough_mass hx hlog hd (hv _ hy))
  exact all_levels (return_slack hX (by omega) (by omega) hy hd' ht)

theorem subpower_dyadic {C : ℝ} (hp : Progression C) (hc : 0 < C)
    (hw : WheelLimit c) (hc' : 0 < c) :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ D ≤ sublevel (2^k),
      Slack D (source (2^k)) (pool (2^k) D) 2 := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨k₀,h⟩ := eventually_atTop.mp (ht.eventually (subpower_general hp hc hw hc'))
  exact ⟨max k₀ 12,le_max_right _ _,fun k hk =>
    h k ((le_max_left _ _).trans hk) (pow_pure (by omega))⟩

theorem below_fixed_power {θ : ℝ} (ht : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, sublevel X < level X θ := by
  filter_upwards [log_sublevel_small (by positivity : (0:ℝ) < θ/2),
    natLog_top.eventually_ge_atTop (2/θ),sublevel_top.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X h h1 hd hx
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hd' : (1:ℝ) ≤ sublevel X := by exact_mod_cast hd
  have hl := (div_le_iff₀ ht).mp h1
  have h2 : log ((sublevel X:ℝ)+1) ≤ log X * θ := by
    have hh := log_le_log (by positivity : 0 < (sublevel X:ℝ)+1)
      (show (sublevel X:ℝ)+1 ≤ 2 * sublevel X by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    linarith only [hh,h,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Nat.le_floor
  rw [Nat.cast_succ,Real.rpow_def_of_pos hx']
  exact (Real.log_le_iff_le_exp (by positivity)).mp h2

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Dilation
/-! 将区间内的素数乘以一个固定整数。模数与该整数互素时，余类只发生置换。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def dilate (r : ℕ) (S : Finset ℕ) := S.image (fun n => r*n)

def shiftCut (S : Finset ℕ) (X y : ℕ) := fromPrimes S X y y

def ShiftOK (X y d a : ℕ) : Prop :=
  a.Coprime d ∧ ∀ p ∈ primes y, p ∣ d → a % p ∉ primeBad X y p

variable {S : Finset ℕ} {X y D d r a t z Q k : ℕ} {M E T : ℝ}

theorem shift_from_permit (hy : y ≤ D) (h : Permit X y D d a) :
    ShiftOK X y d a := ⟨h.coprime,fun _ hp => h.prime _ (primes_mono hy hp)⟩

theorem dilate_card (hr : 0 < r) (S : Finset ℕ) :
    (dilate r S).card = S.card := by
  apply card_image_of_injective
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h

theorem dilate_class (h : d.Coprime r) (ha : a.Coprime d) (S : Finset ℕ) :
    ∃ b : ℕ, b.Coprime d ∧
      cell (dilate r S) d a = dilate r (cell S d b) := by
  have he : r ∣ joinClass d r a 0 := Nat.dvd_of_mod_eq_zero
    ((show joinClass d r a 0 % r = 0 % r from join_right h a 0).trans (Nat.zero_mod _))
  obtain ⟨b,hb⟩ := he
  have hmod := join_left h a 0
  rw [hb] at hmod
  have hc : (r*b).Coprime d :=
    Nat.coprime_iff_gcd_eq_one.mpr (hmod.gcd_eq.trans ha)
  refine ⟨b,(Nat.coprime_mul_iff_left.mp hc).2,?_⟩
  ext q
  simp only [mem_cell,dilate,mem_image]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,hm⟩
    exact ⟨s,⟨hs,Nat.ModEq.cancel_left_of_coprime h
      (Nat.ModEq.trans hm hmod.symm)⟩,rfl⟩
  · rintro ⟨s,⟨hs,hm⟩,rfl⟩
    exact ⟨⟨s,hs,rfl⟩,(Nat.ModEq.mul_left r hm).trans hmod⟩

theorem PrimeEstimate.dilation (h : PrimeEstimate S M Q E) (hX : pure X)
    (hm : 0 ≤ M) (he : 0 ≤ E) (hy : 1 ≤ y) (hr : 0 < r)
    (hf : ∀ p ∈ primes y, p.Coprime r) :
    SieveData (dilate r S) (primes y) (primeBad X y) (fun d => M / d.totient)
      primeRate (fun d a => a.Coprime d ∧ d.Coprime r) y Q E := by
  have hu := h.data hX hm he hy y
  refine ⟨he,hy,hu.main_nonneg,?_,hu.prime,hu.le,hu.few,hu.reduced,hu.loss,hu.ratio,?_⟩
  · intro d hd hq a ha
    obtain ⟨b,hb,heq⟩ := dilate_class ha.2 ha.1 S
    rw [heq,dilate_card hr]
    exact h d hd hq b hb
  · intro p hp d hd hdp a ha i hi
    exact ⟨hu.extend p hp d hd hdp a ha.1 i hi,
      Nat.coprime_mul_iff_left.mpr ⟨ha.2,hf p hp⟩⟩

theorem extend_factor (hy : y ≤ z) (d : ℕ) :
    factor (freePrimes z d) (loss y) = factor (freePrimes y d) (loss y) := by
  have hs : freePrimes y d ⊆ freePrimes z d := filter_subset_filter _ (primes_mono hy)
  refine (prod_subset hs ?_).symm
  intro p hp hp'
  obtain ⟨⟨hpr,_⟩,hpd⟩ := free_spec.mp hp
  have hn : ¬ (2 < p ∧ p ≤ y) := fun h => hp' (free_spec.mpr ⟨⟨hpr,h.2⟩,hpd⟩)
  simp only [loss,ite_eq_right hn,sub_zero]

theorem shift_main (hd : 0 < d) (y : ℕ) (M : ℝ) :
    M / d.totient * factor (freePrimes y d) (loss y) = M * saving y / width y d := by
  rw [← extend_factor (le_max_left y d)]
  exact prime_main hd (smooth_of_le hd (le_max_right _ _)) (le_max_left _ _) M

theorem PrimeEstimate.shift (h : PrimeEstimate S M Q E) (hX : pure X)
    (hm : 0 ≤ M) (he : 0 ≤ E) (hy : 1 ≤ y) (hr : 0 < r)
    (hf : ∀ p ∈ primes y, p.Coprime r) (hd : 0 < d) (ha : ShiftOK X y d a)
    (hcop : d.Coprime r) (hk : d * y^k ≤ Q) (ht : 0 < T) :
    |((cell (shiftCut (dilate r S) X y) d a).card:ℝ) - M * saving y / width y d| ≤
      budget (freePrimes y d) (loss y) E T (M / d.totient) k := by
  have hs := (h.dilation hX hm he hy hr hf).sieve ht
    (show freePrimes y d ⊆ primes y from filter_subset _ _) hd ⟨ha.1,hcop⟩
    (fun _ hp => free_coprime hp) hk
  have hl : ∀ p ∈ freePrimes y d, localLoss (primeBad X y) primeRate p = loss y p :=
    fun p _ => loss_primeBad _ _ _
  rw [factor_congr hl,budget_congr hl,shift_main hd] at hs
  rw [shiftCut,fromPrimes,cell_skip ha.2]
  exact hs

theorem width_mul_prime (hp : Nat.Prime t) (hy : y < t) (hc : d.Coprime t) :
    width y (d*t) = width y d * ((t:ℝ)-1) := by
  by_cases hd : d = 0
  · simp [hd,width]
  have ht : t ∉ d.primeFactors := fun h =>
    (hp.coprime_iff_not_dvd.mp hc.symm) (Nat.mem_primeFactors.mp h).2.1
  rw [width_totient,width_totient,Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,
    Nat.cast_sub hp.one_le,Nat.cast_one,Nat.primeFactors_mul hd hp.ne_zero,hp.primeFactors,
    union_comm,singleton_union,factor,prod_insert ht]
  have hl : loss y t = 0 := ite_eq_right (fun h => hy.not_ge h.2)
  rw [hl]
  unfold factor
  ring

theorem ShiftOK.mark (ha : ShiftOK X y d a) (hx : pure X) (ht : Nat.Prime t)
    (hty : y < t) (ht2 : 2 < t) (hc : d.Coprime t) :
    ShiftOK X y (d*t) (joinClass d t a X) := by
  refine ⟨?_,?_⟩
  · have hu : X.Coprime t := (ht.coprime_iff_not_dvd.mpr (hx.2 t ht ht2)).symm
    rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      (join_left hc a X).gcd_eq,(join_right hc a X).gcd_eq]
    exact ⟨ha.1,hu⟩
  · intro p hp hpt
    obtain ⟨hp',hle⟩ := mem_primes.mp hp
    rcases hp'.dvd_mul.mp hpt with h | h
    · rw [show joinClass d t a X % p = a % p from (join_left hc a X).of_dvd h]
      exact ha.2 p hp h
    · exact False.elim ((ne_of_lt (hle.trans_lt hty))
        ((Nat.prime_dvd_prime_iff_eq hp' ht).mp h))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Slice
/-! 把 X/r 的反射区间按 r 放大，最多只有两个端点落在目标区间之外。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def trimmed (X r : ℕ) := (primePoints (X/r)).filter fun s => r*s ∈ interval X

def stretched (X r : ℕ) := dilate r (trimmed X r)

variable {X Y r s d a Q : ℕ} {E A : ℝ}

theorem div_bounds (X : ℕ) (hr : 0 < r) :
    r*(X/r) ≤ X ∧ X < r*(X/r) + r := by
  have := Nat.mod_add_div X r
  have := Nat.mod_lt X hr
  omega

theorem interior_to_interval (hr : 0 < r)
    (hl : lower (X/r) < s) (hh : s < upper (X/r)) : r*s ∈ interval X := by
  have h1 : 3*(X/r)+8 ≤ 8*s := by unfold lower at hl; omega
  have h2 : 8*s ≤ 5*(X/r) := by unfold upper at hh; omega
  have h3 := Nat.mul_le_mul_left r h1
  have h4 := Nat.mul_le_mul_left r h2
  obtain ⟨h5,h6⟩ := div_bounds X hr
  have hx : 0 < r := hr
  have h7 : 3*X ≤ 8*(r*s) := by nlinarith only [h3,h6,hx]
  have h8 : 8*(r*s) ≤ 5*X := by nlinarith only [h4,h5]
  simp only [interval,mem_Icc,lower,upper]
  omega

theorem trimmed_loss (hr : 0 < r) (X d a : ℕ) :
    |((cell (trimmed X r) d a).card:ℝ) - (cell (primePoints (X/r)) d a).card| ≤ 2 := by
  let B : Finset ℕ := {lower (X/r),upper (X/r)}
  have h0 : B.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have h1 : cell (trimmed X r) d a ⊆ cell (primePoints (X/r)) d a :=
    filter_subset_filter _ (filter_subset _ _)
  have h2 : cell (primePoints (X/r)) d a ⊆ cell (trimmed X r) d a ∪ B := by
    intro s hs
    obtain ⟨hp,hm⟩ := mem_cell.mp hs
    obtain ⟨hl,hh⟩ := mem_Icc.mp (mem_filter.mp hp).1
    by_cases he : s ∈ B
    · exact mem_union_right _ he
    simp only [B,mem_insert,mem_singleton,not_or] at he
    exact mem_union_left _ (mem_cell.mpr ⟨mem_filter.mpr
      ⟨hp,interior_to_interval hr (lt_of_le_of_ne hl (Ne.symm he.1)) (lt_of_le_of_ne hh he.2)⟩,hm⟩)
  have h3 := (card_le_card h2).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left h0 _))
  have h4 := Nat.cast_le (α := ℝ) |>.mpr (card_le_card h1)
  have h5 := Nat.cast_le (α := ℝ) |>.mpr h3
  push_cast at h5
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem trimmed_estimate (hr : 0 < r)
    (he : PrimeEstimate (primePoints (X/r)) (logMass (X/r)) (X/r) E)
    (ha : E+2 ≤ A) :
    PrimeEstimate (trimmed X r) (logMass (X/r)) (X/r) A := by
  intro d hd hd' a hc
  refine (abs_sub_le _ ((cell (primePoints (X/r)) d a).card:ℝ) _).trans ?_
  exact (add_le_add (trimmed_loss hr X d a) (he d hd hd' a hc)).trans (by linarith)

theorem trimmed_one (X : ℕ) : trimmed X 1 = primePoints X := by
  simp only [trimmed,Nat.div_one,one_mul]
  exact filter_true_of_mem fun _ h => (mem_filter.mp h).1

theorem stretched_one (X : ℕ) : stretched X 1 = primePoints X := by
  simp [stretched,trimmed_one,dilate]

theorem mem_stretched (h : s ∈ stretched X r) :
    s ∈ interval X ∧ ∃ q ∈ primePoints (X/r), r*q = s := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  have hh := mem_filter.mp hq
  exact ⟨hh.2,q,hh.1,rfl⟩

theorem scale_mono (h : Y ≤ X) (hy : 1 ≤ Y) : scale Y ≤ scale X := by
  have hy' : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have hxy : (Y:ℝ) ≤ X := by exact_mod_cast h
  exact mul_le_mul (sqrt_le_sqrt hxy)
    (pow_le_pow_left₀ (log_nonneg hy') (log_le_log (zero_lt_one.trans_le hy') hxy) _)
    (sq_nonneg _) (sqrt_nonneg _)

def FamilyAP (A : ℝ) : Prop :=
  ∀ X r : ℕ, 0 < r → 16 ≤ X/r → 2 ≤ log (X/r:ℕ) →
    PrimeEstimate (trimmed X r) (logMass (X/r)) (X/r) (A * scale X)

theorem Progression.family (h : Progression A) (ha : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ FamilyAP C := by
  obtain ⟨C,hc,hp⟩ := h.unweighted ha
  refine ⟨C+2,by linarith,?_⟩
  intro X r hr hx hl
  have hh := log_lower hx
  have h1 := hp (X/r) (lower_size hx).1 (by linarith) (by linarith)
  have h2 := scale_mono (Nat.div_le_self X r) (show 1 ≤ X/r by omega)
  have h3 := scale_large hx hl (le_refl (1:ℝ))
  apply trimmed_estimate hr h1
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hc)]

theorem family_mass (hr : 0 < r) (hx : 16 ≤ X/r) :
    (X:ℝ) / (16 * (r:ℝ) * log X) ≤ logMass (X/r) := by
  have hy : 1 < X/r := by omega
  have hy' : (1:ℝ) < ((X/r:ℕ):ℝ) := by exact_mod_cast hy
  have hx' : ((X/r:ℕ):ℝ) ≤ X := Nat.cast_le.mpr (Nat.div_le_self _ _)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h0 : X ≤ 2*r*(X/r) := by
    have hh := (div_bounds X hr).2
    have h1 : r ≤ r*(X/r) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have h1 : (X:ℝ) ≤ 2*r*((X/r:ℕ):ℝ) := by exact_mod_cast h0
  have h2 : (X:ℝ) / (16*r) ≤ ((X/r:ℕ):ℝ) / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [div_mul_eq_div_div]
  exact (div_le_div₀ (Nat.cast_nonneg _) (h2.trans (interval_size hx).1) (log_pos hy')
    (log_le_log (zero_lt_one.trans hy') hx')).trans (mass_range hx).1

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Height
/-! 只按实际筛限累计周期误差。筛尾的精度参数可以大于实际筛限。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

variable {X : ℕ} {t : ℝ}

theorem sublevel_height : ∀ᶠ X : ℕ in atTop, sublevel X ≤ sieveHeight X := by
  filter_upwards [natLog_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp natLog_top).eventually_ge_atTop 400] with X hl h
  change 400 ≤ log (log X) at h
  have hp : 0 ≤ log X := by linarith
  have ht : 20 * sqrt (log (log X)) ≤ log (log X) := by
    have hh := sqrt_le_sqrt h
    rw [show sqrt 400 = 20 by rw [show (400:ℝ) = 20^2 by norm_num,sqrt_sq (by norm_num)]] at hh
    nlinarith only [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (log (log X))),mul_self_sqrt
      (by linarith : 0 ≤ log (log X))]
  apply Nat.floor_mono
  rw [Real.exp_le_exp,sqrt_mul hp]
  linarith only [mul_le_mul_of_nonneg_left ht (sqrt_nonneg (log X))]

theorem cutoff_height : ∀ᶠ X : ℕ in atTop, cutoff X ≤ sieveHeight X := by
  filter_upwards [cutoff_sublevel,sublevel_height] with X h1 h2 using h1.trans h2

theorem log_le_height : ∀ᶠ X : ℕ in atTop, log X ≤ (sieveHeight X:ℝ) := by
  filter_upwards [log_le_sublevel,sublevel_height] with X h1 h2 using h1.trans (Nat.cast_le.mpr h2)

theorem height_top : Tendsto (fun X => sieveHeight X) atTop atTop :=
  tendsto_atTop_mono' atTop sublevel_height sublevel_top

theorem height_bound (h : 0 < sieveHeight X) :
    log (sieveHeight X) ≤ sqrt (log X) * log (log X) / 400 :=
  (Real.log_le_iff_le_exp (Nat.cast_pos.mpr h)).mpr (Nat.floor_le (by positivity))

theorem height_lower :
    ∀ᶠ X : ℕ in atTop, sqrt (log X) * log (log X) ≤ 500 * log (sieveHeight X) := by
  filter_upwards [height_top.eventually_ge_atTop 1,
    height_top.eventually (natLog_top.eventually_ge_atTop 4)] with X h hh
  have hp : (1:ℝ) ≤ sieveHeight X := Nat.one_le_cast.mpr h
  have ht : exp (sqrt (log X) * log (log X) / 400) < (sieveHeight X:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb := log_le_log (exp_pos _) (ht.le.trans
    (show (sieveHeight X:ℝ)+1 ≤ 2 * sieveHeight X by linarith))
  rw [log_exp,log_mul (by norm_num) (by linarith)] at hb
  change 4 ≤ log (sieveHeight X) at hh
  linarith only [hb,hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem height_log_small (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, log (sieveHeight X) ≤ t * log X := by
  filter_upwards [natLog_top.eventually_ge_atTop 1,height_top.eventually_ge_atTop 1,
    natLog_top.eventually (log_sqrt_small ht)] with X hl hh h
  have hp : 0 ≤ log X := by linarith
  change log (log X) ≤ t * sqrt (log X) at h
  have hb := mul_le_mul_of_nonneg_left h (sqrt_nonneg (log X))
  rw [mul_left_comm,mul_self_sqrt hp] at hb
  exact (height_bound hh).trans (by linarith only [hb,mul_nonneg ht.le hp])

theorem height_below_power (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, sieveHeight X < level X t := by
  filter_upwards [height_log_small (by positivity : (0:ℝ) < t/2),
    natLog_top.eventually_ge_atTop (2/t),height_top.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X h h1 hd hx
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hd' : (1:ℝ) ≤ sieveHeight X := by exact_mod_cast hd
  have hl := (div_le_iff₀ ht).mp h1
  have h2 : log ((sieveHeight X:ℝ)+1) ≤ log X * t := by
    have hh := log_le_log (by positivity : 0 < (sieveHeight X:ℝ)+1)
      (show (sieveHeight X:ℝ)+1 ≤ 2 * sieveHeight X by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    linarith only [hh,h,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Nat.le_floor
  rw [Nat.cast_succ,Real.rpow_def_of_pos hx']
  exact (Real.log_le_iff_le_exp (by positivity)).mp h2

theorem cutoff_log_le (h : 0 < cutoff X) : log (cutoff X) ≤ sqrt (log X) :=
  (Real.log_le_iff_le_exp (Nat.cast_pos.mpr h)).mpr (Nat.floor_le (by positivity))

theorem height_cost :
    ∀ᶠ X : ℕ in atTop, (cutoff X)^(6*depth (sieveHeight X)+28) ≤ X := by
  have ht := natLog_top.comp height_top
  filter_upwards [cutoff_height,cutoff_top.eventually_ge_atTop 4,
    height_top.eventually_ge_atTop 1,ht.eventually_ge_atTop 4,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 4,
    natLog_top.eventually_ge_atTop 1,
    (tendsto_sqrt_atTop.comp natLog_top).eventually_ge_atTop 448,
    eventually_ge_atTop 1] with X hd hy hh h1 h2 hx h3 hx'
  change 4 ≤ log (sieveHeight X) at h1
  change 4 ≤ log (log (sieveHeight X)) at h2
  change 448 ≤ sqrt (log X) at h3
  have h4 := relative_logs hd (zero_lt_one.trans_le hx) h1 h2
  have h5 := (depth_range (by linarith : 1 < log (sieveHeight X))).2
  have hs := sqrt_nonneg (log X)
  have he : 16 * (depth (sieveHeight X):ℝ) ≤ 5/2 * sqrt (log X) := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log (log (sieveHeight X)))
    linarith only [h5,height_bound hh,mul_le_mul_of_nonneg_left h4 hs]
  have hb : 6 * (depth (sieveHeight X):ℝ) + 28 ≤ sqrt (log X) := by linarith
  apply length_power hx' hy
  exact (mul_le_mul hb (cutoff_log_le (by omega))
    (log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ cutoff X))) hs).trans_eq
      (Real.mul_self_sqrt (zero_le_one.trans hx))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03PowerCost
/-! 允许先固定比筛限大得多的余类，再只在平移端筛至 y。筛尾按该余类的主项估计。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Finset
noncomputable section

structure Horizon (X : ℕ) [SieveScale X] (R : ℕ) (A : ℝ) : Prop where
  large : 16 ≤ R
  low : R^128 ≤ X
  high : X ≤ R^256
  small : sieveHeight X ≤ R
  coef : 1 ≤ A
  coef_le : A ≤ (R:ℝ)
  log_large : 2 ≤ log R
  log_le : log X ≤ (R:ℝ)
  sieve_big : 4 ≤ cutoff X
  cover : cutoff X ≤ sieveHeight X
  growth : 4 ≤ sieveHeight X
  log_growth : 1 < log (sieveHeight X)
  cost : (cutoff X)^(6*depth (sieveHeight X)+28) ≤ X
  harmonic : Dy03LowSieve.harmonic ((sieveHeight X)^2) ≤ 2*log (log (sieveHeight X))
  tilt : 4*log (log (sieveHeight X)) ≤ sqrt (log (sieveHeight X))
  density : 1 ≤ (sieveHeight X:ℝ)*saving (cutoff X)

def precision (N : ℕ) := ((N:ℝ)^9)⁻¹

variable {X R D N d k r : ℕ} {A M : ℝ}

theorem Horizon.sieve [SieveScale X] (h : Horizon X R A) : 2 ≤ cutoff X :=
  le_trans (by decide) h.sieve_big

theorem Horizon.power [SieveScale X] (h : Horizon X R A) {n : ℕ} (hn : n ≤ 128) : R^n ≤ X :=
  (Nat.pow_le_pow_right (by have := h.large; omega : 0 < R) hn).trans h.low

theorem Horizon.xlarge [SieveScale X] (h : Horizon X R A) : R ≤ X := by
  simpa only [pow_one] using h.power (n := 1) (by decide)

theorem Horizon.rpos [SieveScale X] (h : Horizon X R A) : 0 < R := by have := h.large; omega

theorem Horizon.div_large [SieveScale X] (h : Horizon X R A) (hr : 0 < r) (hr' : r ≤ R) :
    R ≤ X/r := by
  rw [Nat.le_div_iff_mul_le hr]
  exact (Nat.mul_le_mul_left R hr').trans (by rw [← sq]; exact h.power (by decide))

theorem Horizon.log_pos [SieveScale X] (h : Horizon X R A) : 0 < log X :=
  lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) h.log_large)
    (Real.log_le_log (Nat.cast_pos.mpr h.rpos) (Nat.cast_le.mpr h.xlarge))

theorem joint_growth (hr : 1 ≤ R) (hn : 1 ≤ N) (hl : R^128 ≤ X)
    (hc : N^(6*k+28) ≤ X) :
    (R^20 * N^(2*k))^2 ≤ X := by
  have h1 := (Nat.pow_le_pow_right hr (by decide : 120 ≤ 128)).trans hl
  have h2 := (Nat.pow_le_pow_right hn (by omega : 6*k ≤ 6*k+28)).trans hc
  by_contra! h
  have hb := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  have he : ((R^20 * N^(2*k))^2)^3 = R^120 * (N^(6*k))^2 := by
    rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,← pow_mul,show 2*k*(2*3)=6*k*2 by omega]
  rw [he] at hb
  exact (not_le.mpr hb) ((Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)).trans
    (by rw [pow_succ' X 2]))

theorem Horizon.joint [SieveScale X] (h : Horizon X R A) :
    (R^20 * (cutoff X)^(2*depth (sieveHeight X)))^2 ≤ X :=
  joint_growth h.rpos (by have := h.sieve_big; omega) h.low h.cost

theorem Horizon.sieve_size [SieveScale X] (h : Horizon X R A) (hd : d ≤ R^3)
    (hr : 0 < r) (hr' : r ≤ R) : d * (cutoff X)^depth (sieveHeight X) ≤ X/r := by
  have h1 : d*r ≤ R^20 := by
    apply (Nat.mul_le_mul hd hr').trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right h.rpos (by decide)
  rw [Nat.le_div_iff_mul_le hr,mul_right_comm]
  have h2 : (cutoff X)^depth (sieveHeight X) ≤ (cutoff X)^(2*depth (sieveHeight X)) :=
    Nat.pow_le_pow_right (by have := h.sieve; omega) (by omega)
  exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_self_pow (by decide) _).trans h.joint)

theorem Horizon.initial [SieveScale X] (h : Horizon X R A) (d : ℕ) :
    (1 + 2 * ((freePrimes (cutoff X) d).card:ℝ))^depth (sieveHeight X) * (A * scale X) ≤
      (X:ℝ) / (R:ℝ)^17 := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.rpos
  have hA := zero_lt_one.trans_le h.coef
  have hx := h.log_pos
  have ht : ((freePrimes (cutoff X) d).card:ℝ) ≤ (cutoff X:ℝ)+1 := by
    have hh : freePrimes (cutoff X) d ⊆ range (cutoff X+1) :=
      (filter_subset _ _).trans (filter_subset _ _)
    have hh' := card_le_card hh
    rw [card_range] at hh'
    exact_mod_cast hh'
  have h4 : (4:ℝ) ≤ cutoff X := by exact_mod_cast h.sieve_big
  have h1 : 1 + 2 * ((freePrimes (cutoff X) d).card:ℝ) ≤ (cutoff X:ℝ)^2 := by
    nlinarith only [ht,h4]
  have h2 : A * scale X ≤ R * (sqrt X * (R:ℝ)^2) :=
    mul_le_mul h.coef_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h.log_le _)
      (sqrt_nonneg _)) (by unfold scale; positivity) hr.le
  have h3 : (R:ℝ)^20 * (cutoff X:ℝ)^(2*depth (sieveHeight X)) ≤ sqrt X := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast h.joint
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2
    (by unfold scale; positivity) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((R:ℝ)^20 * (cutoff X:ℝ)^(2*depth (sieveHeight X))) * sqrt X := by
      rw [pow_mul]; ring
    _ ≤ sqrt X * sqrt X := mul_le_mul_of_nonneg_right h3 (sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem Horizon.tail [SieveScale X] (h : Horizon X R A) (d : ℕ) :
    ((tiltParam (sieveHeight X))⁻¹)^depth (sieveHeight X) *
      Dy03LowSieve.tilt (freePrimes (cutoff X) d) (loss (cutoff X)) (tiltParam (sieveHeight X)) ≤
      ((sieveHeight X:ℝ)^11)⁻¹ := by
  have hn : 0 < sieveHeight X := by have := h.growth; omega
  have ht : 0 < tiltParam (sieveHeight X) := sqrt_pos.mpr (zero_lt_one.trans h.log_growth)
  have hs : freePrimes (cutoff X) d ⊆ primes ((sieveHeight X)^2) :=
    (filter_subset _ _).trans (primes_mono (h.cover.trans (Nat.le_self_pow (by decide) _)))
  refine le_trans (mul_le_mul_of_nonneg_left (tilt_cap hs ?_ ht) (by positivity))
    (cost_tail hn h.log_growth h.harmonic h.tilt)
  intro p hp
  have hh := loss_bounds (cutoff X) (free_spec.mp hp).1.1
  exact ⟨hh.1,hh.2.2⟩

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Relative
/-! 在固定正幂大小的指定余类上，平移筛误差相对于主项趋零。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Finset
noncomputable section

def sifted (X : ℕ) [SieveScale X] (r : ℕ) := shiftCut (stretched X r) X (cutoff X)
def localMass (X : ℕ) [SieveScale X] (r d : ℕ) := logMass (X/r) * saving (cutoff X) / width (cutoff X) d

def Near (δ x m : ℝ) : Prop := |x-m| ≤ δ*m

variable {X R D d r a y N : ℕ} {A M δ : ℝ}

theorem width_phi (y d : ℕ) : width y d ≤ d.totient := by
  rw [width_totient]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  exact prod_le_one₀
    (fun _ h => (sub_pos.mpr (loss_bounds y (Nat.mem_primeFactors.mp h).1).2.1).le)
    fun _ h => sub_le_self _ (loss_bounds y (Nat.mem_primeFactors.mp h).1).1

theorem Horizon.mass_base [SieveScale X] (h : Horizon X R A) (hr : 0 < r) (hr' : r ≤ R) :
    (X:ℝ) / (R:ℝ)^3 ≤ logMass (X/r) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hR : (16:ℝ) ≤ R := by exact_mod_cast h.large
  have hr1 : (r:ℝ) ≤ R := by exact_mod_cast hr'
  have hl := h.log_pos
  apply le_trans _ (family_mass hr (h.large.trans (h.div_large hr hr')))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul hR hr1 hr0.le (by positivity)) h.log_le hl.le (by positivity)

theorem Horizon.mass_lower [SieveScale X] (h : Horizon X R A) (hr : 0 < r) (hr' : r ≤ R)
    (hd : 0 < d) (hd' : d ≤ R^3) :
    (X:ℝ) / (R:ℝ)^7 ≤ localMass X r d := by
  have hn : (0:ℝ) < sieveHeight X := by exact_mod_cast (show 0 < sieveHeight X by have := h.growth; omega)
  have hR : (0:ℝ) < R := by exact_mod_cast h.rpos
  have hs : 1/(R:ℝ) ≤ saving (cutoff X) :=
    (one_div_le_one_div_of_le hn (Nat.cast_le.mpr h.small)).trans
      ((div_le_iff₀' hn).mpr h.density)
  have h1 := h.mass_base hr hr'
  have h2 : width (cutoff X) d ≤ (R:ℝ)^3 :=
    (width_le _ _).trans (by exact_mod_cast hd')
  calc
    _ = ((X:ℝ)/(R:ℝ)^3) * (1/R) / (R:ℝ)^3 := by field_simp
    _ ≤ _ := div_le_div₀ (mul_nonneg (mass_pos (h.large.trans (h.div_large hr hr'))).le
      (saving_pos _).le) (mul_le_mul h1 hs (by positivity)
        (mass_pos (h.large.trans (h.div_large hr hr'))).le) (width_pos _ hd) h2

theorem Horizon.rel [SieveScale X] (h : Horizon X R A) (hr : 0 < r) (hr' : r ≤ R)
    (hd : 0 < d) (hd' : d ≤ R^3) :
    budget (freePrimes (cutoff X) d) (loss (cutoff X)) (A*scale X)
      (tiltParam (sieveHeight X)) (logMass (X/r) / d.totient) (depth (sieveHeight X)) ≤
      precision (sieveHeight X) * localMass X r d := by
  have hn4 : (4:ℝ) ≤ sieveHeight X := by exact_mod_cast h.growth
  have hn : (0:ℝ) < sieveHeight X := by linarith
  have hR : (0:ℝ) < R := by exact_mod_cast h.rpos
  have hs := saving_pos (cutoff X)
  have hw := width_pos (cutoff X) hd
  have hm := mass_pos (h.large.trans (h.div_large hr hr'))
  have h0 : (X:ℝ) / (R:ℝ)^17 ≤ ((sieveHeight X:ℝ)^10)⁻¹ * localMass X r d := by
    calc
      _ = ((R:ℝ)^10)⁻¹ * ((X:ℝ)/(R:ℝ)^7) := by field_simp
      _ ≤ _ := mul_le_mul (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ hn.le (Nat.cast_le.mpr h.small) _)) (h.mass_lower hr hr' hd hd')
          (by positivity) (by positivity)
  have h1 : ((sieveHeight X:ℝ)^11)⁻¹ * (logMass (X/r) / d.totient) ≤
      ((sieveHeight X:ℝ)^10)⁻¹ * localMass X r d := by
    have h2 := div_le_div_of_nonneg_left hm.le hw (width_phi (cutoff X) d)
    apply le_trans (mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ ((sieveHeight X:ℝ)^11)⁻¹))
    unfold localMass
    field_simp
    exact h.density
  have h2 := (mul_le_mul_of_nonneg_right (h.tail d)
    (div_nonneg hm.le (Nat.cast_nonneg d.totient))).trans h1
  apply (add_le_add ((h.initial d).trans h0) h2).trans
  rw [← add_mul,precision]
  apply mul_le_mul_of_nonneg_right _ (by unfold localMass; positivity)
  field_simp
  linarith

theorem Horizon.count [SieveScale X] (h : Horizon X R A) (hp : FamilyAP A) (hx : pure X)
    (hr : 0 < r) (hr' : r ≤ R) (hf : ∀ p ∈ primes (cutoff X), p.Coprime r)
    (hd : 0 < d) (hd' : d ≤ R^3) (ha : ShiftOK X (cutoff X) d a) (hc : d.Coprime r) :
    Near (precision (sieveHeight X)) ((cell (sifted X r) d a).card:ℝ) (localMass X r d) := by
  have hy' := h.div_large hr hr'
  have hy := h.large.trans hy'
  have hl := h.log_large.trans (log_le_log (Nat.cast_pos.mpr h.rpos) (Nat.cast_le.mpr hy'))
  have est := hp X r hr hy hl
  have hA := zero_lt_one.trans_le h.coef
  have he : 0 ≤ A*scale X := by unfold scale; positivity
  exact (est.shift hx (mass_pos hy).le he (by have := h.sieve; omega) hr hf hd ha hc
    (h.sieve_size hd' hr hr') (sqrt_pos.mpr (zero_lt_one.trans h.log_growth))).trans
      (h.rel hr hr' hd hd')

theorem sifted_one (X : ℕ) [SieveScale X] (D : ℕ) (hy : cutoff X ≤ D) : sifted X 1 = marked X D := by
  rw [sifted,stretched_one,shiftCut,marked,fromPrimes,fromPrimes]
  ext q
  rw [mem_keep,mem_keep]
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun p hp => h.2 p (primes_mono hy hp)⟩⟩
  intro p hp hbad
  exact h.2 p (mem_primes.mpr ⟨(mem_primes.mp hp).1,(primeBad_spec.mp hbad).2.1⟩) hbad

theorem Horizon.source_estimate [SieveScale X] (h : Horizon X R A) (hp : FamilyAP A) (hx : pure X)
    (hy : cutoff X ≤ D) (hd : 0 < d) (hd' : d ≤ R^3) (ha : Permit X (cutoff X) D d a) :
    Near (precision (sieveHeight X)) ((cell (marked X D) d a).card:ℝ)
      (logMass X * saving (cutoff X) / width (cutoff X) d) := by
  have h1 := h.count hp hx (r := 1) (by decide) h.rpos (fun _ _ => Nat.coprime_one_right _)
    hd hd' (shift_from_permit hy ha) (Nat.coprime_one_right _)
  simpa only [sifted_one X D hy,localMass,Nat.div_one] using h1

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Pairs
/-! 除去反射端的一个素因子 r，另在原端标记一个素因子 t。两段素数不交。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Finset
noncomputable section

def segment (a b : ℕ) := primes b \ primes a
def ticket (X : ℕ) [SieveScale X] (r t : ℕ) := cell (sifted X r) t X
def basket (X : ℕ) [SieveScale X] (D R : ℕ) :=
  (segment D R).biUnion fun r => (segment R (R^2)).biUnion fun t => ticket X r t
def tickets (X : ℕ) [SieveScale X] (D R q : ℕ) : ℝ :=
  ∑ r ∈ segment D R, ∑ t ∈ segment R (R^2), if q ∈ ticket X r t then 1 else 0
def principal (X D R : ℕ) :=
  ∑ r ∈ segment D R, ∑ t ∈ segment R (R^2), logMass (X/r) / ((t:ℝ) - 1)

variable {X R D d r t q a b p : ℕ} {A : ℝ} {S : Finset ℕ}

theorem mem_segment :
    p ∈ segment a b ↔ Nat.Prime p ∧ a < p ∧ p ≤ b := by
  rw [segment,mem_sdiff,mem_primes,mem_primes]
  by_cases hp : Nat.Prime p <;> simp [hp,and_comm]

theorem mem_ticket [SieveScale X] :
    q ∈ ticket X r t ↔ q ∈ sifted X r ∧ q % t = X % t := mem_cell

theorem mem_basket [SieveScale X] :
    q ∈ basket X D R ↔ ∃ r ∈ segment D R, ∃ t ∈ segment R (R^2), q ∈ ticket X r t := by
  simp only [basket,mem_biUnion]

theorem ticket_subset [SieveScale X] (hr : r ∈ segment D R) (ht : t ∈ segment R (R^2)) :
    ticket X r t ⊆ basket X D R :=
  fun _ h => mem_basket.mpr ⟨r,hr,t,ht,h⟩

theorem sifted_stretched [SieveScale X] (h : q ∈ sifted X r) : q ∈ stretched X r := (mem_keep.mp h).1

theorem basket_interval (X : ℕ) [SieveScale X] (D R : ℕ) : basket X D R ⊆ interval X := by
  intro q h
  obtain ⟨_,_,_,_,hh⟩ := mem_basket.mp h
  exact (mem_stretched (sifted_stretched (mem_ticket.mp hh).1)).1

theorem tickets_read [SieveScale X] (hs : basket X D R ⊆ S) (d a : ℕ) :
    (∑ q ∈ cell S d a, tickets X D R q) =
      ∑ r ∈ segment D R, ∑ t ∈ segment R (R^2), ((cell (ticket X r t) d a).card:ℝ) := by
  unfold tickets
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  exact (target_cell ((ticket_subset hr ht).trans hs) 1 d a).trans (one_mul _)

theorem ticket_joint (hc : d.Coprime t) (X : ℕ) [SieveScale X] (r a : ℕ) :
    cell (ticket X r t) d a = cell (sifted X r) (d*t) (joinClass d t a X) := by
  rw [← hc.lcm_eq_mul,← joint_lcm (join_left hc a X) (join_right hc a X)]
  ext n
  simp only [mem_cell,mem_ticket,mem_joint]
  tauto

theorem coprime_far {a b : ℕ} (hs : SmoothAt D d) (hr : r ∈ segment a b)
    (h : D ≤ a) : d.Coprime r := by
  obtain ⟨hp,hgt,_⟩ := mem_segment.mp hr
  exact (hp.coprime_iff_not_dvd.mpr fun hdiv => hgt.not_ge ((hs r hp hdiv).trans h)).symm

theorem Horizon.ticket_estimate [SieveScale X] (h : Horizon X R A) (hp : FamilyAP A) (hx : pure X)
    (hy : cutoff X ≤ D) (hr : r ∈ segment D R) (ht : t ∈ segment R (R^2))
    (hd : 0 < d) (hd' : d ≤ R) (ha : Permit X (cutoff X) D d a) :
    Near (precision (sieveHeight X)) ((cell (ticket X r t) d a).card:ℝ)
      (logMass (X/r) / ((t:ℝ)-1) * saving (cutoff X) / width (cutoff X) d) := by
  obtain ⟨hpr,hgt,hle⟩ := mem_segment.mp hr
  obtain ⟨hpt,htg,htl⟩ := mem_segment.mp ht
  have hDR := hgt.le.trans hle
  have hdt := coprime_far ha.smooth ht hDR
  have hdr := coprime_far ha.smooth hr le_rfl
  have htr := (Nat.coprime_primes hpt hpr).mpr (ne_of_gt (hle.trans_lt htg))
  have hf : ∀ p ∈ primes (cutoff X), p.Coprime r := by
    intro p hp'
    obtain ⟨hpr',hle'⟩ := mem_primes.mp hp'
    exact (Nat.coprime_primes hpr' hpr).mpr (ne_of_lt ((hle'.trans hy).trans_lt hgt))
  have hty := (hy.trans hDR).trans_lt htg
  have hu := (shift_from_permit hy ha).mark hx hpt hty (h.sieve.trans_lt hty) hdt
  have hs : d*t ≤ R^3 := (Nat.mul_le_mul hd' htl).trans (by rw [pow_succ' R 2])
  have h1 := h.count hp hx hpr.pos hle hf (Nat.mul_pos hd hpt.pos) hs hu
    (Nat.coprime_mul_iff_left.mpr ⟨hdr,htr⟩)
  rw [localMass,width_mul_prime hpt hty hdt] at h1
  rw [ticket_joint hdt]
  convert h1 using 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem near_sum {ι : Type} {P : Finset ι} {f g : ι → ℝ} {δ : ℝ}
    (h : ∀ i ∈ P, Near δ (f i) (g i)) :
    Near δ (∑ i ∈ P, f i) (∑ i ∈ P, g i) := by
  rw [Near,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

theorem Horizon.tickets_estimate [SieveScale X] (h : Horizon X R A) (hp : FamilyAP A) (hx : pure X)
    (hy : cutoff X ≤ D) (hs : basket X D R ⊆ S)
    (hd : 0 < d) (hd' : d ≤ R) (ha : Permit X (cutoff X) D d a) :
    Near (precision (sieveHeight X)) (∑ q ∈ cell S d a, tickets X D R q)
      (principal X D R * saving (cutoff X) / width (cutoff X) d) := by
  rw [tickets_read hs]
  simp only [principal,sum_mul,Dy03LowSieve.sum_div]
  exact near_sum (fun r hr => near_sum fun t ht =>
    h.ticket_estimate hp hx hy hr ht hd hd' ha)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Marks
/-! 每个候选 q 的较小素因子 r 唯一。另一端大于 R 的素因子个数由 X ≤ R^256 控制。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Finset
noncomputable section

variable {X R D d r s t q p b : ℕ} {A : ℝ}

theorem Horizon.interior [SieveScale X] (h : Horizon X R A) : R^2 < 3*X/8 := by
  have h1 := h.power (n := 4) (by decide)
  have h2 : 16 ≤ R^2 := h.large.trans (Nat.le_self_pow (by decide) _)
  rw [show R^4 = R^2*R^2 by ring] at h1
  have h3 := (Nat.mul_le_mul_right (R^2) h2).trans h1
  omega

theorem Horizon.big_prime [SieveScale X] (h : Horizon X R A) (hr : r ∈ segment D R)
    (hq : q ∈ sifted X r) : q ∈ interval X ∧ ∃ s : ℕ, Nat.Prime s ∧ R < s ∧ r*s = q := by
  obtain ⟨hi,s,hp,hs⟩ := mem_stretched (sifted_stretched hq)
  refine ⟨hi,s,(mem_filter.mp hp).2,?_,hs⟩
  by_contra! hn
  have h1 := Nat.mul_le_mul (mem_segment.mp hr).2.2 hn
  rw [← sq,hs] at h1
  exact (not_lt.mpr ((interval_spec hi).2.2.trans h1)) h.interior

theorem Horizon.unique_small [SieveScale X] (h : Horizon X R A) (hr : r ∈ segment D R)
    (hb : b ∈ segment D R) (h1 : q ∈ sifted X r) (h2 : q ∈ sifted X b) : b = r := by
  obtain ⟨s,hp,hgt,hs⟩ := (h.big_prime hr h1).2
  obtain ⟨u,_,_,hu⟩ := (h.big_prime hb h2).2
  have hpb := (mem_segment.mp hb).1
  have hd : b ∣ r*s := by rw [hs,← hu]; exact dvd_mul_right _ _
  rcases hpb.dvd_mul.mp hd with hr' | hs'
  · exact (Nat.prime_dvd_prime_iff_eq hpb (mem_segment.mp hr).1).mp hr'
  · exact False.elim ((ne_of_lt ((mem_segment.mp hb).2.2.trans_lt hgt))
      ((Nat.prime_dvd_prime_iff_eq hpb hp).mp hs'))

theorem Horizon.basket_safe [SieveScale X] (h : Horizon X R A) (hq : q ∈ basket X D R) :
    Safe X (cutoff X) D q := by
  obtain ⟨r,hr,t,_,hqt⟩ := mem_basket.mp hq
  have hh := (mem_ticket.mp hqt).1
  obtain ⟨s,hp,hgt,hs⟩ := (h.big_prime hr hh).2
  obtain ⟨hrp,hdr,hrR⟩ := mem_segment.mp hr
  intro p hpr
  obtain ⟨hp',hle⟩ := mem_primes.mp hpr
  rw [plainBad,ite_eq_left hle]
  intro he
  rcases mem_insert.mp he with hz | hz
  · have hd := Nat.dvd_of_mod_eq_zero hz
    rw [← hs] at hd
    rcases hp'.dvd_mul.mp hd with h1 | h1
    · exact (ne_of_lt (hle.trans_lt hdr)) ((Nat.prime_dvd_prime_iff_eq hp' hrp).mp h1)
    · exact (ne_of_lt ((hle.trans (hdr.le.trans hrR)).trans_lt hgt))
        ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h1)
  · exact (mem_keep.mp hh).2 p (mem_primes.mpr ⟨hp',(primeBad_spec.mp hz).2.1⟩) hz

theorem Horizon.basket_supply [SieveScale X] (h : Horizon X R A) (D : ℕ) :
    mirror X (basket X D R) ⊆ supply X := by
  intro m hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hw,_⟩ := interval_spec (basket_interval X D R hq)
  obtain ⟨_,_,t,ht,hqt⟩ := mem_basket.mp hq
  have hdiv := (Nat.modEq_iff_dvd' hx).mp (mem_ticket.mp hqt).2
  have hlt := (mem_segment.mp ht).2.2.trans_lt (h.interior.trans_le (mem_Icc.mp hw).1)
  exact mem_filter.mpr ⟨hw,fun hp => hlt.ne
    (((Nat.dvd_prime hp).mp hdiv).resolve_left (mem_segment.mp ht).1.ne_one)⟩

theorem Horizon.mark_count [SieveScale X] (h : Horizon X R A) (hq : q ∈ interval X) (r : ℕ) :
    ((segment R (R^2)).filter (fun t => q ∈ ticket X r t)).card ≤ 256 := by
  let S := (segment R (R^2)).filter fun t => q ∈ ticket X r t
  obtain ⟨hx,hw,hl⟩ := interval_spec hq
  have h1 := (mem_Icc.mp hw).1
  have h2 := h.interior
  have hxq : 0 < X-q := by omega
  have hlt : X-q < X := by omega
  have hs : S ⊆ (X-q).primeFactors := by
    intro t ht
    obtain ⟨ht',hh⟩ := mem_filter.mp ht
    exact Nat.mem_primeFactors.mpr ⟨(mem_segment.mp ht').1,
      (Nat.modEq_iff_dvd' hx).mp (mem_ticket.mp hh).2,hxq.ne'⟩
  have hd : (∏ t ∈ S, t) ∣ X-q :=
    (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)
  have hp : R^S.card ≤ ∏ t ∈ S, t := by
    rw [← prod_const]
    exact prod_le_prod fun _ ht => (mem_segment.mp (mem_filter.mp ht).1).2.1.le
  change S.card ≤ 256
  by_contra! he
  exact hlt.not_ge (h.high.trans ((Nat.pow_le_pow_right h.rpos he.le).trans
    (hp.trans (Nat.le_of_dvd hxq hd))))

theorem tickets_nonneg (X : ℕ) [SieveScale X] (D R q : ℕ) : 0 ≤ tickets X D R q := by
  unfold tickets
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem tickets_zero [SieveScale X] (h : q ∉ basket X D R) : tickets X D R q = 0 := by
  apply sum_eq_zero
  intro r hr
  apply sum_eq_zero
  intro t ht
  exact ite_eq_right (fun hh => h (ticket_subset hr ht hh))

theorem Horizon.tickets_limit [SieveScale X] (h : Horizon X R A) (D q : ℕ) : tickets X D R q ≤ 256 := by
  by_cases hq : q ∈ basket X D R
  · have hi := basket_interval X D R hq
    obtain ⟨r,hr,t,_,hh⟩ := mem_basket.mp hq
    rw [tickets,sum_eq_single_of_mem r hr]
    · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast h.mark_count hi r
    · intro b hb hn
      apply sum_eq_zero
      exact fun t' _ => ite_eq_right (fun h' => hn
        (h.unique_small hr hb (mem_ticket.mp hh).1 (mem_ticket.mp h').1))
  · rw [tickets_zero hq]
    norm_num

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Reserves
/-! 从 Mertens 乘积推出两个标记素数段的倒数和下界。只需固定常数，无需计算指数的十进制展开。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter Finset
noncomputable section

def segmentSum (a b : ℕ) := ∑ p ∈ segment a b, 1/(p:ℝ)

variable {X R D r t a b p : ℕ} {c A : ℝ}

theorem single_wheel (hp : Nat.Prime p) :
    exp (-2 * (1/(p:ℝ))) ≤ 1 - 1/(p:ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have h1 : 0 ≤ 1 - 1/(p:ℝ) := sub_nonneg.mpr ((div_le_one h0).mpr (by linarith))
  have h2 : 1 ≤ (2*(1/(p:ℝ))+1)*(1-1/(p:ℝ)) := by
    field_simp
    nlinarith
  rw [mul_comm (1 - 1/(p:ℝ))]
  exact h2.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) h1)

theorem segment_factor (h : a ≤ b) :
    exp (-2 * segmentSum a b) * wheel a ≤ wheel b := by
  have hh : (∏ p ∈ segment a b, (1-1/(p:ℝ))) * wheel a = wheel b :=
    prod_sdiff (primes_mono h)
  rw [← hh,segmentSum,mul_sum,exp_sum]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun _ hp => single_wheel (mem_segment.mp hp).1)) (wheel_pos a).le

def WheelGood (c : ℝ) (n : ℕ) :=
  3*c/4 ≤ log n * wheel n ∧ log n * wheel n ≤ 11*c/10

theorem segment_ratio (hc : 0 < c) (ha : 1 < a) (hab : a ≤ b)
    (h1 : WheelGood c a) (h2 : WheelGood c b) :
    15 * log b * exp (-2 * segmentSum a b) ≤ 22 * log a := by
  have hla := log_pos (by exact_mod_cast ha : (1:ℝ) < a)
  have hlb := log_pos (by exact_mod_cast (ha.trans_le hab) : (1:ℝ) < b)
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left h1.1
    (show 0 ≤ log b * exp (-2 * segmentSum a b) by positivity),
    mul_le_mul_of_nonneg_left (segment_factor hab) (mul_nonneg hla.le hlb.le),
    mul_le_mul_of_nonneg_left h2.2 hla.le]

theorem last_segment (hc : 0 < c) (hr : 1 < R)
    (h1 : WheelGood c R) (h2 : WheelGood c (R^2)) : 1/10 ≤ segmentSum R (R^2) := by
  have hh := segment_ratio hc hr (Nat.le_self_pow (by decide) _) h1 h2
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh
  have hl := log_pos (by exact_mod_cast hr : (1:ℝ) < R)
  apply le_of_mul_le_mul_left _ hl
  linarith only [hh,hl,mul_le_mul_of_nonneg_left
    (add_one_le_exp (-2 * segmentSum R (R^2))) hl.le]

theorem long_segment (hc : 0 < c) (hd : 1 < D) (hd' : D ≤ R)
    (h1 : WheelGood c D) (h2 : WheelGood c R)
    (h3 : 2 * exp 800000 * log D ≤ log R) : 400000 ≤ segmentSum D R := by
  have hh := segment_ratio hc hd hd' h1 h2
  have hl := log_pos (by exact_mod_cast hd : (1:ℝ) < D)
  by_contra! he
  have ht : 1 ≤ exp 800000 * exp (-2 * segmentSum D R) := by
    rw [← exp_add,one_le_exp_iff]
    linarith
  linarith only [hh,hl,mul_le_mul_of_nonneg_right h3 (exp_pos (-2 * segmentSum D R)).le,
    mul_le_mul_of_nonneg_left ht hl.le]

theorem Horizon.comparison [SieveScale X] (h : Horizon X R A) (hr : r ∈ segment D R) :
    logMass X / 32 * (1/(r:ℝ)) ≤ logMass (X/r) := by
  obtain ⟨hp,_,hle⟩ := mem_segment.mp hr
  have hr' : (0:ℝ) < r := by exact_mod_cast hp.pos
  have h1 := (mass_range (h.large.trans h.xlarge)).2
  have h2 := (interval_size (h.large.trans h.xlarge)).2
  have hl := h.log_pos
  apply le_trans _ (family_mass hp.pos (h.large.trans (h.div_large hp.pos hle)))
  have hh := (le_div_iff₀ hl).mp h1
  field_simp
  linarith

theorem Horizon.full [SieveScale X] (h : Horizon X R A) (h1 : 400000 ≤ segmentSum D R)
    (h2 : 1/10 ≤ segmentSum R (R^2)) :
    1024 * logMass X ≤ principal X D R := by
  have hm := mass_pos (h.large.trans h.xlarge)
  calc
    _ ≤ logMass X / 32 * segmentSum D R * segmentSum R (R^2) := by
      have h3 : 400000 * (1/10:ℝ) ≤ segmentSum D R * segmentSum R (R^2) :=
        mul_le_mul h1 h2 (by norm_num) (by linarith)
      linarith only [hm,mul_le_mul_of_nonneg_left h3 hm.le]
    _ ≤ _ := by
      rw [segmentSum,segmentSum,mul_sum (s := segment D R),sum_mul,principal]
      refine sum_le_sum ?_
      intro r hr
      rw [mul_sum]
      refine sum_le_sum ?_
      intro t ht
      have ht' : (1:ℝ) < t := by exact_mod_cast (mem_segment.mp ht).1.one_lt
      have h3 := h.comparison hr
      have h4 := one_div_le_one_div_of_le (by linarith : 0 < (t:ℝ)-1)
        (show (t:ℝ)-1 ≤ t by linarith)
      rw [div_eq_mul_one_div (logMass (X/r))]
      exact mul_le_mul h3 h4 (by positivity) (by
        obtain ⟨hp,_,hle⟩ := mem_segment.mp hr
        exact (mass_pos (h.large.trans (h.div_large hp.pos hle))).le)

end
end GoldbachResearch.Dy03LowSieve
