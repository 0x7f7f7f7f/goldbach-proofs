import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdLong
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdQuantile
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdGram

section FileOrdEnergy

/-! Finite energy transfer from the arithmetic sieve to the independent boxes. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X W M U H z Q J : ℕ} {s δ κ₀ C ν η K R r B B' G e : ℝ}
  {A : Finset ℤ} {E : Set Torus} {a : ℤ} {cs : List Column}

def measured (W : ℕ) [NeZero W] (a : ℤ) (A : Finset ℤ) (E : Set Torus) (F : Torus → ℂ) :=
  (W:ℝ) * mass (mask W a (shifted A F)) E

theorem measured_split [NeZero W] {F G H : Torus → ℂ} (a : ℤ) (A : Finset ℤ)
    (he : MeasurableSet E) (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (hd : H = F-G ∨ H = G-F) :
    measured W a A E F ≤ 2 * (measured W a A E H + measured W a A E G) := by
  unfold measured
  rw [← mul_add,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg W)
  apply mass_linear (mask_cont a (shifted_cont A hf)) (mask_cont a (shifted_cont A hh))
    (mask_cont a (shifted_cont A hg)) he
  intro x _
  rcases hd with rfl|rfl
  · change ‖_‖ ≤ ‖mask W a (shifted A (fun y => F y - G y)) x‖ + _
    rw [shifted_sub,mask_sub]
    exact norm_le_norm_sub_add _ _
  · change ‖_‖ ≤ ‖mask W a (shifted A (fun y => G y - F y)) x‖ + _
    rw [shifted_sub,mask_sub,norm_sub_rev]
    exact norm_le_norm_sub_add _ _

theorem measured_sieve [NeZero W]
    (h : veryLarge X s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : κ₀ ≤ s)
    (hc : ∀ c ∈ cs, admitted δ c) (hz : (z:ℝ) ≤ (X:ℝ)^s)
    (hC : 1 ≤ C) (hcs : ∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C)
    (hct : ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C)
    (hQ : 0 < Q) (hsmall : (Q*z)^2*W ≤ X) (hr : 0 ≤ r) (hzr : (z:ℝ)^r ≤ 2)
    (hsize : 2*(W:ℝ) ≤ tolerance X*(X:ℝ)^s)
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d) (ha : IsUnit (a:ZMod W))
    (he : MeasurableSet E) (hE : WheelStable W E)
    (ht : shortTrial X (markedLimit X Q δ) A E B) (hl : longTrial X Q δ κ₀ A E B')
    (hco : collisionCost X W C ≤ e) (htr : truncCost X z Q C r ≤ e)
    (hpe : measured W a A E (signal X (smallSieve X s cs z) -
      signal X (coarseWeight X s cs)) ≤ e)
    (hma : (W:ℝ)*markedCost X Q s B B' cs ≤ e) :
    measured W a A E ((tiled X s cs).rawSeries X) ≤ 22*e := by
  have h1 : measured W a A E ((tiled X s cs).rawSeries X -
      signal X (coarseWeight X s cs)) ≤ e :=
    (mass_coarse a E hA ha h hδ hc hsize hC hcs hct).trans hco
  have h2 : measured W a A E (signal X (shortWeight X s cs z Q) -
      signal X (smallSieve X s cs z)) ≤ e :=
    (mass_trunc a E hA ha hQ hsmall hr hzr (zero_le_one.trans hC) hct).trans htr
  have h3 : measured W a A E (signal X (shortWeight X s cs z Q)) ≤ e :=
    (mul_le_mul_of_nonneg_left (marked_cost a h.1 hδ hδ' hs hc hz he hE ht hl)
      (Nat.cast_nonneg W)).trans hma
  have hc₀ := signal_cont X (coarseWeight X s cs)
  have hc₁ := signal_cont X (smallSieve X s cs z)
  have hc₂ := signal_cont X (shortWeight X s cs z Q)
  have hc₃ : Continuous ((tiled X s cs).rawSeries X) := series_cont _ _
  have h4 := measured_split (W := W) a A he hc₁ hc₂ (hc₂.sub hc₁) (Or.inr rfl)
  have h5 := measured_split (W := W) a A he hc₀ hc₁ (hc₁.sub hc₀) (Or.inr rfl)
  have h6 := measured_split (W := W) a A he hc₃ hc₀ (hc₃.sub hc₀) (Or.inl rfl)
  linarith only [h1,h2,h3,h4,h5,h6,hpe]

theorem critical_found [NeZero W]
    (h : veryLarge X s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : κ₀ ≤ s)
    (hc : ∀ c ∈ cs, admitted δ c) (hz : (z:ℝ) ≤ (X:ℝ)^s)
    (hC : 1 ≤ C) (hcs : ∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C)
    (hct : ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C)
    (hQ : 0 < Q) (hsmall : (Q*z)^2*W ≤ X) (hr : 0 ≤ r) (hzr : (z:ℝ)^r ≤ 2)
    (hsize : 2*(W:ℝ) ≤ tolerance X*(X:ℝ)^s)
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d) (ha : IsUnit (a:ZMod W))
    (hz' : 4 ≤ z) (hw : W ≤ z)
    (hcA : 0 < A.card) (hsize' : 4*(X:ℝ)^s ≤ ν * A.card)
    (hν : 0 < ν) (hη : 0 < η) (hG : 0 ≤ G)
    (hh : singleHigh W M U z A ((tiled X s cs).rawSeries X) ν G)
    (ht : ∀ E : Set Torus, MeasurableSet E → E ⊆ (wheelNear M W U)ᶜ →
      shortTrial X (markedLimit X Q δ) A E B)
    (hl : ∀ E : Set Torus, MeasurableSet E → E ⊆ (wheelNear M W U)ᶜ →
      longTrial X Q δ κ₀ A E B')
    (hco : collisionCost X W C ≤ e) (htr : truncCost X z Q C r ≤ e)
    (hpe : W * peeledBound X C ν η ≤ e)
    (hma : (W:ℝ)*markedCost X Q s B B' cs ≤ e)
    (hhi : (W:ℝ) * ((rows X).card * G) ≤ e) :
    ∃ H : Set Torus, MeasurableSet H ∧ WheelStable W H ∧
      W * mass ((tiled X s cs).rawSeries X) ((wheelNear M W U)ᶜ ∩ H) ≤ e ∧
      measured W a A (critical A M W U η H) ((tiled X s cs).rawSeries X) ≤ 22*e := by
  obtain ⟨H,hH,hS,h₁,h₂⟩ := peeled_rows a h hz hz' hw hcA hsize' hν hη hG hA hh
    (series_cont _ _) hct
  have he := critical_meas A M W U η hH
  have hu : critical A M W U η H ⊆ (wheelNear M W U)ᶜ := fun _ h => h.1
  exact ⟨H,hH,hS,(mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg W)).trans hhi,
    measured_sieve h hδ hδ' hs hc hz hC hcs hct hQ hsmall hr hzr hsize hA ha he
      (critical_stable hA M U η hS) (ht _ he hu) (hl _ he hu) hco htr
      ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg W)).trans hpe) hma⟩

theorem bundle_energy {ι : Type} (b : Bundle ι) {Z : ℝ} [NeZero (wheel X)]
    (h : b.Bounded X Z C) (hK : 0 < K) (hT : TwistBound K)
    (hX : 16 ≤ X) (hZ : 2 ≤ Z) (hZx : Z ≤ (X:ℝ))
    (hH : 0 < H) (hM : 8*H ≤ M) (hspan : 24*(wheel X*U*H) ≤ X)
    (hA : ∀ d ∈ A, (wheel X:ℤ) ∣ d) (hη : 0 < η)
    (hn : wheel X * ((b.I.card*C)^2 * (U*nearCost K X (wheel X) U M H Z)) ≤ e)
    (hl : wheel X * (η * ((2*X:ℝ) * (b.I.card*C*(Nat.factorial 9 : ℝ))^2)) ≤ e)
    (hs : wheel X * ((b.I.card*C)^2 * (64 * densityCost^2 * (wheel X:ℝ)^4 * U^8 * M)) ≤ e)
    (hc : ∃ T : Set Torus, MeasurableSet T ∧ WheelStable (wheel X) T ∧
      wheel X * mass (b.rawSeries X) ((wheelNear M (wheel X) U)ᶜ ∩ T) ≤ e ∧
      measured (wheel X) a A (critical A M (wheel X) U η T) (b.rawSeries X) ≤ 22*e) :
    (wheel X:ℝ) * b.gapEnergy X U a A ≤ 51*e := by
  obtain ⟨T,hT',hw,h₁,h₂⟩ := hc
  have hf : Continuous (b.rawSeries X) := series_cont _ _
  have hg : Continuous (b.smoothSeries X (wheel X) U) := series_cont _ _
  have he := local_energy (M := M) (U := U) a hA hη.le hf hg hT' hw
  have hW := Nat.cast_nonneg (wheel X) (α := ℝ)
  have h₃ := (mul_le_mul_of_nonneg_left (b.mass_residual h hK hT hX hZ hZx
    (wheel_pos X) hH hM hspan) hW).trans hn
  have h₄ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (b.mass_raw h) hη.le) hW).trans hl
  have h₅ := (mul_le_mul_of_nonneg_left (b.mass_smooth h (M := M)
    (U := U) (wheel_pos X) (by omega)) hW).trans hs
  unfold measured at h₂
  unfold Bundle.gapEnergy
  refine (mul_le_mul_of_nonneg_left he hW).trans ?_
  linarith only [h₁,h₂,h₃,h₄,h₅]

end
end AdjacentPair.Ord

end FileOrdEnergy

section FileOrdScale

/-
The three estimates up to card_divisors_pow_le are adapted from
Conjectures.Cuts.Taskd7633dd858178f9bdbc49612, by Andrew D. Droll and contributors.
Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
Upstream notices https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
-/
namespace AdjacentPair.Ord
open Finset Filter
noncomputable section

private theorem succ_pow_le_factorial_mul_two_pow (k a : ℕ) :
    (a + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ a := by
  calc
    (a + 1) ^ k ≤ (a + k).descFactorial k := by
      simpa only [show a + k + 1 - k = a + 1 by omega] using
        (a + k).pow_sub_le_descFactorial k
    _ = k.factorial * (a + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (a + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ a := by rw [pow_add]; ac_rfl

private theorem succ_pow_le_prime_pow {k p : ℕ} (hp : 2 ^ k ≤ p) (a : ℕ) :
    (a + 1) ^ k ≤ p ^ a := by
  calc
    (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
    _ = (2 ^ k) ^ a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

theorem card_divisors_pow_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 →
    (m.divisors.card : ℝ) ^ k ≤ C * m := by
  let B : ℕ := k.factorial * 2 ^ k
  have hB : 0 < B := Nat.mul_pos k.factorial_pos (pow_pos (by decide) _)
  refine ⟨(B ^ (2 ^ k) : ℕ), Nat.cast_pos.mpr (pow_pos hB _), ?_⟩
  intro m hm
  have hsmall : (m.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (range (2 ^ k)).card :=
        card_le_card fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
      _ = 2 ^ k := card_range _
  have hbound : m.divisors.card ^ k ≤ B ^ (2 ^ k) * m := by
    rw [Nat.card_divisors hm, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ k then B else 1) * p ^ m.factorization p := by
        apply Finset.prod_le_prod
        intro p hp
        split_ifs with h
        · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          exact (succ_pow_le_factorial_mul_two_pow k _).trans
            (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp2 _))
        · simpa only [one_mul] using succ_pow_le_prime_pow (not_lt.mp h) (m.factorization p)
      _ = B ^ (m.primeFactors.filter (· < 2 ^ k)).card * m := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization hm]
      _ ≤ B ^ (2 ^ k) * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hB hsmall)
  exact_mod_cast hbound

theorem ratio_le_divisors {d : ℕ} (hd : 0 < d) :
    (d : ℝ) / d.totient ≤ d.divisors.card := by
  have hp := Nat.totient_pos.mpr hd
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp)]
  have h : d ≤ d.divisors.card * d.totient := calc
    _ = ∑ m ∈ d.divisors, Nat.totient m := (Nat.sum_totient d).symm
    _ ≤ ∑ _m ∈ d.divisors, d.totient := sum_le_sum fun m hm =>
      Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hm))
    _ = _ := by rw [sum_const, smul_eq_mul]
  exact_mod_cast h

theorem rpow_eventually {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, B ≤ (X : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop B

theorem tau_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ X →
      (d.divisors.card : ℝ) ≤ (X : ℝ)^a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
  have hk₀ : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hka : 1 < a * k := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hk
  obtain ⟨C,hC,h⟩ := card_divisors_pow_le k
  filter_upwards [rpow_eventually (sub_pos.mpr hka) C, eventually_ge_atTop 1] with X hCX hX
  intro d hd hdX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt (Nat.cast_pos.mp hk₀)) (by positivity)
  rw [← Real.rpow_mul_natCast hx.le]
  calc
    _ ≤ C * d := h d hd.ne'
    _ ≤ (X : ℝ)^(a*k - 1) * X :=
      mul_le_mul hCX (Nat.cast_le.mpr hdX) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']

theorem wheel_pow_small (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, ((wheel X : ℝ) ^ k) ≤ (X : ℝ)^a := by
  by_cases hk : k = 0
  · filter_upwards [eventually_ge_atTop 1] with X hX
    rw [hk, pow_zero]
    exact Real.one_le_rpow (Nat.one_le_cast.mpr hX) ha.le
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  filter_upwards [wheel_small (div_pos ha hp)] with X hX
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hX k).trans_eq ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X), div_mul_cancel₀ _ hp.ne']

def scaleFloor (X : ℕ) (a : ℝ) := ⌊(X : ℝ)^a⌋₊

theorem scale_le (X : ℕ) (a : ℝ) : (scaleFloor X a : ℝ) ≤ (X : ℝ)^a :=
  Nat.floor_le (by positivity)

theorem scale_pos {X : ℕ} {a : ℝ} (hX : 1 ≤ X) (ha : 0 ≤ a) : 0 < scaleFloor X a :=
  Nat.floor_pos.mpr (Real.one_le_rpow (Nat.one_le_cast.mpr hX) ha)

theorem le_twice_scale {X : ℕ} {a : ℝ} (hX : 1 ≤ X) (ha : 0 ≤ a) :
    (X : ℝ)^a ≤ 2 * scaleFloor X a := by
  have h : (1 : ℝ) ≤ scaleFloor X a := Nat.one_le_cast.mpr (scale_pos hX ha)
  have h' : (X : ℝ)^a < scaleFloor X a + (1 : ℝ) := Nat.lt_floor_add_one _
  linarith

theorem tail_scales (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop,
      TailOK X (scaleFloor X (1-a)) (scaleFloor X a) (wheel X ^ k) := by
  have hd : 0 < a/10 := by positivity
  filter_upwards [tau_small hd,wheel_pow_small k hd,rpow_eventually (a := a/2) (by positivity) 5,
    eventually_ge_atTop 1] with X ht hw h5 hX
  intro d hd hdX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hu : 0 < (scaleFloor X a : ℝ) := Nat.cast_pos.mpr (scale_pos hX ha.le)
  have hq : (Y X : ℝ) / scaleFloor X a ≤ 4 * (X : ℝ)^(1-a) := by
    rw [div_le_iff₀ hu]
    calc
      _ = 2 * (X : ℝ)^(1-a) * (X : ℝ)^a := by
        rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
        simp [Y]
      _ ≤ 2 * (X : ℝ)^(1-a) * (2 * scaleFloor X a) :=
        mul_le_mul_of_nonneg_left (le_twice_scale hX ha.le) (by positivity)
      _ = _ := by ring
  have hscale : (scaleFloor X (1-a) : ℝ) + (Y X : ℝ) / scaleFloor X a ≤
      5 * (X : ℝ)^(1-a) := by linarith [scale_le X (1-a)]
  have hr := (ratio_le_divisors hd).trans (ht d hd hdX)
  rw [Nat.cast_pow]
  refine (mul_le_mul (mul_le_mul (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (ht d hd hdX) 2)
    (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
    hscale (by positivity) (by positivity)) hw (by positivity) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h5 (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx.le]
  repeat rw [← Real.rpow_add hx]
  norm_num
  ring_nf
  simp

end
end AdjacentPair.Ord

end FileOrdScale

section FileOrdRate

/-! Elementary calculus for uniform powers of X, of the wheel and of the logarithm. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

structure Base where
  val : ℕ → ℝ
  top : Tendsto val atTop atTop

def Rate (w : Base) (a : ℝ) (f : ℕ → ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ X : ℕ in atTop, |f X| ≤ (w.val X)^b

def sizeBase : Base := ⟨fun X => X,tendsto_natCast_atTop_atTop⟩

variable {w : Base} {a b c : ℝ} {f g : ℕ → ℝ}

theorem Base.gt (w : Base) : ∀ᶠ X in atTop, 1 < w.val X := w.top.eventually_gt_atTop _

theorem Base.big (w : Base) (ha : 0 < a) (C : ℝ) : ∀ᶠ X in atTop, C ≤ (w.val X)^a :=
  ((tendsto_rpow_atTop ha).comp w.top).eventually_ge_atTop _

theorem Rate.of_le (h : ∀ᶠ X in atTop, |f X| ≤ (w.val X)^a) : Rate w a f := by
  intro b hb
  filter_upwards [h,w.gt] with X hf hx
  exact hf.trans (Real.rpow_le_rpow_of_exponent_le hx.le hb.le)

theorem Rate.weaken (h : Rate w a f) (hab : a ≤ b) : Rate w b f :=
  fun _ hc => h _ (hab.trans_lt hc)

theorem Rate.congr (h : Rate w a f) (he : ∀ᶠ X in atTop, f X = g X) : Rate w a g := by
  intro b hb
  filter_upwards [h b hb,he] with X hh he
  rwa [← he]

theorem Rate.le (h : Rate w a f) (he : ∀ᶠ X in atTop, 0 ≤ g X ∧ g X ≤ f X) : Rate w a g := by
  intro b hb
  filter_upwards [h b hb,he] with X hh he
  rw [abs_of_nonneg he.1]
  exact he.2.trans ((le_abs_self _).trans hh)

theorem Rate.fixed (w : Base) (C : ℝ) : Rate w 0 (fun _ => C) :=
  fun _ hb => w.big hb |C|

theorem Rate.rpow (w : Base) (a : ℝ) : Rate w a (fun X => (w.val X)^a) := by
  apply Rate.of_le
  filter_upwards [w.gt] with X h
  have : 0 < w.val X := by linarith
  exact (abs_of_nonneg (by positivity : 0 ≤ (w.val X)^a)).le

theorem Rate.base (w : Base) : Rate w 1 w.val :=
  (Rate.rpow w 1).congr (Eventually.of_forall fun _ => Real.rpow_one _)

theorem Rate.mul (h : Rate w a f) (h' : Rate w b g) :
    Rate w (a+b) (fun X => f X * g X) := by
  intro d hd
  obtain ⟨e,h₁,h₂⟩ := exists_between (show a < d-b by linarith)
  filter_upwards [h e h₁,h' (d-e) (by linarith),w.gt] with X hp hq hx
  have hx' : 0 < w.val X := by linarith
  rw [abs_mul,show d = e+(d-e) by ring,Real.rpow_add hx']
  exact mul_le_mul hp hq (abs_nonneg _) (by positivity)

theorem Rate.pow (h : Rate w a f) (k : ℕ) : Rate w (a*k) (fun X => (f X)^k) := by
  induction k with
  | zero => simpa using Rate.fixed w 1
  | succ k ih =>
    simpa only [pow_succ,Nat.cast_succ,mul_add,mul_one] using ih.mul h

theorem Rate.small (h : Rate w a f) (hab : a < b) (hc : 0 < c) :
    ∀ᶠ X in atTop, |f X| ≤ (w.val X)^b * c := by
  obtain ⟨d,hd,hd'⟩ := exists_between hab
  filter_upwards [h d hd,w.big (sub_pos.mpr hd') (1/c),w.gt] with X hf he hx
  have hx' : 0 < w.val X := by linarith
  rw [div_le_iff₀ hc] at he
  refine hf.trans ?_
  calc
    _ ≤ (w.val X)^d * ((w.val X)^(b-d)*c) := le_mul_of_one_le_right (by positivity) he
    _ = _ := by rw [← mul_assoc,← Real.rpow_add hx',show d+(b-d) = b by ring]

theorem Rate.plus (h : Rate w a f) (h' : Rate w b g) (h₁ : a ≤ c) (h₂ : b ≤ c) :
    Rate w c (fun X => f X + g X) := by
  intro d hd
  filter_upwards [h.small (h₁.trans_lt hd) (show (0:ℝ) < 1/2 by norm_num),
    h'.small (h₂.trans_lt hd) (show (0:ℝ) < 1/2 by norm_num)] with X hf hg
  exact (abs_add_le _ _).trans (by linarith)

theorem Rate.add (h : Rate w a f) (h' : Rate w b g) :
    Rate w (max a b) (fun X => f X + g X) :=
  h.plus h' (le_max_left _ _) (le_max_right _ _)

theorem Rate.sup (h : Rate w a f) (h' : Rate w b g) (h₁ : a ≤ c) (h₂ : b ≤ c) :
    Rate w c (fun X => max (f X) (g X)) := by
  intro d hd
  filter_upwards [h d (h₁.trans_lt hd),h' d (h₂.trans_lt hd)] with X hf hg
  rcases le_total (f X) (g X) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Rate.inv_base (w : Base) : Rate w (-1) (fun X => (w.val X)⁻¹) := by
  refine (Rate.rpow w (-1)).congr ?_
  filter_upwards [w.gt] with X h
  rw [Real.rpow_neg (by linarith : 0 ≤ w.val X),Real.rpow_one]

theorem Rate.inv_rpow (w : Base) (a : ℝ) :
    Rate w (-a) (fun X => ((w.val X)^a)⁻¹) := by
  refine (Rate.rpow w (-a)).congr ?_
  filter_upwards [w.gt] with X h
  rw [Real.rpow_neg (by linarith : 0 ≤ w.val X)]

theorem Rate.div (h : Rate w a f) (h' : Rate w b (fun X => (g X)⁻¹)) :
    Rate w (a+b) (fun X => f X / g X) := by
  simpa only [div_eq_mul_inv] using h.mul h'

theorem Rate.pow0 (h : Rate w 0 f) (k : ℕ) : Rate w 0 (fun X => (f X)^k) := by
  simpa only [zero_mul] using h.pow k

theorem Rate.mul0 (h : Rate w 0 f) (h' : Rate w 0 g) :
    Rate w 0 (fun X => f X * g X) := by simpa only [zero_add] using h.mul h'

theorem Rate.add0 (h : Rate w 0 f) (h' : Rate w 0 g) :
    Rate w 0 (fun X => f X + g X) := h.plus h' le_rfl le_rfl

theorem Rate.ceil0 (h : Rate w 0 f) (hp : ∀ᶠ X in atTop, 0 ≤ f X) :
    Rate w 0 (fun X => (⌈f X⌉₊ : ℝ)) := by
  refine (h.add0 (Rate.fixed w 1)).le ?_
  filter_upwards [hp] with X hh
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hh).le⟩

theorem Rate.oX (h : Rate sizeBase a f) (ha : a < 1) (hc : 0 < c) :
    ∀ᶠ X in atTop, f X ≤ (X:ℝ)*c := by
  filter_upwards [h.small ha hc] with X hf
  simpa [sizeBase] using (le_abs_self _).trans hf

theorem Rate.o1 (h : Rate w a f) (ha : a < 0) (hc : 0 < c) :
    ∀ᶠ X in atTop, f X ≤ c := by
  filter_upwards [h.small ha hc] with X hf
  simpa using (le_abs_self _).trans hf

theorem Rate.log (w : Base) : Rate w 0 (fun X => Real.log (w.val X)) := by
  intro d hd
  filter_upwards [w.gt,w.top.eventually
    ((isLittleO_log_rpow_atTop hd).bound (by norm_num : (0:ℝ) < 1))] with X hx hh
  have hx' : 0 < w.val X := by linarith
  simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (by positivity : 0 ≤ (w.val X)^d)]
    using hh

theorem rate_scale (a : ℝ) :
    Rate sizeBase a (fun X => (scaleFloor X a : ℝ)) := by
  apply Rate.of_le
  exact Eventually.of_forall fun X =>
    (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (scale_le X a)

theorem rate_scale_inv (ha : 0 ≤ a) :
    Rate sizeBase (-a) (fun X => (scaleFloor X a : ℝ)⁻¹) := by
  have hh := (Rate.fixed sizeBase 2).mul (Rate.inv_rpow sizeBase a)
  rw [zero_add] at hh
  refine hh.le ?_
  filter_upwards [eventually_ge_atTop 1] with X hx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have ht : 0 < (scaleFloor X a:ℝ) := Nat.cast_pos.mpr (scale_pos hx ha)
  change 0 ≤ _ ∧ _ ≤ 2 * ((X:ℝ)^a)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact ⟨by positivity,by rw [inv_mul_le_iff₀ ht,mul_comm];exact le_twice_scale hx ha⟩

theorem rate_scale_pow_inv (ha : 0 ≤ a) (k : ℕ) :
    Rate sizeBase (-a*k) (fun X => ((scaleFloor X a:ℝ)^k)⁻¹) := by
  simpa only [inv_pow] using (rate_scale_inv ha).pow k

theorem rate_wheel : Rate sizeBase 0 (fun X => (wheel X:ℝ)) := by
  intro b hb
  filter_upwards [wheel_small hb] with X hx
  exact (abs_of_nonneg (Nat.cast_nonneg _)).trans_le hx

theorem rate_scale_cmp (h : Rate sizeBase a f) (hab : a < b) (hb : 0 ≤ b) :
    ∀ᶠ X in atTop, f X ≤ scaleFloor X b := by
  filter_upwards [h.small hab (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop 1] with X hf hX
  change |f X| ≤ (X:ℝ)^b * (1/2) at hf
  linarith [le_abs_self (f X),le_twice_scale hX hb]

end
end AdjacentPair.Ord

end FileOrdRate

section FileOrdGrowth

/-! Simultaneous control of the logarithm and the wheel. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

def logBase : Base := ⟨fun X => Real.log X,Real.tendsto_log_atTop.comp
  (tendsto_natCast_atTop_atTop (R := ℝ))⟩

def primCut (X : ℕ) := Real.log X / (Real.log (Real.log X)) ^ 2

theorem primCut_top : Tendsto primCut atTop atTop :=
  log_div_log_sq_atTop.comp logBase.top

theorem wheel_logs : ∀ᶠ X : ℕ in atTop, primCut X ≤ 2 * Real.log (wheel X) ∧
    Real.log (wheel X) ≤ 2 * primCut X := by
  have h := Chebyshev.tendsto_theta_div_atTop.comp primCut_top
  filter_upwards [primCut_top.eventually_gt_atTop 0,h.eventually
    (Ioo_mem_nhds (show (1:ℝ)/2 < 1 by norm_num) (show (1:ℝ) < 2 by norm_num))]
    with X hx hX
  change (1:ℝ)/2 < Chebyshev.theta (primCut X) / primCut X ∧
    Chebyshev.theta (primCut X) / primCut X < 2 at hX
  rw [Chebyshev.theta_eq_log_primorial, lt_div_iff₀ hx,div_lt_iff₀ hx] at hX
  change (1:ℝ)/2 * primCut X < Real.log (wheel X) ∧ Real.log (wheel X) < 2*primCut X at hX
  constructor <;> linarith

theorem wheel_top : Tendsto (fun X => (wheel X:ℝ)) atTop atTop := by
  have hh : Tendsto (fun X => Real.log (wheel X)) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [wheel_logs,primCut_top.eventually_ge_atTop (2*c)] with X h h'
    linarith [h.1]
  refine (Real.tendsto_exp_atTop.comp hh).congr ?_
  exact fun X => Real.exp_log (Nat.cast_pos.mpr (wheel_pos X))

def wheelBase : Base := ⟨fun X => (wheel X:ℝ),wheel_top⟩

theorem log_wheel_rate : Rate wheelBase 0 (fun X => Real.log X) := by
  intro b hb
  have h := ((Rate.log logBase).pow0 3).small (zero_lt_one) (show 0 < b/2 by positivity)
  filter_upwards [h,wheel_logs,logBase.gt] with X hh hw hx
  change 1 < Real.log X at hx
  change |Real.log (Real.log X)^3| ≤ (Real.log X)^(1:ℝ) * (b/2) at hh
  rw [Real.rpow_one] at hh
  have hpos := Real.log_pos hx
  have hp : 0 < (wheel X:ℝ) := Nat.cast_pos.mpr (wheel_pos X)
  have hm : Real.log (Real.log X) ≤ primCut X * (b/2) := by
    rw [primCut,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [le_abs_self (Real.log (Real.log X)^3)]
  change |Real.log X| ≤ (wheel X:ℝ)^b
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log X),
    ← Real.log_le_log_iff (by linarith : 0 < Real.log X) (by positivity),
    Real.log_rpow hp]
  nlinarith [mul_le_mul_of_nonneg_left hw.1 hb.le]

theorem waveLevels_le {n X : ℕ} (hn : 0 < n) (hX : 0 < X) (h : n ≤ 3*X) :
    (waveLevels n:ℝ) ≤ (Real.log 3 + Real.log X) / Real.log 2 + 1 := by
  have hm := Nat.pow_log_le_self 2 hn.ne'
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have he := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^(Nat.log 2 n))
    (show (2:ℝ)^(Nat.log 2 n) ≤ 3*X by exact_mod_cast hm.trans h)
  rw [Real.log_pow,Real.log_mul (by norm_num) hx.ne'] at he
  unfold waveLevels
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr he) _

theorem L_le {X : ℕ} (hx : 0 < X) :
    L X ≤ (1 + Real.log 2) + Real.log X := by
  rw [L,Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hx.ne'),add_assoc]

theorem L_pos' {X : ℕ} (hx : 0 < X) : 0 < L X := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith))
  
variable {w : Base}

theorem rate_L (h : Rate w 0 (fun X => Real.log X)) : Rate w 0 L := by
  refine ((Rate.fixed w (1+Real.log 2)).add0 h).le ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  exact ⟨(L_pos' hx).le,L_le hx⟩

theorem rate_levels_common (h : Rate w 0 (fun X => Real.log X)) (f : ℕ → ℕ)
    (hf : ∀ X, 0 < X → 0 < f X ∧ f X ≤ 3*X) :
    Rate w 0 (fun X => (waveLevels (f X):ℝ)) := by
  have hh := (((Rate.fixed w (Real.log 3)).add0 h).mul0 (Rate.fixed w (Real.log 2)⁻¹)).add0
    (Rate.fixed w 1)
  refine hh.le ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  have hm := waveLevels_le (hf X hx).1 hx (hf X hx).2
  exact ⟨Nat.cast_nonneg _,by rwa [← div_eq_mul_inv]⟩

theorem rate_levels (h : Rate w 0 (fun X => Real.log X)) : Rate w 0 (fun X => (levels X:ℝ)) :=
  rate_levels_common h (fun X => Y X + 1) (by intro X hx;unfold Y;omega)

theorem rate_waveLevels : Rate sizeBase 0 (fun X => (waveLevels (Y X):ℝ)) :=
  rate_levels_common (Rate.log sizeBase) Y (by intro X hx;unfold Y;omega)

theorem rate_basket (h : Rate w 0 (fun X => Real.log X)) (s : ℝ) :
    Rate w 0 (fun X => ((basket X s).card:ℝ)) := by
  simp only [basket,card_range]
  exact ((Rate.fixed w 2).mul0 (h.pow0 12)).ceil0 (Eventually.of_forall fun _ => by positivity)

theorem rate_rows (h : Rate w 0 (fun X => Real.log X)) :
    Rate w 0 (fun X => ((rows X).card:ℝ)) := by
  simp only [row_count,Nat.cast_pow]
  exact (rate_levels h).pow0 2

theorem rate_tiled (h : Rate w 0 (fun X => Real.log X)) (s : ℝ) (cs : List Column) :
    Rate w 0 (fun X => ((tiled X s cs).I.card:ℝ)) := by
  refine ((Rate.fixed w 9).mul0 (((rate_basket h s).add0 (Rate.fixed w 1)).pow0 9)).le ?_
  exact Eventually.of_forall fun X => ⟨Nat.cast_nonneg _, by exact_mod_cast tiled_card X s cs⟩

theorem rate_coeff (h : Rate w 0 (fun X => Real.log X)) (s C : ℝ) (cs : List Column) :
    Rate w 0 (fun X => (tiled X s cs).I.card * (Real.log X*C)) :=
  (rate_tiled h s cs).mul0 (h.mul0 (Rate.fixed _ _))

theorem rate_height (s C : ℝ) (cs : List Column) :
    Rate sizeBase 0 (fun X => (tiled X s cs).height (Real.log X*C)) :=
  (rate_coeff (Rate.log sizeBase) s C cs).mul0 (Rate.fixed _ _)

theorem rate_log_X : Rate sizeBase 0 (fun X => Real.log X) := Rate.log sizeBase

theorem loglog_top : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp logBase.top

theorem scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => (scaleFloor X a:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  filter_upwards [rpow_eventually ha (2*c),eventually_ge_atTop 1] with X h hX
  linarith [le_twice_scale hX ha.le]

theorem collision_size {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, 2*(wheel X:ℝ) ≤ tolerance X*(X:ℝ)^s := by
  have hh := ((Rate.fixed sizeBase 2).mul0 rate_wheel).mul0 (rate_log_X.pow0 11)
  filter_upwards [hh.small hs (show (0:ℝ) < 18 by norm_num),logBase.gt] with X h hx
  have hx' : 0 < Real.log X := zero_lt_one.trans hx
  rw [tolerance,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (18:ℝ)]
  exact (le_abs_self _).trans h

theorem collision_small (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, collisionCost X (wheel X) C ≤ (X:ℝ)*e := by
  have hL : Rate logBase 1 L := by
    refine ((Rate.fixed logBase (1+Real.log 2)).plus (Rate.base logBase)
      zero_le_one le_rfl).le ?_
    filter_upwards [eventually_gt_atTop 0] with X hx
    exact ⟨(L_pos' hx).le,L_le hx⟩
  have hτ : Rate logBase (-11) tolerance := by
    have h := (Rate.fixed logBase 18).div
      (g := fun X => (Real.log X)^11)
      (show Rate logBase (-11) (fun X => ((Real.log X)^11)⁻¹) from by
        simpa [logBase] using (Rate.inv_base logBase).pow 11)
    rwa [zero_add] at h
  have hh := (((Rate.fixed logBase 10).mul hL).mul hτ).mul
    (((Rate.fixed logBase 10).mul ((Rate.base logBase).mul (Rate.fixed logBase C))).pow 2)
  filter_upwards [hh.o1 (by norm_num) he,collision_size zero_lt_one,logBase.gt,
    eventually_ge_atTop 1] with X h hW hx hX
  change 10*L X*tolerance X*(10*(Real.log X*C))^2 ≤ e at h
  rw [Real.rpow_one] at hW
  have hl : 1 ≤ L X := le_add_of_nonneg_right (Real.log_nonneg
    (by have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX
        linarith))
  have ht : 0 ≤ tolerance X := by unfold tolerance;positivity
  unfold collisionCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X))
  rw [← mul_assoc (X:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (X:ℝ)*tolerance X by positivity)]

end
end AdjacentPair.Ord

end FileOrdGrowth

section FileOrdRankin

/-! The local sieve tail after the choice of the smoothness limit. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

open Erdos970.Mertens

def zCut (X : ℕ) := wheel X ^ 1000
def rankPower (X : ℕ) (a : ℝ) := 40*Real.log (Real.log X) / (a*Real.log X)

theorem recip_bound : ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, z ≤ X →
    recip 1 (z:ℝ) ≤ 2*Real.log (Real.log X) := by
  have hm := mertens_error.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hm.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    loglog_top.eventually_ge_atTop (1 - E₂p 1),eventually_ge_atTop 1] with X hh hl hX
  change E₂p X < 1 at hh
  intro z hz
  have hsub : primesIn 1 (z:ℝ) ⊆ primesIn 1 (X:ℝ) := by
    intro p hp
    have h := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨h.1,h.2.1,h.2.2.trans (Nat.cast_le.mpr hz)⟩
  have hc : recip 1 (z:ℝ) ≤ recip 1 (X:ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [recip_eq (show (1:ℝ) ≤ X by exact_mod_cast hX),Real.log_one,Real.log_zero] at hc
  linarith

theorem recip_exp : ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, z ≤ X →
    Real.exp (5 * recip 1 z) ≤ (Real.log X)^10 := by
  filter_upwards [recip_bound,logBase.gt] with X h hh
  intro z hz
  have hl : 0 < Real.log X := zero_lt_one.trans hh
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  push_cast
  linarith [h z hz]

variable {a : ℝ}

theorem rankPower_pos (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, 0 < rankPower X a := by
  filter_upwards [logBase.gt] with X hx
  have hp := Real.log_pos (show 1 < Real.log X from hx)
  have hh : 0 < Real.log X := zero_lt_one.trans hx
  unfold rankPower
  positivity

theorem rankPower_big (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^20 ≤ (scaleFloor X a : ℝ)^(rankPower X a) := by
  filter_upwards [rate_scale_cmp (Rate.rpow sizeBase (a/2)) (by linarith : a/2 < a) ha.le,
    rankPower_pos ha,logBase.gt,eventually_ge_atTop 1] with X hx hr hh hX
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hl : 0 < Real.log X := zero_lt_one.trans hh
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity : 0 ≤ (X:ℝ)^(a/2)) hx hr.le)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_rpow hx',Real.log_pow,rankPower]
  push_cast
  exact le_of_eq (by field_simp;ring)

theorem rankPower_smooth (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, (zCut X:ℝ)^(rankPower X a) ≤ 2 := by
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [wheel_logs,rankPower_pos ha,logBase.gt,
    loglog_top.eventually_ge_atTop (80000/(a*Real.log 2))] with X hw hr hx hh
  have hl : 0 < Real.log X := zero_lt_one.trans hx
  have hp := Real.log_pos (show 1 < Real.log X from hx)
  have hw' : 0 < (wheel X:ℝ) := Nat.cast_pos.mpr (wheel_pos X)
  rw [zCut,Nat.cast_pow,← Real.log_le_log_iff (by positivity) (by norm_num),
    Real.log_rpow (by positivity),Real.log_pow]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw.2 (by norm_num : (0:ℝ) ≤ 1000)) hr.le) ?_
  calc
    _ = 80000 / (a * Real.log (Real.log X)) := by
      unfold primCut rankPower
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)] at hh ⊢
      linarith

theorem trunc_small {e : ℝ} (ha : 0 < a) (he : 0 < e) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, truncCost X (zCut X) (scaleFloor X a) C (rankPower X a) ≤ (X:ℝ)*e := by
  have hc := logBase.big (by norm_num : (0:ℝ) < 8) (4*C^2/e)
  filter_upwards [wheel_pow_small 1000 zero_lt_one,recip_exp,logBase.gt,rankPower_big ha,hc,
    eventually_ge_atTop 1] with X hz hrec hl hbig hh hX
  rw [Real.rpow_one] at hz
  have hz' : zCut X ≤ X := by exact_mod_cast hz
  have hl' : 0 < Real.log X := zero_lt_one.trans hl
  have hq : 0 < (scaleFloor X a : ℝ) := Nat.cast_pos.mpr (scale_pos hX ha.le)
  change 4*C^2/e ≤ (Real.log X)^(8:ℝ) at hh
  rw [Real.rpow_ofNat,div_le_iff₀ he] at hh
  rw [truncCost,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrec _ hz')
    (by positivity : (0:ℝ) ≤ 4*X)) (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbig
    (by positivity : 0 ≤ (X:ℝ)*e))
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (X:ℝ)*(Real.log X)^12 by positivity)]

def lowLevel (X : ℕ) := ((wheel X:ℝ)^8)⁻¹
def rowLevel (X : ℕ) := ((wheel X:ℝ)^25)⁻¹
def resolution (X : ℕ) := (wheel X:ℝ)^50

theorem rate_lowLevel : Rate wheelBase (-8) lowLevel := by
  unfold lowLevel
  simpa [wheelBase] using (Rate.inv_base wheelBase).pow 8

theorem rate_rowLevel : Rate wheelBase (-25) rowLevel := by
  unfold rowLevel
  simpa [wheelBase] using (Rate.inv_base wheelBase).pow 25

variable {e : ℝ}

theorem low_small (he : 0 < e) (s C : ℝ) (cs : List Column) :
    ∀ᶠ X : ℕ in atTop,
      wheel X * (lowLevel X * ((2*X:ℝ) * ((tiled X s cs).I.card *
        (Real.log X*C)*(Nat.factorial 9 : ℝ))^2)) ≤ (X:ℝ)*e := by
  have hh := (Rate.base wheelBase).mul (rate_lowLevel.mul
    ((Rate.fixed wheelBase 2).mul0
      (((rate_coeff log_wheel_rate s C cs).mul0
        (Rate.fixed wheelBase (Nat.factorial 9))).pow0 2)))
  filter_upwards [hh.o1 (by norm_num) he] with X h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X))
  simp only [wheelBase]
  exact le_of_eq (by ring)

theorem peel_small (he : 0 < e) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, wheel X * peeledBound X C (rowLevel X) (lowLevel X) ≤ (X:ℝ)*e := by
  have hh := (Rate.base wheelBase).mul
    (((rate_rows log_wheel_rate).pow0 2).mul
      (((Rate.fixed wheelBase 4).mul0 ((rate_levels log_wheel_rate).pow0 2)).mul
        (((Rate.fixed wheelBase 4).mul0
          ((log_wheel_rate.mul0 (Rate.fixed wheelBase C)).pow0 2)).mul
            (((Rate.base wheelBase).pow 8).mul rate_rowLevel))))
  filter_upwards [hh.o1 (by norm_num) he] with X h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X))
  unfold peeledBound rowBound tileBound lowLevel
  simp only [wheelBase,one_div,inv_inv]
  exact le_of_eq (by ring)

theorem comb_nonneg {K C : ℝ} {X n : ℕ} (hx : 0 < X) :
    0 ≤ combBound K C (resolution X) (rowLevel X) X n := by
  have := L_pos' hx
  have := boxCost_pos K
  unfold combBound farCost resolution rowLevel
  positivity

theorem comb_small (he : 0 < e) (s C K : ℝ) (cs : List Column) :
    ∀ᶠ X : ℕ in atTop, wheel X * ((rows X).card *
      combBound K (Real.log X*C) (resolution X) (rowLevel X) X
        (tiled X s cs).I.card) ≤ (X:ℝ)*e := by
  have hL := rate_L log_wheel_rate
  have hF := (Rate.fixed wheelBase 2).mul0
    (((Rate.fixed wheelBase (boxCost K)).mul0 (hL.pow0 37)).add0
      (Rate.fixed wheelBase (64*densityCost^2)))
  have hh := (Rate.base wheelBase).mul
    ((rate_rows log_wheel_rate).mul
      (((rate_coeff log_wheel_rate s C cs).pow0 2).mul
        ((((Rate.fixed wheelBase 4).mul0 hF).mul0 hL).mul rate_rowLevel)))
  filter_upwards [hh.o1 (by norm_num) he] with X h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X))
  have hw : 0 < (wheel X:ℝ) := Nat.cast_pos.mpr (wheel_pos X)
  unfold combBound farCost rowLevel resolution
  simp only [wheelBase]
  exact le_of_eq (by field_simp)

theorem row_size {s κ : ℝ} (hk : s < κ) :
    ∀ᶠ X : ℕ in atTop, 4*(X:ℝ)^s ≤ rowLevel X * (X:ℝ)^κ := by
  have h := ((Rate.fixed sizeBase 4).mul (Rate.rpow sizeBase s)).mul (rate_wheel.pow0 25)
  filter_upwards [h.small (by linarith : 0+s+0 < κ) zero_lt_one] with X h'
  have hw : 0 < (wheel X:ℝ) := Nat.cast_pos.mpr (wheel_pos X)
  rw [rowLevel,le_inv_mul_iff₀ (by positivity),mul_comm]
  rw [mul_one] at h'
  exact (le_abs_self _).trans h'

end
end AdjacentPair.Ord

end FileOrdRankin

section FileOrdPower

/-! Power savings for the near arcs, the smooth profile and the marked sums. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

structure Slack (u : ℝ) : Prop where
  pos : 0 < u
  small : u < 1/1000000

def cutQ (X : ℕ) (u : ℝ) := scaleFloor X u
def cutU (X : ℕ) (u : ℝ) := scaleFloor X (10*u)
def cutM (X : ℕ) (u : ℝ) := scaleFloor X (1-100*u)
def cutH (X : ℕ) (u : ℝ) := scaleFloor X (1-110*u)
def profileH (X : ℕ) := scaleFloor X (999/1000)

variable {u δ s κ ξ σ C K e : ℝ} {cs : List Column}

theorem rate_Y : Rate sizeBase 1 (fun X => (Y X:ℝ)) := by
  simpa [Y,sizeBase] using (Rate.fixed sizeBase 2).mul (Rate.base sizeBase)

theorem rate_Q (u : ℝ) : Rate sizeBase u (fun X => (cutQ X u:ℝ)) := rate_scale _
theorem rate_U (u : ℝ) : Rate sizeBase (10*u) (fun X => (cutU X u:ℝ)) := rate_scale _
theorem rate_M (u : ℝ) : Rate sizeBase (1-100*u) (fun X => (cutM X u:ℝ)) := rate_scale _
theorem rate_H (u : ℝ) : Rate sizeBase (1-110*u) (fun X => (cutH X u:ℝ)) := rate_scale _

theorem rate_MW (u : ℝ) :
    Rate sizeBase (1-100*u) (fun X => ((cutM X u * wheel X : ℕ):ℝ)) := by
  simp only [Nat.cast_mul]
  simpa only [add_zero] using (rate_M u).mul rate_wheel

theorem rate_local (h : Slack u) :
    Rate sizeBase (140*u) (fun X => localCost X (wheel X) (cutU X u) (cutM X u)) := by
  have hm := rate_scale_inv (show 0 ≤ 1-100*u by linarith [h.small])
  have h1 := (Rate.fixed sizeBase 2).mul (rate_wheel.mul (rate_U u))
  have h2 := rate_Y.mul ((Rate.fixed sizeBase 4).div hm)
  have h3 := h1.plus h2 (c := 100*u) (by linarith [h.pos]) (by linarith)
  have h4 := (rate_wheel.pow0 2).mul ((rate_U u).pow 4)
  exact ((Rate.fixed sizeBase (2*densityCost)).mul (h3.mul h4)).weaken (by norm_num;linarith)

theorem rate_near (h : Slack u) (hs : 1/10 ≤ s) (K : ℝ) :
    Rate sizeBase (1-50*u) (fun X =>
      nearCost K X (wheel X) (cutU X u) (cutM X u) (cutH X u) ((X:ℝ)^s)) := by
  have hh := rate_scale_pow_inv (show 0 ≤ 1-110*u by linarith [h.small]) 2
  have h1 := ((rate_H u).pow 2).div (Rate.inv_rpow sizeBase s)
  have h2 := (rate_H u).plus h1 (c := 2*(1-110*u) - 1/10)
    (by linarith [h.small]) (by push_cast;linarith)
  have h3 := (((Rate.fixed sizeBase
    (CT (7 * windowConstant K) densityCost (2 * (Nat.factorial 9 : ℝ)))).mul
      (Rate.base sizeBase)).mul ((rate_L rate_log_X).pow0 37)).mul h2
  have h4 := ((Rate.fixed sizeBase 4).mul h3).div hh
  have h5 := h4.plus ((rate_local h).pow 2) (c := 1-50*u)
    (by push_cast;linarith [h.small]) (by push_cast;linarith [h.small])
  exact ((Rate.fixed sizeBase 2).mul h5).weaken (by linarith)

theorem near_small (h : Slack u) (hs : 1/10 ≤ s) (he : 0 < e) (K C : ℝ)
    (cs : List Column) :
    ∀ᶠ X : ℕ in atTop, wheel X * (((tiled X s cs).I.card * (Real.log X*C))^2 *
      (cutU X u * nearCost K X (wheel X) (cutU X u) (cutM X u) (cutH X u)
        ((X:ℝ)^s))) ≤ (X:ℝ)*e := by
  have hh := rate_wheel.mul (((rate_coeff rate_log_X s C cs).pow0 2).mul
    ((rate_U u).mul (rate_near h hs K)))
  exact hh.oX (by linarith [h.pos]) he

theorem smooth_small (h : Slack u) (he : 0 < e) (s C : ℝ) (cs : List Column) :
    ∀ᶠ X : ℕ in atTop, wheel X * (((tiled X s cs).I.card * (Real.log X*C))^2 *
      (64 * densityCost^2 * (wheel X:ℝ)^4 * (cutU X u:ℝ)^8 * cutM X u)) ≤ (X:ℝ)*e := by
  have hh := rate_wheel.mul (((rate_coeff rate_log_X s C cs).pow0 2).mul
    ((((Rate.fixed sizeBase (64*densityCost^2)).mul0 (rate_wheel.pow0 4)).mul
      ((rate_U u).pow 8)).mul (rate_M u)))
  exact hh.oX (by push_cast;linarith [h.pos]) he

theorem rate_variance (hs : 1/10 ≤ s) (K : ℝ) :
    Rate sizeBase (3-1/10) (fun X => Bundle.varianceCost K X (profileH X) ((X:ℝ)^s)) := by
  have hH := rate_scale (999/1000)
  have h1 := (Rate.base sizeBase).mul hH
  have h2 := ((Rate.base sizeBase).mul (hH.pow 2)).div (Rate.inv_rpow sizeBase s)
  have h3 := ((Rate.fixed sizeBase (7*windowConstant K)).mul0 ((rate_L rate_log_X).pow0 36))
  exact (h3.mul (h1.plus h2 (c := 3-1/10) (by norm_num)
    (by push_cast;linarith))).weaken (by linarith)

theorem profile_small (hs : 1/10 ≤ s) (he : 0 < e) (K C : ℝ) (cs : List Column) :
    ∀ᶠ X : ℕ in atTop, 10*wheel X*(tiled X s cs).profileCost K (Real.log X*C) X
      (profileH X) ((X:ℝ)^s) ≤ (X:ℝ)*e := by
  have hH := rate_scale (999/1000)
  have hw := rate_height s C cs
  have h1 := ((Rate.fixed sizeBase 2).mul hH).plus (Rate.fixed sizeBase 1)
    (c := 999/1000) (by linarith) (by norm_num)
  have h2 := ((Rate.fixed sizeBase 6).mul0 hw).mul (h1.mul hw)
  have h3 := (((rate_coeff rate_log_X s C cs).pow0 2).mul
    (rate_variance hs K)).div (rate_scale_pow_inv (show (0:ℝ) ≤ 999/1000 by norm_num) 2)
  have h4 := (Rate.fixed sizeBase 3).mul h3
  have hh := ((Rate.fixed sizeBase 10).mul0 rate_wheel).mul
    (h2.plus h4 (c := 999/1000) (by linarith) (by norm_num))
  exact hh.oX (by norm_num) he

theorem movement_small (h : Slack u) (hξ : 100*u < ξ) (hξ' : ξ < 1) (he : 0 < e) (s C : ℝ) (hC : 0 ≤ C)
    (cs : List Column) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^(1-ξ) →
      10*wheel X*((2*D+1:ℝ)*(tiled X s cs).height (Real.log X*C)*cutU X u) ≤ (X:ℝ)*e := by
  have h1 := ((Rate.fixed sizeBase 2).mul (Rate.rpow sizeBase (1-ξ))).plus
    (Rate.fixed sizeBase 1) (c := 1-ξ) (by linarith) (by linarith)
  have hh := ((Rate.fixed sizeBase 10).mul0 rate_wheel).mul
    ((h1.mul (rate_height s C cs)).mul (rate_U u))
  filter_upwards [hh.oX (by linarith [h.pos]) he] with X hx
  intro D hD
  refine le_trans ?_ hx
  have hH : 0 ≤ (tiled X s cs).height (Real.log X*C) := by
    have := densityCost_pos
    have := Real.log_natCast_nonneg X
    unfold Bundle.height
    positivity
  gcongr
  exact hD

def shortBound (X : ℕ) (u δ κ : ℝ) :=
  1^2 * (headSize (Y X) (markedLimit X (cutQ X u) δ) * (1/(X:ℝ)^κ) +
    bandSize (Y X) * ((waveLevels (Y X):ℝ) * ((Y X:ℝ)/(X:ℝ)^κ +
      (((cutM X u * wheel X : ℕ):ℝ) + (Y X:ℝ)/cutU X u) * (X:ℝ)^u)))

theorem shortBound_apply {X : ℕ} {A : Finset ℤ} (hX : 0 < X)
    (ha : (X:ℝ)^κ ≤ A.card) :
    shortCost A (Y X) (markedLimit X (cutQ X u) δ) (cutM X u*wheel X) (cutU X u)
      ((X:ℝ)^u) 1 ≤ shortBound X u δ κ := by
  have hp : 0 < (X:ℝ)^κ := by positivity
  have hb : 0 ≤ bandSize (Y X) := by unfold bandSize;positivity
  have hh : 0 ≤ headSize (Y X) (markedLimit X (cutQ X u) δ) := by unfold headSize;positivity
  unfold shortCost shortBound
  gcongr

theorem rate_markLimit (h : Slack u) (hδ : δ ≤ 1) :
    Rate sizeBase (u+(10/9-δ)/2) (fun X => (markedLimit X (cutQ X u) δ:ℝ)) := by
  have h1 := ((Rate.fixed sizeBase 2).mul (rate_Q u)).mul (Rate.rpow sizeBase ((10/9-δ)/2))
  have h2 := h1.plus (Rate.fixed sizeBase 1) (c := u+(10/9-δ)/2)
    (by linarith) (by linarith [h.pos])
  refine h2.le ?_
  apply Eventually.of_forall
  intro X
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one
    (show 0 ≤ 2 * cutQ X u * (X:ℝ)^((10/9-δ)/2) by positivity)).le⟩

theorem rate_head (h : Slack u) (hδ : δ ≤ 1) :
    Rate sizeBase (2*u+10/9-δ) (fun X => headSize (Y X) (markedLimit X (cutQ X u) δ)) := by
  have hm := rate_markLimit h hδ
  have h1 := ((Rate.fixed sizeBase 16).mul hm).plus (Rate.fixed sizeBase 128)
    (c := u+(10/9-δ)/2) (by linarith) (by linarith [h.pos])
  have h2 := hm.plus (rate_waveLevels.mul h1)
    (c := u+(10/9-δ)/2) le_rfl (by linarith)
  exact ((Rate.fixed sizeBase 2).mul (h2.pow 2)).weaken (by push_cast;linarith)

theorem rate_band : Rate sizeBase 0 (fun X => bandSize (Y X)) :=
  (Rate.fixed sizeBase 2).mul0 (((Rate.fixed sizeBase 512).mul0 rate_waveLevels).pow0 2)

theorem rate_short (h : Slack u) (hδ : δ ≤ 1) (hu : 100*u < δ)
    (hk : 1/9 - δ/2 < κ) (hk' : 1/10 ≤ κ) :
    Rate sizeBase (1-8*u) (fun X => shortBound X u δ κ) := by
  have he := rate_scale_inv (show 0 ≤ 10*u by linarith [h.pos])
  have h1 := (rate_MW u).plus (rate_Y.div he) (c := 1-10*u) (by linarith [h.pos]) (by linarith)
  have h2 := (rate_Y.div (Rate.inv_rpow sizeBase κ)).plus
    (h1.mul (Rate.rpow sizeBase u)) (c := 1-8*u) (by linarith [h.small]) (by linarith [h.pos])
  have h3 := rate_band.mul (rate_waveLevels.mul h2)
  have h4 := (rate_head h hδ).mul ((Rate.fixed sizeBase 1).div (Rate.inv_rpow sizeBase κ))
  exact ((Rate.fixed sizeBase (1^2)).mul (h4.plus h3 (c := 1-8*u)
    (by linarith [h.pos]) (by linarith))).weaken (by linarith)

theorem rate_long (h : Slack u) (hσ : 100*u < σ) :
    Rate sizeBase (1-8*u) (fun X => longCost X (cutQ X u) (cutM X u) (wheel X) σ) := by
  have h1 := (((Rate.fixed sizeBase 2).mul (rate_Q u)).mul
    (Rate.fixed sizeBase (1250*1250))).pow 2
  have h2 := ((Rate.fixed sizeBase 4).mul h1).mul ((rate_M u).mul rate_wheel)
  have h3 := (Rate.rpow sizeBase (1-σ)).plus h2 (c := 1-8*u)
    (by linarith [h.pos]) (by push_cast;linarith [h.pos])
  exact ((Rate.fixed sizeBase 2).mul h3).weaken (by linarith)

theorem marked_small (h : Slack u) (hδ : δ ≤ 1) (hu : 100*u < δ)
    (hk : 1/9 - δ/2 < κ) (hk' : 1/10 ≤ κ) (hσ : 100*u < σ)
    (he : 0 < e) (s : ℝ) (cs : List Column) :
    ∀ᶠ X : ℕ in atTop, wheel X * markedCost X (cutQ X u) s (shortBound X u δ κ)
      (longCost X (cutQ X u) (cutM X u) (wheel X) σ) cs ≤ (X:ℝ)*e := by
  have h1 := (rate_short h hδ hu hk hk').sup (rate_long h hσ) le_rfl le_rfl
  have h2 := ((rate_basket rate_log_X s).add0 (Rate.fixed _ 1)).pow0 10
  have h3 := (Rate.fixed sizeBase (priceNorm cs)).mul (h2.mul h1)
  have h4 := rate_wheel.mul ((((rate_Q u).mul rate_log_X).pow 2).mul h3)
  exact h4.oX (by push_cast;linarith [h.pos]) he

end
end AdjacentPair.Ord

end FileOrdPower

section FileOrdWidths

/-! Compatibility of the divisor, near-arc and translation scales. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X : ℕ} {u s κ ξ σ : ℝ}

structure Widths (X : ℕ) (u : ℝ) : Prop where
  Q : 0 < cutQ X u
  U : 0 < cutU X u
  M : 0 < cutM X u
  H : 0 < cutH X u
  qU : cutQ X u ≤ cutU X u
  qz : (cutQ X u*zCut X)^2*wheel X ≤ X
  hu : 8*cutH X u ≤ cutM X u
  span : 24*(wheel X*cutU X u*cutH X u) ≤ X
  tail : TailOK X (cutM X u*wheel X) (cutU X u) (wheel X^100)
  U4 : (cutU X u:ℝ)^4 ≤ scale X
  Ux : (cutU X u:ℝ) < (X:ℝ)^(1/4:ℝ)
  pH : 0 < profileH X
  pX : 40*profileH X ≤ X
  pH2 : 2*(X:ℝ) ≤ (profileH X:ℝ)*scale X^2
  W : 10*wheel X ≤ X

theorem x_bound {a : ℝ} {f : ℕ → ℝ} (h : Rate sizeBase a f) (ha : a < 1) :
    ∀ᶠ X in atTop, f X ≤ X := by simpa only [mul_one] using h.oX ha zero_lt_one

theorem z_rate : Rate sizeBase 0 (fun X => (zCut X:ℝ)) := by
  simp only [zCut,Nat.cast_pow]
  exact rate_wheel.pow0 _

theorem qz_bound (h : Slack u) :
    ∀ᶠ X in atTop, (cutQ X u * zCut X)^2 * wheel X ≤ X := by
  have hh := (((rate_Q u).mul z_rate).pow 2).mul rate_wheel
  filter_upwards [x_bound hh (by push_cast; linarith [h.small])] with X hx
  exact_mod_cast hx

theorem span_bound (h : Slack u) :
    ∀ᶠ X in atTop, 24*(wheel X*cutU X u*cutH X u) ≤ X := by
  have hh := (Rate.fixed sizeBase 24).mul ((rate_wheel.mul (rate_U u)).mul (rate_H u))
  filter_upwards [x_bound hh (by linarith [h.pos])] with X hx
  exact_mod_cast hx

theorem H_M_bound (h : Slack u) :
    ∀ᶠ X in atTop, 8*cutH X u ≤ cutM X u := by
  have hh := (Rate.fixed sizeBase 8).mul (rate_H u)
  filter_upwards [rate_scale_cmp hh (b := 1-100*u) (by linarith [h.pos])
    (by linarith [h.small])] with X hx
  exact_mod_cast hx

theorem tail_bound (h : Slack u) :
    ∀ᶠ X in atTop, TailOK X (cutM X u*wheel X) (cutU X u) (wheel X^100) := by
  filter_upwards [rate_scale_cmp (rate_MW u) (b := 1-10*u) (by linarith [h.pos])
    (by linarith [h.small]),tail_scales 100 (show 0 < 10*u by linarith [h.pos])]
    with X hm ht
  intro d hd hdX
  refine le_trans ?_ (ht d hd hdX)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add hm le_rfl) (by positivity)) (by positivity)

theorem profile_span : ∀ᶠ X : ℕ in atTop, 2*(X:ℝ) ≤ (profileH X:ℝ)*scale X^2 := by
  filter_upwards [rpow_eventually (by norm_num : (0:ℝ) < 1/1000) 4,
    eventually_ge_atTop 1] with X h hX
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have ht := le_twice_scale hX (show (0:ℝ) ≤ 999/1000 by norm_num)
  have he : (X:ℝ)^(999/1000:ℝ) * scale X = X := by
    rw [scale,← Real.rpow_add hx,show (999:ℝ)/1000 + 1/1000 = 1 by norm_num,Real.rpow_one]
  change 4 ≤ scale X at h
  change (X:ℝ)^(999/1000:ℝ) ≤ 2*profileH X at ht
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ scale X by linarith),
    mul_le_mul_of_nonneg_left h (show 0 ≤ (profileH X:ℝ)*scale X from
      mul_nonneg (Nat.cast_nonneg _) (by linarith))]

theorem widths (h : Slack u) : ∀ᶠ X in atTop, Widths X u := by
  have hp := (Rate.fixed sizeBase 40).mul (rate_scale (999/1000))
  have hw := (Rate.fixed sizeBase 10).mul0 rate_wheel
  filter_upwards [qz_bound h,H_M_bound h,span_bound h,tail_bound h,profile_span,
    x_bound hp (by norm_num),x_bound hw zero_lt_one,eventually_gt_atTop 1]
    with X hq hh hs ht hps hpc hw hX
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hu := h.pos
  have hu' := h.small
  refine ⟨scale_pos hX.le hu.le,scale_pos hX.le (by linarith),
    scale_pos hX.le (by linarith),scale_pos hX.le (by linarith),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)),
    hq,hh,hs,ht,?_,?_,scale_pos hX.le (by norm_num),?_,hps,?_⟩
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_le _ _) 4).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  · exact (scale_le _ _).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx (by linarith))
  · exact_mod_cast hpc
  · exact_mod_cast hw

theorem window_D (hξ : 0 < ξ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^(1-ξ) → 40*D ≤ X := by
  have hh := (Rate.fixed sizeBase 40).mul (Rate.rpow sizeBase (1-ξ))
  filter_upwards [x_bound hh (by linarith)] with X hx
  intro D hD
  exact_mod_cast (mul_le_mul_of_nonneg_left hD (show (0:ℝ) ≤ 40 by norm_num)).trans hx

theorem z_struct (hs : 0 < s) : ∀ᶠ X in atTop,
    4 ≤ zCut X ∧ wheel X ≤ zCut X ∧ (zCut X:ℝ) ≤ (X:ℝ)^s ∧
    ((wheel X^100 : ℕ):ℝ) ≤ (X:ℝ)^s ∧
    48*wheel X^100 ≤ zCut X ∧
    resolution X ^ 2 ≤ ((wheel X^100 : ℕ):ℝ) ∧
    2*((wheel X^100 : ℕ):ℝ) * resolution X ≤ zCut X := by
  filter_upwards [wheel_pow_small 1000 hs,wheel_pow_small 100 hs,
    wheel_top.eventually_ge_atTop 48] with X h1 h2 h3
  have hw : 48 ≤ wheel X := by exact_mod_cast h3
  have hp := wheel_pos X
  have hpow (i : ℕ) (hi : i ≤ 1000) := Nat.pow_le_pow_right hp hi
  have h4 : wheel X ≤ zCut X := by simpa [zCut] using hpow 1 (by decide)
  refine ⟨by omega,h4,?_,?_,?_,?_,?_⟩
  · simpa only [zCut,Nat.cast_pow] using h1
  · simpa only [Nat.cast_pow] using h2
  · exact (Nat.mul_le_mul_right _ hw).trans
      ((pow_succ' (wheel X) 100).symm.trans_le (hpow 101 (by decide)))
  · rw [resolution,Nat.cast_pow,← pow_mul]
  · have h : 2 * wheel X^100 * wheel X^50 ≤ zCut X := by
      rw [mul_assoc,← pow_add]
      exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ wheel X)).trans
        ((pow_succ' (wheel X) 150).symm.trans_le (hpow 151 (by decide)))
    unfold resolution
    exact_mod_cast h

theorem differences (hu : 0 < u) :
    ∀ᶠ X in atTop, ∀ D : ℕ, 40*D ≤ X → ∀ a b : ℤ, |a| ≤ D → |b| ≤ D →
      (a-b).natAbs ≤ Y X ∧ (a ≠ b → ((a-b).natAbs.divisors.card:ℝ) ≤ (X:ℝ)^u) := by
  filter_upwards [tau_small hu] with X h
  intro D hD a b ha hb
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hdif : (a-b).natAbs ≤ X := by omega
  exact ⟨hdif.trans (by unfold Y; omega),
    fun hn => h _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) hdif⟩

theorem cutting_scales {X : ℕ} (h : Slack u) (hσ : 100*u < σ) (hx : 1 ≤ X) :
    (cutQ X u:ℝ) ≤ (X:ℝ)^σ := by
  exact (scale_le _ _).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx : (1:ℝ) ≤ X) (by linarith [h.pos]))

end
end AdjacentPair.Ord

end FileOrdWidths

section FileOrdControl

/-! Uniform energy estimate with constants independent of the shifts and of the residue class. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

open Walk

variable {X : ℕ} {u s κ ξ σ K C e δ κ₀ : ℝ} {cs : List Column}

structure Controlled (X : ℕ) (u s κ ξ σ K C e δ : ℝ) (cs : List Column) : Prop where
  large : veryLarge X s
  widths : Widths X u
  hD : ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^(1-ξ) → 40*D ≤ X
  size : 2*(wheel X:ℝ) ≤ tolerance X*(X:ℝ)^s
  rank : 0 < rankPower X u
  zr : (zCut X:ℝ)^(rankPower X u) ≤ 2
  z : 4 ≤ zCut X ∧ wheel X ≤ zCut X ∧ (zCut X:ℝ) ≤ (X:ℝ)^s ∧
    ((wheel X^100 : ℕ):ℝ) ≤ (X:ℝ)^s ∧
    48*wheel X^100 ≤ zCut X ∧
    resolution X ^ 2 ≤ ((wheel X^100 : ℕ):ℝ) ∧
    2*((wheel X^100 : ℕ):ℝ) * resolution X ≤ zCut X
  sizeA : 4*(X:ℝ)^s ≤ rowLevel X * (X:ℝ)^κ
  diff : ∀ D : ℕ, 40*D ≤ X → ∀ a b : ℤ, |a| ≤ D → |b| ≤ D →
      (a-b).natAbs ≤ Y X ∧ (a ≠ b → ((a-b).natAbs.divisors.card:ℝ) ≤ (X:ℝ)^u)
  collision : collisionCost X (wheel X) C ≤ (X:ℝ)*e
  trunc : truncCost X (zCut X) (cutQ X u) C (rankPower X u) ≤ (X:ℝ)*e
  peel : wheel X * peeledBound X C (rowLevel X) (lowLevel X) ≤ (X:ℝ)*e
  comb : wheel X * ((rows X).card *
      combBound K (Real.log X*C) (resolution X) (rowLevel X) X
        (tiled X s cs).I.card) ≤ (X:ℝ)*e
  marked : wheel X * markedCost X (cutQ X u) s (shortBound X u δ κ)
      (longCost X (cutQ X u) (cutM X u) (wheel X) σ) cs ≤ (X:ℝ)*e
  low : wheel X * (lowLevel X * ((2*X:ℝ) * ((tiled X s cs).I.card *
        (Real.log X*C)*(Nat.factorial 9 : ℝ))^2)) ≤ (X:ℝ)*e
  near : wheel X * (((tiled X s cs).I.card * (Real.log X*C))^2 *
      (cutU X u * nearCost K X (wheel X) (cutU X u) (cutM X u) (cutH X u)
        ((X:ℝ)^s))) ≤ (X:ℝ)*e
  smooth : wheel X * (((tiled X s cs).I.card * (Real.log X*C))^2 *
      (64 * densityCost^2 * (wheel X:ℝ)^4 * (cutU X u:ℝ)^8 * cutM X u)) ≤ (X:ℝ)*e

theorem controlled (h : Slack u) (hs : 1/10 < s) (hsk : s < κ) (hk : κ < 1/9)
    (hk' : 1/9 - δ/2 < κ) (hδ : δ ≤ 1) (hu : 100*u < δ) (hσ : 100*u < σ)
    (hξ : 0 < ξ) (he : 0 < e) (K C : ℝ) (cs : List Column) :
    ∀ᶠ X in atTop, Controlled X u s κ ξ σ K C e δ cs := by
  have hs' : 0 < s := by linarith
  filter_upwards [veryLarge_eventually hs (by linarith),widths h,window_D hξ,
    collision_size hs',rankPower_pos h.pos,rankPower_smooth h.pos,z_struct hs',
    row_size hsk,differences h.pos,collision_small C he,trunc_small h.pos he C,
    peel_small he C,comb_small he s C K cs,marked_small h hδ hu hk' (by linarith) hσ he s cs,
    low_small he s C cs,near_small h hs.le he K C cs,smooth_small h he s C cs]
    with X ha hb hc hd hf hg hh hi hj hl hm hn ho hp hq hr ht
  exact ⟨ha,hb,hc,hd,hf,hg,hh,hi,hj,hl,hm,hn,ho,hp,hq,hr,ht⟩

def LongFixed (X : ℕ) (δ κ₀ κ ξ σ : ℝ) : Prop :=
  ∀ {M W U D Q : ℕ} {A : Finset ℤ} {E : Set Torus},
    0 < M → 0 < W → (D : ℝ) ≤ (X : ℝ)^(1-ξ) → Walk.Shifts X W D κ A →
    MeasurableSet E → E ⊆ (wheelNear M W U)ᶜ →
    (Q:ℝ) ≤ (X:ℝ)^σ → Q ≤ U →
    longTrial X Q δ κ₀ A E (longCost X Q M W σ)

def CoeffBound (cs : List Column) (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C) ∧
    ∀ {X : ℕ} {s : ℝ}, veryLarge X s →
      ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C

theorem gap_control {D : ℕ} {A : Finset ℤ} {a : ℤ}
    (hK : 0 < K) (hT : TwistBound K)
    (h : Controlled X u s κ ξ σ K C e δ cs) (hu : Slack u) (hσ : 100*u < σ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : κ₀ ≤ s)
    (hc : ∀ c ∈ cs, admitted δ c) (hC : CoeffBound cs C)
    (hL : LongFixed X δ κ₀ κ ξ σ)
    (ha : IsUnit (a:ZMod (wheel X))) (hD : (D:ℝ) ≤ (X:ℝ)^(1-ξ))
    (hA : Shifts X (wheel X) D κ A) :
    (wheel X:ℝ) * (tiled X s cs).gapEnergy X (cutU X u) a A ≤ 51*((X:ℝ)*e) := by
  letI : NeZero (wheel X) := ⟨(wheel_pos X).ne'⟩
  have hw := h.widths
  have hbin := h.large.1
  have hX := hbin.large
  have hX' : 0 < X := by omega
  have hpos : 0 < (X:ℝ) := Nat.cast_pos.mpr hX'
  have hw' : 0 < (wheel X:ℝ) := Nat.cast_pos.mpr (wheel_pos X)
  have hν : 0 < rowLevel X := by unfold rowLevel;positivity
  have hη : 0 < lowLevel X := by unfold lowLevel;positivity
  have hR : 0 < resolution X := by unfold resolution;positivity
  have hJ : 0 < wheel X^100 := pow_pos (wheel_pos X) _
  have hcard : 0 < A.card := Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity : 0 < (X:ℝ)^κ) hA.1)
  have hZx : (X:ℝ)^s ≤ X := by linarith [h.large.2.2.2]
  have hs₀ : ∀ d ∈ A, (wheel X:ℤ) ∣ d := fun _ hd => (hA.2 _ hd).2
  have hd (d : ℤ) (hd : d ∈ A) (b : ℤ) (hb : b ∈ A) :=
    h.diff D (h.hD D hD) d b (hA.2 d hd).1 (hA.2 b hb).1
  have hb := tiled_bounded hbin hC.1 hC.2.1
  obtain ⟨hz₁,hz₂,hz₃,hjz,hjs,hjr,hjn⟩ := h.z
  have hhi := single_rows (tiled X s cs) hK hT hb (by omega) hbin.rough hZx
    hw.M hw.U hw.tail hJ hjz hjs hR hjr hjn hν hs₀
    (fun d hd' b hb' => (hd d hd' b hb').1) (wheel_pos X)
  have hshort (E : Set Torus) (hm : MeasurableSet E)
      (he : E ⊆ (wheelNear (cutM X u) (wheel X) (cutU X u))ᶜ) :
      shortTrial X (markedLimit X (cutQ X u) δ) A E (shortBound X u δ κ) := by
    have hb' := short_trial hw.U (by positivity : 0 ≤ (X:ℝ)^u) hcard
      (fun d hd' b hb' => (hd d hd' b hb').2) hm he X (markedLimit X (cutQ X u) δ)
    exact fun I hI => (hb' I hI).trans (shortBound_apply hX' hA.1)
  have hlong (E : Set Torus) (hm : MeasurableSet E)
      (he : E ⊆ (wheelNear (cutM X u) (wheel X) (cutU X u))ᶜ) :=
    hL hw.M (wheel_pos X) hD hA hm he (cutting_scales hu hσ hX') hw.qU
  have hz := h.sizeA.trans (mul_le_mul_of_nonneg_left hA.1 hν.le)
  have hfound := critical_found h.large hδ hδ' hs hc hz₃ hC.1 hC.2.1
    (hC.2.2 h.large) hw.Q hw.qz h.rank.le h.zr h.size hs₀ ha hz₁ hz₂ hcard hz
    hν hη (comb_nonneg hX') hhi hshort hlong h.collision h.trunc h.peel h.marked h.comb
  exact bundle_energy (tiled X s cs) hb hK hT (by omega) hbin.rough hZx
    hw.H hw.hu hw.span hs₀ hη h.near h.low h.smooth hfound

end
end AdjacentPair.Ord

end FileOrdControl
