import Conjectures.TriangleLogSaving.Rv01.SupportPatch

/-! Orthogonality after clipping, and the quadratic price of discarded
terms. Grouping by the p-adic order cancels the entire positive p-power
in each squared coefficient against harmonic summation on multiples. -/
noncomputable section
namespace TriangleRv01.Support
open Filter Finset MeasureTheory TriangleRv03
open PrimeRows (X μ)
open scoped Classical ComplexConjugate

variable {c : Case} {j q : ℕ} {z : ℂ} {a : ℝ}

lemma prob (K : ℕ) : IsProbabilityMeasure (μ K) := by
  rw [cube_law]
  infer_instance

def mass (c : Case) (b : ℕ → ℝ) :=
  ∑ n ∈ Icc 1 c.K, b n^2 * (n:ℝ)⁻¹

private lemma harmonic (hc : c.Legal) :
    mass c (fun _ => 1) ≤ 4*c.H := by
  have h := harmonic_sub (K := c.K) (s := Icc 1 c.K) (r := 1)
    (by decide) (fun _ hn => hn) (fun _ _ => one_dvd _)
  simp only [Nat.cast_one,one_mul] at h
  simp only [mass,one_pow,one_mul]
  exact h.trans (by unfold Case.H; linarith [hc.time.log])

private lemma mass_layer (hc : c.Legal) (ha : a ∈ Set.Icc (0:ℝ) (3/5)) (k : ℕ) :
    (∑ n ∈ (Icc 1 c.K).filter (fun n => n.factorization c.p = k),
      c.scaleAt a n ^ 2 * (n:ℝ)⁻¹) ≤ (1/2:ℝ)^k * (1 + c.H) := by
  let s := (Icc 1 c.K).filter (fun n => n.factorization c.p = k)
  have hd (n : ℕ) (hn : n ∈ s) : c.p ^ k ∣ n := by
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    exact (hc.prime.pow_dvd_iff_le_factorization
      (Nat.ne_of_gt (mem_Icc.mp hm).1)).mpr he.ge
  have hh := harmonic_sub (s := s) (K := c.K)
    (pow_pos hc.prime.pos k) (filter_subset _ _) hd
  have hk (n : ℕ) (hn : n ∈ s) :
      c.scaleAt a n ^ 2 ≤ (1/2:ℝ)^k * ((c.p^k:ℕ):ℝ) := by
    obtain ⟨_,he⟩ := mem_filter.mp hn
    unfold Case.scaleAt
    split
    · rw [he,← pow_mul,mul_comm k, pow_mul,mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,Nat.cast_pow]
      have hb : a^2 ≤ (1/2:ℝ) := by nlinarith [ha.1,ha.2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hb k) (by positivity)
    · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1/2:ℝ)^k))
  rw [← mul_assoc,mul_sum]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hk n hn) (by positivity)

private lemma weighted (hc : c.Legal) (ha : a ∈ Set.Icc (0:ℝ) (3/5)) :
    mass c (c.scaleAt a) ≤ 4*c.H := by
  let f : ℕ → ℕ := fun n => n.factorization c.p
  let s := (Icc 1 c.K).image f
  have ht : (∑ k ∈ s, (1/2:ℝ)^k) ≤ 2 := by
    have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine (hs.sum_le_tsum s (fun _ _ => by positivity)).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hm : ∀ n ∈ Icc 1 c.K, f n ∈ s := fun _ hn => mem_image_of_mem f hn
  rw [mass,← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (fun k _ => mass_layer hc ha k)).trans ?_
  have hp : 100 ≤ c.H := hc.time.log
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ 1+c.H)).trans (by linarith)

private lemma term_split (c : Case) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) (z : ℂ) (x : X c.K) :
    part c q d b x z =
      poly q (Icc 1 c.K) (fun n => (b n:ℂ) * weightP (Many.correction c.S d) (Rsv.th c.G z) z n) x +
      conj (poly q (Icc 1 c.K) (fun n => (b n:ℂ) *
        weightN (Many.correction c.S d) (Rsv.th c.G z) z n) x) := by
  rw [part,poly,poly,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h : Osc.term c.G (c.phase q d x) z n = _ :=
    split_sample q n (Many.correction c.S d) (Rsv.th c.G z) z x
  rw [h,mul_add]
  simp only [term,mul_assoc,map_mul,Complex.conj_ofReal]

lemma part_energy (hc : c.Legal) (hq : c.adjacent q) (d : Many.Tune)
    (b : ℕ → ℝ) (hz : Osc.Close c.K z) :
    (∫ x, ‖part c q d b x z‖^2 ∂μ c.K) ≤ 4 * charge * mass c b := by
  let w := Many.correction c.S d
  let θ := Rsv.th c.G z
  let V (u : ℕ → ℂ) := poly (K := c.K) q (Icc 1 c.K) (fun n => (b n:ℂ)*u n)
  have hq' : q ≤ c.K := by have := adjacent_le hq; have := prime_le hc; omega
  have hw (u : ℕ → ℂ) (h : ∀ n ∈ Icc 1 c.K, ‖u n‖^2 ≤ charge * (n:ℝ)⁻¹) :
      (∫ x, ‖V u x‖^2 ∂μ c.K) ≤ charge * mass c b := by
    unfold V
    rw [poly_energy (s := Icc 1 c.K) hq' (fun _ hn => hn),mass,mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_left_comm charge]
    exact mul_le_mul_of_nonneg_left (h n hn) (sq_nonneg _)
  have ht (n : ℕ) (hn : n ∈ Icc 1 c.K) : |(θ-z*(Real.log n:ℂ)).im| ≤ 17 := by
    simpa only [θ,Osc.waveArg,Pi.zero_apply,mul_zero,zero_add,Complex.ofReal_zero,add_zero] using
      hz.argBound hc.gamma 0 0 hn
  have hp := hw (weightP w θ z) (fun n hn => (weight_both w θ z (ht n hn)).1)
  have hm := hw (weightN w θ z) (fun n hn => (weight_both w θ z (ht n hn)).2)
  have he := sq_pair (V (weightP w θ z)) (V (weightN w θ z))
    (fun x => part c q d b x z) (poly_cont ..) (poly_cont ..)
    (part_ct c q d b z) (fun x => by
      rw [term_split]
      exact (norm_add_le ..).trans_eq (by rw [Complex.norm_conj]))
  linarith only [hp,hm,he]

structure Sized (c : Case) : Prop where
  ch : charge ≤ c.H
  rem : ∀ z, Osc.Close c.K z → ‖Osc.remTerm c.K z‖ ≤ c.H

theorem sized : EventuallyFor Sized := by
  obtain ⟨A,hA,h⟩ := Osc.rem_wide
  apply ((EventuallyFor.log charge).and (EventuallyFor.log A)).imp
  intro c hc hs
  refine ⟨hs.1,fun z hz => ?_⟩
  have hk : (1:ℝ) ≤ c.K := by linarith [hc.time.k]
  refine (h c.K z hz).1.trans (le_trans ?_ hs.2)
  exact mul_le_of_le_one_right (by linarith)
    (Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num))

private lemma model_energy (hc : c.Legal) (hs : Sized c) (hq : c.adjacent q) (d : Many.Tune)
    (b : ℕ → ℝ) (hb : mass c b ≤ 4*c.H) (hz : Osc.Close c.K z) :
    (∫ x, ‖model c q d b x z‖^2 ∂μ c.K) ≤ c.H^4 := by
  have : IsProbabilityMeasure (μ c.K) := prob _
  have hh : 100 ≤ c.H := hc.time.log
  have hp : 0 < c.H := hc.time.hp
  have hr : (∫ _x, ‖Osc.remTerm c.K z‖^2 ∂μ c.K) ≤ c.H^2 := by
    rw [integral_const,probReal_univ,one_smul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs.rem z hz) 2
  have he := part_energy hc hq d b hz
  have ht : 4*charge*mass c b ≤ 16*c.H^2 := by
    have hx := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * charge by
      have := charge_pos; positivity)
    linarith only [hx,mul_le_mul_of_nonneg_right hs.ch hp.le]
  have hq := sq_pair (fun _ : X c.K => Osc.remTerm c.K z)
    (fun x => part c q d b x z) (fun x => model c q d b x z) continuous_const
    (part_ct c q d b z) (model_ct c q d b z) (fun _ => norm_add_le ..)
  have h₂ : 34 ≤ c.H^2 := by nlinarith
  linarith only [hr,he,ht,hq,mul_le_mul_of_nonneg_right h₂ (sq_nonneg c.H)]

private lemma bounded (hc : c.Legal) (hs : Sized c) (hv : c.SieveLaw)
    (hj : j < c.K) (hq : c.adjacent q) (d : Many.Tune) (b : ℕ → ℝ)
    (h₁ : ∀ n ∈ c.high, b n = 1) (h₂ : mass c b ≤ 4*c.H) :
    Bounds c j (model c q d b) := by
  have hi := inverse_moment hc hv hq h₁ d
  exact ⟨form hc hj q d b,fun z _ => (hi z).1,fun z _ => (hi z).2.2,
    fun z _ => (hi z).2.1,fun _ hz => model_energy hc hs hq d b h₂ (on_sheet hc hj hz)⟩

lemma raw_bounds (hc : c.Legal) (hs : Sized c) (hv : c.SieveLaw)
    (hj : j < c.K) (hq : c.adjacent q) (d : Many.Tune) :
    Bounds c j (c.raw q d) := by
  rw [original]
  exact bounded hc hs hv hj hq d _ (fun _ _ => rfl) (harmonic hc)

lemma wave_bounds (hc : c.Legal) (hs : Sized c) (hv : c.SieveLaw)
    (hj : j < c.K) (hq : c.adjacent q) (d : Many.Tune) (ha : a ∈ Set.Icc (0:ℝ) (3/5)) :
    Bounds c j (c.wave q d a) :=
  bounded hc hs hv hj hq d _ (high_scale hc a) (weighted hc ha)

private def discarded (c : Case) (n : ℕ) : ℝ := if c.keep n then 0 else 1

private lemma discarded_mass (hv : c.SieveLaw) : mass c (discarded c) ≤ (c.H^100000)⁻¹ := by
  refine le_trans (le_of_eq ?_) hv.rankin
  rw [Case.lost,sum_filter,mass]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : c.keep n <;> simp [discarded,h]

private lemma difference (hc : c.Legal) (q : ℕ) (d : Many.Tune) (x : X c.K) (z : ℂ) :
    c.raw q d x z - c.wave q d c.actual x z = part c q d (discarded c) x z := by
  have hp : 0 < Real.sqrt c.p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc.prime.pos)
  rw [Case.raw,Osc.field,Case.wave,add_sub_add_left_eq_sub,← sum_sub_distrib,part]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : c.keep n <;> simp [Case.scaleAt,discarded,h,Case.actual,inv_mul_cancel₀ hp.ne']

lemma discarded_energy (hc : c.Legal) (hs : Sized c) (hv : c.SieveLaw) (hq : c.adjacent q)
    (d : Many.Tune) (hz : Osc.Close c.K z) :
    (c.H^48000)^2 * (∫ x, ‖c.raw q d x z - c.wave q d c.actual x z‖^2 ∂μ c.K) ≤ 1 := by
  simp_rw [difference hc]
  have hp : 0 < c.H := hc.time.hp
  have hh : 100 ≤ c.H := hc.time.log
  have h₁ : 1 ≤ c.H := by linarith
  have ht := (part_energy hc hq d (discarded c) hz).trans
    (mul_le_mul_of_nonneg_left (discarded_mass hv)
      (show 0 ≤ 4 * charge by have := charge_pos; positivity))
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  rw [← mul_assoc,mul_inv_le_iff₀ (by positivity),one_mul]
  have h₂ : 4 * charge ≤ c.H^2 := by nlinarith [hs.ch]
  refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ h₁ (by decide)

end TriangleRv01.Support
