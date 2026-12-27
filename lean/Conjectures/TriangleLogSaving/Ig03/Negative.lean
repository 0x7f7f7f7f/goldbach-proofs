import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Filter MeasureTheory Asymptotics Finset
open scoped Topology
noncomputable section
namespace Swing

private theorem igDecay {e : ℝ} (he : 0 < e) (a b : ℝ) :
    Tendsto (fun x : ℝ => (a+b*Real.log x)*x^(-e)) atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero
  have ht := ((tendsto_rpow_neg_atTop he).const_mul a).add (hl.const_mul b)
  simp only [mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Real.rpow_neg hx.le,div_eq_mul_inv]
  ring

private def igKernel (s a b x : ℝ) : ℝ := x^(-s)*(a+b*Real.log x)
private def igDK (s a b x : ℝ) : ℝ := x^(-s-1)*((b-s*a)+(-s*b)*Real.log x)
private theorem igDeriv (s a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (igKernel s a b) (igDK s a b x) x := by
  have hd := (Real.hasDerivAt_rpow_const (p:=-s) (Or.inl hx.ne')).mul
    (((Real.hasDerivAt_log hx.ne').const_mul b).const_add a)
  convert hd using 1 <;> try rfl
  rw [igDK, Real.rpow_sub_one hx.ne']
  field_simp
  ring

private def igSum (f : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ Icc 0 ⌊x⌋₊, f k

private theorem igBound (s a b θ D : ℝ) (f : ℕ → ℝ) {x : ℝ}
    (hx : 0 < x) (hg : |igSum f x| ≤ D*x^θ) :
    ‖igKernel s a b x * igSum f x‖ ≤ D * |(a+b*Real.log x) * x^(-(s-θ))| := by
  simp only [Real.norm_eq_abs, igKernel, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
  rw [show -(s-θ) = -s+θ by ring,Real.rpow_add hx]
  ring

private theorem igAbel {s θ D : ℝ} (hs : θ < s) {f : ℕ → ℝ} (hf : f 0 = 0)
    (hg : ∀ᶠ x : ℝ in atTop, |igSum f x| ≤ D*x^θ) (a b : ℝ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 n, f k * igKernel s a b k) atTop
      (𝓝 (0 - ∫ t in Set.Ioi (1:ℝ), deriv (igKernel s a b) t * igSum f t)) := by
  have hd {x : ℝ} (hx : 1 ≤ x) := igDeriv s a b (zero_lt_one.trans_le hx)
  have hl : Tendsto (fun n : ℕ => igKernel s a b n * ∑ k ∈ Icc 0 n, f k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := (((igDecay (sub_pos.mpr hs) a b).abs.const_mul D).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    simp only [abs_zero,mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hg,
      eventually_ge_atTop 1] with n hn h1
    simpa only [igSum,Nat.floor_natCast,Function.comp_apply] using
      igBound s a b θ D f (x:=n) (by positivity) hn
  have hloc : LocallyIntegrableOn (deriv (igKernel s a b)) (Set.Ici 1) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    refine ContinuousOn.congr (f:=igDK s a b) ?_ (fun x hx => (hd hx).deriv)
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    unfold igDK
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:= positivity)
  let e := (s-θ)/2
  have he : 0 < e := by unfold e; linarith
  have hoi : (fun t => deriv (igKernel s a b) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k)
      =O[atTop] fun x : ℝ => x^(-1-e) := by
    refine IsBigO.of_bound D ?_
    filter_upwards [hg,eventually_ge_atTop 1,
      ((igDecay he (b-s*a) (-s*b)).abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)))]
      with x hx hx1 hxe
    have hx0 := zero_lt_one.trans_le hx1
    have hd0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx)
      (Real.rpow_pos_of_pos hx0 _)
    rw [(hd hx1).deriv, Real.norm_eq_abs (x^(-1-e)), abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have h1 := igBound (s+1) (b-s*a) (-s*b) θ D f hx0 hx
    rw [show -(s+1-θ) = -e + (-1-e) by unfold e;ring, Real.rpow_add hx0,
      ←mul_assoc, abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at h1
    rw [igDK,show -s-1 = -(s+1) by ring]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hd0)
    exact mul_le_of_le_one_left (by positivity) hxe.le
  have hi : IntegrableAtFilter (fun x : ℝ => x^(-1-e)) atTop :=
    ⟨Set.Ioi 1, Ioi_mem_atTop _, integrableOn_Ioi_rpow_of_lt (by linarith : -1-e < -1)
      (show (0:ℝ)<1 by norm_num)⟩
  have ht := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ f hf
    (fun _ hx => (hd hx).differentiableAt) hloc hl hoi hi
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [show Icc 0 n = insert 0 (Icc 1 n) by ext; simp;omega, sum_insert (by simp),hf,mul_zero,zero_add]
  exact sum_congr rfl fun _ _ => mul_comm ..

private def igValue (f : ℕ → ℝ) (s : ℝ) :=
  ∫ t in Set.Ici (1:ℝ), igSum f t * t^(-s-1)

private theorem igLimit {s θ D : ℝ} (hs : θ < s) {f : ℕ → ℝ} (hf : f 0 = 0)
    (hg : ∀ᶠ x : ℝ in atTop, |igSum f x| ≤ D*x^θ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 n, f k * (k:ℝ)^(-s)) atTop
      (𝓝 (s * igValue f s)) := by
  have h := igAbel hs hf hg 1 0
  have he : (∫ t in Set.Ioi (1:ℝ), deriv (igKernel s 1 0) t * igSum f t) =
      -s * igValue f s := by
    rw [igValue,integral_Ici_eq_integral_Ioi,←integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [(igDeriv s 1 0 (zero_lt_one.trans ht)).deriv,igDK]
    ring
  rw [he,neg_mul,sub_neg_eq_add,zero_add] at h
  simpa only [igKernel,zero_mul,add_zero,mul_one] using h

private theorem igLogConverges {s θ D : ℝ} (hs : θ < s) {f : ℕ → ℝ} (hf : f 0 = 0)
    (hg : ∀ᶠ x : ℝ in atTop, |igSum f x| ≤ D*x^θ) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 n, f k * (k:ℝ)^(-s) * Real.log k)
      atTop (𝓝 l) := by
  refine ⟨0 - ∫ t in Set.Ioi (1:ℝ), deriv (igKernel s 0 1) t * igSum f t,?_⟩
  simpa only [igKernel,one_mul,zero_add,←mul_assoc] using igAbel hs hf hg 0 1

private theorem igCont {a b θ D : ℝ} (ha : θ < a) (hb : a < b) {f : ℕ → ℝ}
    (hm : Measurable (igSum f)) (hg : ∀ x : ℝ, 1 ≤ x → |igSum f x| ≤ D*x^θ) :
    ContinuousAt (igValue f) b := by
  have hi : IntegrableOn (fun x : ℝ => D * x^(θ+(-a-1))) (Set.Ici 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : θ + (-a-1) < -1)
      (show (0:ℝ)<1 by norm_num)).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul D
  unfold ContinuousAt igValue
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun s => (hm.mul (measurable_id.pow_const (-s-1))).aestronglyMeasurable.restrict)
    ?_ hi ?_
  · filter_upwards [le_mem_nhds hb] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht1 : 1 ≤ t := ht
    have ht0 := zero_lt_one.trans_le ht1
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      Real.rpow_add ht0,←mul_assoc]
    exact mul_le_mul (hg t ht1)
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : -s-1 ≤ -a-1))
      (by positivity) ((abs_nonneg _).trans (hg t ht1))
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    change ContinuousAt (fun s : ℝ => igSum f t * t^(-s-1)) b
    fun_prop (disch:= positivity)

private theorem igMeas (f : ℕ → ℝ) : Measurable (igSum f) :=
  (measurable_of_countable (f:=fun n : ℕ => ∑ k ∈ Icc 0 n, f k)).comp
    (measurable_id'.nat_floor : Measurable fun t : ℝ => ⌊t⌋₊)

private theorem igNegative {b q θ D : ℝ} (ha : θ < q) (hb : q < b) {f : ℕ → ℝ}
    (hg : ∀ x : ℝ, 1 ≤ x → |igSum f x| ≤ D*x^θ) (hn : igValue f b < 0) :
    ∃ s, q < s ∧ s < b ∧ igValue f s < 0 := by
  have h := (igCont ha hb (igMeas f) hg).tendsto
  have hu : ∀ᶠ s in 𝓝[<] b, q < s ∧ s < b ∧ igValue f s < 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hb),
      (show ∀ᶠ x in 𝓝[<] b, x < b from self_mem_nhdsWithin),
      eventually_nhdsWithin_of_eventually_nhds (h.eventually (gt_mem_nhds hn))] with s hs ht hu
    exact ⟨hs,ht,hu⟩
  exact hu.exists

private theorem igBdd {u : ℕ → ℝ} {l : ℝ} (hu : Tendsto u atTop (𝓝 l)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |u n| ≤ B := by
  obtain ⟨B,hB⟩ := hu.abs.bddAbove_range
  have hh (n : ℕ) : |u n| ≤ B := hB (Set.mem_range_self n)
  exact ⟨B,(abs_nonneg _).trans (hh 0),hh⟩

private theorem igZero {g : ℕ → ℝ} (h : g 0 = 0) (n : ℕ) :
    (∑ k ∈ Icc 0 n, g k) = ∑ k ∈ Icc 1 n, g k := by
  rw [show Icc 0 n = insert 0 (Icc 1 n) by ext; simp;omega, sum_insert (by simp), h,zero_add]

private theorem igAdded {g : ℕ → ℝ} {s q B : ℝ}
    (hl : 1/2 < q) (hu : q < s) (hb : 0 < B)
    (hz : g 0 = 0) (hp : ∀ n, 0 ≤ g n)
    (hg : ∀ N : ℕ, (∑ k ∈ Icc 1 N, g k) ≤ Real.sqrt N * B * Real.log N) :
    ∃ A : ℝ, ∀ N : ℕ, (∑ k ∈ Icc 1 N, g k * (k:ℝ)^(-s)) ≤ A := by
  have he := (isLittleO_log_rpow_atTop (sub_pos.mpr hl)).tendsto_div_nhds_zero
  have h : ∀ᶠ x : ℝ in atTop, |igSum g x| ≤ B*x^q := by
    filter_upwards [eventually_ge_atTop (1:ℝ),he.eventually (gt_mem_nhds zero_lt_one)] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    change Real.log x / x^(q-1/2) < 1 at hx1
    rw [div_lt_iff₀ (by positivity),one_mul,Real.rpow_sub hx0,← Real.sqrt_eq_rpow,
      lt_div_iff₀ (by positivity)] at hx1
    have hn : 0 < (⌊x⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
    rw [igSum,igZero hz,abs_of_nonneg (sum_nonneg fun i _ => hp i)]
    calc
      _ ≤ _ := hg _
      _ ≤ Real.sqrt x * B * Real.log x := by
        gcongr
        all_goals exact Nat.floor_le hx0.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hx1.le hb.le]
  obtain ⟨A,_,ha⟩ := igBdd (igLimit hu hz h)
  exact ⟨A, fun n => (le_abs_self _).trans (ha n)⟩

private theorem igLower {F G P Z : ℕ → ℝ} {l v A : ℝ}
    (h : Tendsto P atTop (𝓝 l)) (hz : Tendsto Z atTop (𝓝 v))
    (hg : ∀ p : ℕ, 0 ≤ G p)
    (ha : ∀ N : ℕ, (∑ p ∈ Icc 1 N, G p) ≤ A)
    (hc : ∀ N : ℕ, Z N = ∑ p ∈ Icc 1 N, (2 * G p - F p) * P (N/p)) :
    ∃ K : ℝ, ∀ N : ℕ, K ≤ ∑ p ∈ Icc 1 N, F p * P (N/p) := by
  obtain ⟨B,hB,hb⟩ := igBdd h
  obtain ⟨C,_,hc'⟩ := igBdd hz
  refine ⟨-(2*A*B+C), fun N => ?_⟩
  have he := hc N
  simp only [sub_mul,sum_sub_distrib] at he
  have hm : -(2*A*B) ≤ ∑ p ∈ Icc 1 N, 2 * G p * P (N/p) := by
    calc
      _ ≤ -(2*(∑ p ∈ Icc 1 N, G p)*B) := by
        exact neg_le_neg (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ha N) (by norm_num)) hB)
      _ = ∑ p ∈ Icc 1 N, 2 * G p * (-B) := by rw [mul_sum,sum_mul];simp only [mul_neg,sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (abs_le.mp (hb _)).1
        (mul_nonneg (by norm_num) (hg p))
  linarith only [hm,he,(abs_le.mp (hc' N)).2]

theorem negative_prefix {f g r : ℕ → ℝ} {b q θ D B : ℝ}
    (ht : θ < q) (hq : q < b) (hl : 1/2 < q) (hb : 0 < B)
    (hf : f 0 = 0)
    (hslow : ∀ x : ℝ, 1 ≤ x → |∑ n ∈ Icc 1 ⌊x⌋₊, f n| ≤ D * x^θ)
    (hn : (∫ x in Set.Ici (1:ℝ), (∑ n ∈ Icc 1 ⌊x⌋₊, f n) * x^(-b-1)) < 0)
    (hz : g 0 = 0) (hp : ∀ n, 0 ≤ g n)
    (hg : ∀ N : ℕ, (∑ k ∈ Icc 1 N, g k) ≤ Real.sqrt N * B * Real.log N)
    (hc : ∀ s : ℝ, ∀ N : ℕ, (∑ n ∈ Icc 1 N, f n * (n:ℝ)^(-s) * Real.log n) =
      ∑ p ∈ Icc 1 N, (2*g p-r p) * (p:ℝ)^(-s) *
        (∑ d ∈ Icc 1 (N / p), f d * (d:ℝ)^(-s))) :
    ∃ s, q < s ∧ s < b ∧ ∃ (P : ℕ → ℝ) (l : ℝ),
      Tendsto P atTop (𝓝 l) ∧ l < 0 ∧
      ∃ A : ℝ, ∀ N : ℕ, A ≤ ∑ p ∈ Icc 1 N, r p * (p:ℝ)^(-s) * P (N / p) := by
  have hs : ∀ x : ℝ, 1 ≤ x → |igSum f x| ≤ D*x^θ := by
    simpa only [igSum,igZero hf] using hslow
  have hn' : igValue f b < 0 := by simpa only [igValue,igSum,igZero hf] using hn
  obtain ⟨s,hqs,hsb,hsn⟩ := igNegative ht hq hs hn'
  have hpos : 0 < s := lt_trans (by linarith : 0 < q) hqs
  have heu : ∀ᶠ x : ℝ in atTop, |igSum f x| ≤ D*x^θ :=
    (eventually_ge_atTop (1:ℝ)).mono hs
  have hlim := igLimit (ht.trans hqs) hf heu
  obtain ⟨l,hlm⟩ := igLogConverges (ht.trans hqs) hf heu
  obtain ⟨A,ha⟩ := igAdded hl hqs hb hz hp hg
  refine ⟨s,hqs,hsb,_,_,hlim,mul_neg_of_pos_of_neg hpos hsn,?_⟩
  refine igLower (F:=fun p => r p * (p:ℝ)^(-s))
    (G:=fun p => g p * (p:ℝ)^(-s)) hlim hlm
    (fun p => mul_nonneg (hp p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ha ?_
  exact fun N => by simpa only [sub_mul,mul_assoc] using hc s N
end Swing
end
