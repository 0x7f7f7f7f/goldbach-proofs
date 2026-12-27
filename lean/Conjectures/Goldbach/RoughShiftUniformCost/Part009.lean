import Conjectures.Goldbach.RoughShiftUniformCost.Part006
import Conjectures.Goldbach.RoughShiftUniformCost.Part007
import Conjectures.Goldbach.RoughShiftUniformCost.Part008

/-! 保留逐个 N 的量词。固定幂次的对数损失由严格的指数余量吸收。 -/

namespace UniformCostResearch.RoughShift
open Filter Real
noncomputable section

theorem eventually_pow_log {a K ε : ℝ} (ha : 0 < a) (hk : 0 < K) (he : 0 < ε) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, K * (N:ℝ)^(1-a) * (log N)^m ≤ ε * N := by
  have ht := (isLittleO_log_rpow_rpow_atTop (m:ℝ) ha).bound (div_pos he hk)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,eventually_ge_atTop 2] with N h hn
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have hp := log_pos hn'
  simp only [Real.norm_eq_abs,rpow_natCast,abs_of_pos (pow_pos hp m),
    abs_of_pos (rpow_pos_of_pos np a)] at h
  have u := mul_le_mul_of_nonneg_left h (rpow_pos_of_pos np (1-a)).le
  have v : (N:ℝ)^(1-a)*(N:ℝ)^a = N := by
    rw [← rpow_add np,sub_add_cancel,rpow_one]
  have w := mul_le_mul_of_nonneg_left u hk.le
  have eq : K * ((N:ℝ)^(1-a)*(ε / K * (N:ℝ)^a)) = ε*N := by
    calc
      _ = ε * ((N:ℝ)^(1-a)*(N:ℝ)^a) := by field_simp
      _ = _ := by rw [v]
  linarith only [w,eq]

theorem scale_large (ht : 0 < twins) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, K ≤ scale N := by
  have h := eventually_pow_log (a := 1) zero_lt_one hk (show 0 < 2*twins by positivity) 2
  filter_upwards [h,eventually_ge_atTop 2] with N hN hn
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  simp only [sub_self,rpow_zero,mul_one] at hN
  rw [scale_eq,le_div_iff₀ (sq_pos_of_pos hl)]
  exact hN.trans (mul_le_mul_of_nonneg_right (singular_ge ht N) (Nat.cast_nonneg _))

theorem large_log : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)

theorem finite_error {c : ℝ} (hc : 0 < c) {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ log N) :
    2 * (level N:ℝ) * budget c N + gate N * log (gate N) ≤
      (4*(1+9*c)+1) * gate N * log N ^ 2 := by
  have nx : (1:ℝ) < N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have lp : 0 < log N := log_pos nx
  have rs : 1 ≤ sqrt (N:ℝ) := one_le_sqrt.mpr nx.le
  have ls : 1 ≤ log N ^ 2 := one_le_pow₀ hl
  have he : budget c N ≤ (1+9*c)*sqrt (N:ℝ)*log N^2 := by
    unfold budget
    linarith only [one_le_mul_of_one_le_of_one_le rs ls]
  have hd : (level N:ℝ) * sqrt (N:ℝ) ≤ 2 * gate N := by
    refine (mul_le_mul_of_nonneg_right (level_le_twice (by omega : 1 ≤ N)) (sqrt_nonneg _)).trans ?_
    rw [sqrt_eq_rpow,mul_assoc,← rpow_add np]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le nx.le expo_margin.le)
      (by norm_num)
  have hl' : log (gate N) ≤ log N^2 := by
    rw [gate_log (by omega)]
    nlinarith only [hl,mul_pos slack_pos lp]
  have hg : 0 ≤ gate N := zero_le_one.trans (gate_one (by omega))
  have h₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (level N))
  have h₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (1+9*c)*log N^2 by positivity)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl' hg]

theorem error_small (ht : 0 < twins) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      2 * (level N:ℝ) * budget c N + gate N * log (gate N) ≤
        allowance * scale N * log (gate N) := by
  have ht' := eventually_pow_log slack_pos (show 0 < 4*(1+9*c)+1 by positivity)
    (mul_pos allowance_pos ht) 3
  filter_upwards [ht',large_log,eventually_ge_atTop 2] with N h hl hn
  have nx : (1:ℝ) < N := by exact_mod_cast hn
  have lp := log_pos nx
  have hs : twins ≤ singular N * (1-slack) := by
    have hhalf : 1/2 ≤ 1-slack := by norm_num [slack]
    linarith only [singular_ge ht N,
      mul_le_mul_of_nonneg_left hhalf (singular_pos ht N).le]
  apply (finite_error hc hn hl).trans
  rw [scale_eq,gate_log (by omega)]
  have eq : allowance * (singular N * N / log N ^ 2) * ((1-slack) * log N) =
      allowance * (singular N * (1-slack)) * N / log N := by
    field_simp
  rw [eq,le_div_iff₀ lp]
  change (4*(1+9*c)+1) * gate N * log N ^ 3 ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs allowance_pos.le)
    (Nat.cast_nonneg (α := ℝ) N)]

end
end UniformCostResearch.RoughShift

/-! 大素数且与 N 互素的中心区间。用有序端点 U < p ≤ V 来反射 [a,b)。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
noncomputable section

def center (N : ℕ) : Finset ℕ :=
  (reflected N).filter fun m => N < 100000*(N-m) ∧ N.Coprime (N-m)

def pband (N U V : ℕ) := (range N).filter fun p =>
  N < 100000*p ∧ N.Coprime p ∧ p.Prime ∧ U < p ∧ p ≤ V

def pvolume (N U V : ℕ) := ∑ p ∈ pband N U V, log p

def psift (N U V : ℕ) := ∑ p ∈ (pband N U V).filter (fun p => N-p ∈ rough N), log p

def CenterInput : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, Even N → ∀ U V : ℕ,
    psift N U V ≤ pvolume N U V * (deepRate * singular N / log N) +
      e * (scale N * log N)

theorem center_reflect {N : ℕ} : center N ⊆ reflected N := filter_subset _ _

theorem pvolume_upper {N U V : ℕ} {E : ℝ} (hn : 1 ≤ N) (he : APControl N E)
    (hu : U ≤ V) (hv : V ≤ N) :
    pvolume N U V ≤ ((V-U:ℕ):ℝ) + 2*E := by
  have h₁ := he 1 Nat.one_pos hn (Nat.coprime_one_right _) V hv
  have h₂ := he 1 Nat.one_pos hn (Nat.coprime_one_right _) U (hu.trans hv)
  rw [Nat.totient_one,Nat.cast_one,div_one] at h₁ h₂
  have hsub : pband N U V ⊆ Ico (U+1) (V+1) := by
    intro p hp
    obtain ⟨_,_,_,_,h₃,h₄⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨h₃,Nat.lt_succ_of_le h₄⟩
  have h : pvolume N U V = ∑ p ∈ pband N U V, vonMangoldt p :=
    sum_congr rfl fun _ hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2.2.2.1).symm
  rw [h]
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans
  have h₃ := progression_band hu hv 1
  simp only [one_dvd,ite_true] at h₃
  rw [h₃,Nat.cast_sub hu]
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem center_map {N a b : ℕ} {B : Finset ℕ} (h : B ⊆ center N) :
    (slice B a b).image (fun m => N-m) ⊆
      (pband N (N-b) (N-a)).filter (fun p => N-p ∈ rough N) := by
  intro p hp
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
  obtain ⟨hm,ha,hb⟩ := mem_filter.mp hm
  obtain ⟨hr,hw,hc⟩ := mem_filter.mp (h hm)
  obtain ⟨hr,hp⟩ := mem_filter.mp hr
  have := rough_range hr
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hw,hc,hp,by omega,by omega⟩,
    by rwa [Nat.sub_sub_self this.2.le]⟩

theorem pvolume_nonneg (N U V : ℕ) : 0 ≤ pvolume N U V :=
  sum_nonneg (fun _ hp => log_nonneg
    (Nat.one_le_cast.mpr (mem_filter.mp hp).2.2.2.1.one_le))

theorem psift_lower {N a b : ℕ} {B : Finset ℕ} (h : B ⊆ center N) (hn : 0 < N) :
    ((slice B a b).card:ℝ) * (log N - log 100000) ≤ psift N (N-b) (N-a) := by
  have hr {m} (hm : m ∈ slice B a b) : 2 ≤ m ∧ m < N :=
    rough_range (mem_filter.mp (center_reflect (h (mem_filter.mp hm).1))).1
  have hi : Set.InjOn (fun m => N-m) ↑(slice B a b) := by
    intro m hm n hn he
    have := hr hm
    have := hr hn
    dsimp at he
    omega
  unfold psift
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (center_map (a := a) (b := b) h)
    (f := fun p : ℕ => log p) (fun p hp _ => log_nonneg
      (Nat.one_le_cast.mpr (mem_filter.mp (mem_filter.mp hp).1).2.2.2.1.one_le)))
  rw [sum_image hi,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m hm => ?_
  have ht : 0 < ((N-m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hr hm).2)
  have hh : (N:ℝ) ≤ 100000*((N-m:ℕ):ℝ) := by
    exact_mod_cast (mem_filter.mp (h (mem_filter.mp hm).1)).2.1.le
  have hl := log_le_log (Nat.cast_pos.mpr hn) hh
  rw [log_mul (by norm_num) ht.ne'] at hl
  linarith only [hl]

end
end UniformCostResearch.RoughShift
