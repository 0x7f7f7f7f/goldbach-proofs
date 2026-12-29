import Conjectures.Collatz.InverseUniformGrowth.G070
import Conjectures.Collatz.InverseUniformGrowth.G072
import Conjectures.Collatz.InverseUniformGrowth.G083
section
 



noncomputable section

namespace Ternary.Critical.Observation

open Ternary.Sync Sparse Filter Finset
open scoped Topology

variable {ι : Type*} {w : ι → ℝ} {c : ι → ℤ} {h : ℕ} {u : ℤ}


 
def LocalCauchy (w : ι → ℝ) (c : ι → ℤ) (h : ℕ) (u : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (l : ℕ) (x : ℤ),
    x ≡ u [ZMOD (3:ℤ)^h] → |average w c (m+l) x - average w c m x| ≤ ε

 
theorem average_diff (hw : Probability w) (hh : 1 ≤ h) (hc : ∀ i, ¬3 ∣ u+c i)
    {E : ℝ} {m n : ℕ} (hd : ∀ t, |W n t-W m t| ≤ E)
    {x : ℤ} (hx : x ≡ u [ZMOD (3:ℤ)^h]) :
    |average w c n x - average w c m x| ≤ E := by
  have hs := (average_sum hw c n x).sub (average_sum hw c m x)
  have hv (i : ι) : -(w i*E) ≤ w i*readW n (x+c i)-w i*readW m (x+c i) ∧
      w i*readW n (x+c i)-w i*readW m (x+c i) ≤ w i*E := by
    have hu := unit_add hh (hc i) hx
    rw [readW_eq _ hu,readW_eq _ hu,← mul_sub,← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (abs_le.mp (hd _)).1 (hw.nonneg _),
      mul_le_mul_of_nonneg_left (abs_le.mp (hd _)).2 (hw.nonneg _)⟩
  have hl := hasSum_le (fun i => (hv i).1) (hw.total.mul_right E).neg hs
  have hu := hasSum_le (fun i => (hv i).2) hs (hw.total.mul_right E)
  exact abs_le.mpr (by simpa only [one_mul] using And.intro hl hu)

theorem localCauchy_of_uniform (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) {f : Weight} (hf : UniformLimit f) : LocalCauchy w c h u := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf _ (half_pos hε))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro l x hx
  apply average_diff hw hh hc _ hx
  intro t
  have hle := abs_sub_le (W (m+l) t) (f t) (W m t)
  rw [abs_sub_comm (f t)] at hle
  linarith only [hle,hN m hm t,hN (m+l) (by omega) t]

theorem uniform_of_localCauchy (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (hE : LocalCauchy w c h u) :
    ∃ f : Weight, UniformLimit f := by
  have hm := meanBounds_of_localCauchy hw hh hc hE
  obtain ⟨K,hK⟩ := lag_bounded hm
  obtain ⟨d,_,ρ,C,hr₀,hr,hC,ht⟩ := forced_step hw hh hc hm
  obtain ⟨_,H,_,hbox⟩ := hm
  apply uniform_of_vanishing (H := H) (fun n t => (hbox n t).2) lag_diff
  apply forced_vanish (d := d) hr₀ hr hK
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hE _ (div_pos hε hC))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro l
  simpa only [mul_div_cancel₀ _ hC.ne'] using
    ht m l (ε/C) (hN (m+1) (by omega) l)

theorem localCauchy_iff_uniform (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) :
    LocalCauchy w c h u ↔ ∃ f : Weight, UniformLimit f :=
  ⟨uniform_of_localCauchy hw hh hc,fun ⟨_,hf⟩ => localCauchy_of_uniform hw hh hc hf⟩

end Ternary.Critical.Observation
end
end

section
 



noncomputable section

namespace Ternary.Critical.Observation

open Ternary.Sync Sparse Filter Finset
open scoped Topology

variable {ι : Type*} {w : ι → ℝ} {c : ι → ℤ} {h : ℕ} {u : ℤ}

 
def LocalSeries (w : ι → ℝ) (c : ι → ℤ) (h : ℕ) (u : ℤ) : Prop :=
  ∃ E : ℕ → ℝ, Summable E ∧ ∀ (m : ℕ) (x : ℤ), x ≡ u [ZMOD (3:ℤ)^h] →
    |average w c (m+1) x - average w c m x| ≤ E m

theorem LocalSeries.cauchy (hs : LocalSeries w c h u) : LocalCauchy w c h u := by
  obtain ⟨E,he,hE⟩ := hs
  let F (m : ℕ) := ∑ j ∈ range m, E j
  have hsum (m l : ℕ) (x : ℤ) (hx : x ≡ u [ZMOD (3:ℤ)^h]) :
      |average w c (m+l) x - average w c m x| ≤ F (m+l) - F m := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.add_succ]
      have hle := abs_sub_le (average w c (m+l+1) x) (average w c (m+l) x) (average w c m x)
      rw [show F (m+l+1) = F (m+l) + E (m+l) by simp only [F,sum_range_succ]]
      linarith only [hle,hE (m+l) x hx,ih]
  have hc : CauchySeq F := he.hasSum.tendsto_sum_nat.cauchySeq
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  filter_upwards [eventually_ge_atTop N] with m hm
  intro l x hx
  have hv := hN (m+l) (by omega) m hm
  rw [Real.dist_eq] at hv
  exact (hsum m l x hx).trans ((le_abs_self _).trans hv.le)

theorem localSeries_of_summable (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (hb : Summable B) : LocalSeries w c h u := by
  obtain ⟨_,H,_,hbox⟩ := mean_bounds_of_summable hb
  refine ⟨fun m => B m*H,hb.mul_right H,?_⟩
  intro m x hx
  exact average_diff hw hh hc (fun t => (W_step m t).trans
    (mul_le_mul_of_nonneg_left (hbox m t).2 (B_nonneg m))) hx

theorem summable_of_localSeries (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (hs : LocalSeries w c h u) : Summable B := by
  have hm := meanBounds_of_localCauchy hw hh hc hs.cauchy
  obtain ⟨d,hd,ρ,C,_,hr,_,ht⟩ := forced_step hw hh hc hm
  obtain ⟨E,he,hE⟩ := hs
  have he' : Summable (fun j : ℕ => E (j+1)) := (summable_nat_add_iff 1).mpr he
  apply summable_of_forced he' hd (C := C) hr
  intro m
  simpa only [lag_one] using ht m 1 (E (m+1)) (hE (m+1))

theorem localSeries_iff_summable (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) :
    LocalSeries w c h u ↔ Summable B :=
  ⟨summable_of_localSeries hw hh hc,localSeries_of_summable hw hh hc⟩

theorem countBounds_of_localSeries (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (hs : LocalSeries w c h u) : CountBounds :=
  mean_iff_countBounds.mp (mean_bounds_of_summable (summable_of_localSeries hw hh hc hs))

end Ternary.Critical.Observation
end
end

section
 

noncomputable section
namespace MathFind.Bridge

abbrev Word := List Bool

def ones : Word → ℕ
  | [] => 0
  | false :: u => ones u
  | true :: u => ones u + 1

def numerator : Word → ℤ
  | [] => 0
  | false :: u => numerator u
  | true :: u => 2^u.length + 3*numerator u

def hit (j : ℕ) (x : ℤ) (u : Word) : Prop :=
  (3:ℤ)^j ∣ 2^u.length*x - numerator u

instance (j : ℕ) (x : ℤ) (u : Word) : Decidable (hit j x u) := by
  unfold hit
  infer_instance

@[simp] theorem hit_zero (x : ℤ) (u : Word) : hit 0 x u := by
  simp [hit]

theorem hit_false (j : ℕ) (x : ℤ) (u : Word) :
    hit j x (false :: u) ↔ hit j (2*x) u := by
  simp only [hit, List.length_cons, numerator, pow_succ, mul_assoc]

theorem cancel_two (a : ℤ) (k : ℕ) : (3:ℤ) ∣ 2^k*a ↔ (3:ℤ) ∣ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    omega

theorem hit_true (j : ℕ) (x : ℤ) (u : Word) :
    hit (j+1) x (true :: u) ↔ 3 ∣ 2*x-1 ∧ hit j ((2*x-1)/3) u := by
  have he : 2^(true :: u).length*x - numerator (true :: u) =
      2^u.length*(2*x-1) - 3*numerator u := by
    rw [List.length_cons, numerator, pow_succ]
    ring
  have hf (h : 3 ∣ 2*x-1) :
      2^u.length*(2*x-1) - 3*numerator u =
      3*(2^u.length*((2*x-1)/3)-numerator u) := by
    have h3 : 3*((2*x-1)/3) = 2*x-1 := by omega
    calc
      _ = 2^u.length*(3*((2*x-1)/3)) - 3*numerator u := by rw [h3]
      _ = _ := by ring
  unfold hit
  rw [he,pow_succ']
  constructor
  · intro h
    have hd : 3 ∣ 2^u.length*(2*x-1) - 3*numerator u :=
      dvd_trans (dvd_mul_right _ _) h
    have ha : 3 ∣ 2*x-1 := (cancel_two _ u.length).mp (by omega)
    rw [hf ha] at h
    exact ⟨ha,Int.dvd_of_mul_dvd_mul_left (by decide : (3:ℤ) ≠ 0) h⟩
  · rintro ⟨ha,h⟩
    rw [hf ha]
    exact mul_dvd_mul_left _ h

theorem hit_append (j : ℕ) (x : ℤ) (u v : Word) (h : j ≤ ones u) :
    hit j x (u ++ v) ↔ hit j x u := by
  induction u generalizing j x with
  | nil =>
    have : j = 0 := by simp [ones] at h; omega
    simp [this]
  | cons a u ih =>
    cases a with
    | false =>
      rw [List.cons_append,hit_false,hit_false]
      exact ih j (2*x) h
    | true =>
      cases j with
      | zero => simp
      | succ j =>
        rw [List.cons_append,hit_true,hit_true]
        exact and_congr_right (fun _ => ih j _ (by simp only [ones] at h; omega))

theorem ones_append (u v : Word) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b u ih => cases b <;> simp [ones,ih,Nat.add_right_comm]


 
def score (j : ℕ) (x : ℤ) (u : Word) : ℝ :=
  if j < ones u then
    (if hit (j+1) x u then (3:ℝ)^(j+1) else 0) -
    (if hit j x u then (3:ℝ)^j else 0)
  else 0

theorem score_false (j : ℕ) (x : ℤ) (u : Word) :
    score j x (false :: u) = score j (2*x) u := by
  simp only [score,ones,hit_false]

theorem score_true_zero (x : ℤ) (u : Word) :
    score 0 x (true :: u) = (if 3 ∣ 2*x-1 then 3 else 0) - 1 := by
  simp [score,ones,hit_true]

theorem score_true_succ (j : ℕ) (x : ℤ) (u : Word) :
    score (j+1) x (true :: u) =
      if 3 ∣ 2*x-1 then 3 * score j ((2*x-1)/3) u else 0 := by
  simp only [score,ones,Nat.succ_lt_succ_iff,hit_true]
  by_cases hd : 3 ∣ 2*x-1
  · simp only [hd, true_and, ite_true]
    split_ifs <;> ring
  · simp [hd]

theorem score_append (j : ℕ) (x : ℤ) (u v : Word) (h : j < ones u) :
    score j x (u ++ v) = score j x u := by
  have hl : j < ones (u ++ v) := by rw [ones_append]; omega
  simp only [score,ite_eq_left h,ite_eq_left hl,hit_append (j+1) x u v h,hit_append j x u v h.le]

def avg : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => 3/4 * avg k (fun w => f (false :: w)) +
              1/4 * avg k (fun w => f (true :: w))

theorem avg_const (k : ℕ) (a : ℝ) : avg k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [avg,ih]; ring

theorem avg_mul (k : ℕ) (a : ℝ) (f : Word → ℝ) :
    avg k (fun w => a*f w) = a * avg k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [avg,ih,ih,avg]; ring

theorem avg_sub (k : ℕ) (f g : Word → ℝ) :
    avg k (fun w => f w-g w) = avg k f-avg k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [avg,ih,ih,avg,avg]; ring

theorem avg_take {m k : ℕ} (h : m ≤ k) (f : Word → ℝ) :
    avg k (fun w => f (w.take m)) = avg m f := by
  induction m generalizing f k with
  | zero => simp only [List.take_zero, avg_const, avg]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hm : m ≤ k := by omega
      simp only [avg,List.take_succ_cons]
      rw [ih hm (fun w => f (false :: w)), ih hm (fun w => f (true :: w))]

 
def partialLayer (j k : ℕ) (x : ℤ) := avg k (score j x)


 
def endpoint (d j h : ℕ) (x : ℤ) :=
  avg ((h+1)*d) (fun w =>
    if ones (w.take (h*d)) ≤ j then score j x w else 0)

theorem endpoint_eq (d j h : ℕ) (x : ℤ) :
    endpoint d j h x = partialLayer j ((h+1)*d) x - partialLayer j (h*d) x := by
  have ht : h*d ≤ (h+1)*d := Nat.mul_le_mul_right _ (by omega)
  have he (w : Word) :
      (if ones (w.take (h*d)) ≤ j then score j x w else 0) =
      score j x w - score j x (w.take (h*d)) := by
    split
    next hh => simp [score,not_lt.mpr hh]
    next hh =>
      have hs := score_append j x (w.take (h*d)) (w.drop (h*d)) (by omega)
      rw [List.take_append_drop] at hs
      rw [hs,sub_self]
  unfold endpoint partialLayer
  simp_rw [he]
  rw [avg_sub,avg_take ht]

end MathFind.Bridge
end
end

section
 

noncomputable section
namespace MathFind.Bridge

open Ternary.Critical Ternary.Critical.Observation
open Finset Filter
open scoped Topology

theorem start_zero (j : ℕ) (x : ℤ) : partialLayer j 0 x = 0 := by
  simp [partialLayer,avg,score,ones]

def source (x : ℤ) : ℝ := 1/4 * ((if 3 ∣ 2*x-1 then (3:ℝ) else 0)-1)

theorem partial_base (k : ℕ) (x : ℤ) :
    partialLayer 0 (k+1) x = 3/4 * partialLayer 0 k (2*x) + source x := by
  simp only [partialLayer,avg,score_false,score_true_zero,avg_const,source]

theorem partial_step (j k : ℕ) (x : ℤ) :
    partialLayer (j+1) (k+1) x = 3/4 * partialLayer (j+1) k (2*x) +
      (if 3 ∣ 2*x-1 then 3/4 * partialLayer j k ((2*x-1)/3) else 0) := by
  by_cases h : 3 ∣ 2*x-1
  · simp only [partialLayer,avg,score_false,score_true_succ,h,ite_true,avg_mul]
    ring
  · simp [partialLayer,avg,score_false,score_true_succ,h,avg_const]

 
theorem readW_step (j : ℕ) (x : ℤ) :
    readW (j+1) x = 3/4 * readW (j+1) (2*x) +
      (if 3 ∣ 2*x-1 then 3/4 * readW j ((2*x-1)/3) else 0) := by
  by_cases hx : 3 ∣ x
  · have he : 3 ∣ 2*x := by omega
    have hf : ¬ 3 ∣ 2*x-1 := by omega
    simp [readW,hx,he,hf]
  have hd : ¬3 ∣ 2*x := by omega
  rw [readW_eq _ hx, W_recurrence_integer, readW_eq _ hd]
  simp only [double]
  congr 1
  unfold readW
  split_ifs <;> first | rfl | omega | simp

 
def level : ℕ → ℤ → ℝ
  | 0, x => 3/2 * readW 0 x - 1
  | j+1, x => 3/2 * (readW (j+1) x - readW j x)

theorem level_base (x : ℤ) :
    level 0 x = 3/4 * level 0 (2*x) + source x := by
  simp only [level,source,readW,W_zero]
  split_ifs <;> first | omega | norm_num

theorem level_step (j : ℕ) (x : ℤ) :
    level (j+1) x = 3/4 * level (j+1) (2*x) +
      (if 3 ∣ 2*x-1 then 3/4 * level j ((2*x-1)/3) else 0) := by
  cases j with
  | zero =>
    have hb := level_base x
    simp only [level,source] at hb
    rw [level,level,readW_step 0 x]
    simp only [level]
    split_ifs at * <;> linarith
  | succ j =>
    simp only [level]
    rw [readW_step (j+1) x,readW_step j x]
    split_ifs <;> ring

theorem readW_size (j : ℕ) (x : ℤ) : |readW j x| ≤ 2 * 6^j := by
  rw [abs_of_nonneg (Ternary.Critical.Observation.nonneg _ _)]
  unfold readW
  split
  next hx =>
    apply (W_nonneg j ⟨x,hx⟩).2.trans
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
      (by norm_num : (3:ℝ) ≤ 6) j
    linarith only [hp,show (0:ℝ) ≤ 6^j by positivity]
  next => positivity

theorem level_size (j : ℕ) (x : ℤ) : |level j x| ≤ 9 * 6^j := by
  cases j with
  | zero =>
    have ha := abs_le.mp (readW_size 0 x)
    rw [level,pow_zero]
    apply abs_le.mpr
    constructor <;> linarith
  | succ j =>
    have ha := abs_le.mp (readW_size j x)
    have hb := abs_le.mp (readW_size (j+1) x)
    rw [pow_succ] at hb
    rw [level,pow_succ]
    apply abs_le.mpr
    constructor <;> linarith [show (0:ℝ) ≤ 6^j by positivity]

 
theorem truncation (j k : ℕ) (x : ℤ) :
    |partialLayer j k x - level j x| ≤ 9*6^j * (7/8:ℝ)^k := by
  induction k generalizing j x with
  | zero => simpa only [start_zero,zero_sub,abs_neg,pow_zero,mul_one] using level_size j x
  | succ k ih =>
    cases j with
    | zero =>
      rw [partial_base,level_base x,pow_succ]
      have ha := abs_le.mp (ih 0 (2*x))
      apply abs_le.mpr
      constructor <;> linarith only [ha,show (0:ℝ) ≤ (7/8)^k by positivity]
    | succ j =>
      rw [partial_step,level_step j x,pow_succ (6:ℝ),pow_succ (7/8:ℝ)]
      have ha := abs_le.mp (ih (j+1) (2*x))
      have hb := abs_le.mp (ih j ((2*x-1)/3))
      rw [pow_succ] at ha
      split_ifs <;> apply abs_le.mpr <;> constructor <;>
        linarith only [ha,hb,show (0:ℝ) ≤ 6^j*(7/8)^k by positivity]

theorem tendsto_layer (j : ℕ) (x : ℤ) :
    Tendsto (fun k => partialLayer j k x) atTop (𝓝 (level j x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 7/8)
    (by norm_num)).const_mul ((9:ℝ)*6^j)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun k => norm_nonneg _
  · exact fun k => by simpa only [Real.norm_eq_abs] using truncation j k x

theorem endpoint_telescope (d j h : ℕ) (x : ℤ) :
    ∑ i ∈ range h, endpoint d j i x = partialLayer j (h*d) x := by
  simp_rw [endpoint_eq]
  simpa only [zero_mul,start_zero,sub_zero] using
    sum_range_sub (fun i => partialLayer j (i*d) x) h

theorem endpoint_series {d : ℕ} (hd : 0 < d) (j : ℕ) (x : ℤ) :
    Tendsto (fun h => ∑ i ∈ range h, endpoint d j i x) atTop (𝓝 (level j x)) := by
  simp_rw [endpoint_telescope]
  have ht : Tendsto (fun h : ℕ => h*d) atTop atTop :=
    tendsto_atTop_mono (fun h => Nat.le_mul_of_pos_right h hd) tendsto_id
  exact (tendsto_layer j x).comp ht

end MathFind.Bridge
end
end

section
 

noncomputable section
namespace MathFind.Bridge

open Ternary.Critical Ternary.Critical.Observation
open ApplegateLagarias
open Finset Filter
open scoped Topology


 
def StoppedSeries (d : ℕ) : Prop :=
  ∃ E : ℕ × ℕ → ℝ, Summable E ∧
    ∀ (j h : ℕ) (x : ℤ), x ≡ 1 [ZMOD 3] →
      |endpoint d (j+1) h x| ≤ E (j,h)

theorem level_bound {d : ℕ} (hd : 0 < d) {j : ℕ} {x : ℤ} {f : ℕ → ℝ}
    (hf : Summable f) (h : ∀ i, |endpoint d j i x| ≤ f i) :
    |level j x| ≤ ∑' i, f i := by
  apply le_of_tendsto (endpoint_series hd j x).abs
  apply Eventually.of_forall
  intro n
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans
    (hf.sum_le_tsum _ (fun i _ => (abs_nonneg _).trans (h i))))

theorem step_bound {d : ℕ} (hd : 0 < d) {j : ℕ} {x : ℤ} {f : ℕ → ℝ}
    (hf : Summable f) (h : ∀ i, |endpoint d (j+1) i x| ≤ f i) :
    |readW (j+1) x - readW j x| ≤ 2/3 * ∑' i, f i := by
  have hp := level_bound hd hf h
  rw [level,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)] at hp
  linarith only [hp]

def singleWeight : Unit → ℝ := fun _ => 1
def noShift : Unit → ℤ := fun _ => 0

theorem single_prob : Probability singleWeight :=
  ⟨fun _ => zero_le_one,hasSum_unique singleWeight⟩

theorem one_observation (n : ℕ) (x : ℤ) :
    Observation.average singleWeight noShift n x = readW n x := by
  unfold Observation.average
  rw [(hasSum_unique _).tsum_eq]
  simp [singleWeight,noShift]

 
theorem local_of_stopped {d : ℕ} (hd : 0 < d) (h : StoppedSeries d) :
    LocalSeries singleWeight noShift 1 1 := by
  obtain ⟨E,he,hE⟩ := h
  refine ⟨fun j => (2/3:ℝ) * ∑' i, E (j,i),he.prod.mul_left (2/3:ℝ),?_⟩
  intro j x hx
  rw [one_observation,one_observation]
  apply step_bound hd (he.prod_factor j)
  exact fun i => hE j i x (by simpa only [pow_one] using hx)

theorem relative_of_stopped {d : ℕ} (hd : 0 < d) (h : StoppedSeries d) :
    Summable Ternary.Critical.Sparse.B :=
  summable_of_localSeries single_prob (by decide : 1 ≤ (1:ℕ))
    (fun _ => by norm_num [noShift]) (local_of_stopped hd h)

theorem counts_of_stopped {d : ℕ} (hd : 0 < d) (h : StoppedSeries d) :
    ∃ c C : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
       c*(4/3:ℝ)^k ≤ (countStar k x : ℝ) ∧
       (countStar k x : ℝ) ≤ C*(4/3:ℝ)^k :=
  mean_iff_countStar.mp
    (Ternary.Critical.Sparse.mean_bounds_of_summable (relative_of_stopped hd h))

theorem periodic_count (k : ℕ) (x u : ℤ) :
    countStar k x = countStar k (x+3^(k+1)*u) := by
  simp only [countStar, ApplegateLagarias.step_eq, Ternary.IntegerTree.pruned_set,
    Set.ncard_coe_finset]
  exact (Ternary.IntegerTree.periodic k x u).2

theorem leaves_pos (k : ℕ) (x : ℤ) : 0 < leaves k x := by
  induction k generalizing x with
  | zero => simp [leaves]
  | succ k ih =>
    rw [leaves]
    exact Nat.add_pos_left (ih _) _

theorem half_period (k : ℕ) :
    ∃ x : ℤ, x % 3 = 1 ∧ 2*x = -1 + 3^(k+1) := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨x,_,hx⟩ := ih
    refine ⟨3*x+1,by omega,?_⟩
    rw [pow_succ (3:ℤ) (k+1)]
    linarith only [hx]

 
theorem extrema_strict (k : ℕ) :
    sInf (totals (k+1)) < sSup (totals (k+1)) := by
  obtain ⟨x,hx,hd⟩ := half_period k
  have hu : ¬3 ∣ x := by omega
  have he : countStar (k+1) x = countStar k (-1) := by
    rw [← leaves_eq _ _ hu,leaves]
    have h9 : ¬(x % 9 = 2 ∨ x % 9 = 8) := by omega
    rw [ite_eq_right h9, add_zero,leaves_eq _ _ (by omega), hd]
    simpa only [mul_one] using (periodic_count k (-1) 1).symm
  have hl : countStar k (-1) < countStar (k+1) (-1) := by
    rw [← leaves_eq _ _ (by decide), ← leaves_eq (k+1) _ (by decide)]
    rw [leaves.eq_2]
    simp only [show (-1:ℤ) % 9 = 8 by decide, or_true,ite_true,
      show (2*(-1:ℤ)-1)/3 = -1 by decide]
    exact Nat.lt_add_of_pos_left (leaves_pos _ _)
  obtain ⟨hmin,hmax⟩ := extrema_attained (k+1)
  have hlt : countStar (k+1) x < countStar (k+1) (-1) := by rw [he]; exact hl
  exact lt_of_le_of_lt (hmin.2 ⟨x,hu,rfl⟩)
    (lt_of_lt_of_le hlt (hmax.2 ⟨-1,by decide,rfl⟩))

 
theorem conjecture_prime_of_stopped {d : ℕ} (hd : 0 < d) (h : StoppedSeries d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      c*(4/3:ℝ)^k ≤ ((sInf (totals k) : ℕ) : ℝ) ∧
      sInf (totals k) < sSup (totals k) ∧
      ((sSup (totals k) : ℕ) : ℝ) ≤ C*(4/3:ℝ)^k := by
  obtain ⟨c,C,hc,hb⟩ := counts_of_stopped hd h
  have hC : 0 < C := by
    have h0 := hb 0 1 (by decide)
    rw [pow_zero,mul_one,mul_one] at h0
    exact hc.trans_le (h0.1.trans h0.2)
  refine ⟨c,C,hc,hC,?_⟩
  intro k hk
  obtain ⟨hl,hu⟩ := extrema_attained k
  obtain ⟨a,ha,he⟩ := hl.1
  obtain ⟨b,hb',hf⟩ := hu.1
  refine ⟨?_,?_,?_⟩
  · rw [← he]
    exact (hb k a ha).1
  · cases k with
    | zero => omega
    | succ j => exact extrema_strict j
  · rw [← hf]
    exact (hb k b hb').2

end MathFind.Bridge
end
end
