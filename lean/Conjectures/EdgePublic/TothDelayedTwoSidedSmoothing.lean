import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Filter Real

namespace WindowSmoothing

noncomputable def scale (d : ℕ) (β : ℝ) :=
  if d = 3 then β ^ (-(1:ℝ)/4) else if d = 4 then β⁻¹ * log (2*β) else β ^ (1-(d:ℝ)/2)

noncomputable def cut (d : ℕ) (β : ℝ) :=
  if d = 3 then ⌊√β⌋₊ else ⌊β⌋₊

noncomputable def partialSum (s : ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.Icc 1 m, (j:ℝ)^(1-s)

theorem root_sum (m : ℕ) : partialSum (3/2) m ≤ 2*√(m:ℝ) := by
  unfold partialSum
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hn : 0 ≤ (n:ℝ) := by positivity
    have ht : 0 < √((n:ℝ)+1) := by positivity
    have hs : 1 ≤ 2 * (√((n:ℝ)+1) - √(n:ℝ)) * √((n:ℝ)+1) := by
      nlinarith [sq_sqrt hn, sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1 by positivity),
        sq_nonneg (√((n:ℝ)+1) - √(n:ℝ))]
    have hu : ((n:ℝ)+1)^(1-(3:ℝ)/2) ≤ 2 * (√((n:ℝ)+1) - √(n:ℝ)) := by
      rw [show (1:ℝ)-3/2 = -(1/2) by norm_num, rpow_neg (by positivity),
        ← sqrt_eq_rpow, ← one_div]
      exact (div_le_iff₀ ht).mpr hs
    linarith

theorem log_sum (m : ℕ) : partialSum 2 m ≤ 1 + log (m:ℝ) := by
  unfold partialSum
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    rw [show (1:ℝ)-2 = -1 by norm_num, rpow_neg_one]
    by_cases hn : n = 0
    · subst n
      simp
    have hp : 0 < (n:ℝ) := by positivity
    have hq : 0 < (n:ℝ)+1 := by positivity
    have h := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at h
    have eq : (n:ℝ)/((n:ℝ)+1) - 1 = -((n:ℝ)+1)⁻¹ := by field_simp; ring
    rw [eq] at h
    rw [show (1:ℝ)-2 = -1 by norm_num] at ih
    linarith

theorem cut_le {d : ℕ} {β : ℝ} (hb : 1 ≤ β) :
    1 ≤ cut d β ∧ (cut d β : ℝ) ≤ β := by
  unfold cut
  split
  · exact ⟨Nat.floor_pos.mpr (one_le_sqrt.mpr hb),
      (Nat.floor_le (sqrt_nonneg β)).trans (sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)⟩
  · exact ⟨Nat.floor_pos.mpr hb, Nat.floor_le (by linarith)⟩

theorem scale_bounds {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 1 ≤ β)
    (hl : 1 ≤ log (2*β)) :
    β^(1-(d:ℝ)/2) ≤ scale d β ∧
    (cut d β : ℝ)^(1-(d:ℝ)/2) ≤ (2:ℝ)^((d:ℝ)/2-1) * scale d β := by
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < β := by linarith
  let x := if d = 3 then √β else β
  have hx : 1 ≤ x := by unfold x; split; exact one_le_sqrt.mpr hb; exact hb
  have hn : (cut d β : ℝ) = (⌊x⌋₊ : ℝ) := by unfold cut x; split <;> rfl
  have hx' : x/2 ≤ (cut d β:ℝ) := by
    rw [hn]
    have hfloor : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hx : 1 ≤ ⌊x⌋₊)
    linarith [Nat.lt_floor_add_one x]
  have hscale : x^(1-(d:ℝ)/2) ≤ scale d β := by
    unfold x scale
    split
    · rw [sqrt_eq_rpow, ← rpow_mul hp.le]
      apply rpow_le_rpow_of_exponent_le hb
      subst d
      norm_num
    · split
      · subst d
        rw [show 1-((4:ℕ):ℝ)/2 = -1 by norm_num, rpow_neg_one]
        exact le_mul_of_one_le_right (by positivity) hl
      · exact le_rfl
  constructor
  · have hxβ : x ≤ β := by
      unfold x
      split
      · exact sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
      · exact le_rfl
    exact (rpow_le_rpow_of_nonpos (by linarith : 0 < x) hxβ (by linarith)).trans hscale
  · calc
      _ ≤ (x/2)^(1-(d:ℝ)/2) := rpow_le_rpow_of_nonpos (by linarith) hx' (by linarith)
      _ = (2:ℝ)^((d:ℝ)/2-1) * x^(1-(d:ℝ)/2) := by
        rw [div_rpow (by linarith : 0 ≤ x) (by norm_num),
          show (d:ℝ)/2-1 = -(1-(d:ℝ)/2) by ring, rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
end WindowSmoothing
namespace WindowSmoothing

theorem window_sum (d : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, 1 ≤ β → 1 ≤ log (2*β) →
      β^(1-(d:ℝ)/2) * partialSum ((d:ℝ)/2) (2*cut d β) ≤ M * scale d β := by
  by_cases h3 : d = 3
  · subst d
    refine ⟨4, by norm_num, ?_⟩
    intro β hb _
    have hp : 0 < β := by linarith
    have hcut : (↑(2 * cut 3 β : ℕ) : ℝ) ≤ 4 * √β := by
      simp only [cut, ite_true, Nat.cast_mul, Nat.cast_ofNat]
      linarith [Nat.floor_le (sqrt_nonneg β),sqrt_nonneg β]
    have hroot := (root_sum (2*cut 3 β)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hcut) (by norm_num : (0:ℝ) ≤ 2))
    have four : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), four, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hp.le] at hroot
    rw [show ((3:ℕ):ℝ) = 3 by norm_num]
    calc
      _ ≤ β^(1-(3:ℝ)/2) * (2 * (2 * β^((1/2:ℝ)*(1/2)))) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 4 * (β^(1-(3:ℝ)/2) * β^((1/2:ℝ)*(1/2))) := by ring
      _ = 4 * scale 3 β := by
        rw [← rpow_add hp,show (1:ℝ)-3/2+1/2*(1/2) = -1/4 by norm_num]
        rfl
  by_cases h4 : d = 4
  · subst d
    refine ⟨2, by norm_num, ?_⟩
    intro β hb hl
    have hn := cut_le (d := 4) hb
    have hm : 0 < (↑(2 * cut 4 β : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hn.1
    have hu : (↑(2 * cut 4 β : ℕ) : ℝ) ≤ 2*β := by
      push_cast
      linarith [hn.2]
    have hlog := (log_sum (2*cut 4 β)).trans (show
        1 + log (↑(2 * cut 4 β : ℕ) : ℝ) ≤ 2*log (2*β) by linarith [log_le_log hm hu])
    rw [show ((4:ℕ):ℝ)/2 = 2 by norm_num, show (1:ℝ)-2 = -1 by norm_num, rpow_neg_one]
    calc
      _ ≤ β⁻¹ * (2*log (2*β)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * scale 4 β := by change _ = 2 * (β⁻¹ * log (2*β)); ring
  have hd' : 4 < (d:ℝ) := by exact_mod_cast (by omega : 4 < d)
  let f : ℕ → ℝ := fun j => (j:ℝ)^(1-(d:ℝ)/2)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨|(∑' j, f j)| + 1, by positivity, ?_⟩
  intro β hb _
  have hp : 0 < β := by linarith
  have hsum : partialSum ((d:ℝ)/2) (2*cut d β) ≤ ∑' j, f j :=
    hf.sum_le_tsum _ (fun j _ => rpow_nonneg (by positivity) _)
  simp only [scale, h3, h4, ↓reduceIte]
  rw [mul_comm (|_| + 1)]
  exact mul_le_mul_of_nonneg_left
    (hsum.trans (by linarith [le_abs_self (∑' j, f j)])) (by positivity)

theorem exponential_decay (d : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β → 1 ≤ log (2*β) ∧ exp (-β^ξ) ≤ β^(-(d:ℝ)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d:ℝ)/ξ) 1 one_pos).comp
    (tendsto_rpow_atTop hξ)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨max b (exp 1 + 2), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith [exp_pos 1]) (le_max_right _ _)
  intro β hβ
  have hlarge := (max_le_iff.mp hβ).2
  have hpos : 0 < β := by linarith [exp_pos 1]
  constructor
  · exact (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  · have hh : (β^ξ)^((d:ℝ)/ξ)*exp (-1*β^ξ) < 1 := hb β (max_le_iff.mp hβ).1
    rw [← rpow_mul hpos.le, mul_div_cancel₀ _ hξ.ne', neg_one_mul] at hh
    rw [rpow_neg hpos.le, ← one_div]
    exact (le_div_iff₀' (by positivity : 0 < β^(d:ℝ))).mpr hh.le

end WindowSmoothing
namespace WindowSmoothing

theorem bad_bound (d : ℕ) (hd : 3 ≤ d) {β ξ : ℝ} (hb : 1 ≤ β)
    (he : exp (-β^ξ) ≤ β^(-(d:ℝ))) (j : ℕ) (hj : j ≤ 2 * cut d β) :
    ((j:ℝ)*β)^d * β^(-((d:ℝ)^2)) + exp (-β^ξ) ≤
      ((2:ℝ)^d + 1) * β^(-(d:ℝ)) := by
  have hβ : 0 < β := by linarith
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hj' : (j:ℝ) ≤ 2*β := by
    have t : (j:ℝ) ≤ ((2 * cut d β : ℕ):ℝ) := by exact_mod_cast hj
    push_cast at t
    linarith [(cut_le (d := d) hb).2]
  have hr : ((j:ℝ)*β)^d * β^(-((d:ℝ)^2)) ≤ (2:ℝ)^d * β^(-(d:ℝ)) := by
    calc
      _ ≤ (2*β*β)^d * β^(-((d:ℝ)^2)) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hj' hβ.le) d)
          (by positivity)
      _ = (2:ℝ)^d * β^(((d:ℝ)+d) + -((d:ℝ)^2)) := by
        rw [mul_pow,mul_pow,rpow_add hβ,rpow_add hβ,rpow_natCast]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hb
        (by nlinarith)) (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add hr he

theorem coupled_bound {K E L a t : ℝ} (_hK : 0 < K) (hE : 0 ≤ E) (ht : 0 ≤ t)
    (u : E ≤ K * (a + √t * √E)) (v : L ≤ K * (a + √t * √E)) :
    E + L + t ≤ 4*K*a + (2*K^2+1)*t := by
  have h : 2*K*(√t * √E) ≤ K^2*t+E := by
    have h' := sq_nonneg (K * √t - √E)
    rw [sub_sq, mul_pow, sq_sqrt ht, sq_sqrt hE] at h'
    linarith
  linarith

theorem kernel_sum (s β : ℝ) (hβ : 0 < β) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 (2*n), ((j:ℝ)*β)^(-s) * j * β^(1-s)) =
      β^(-s) * (β^(1-s) * partialSum s (2*n)) := by
  unfold partialSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  rw [Real.mul_rpow hj'.le hβ.le, show 1-s = -s+1 by ring,
    rpow_add_one hj'.ne',rpow_add_one hβ.ne']
  ring

theorem scale_product (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 1 ≤ β)
    (hl : 1 ≤ log (2*β)) :
    β * β^(-(d:ℝ)) ≤ β^(-((d:ℝ)/2)) * scale d β := by
  have hp : 0 < β := by linarith
  have h := (scale_bounds hd hb hl).1
  calc
    _ = β^(-((d:ℝ)/2)) * β^(1-(d:ℝ)/2) := by
      rw [← rpow_add hp, show -((d:ℝ)/2)+(1-d/2) = -(d:ℝ)+1 by ring,
        rpow_add_one hp.ne', mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
end WindowSmoothing

open WindowSmoothing

set_option maxHeartbeats 3000000 in

theorem Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ K ξ : ℝ, 0 < K → 0 < ξ → ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

let s := (d : ℝ)/2
let err := if d = 3 then β^(-(1:ℝ)/4) else
 if d = 4 then β⁻¹ * Real.log (2*β) else β^(1-s)

let n := if d = 3 then ⌊Real.sqrt β⌋₊ else ⌊β⌋₊
let bad := fun (j : ℕ) => ((j:ℝ)*β)^d * β^(-((d:ℝ)^2)) + Real.exp (-β^ξ)
let tail := β^(-s)*(n:ℝ)^(1-s)
∀ E L : ℝ, 0 ≤ E → 0 ≤ L →
 E ≤ K*(bad n + Real.sqrt tail * Real.sqrt E) →
 L ≤ K*(bad n + Real.sqrt tail * Real.sqrt E) →
 E + L + tail + (∑ j ∈ Finset.Icc 1 (2*n),
    (((j:ℝ)*β)^(-s) * j * β^(1-s) + bad j)) ≤ C*β^(-s)*err)) := by
  intro d hd K ξ hK hξ
  obtain ⟨M,hM,hwindow⟩ := window_sum d hd
  obtain ⟨b,hb,hdecay⟩ := exponential_decay d hξ
  let B := (2:ℝ)^d + 1
  let R := (2:ℝ)^((d:ℝ)/2 - 1)
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨4*K*B + (2*K^2+1)*R + M + 2*B,b,by positivity,hb,?_⟩
  intro β hβ s err n bad tail E L hE _ h1 h2
  have hb1 := hb.le.trans hβ
  have hp : 0 < β := by linarith
  obtain ⟨hl,he⟩ := hdecay β hβ
  have hn : (n:ℝ) ≤ β := (cut_le (d := d) hb1).2
  let T := β^(-s) * err
  have hprod : β * β^(-(d:ℝ)) ≤ T := scale_product d hd hb1 hl
  have hbad : ∀ j : ℕ, j ≤ 2*n → bad j ≤ B * β^(-(d:ℝ)) :=
    fun j hj => bad_bound d hd hb1 he j hj
  have ha : bad n ≤ B*T := by
    apply (hbad n (by omega)).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ β^(-(d:ℝ))) hb1).trans hprod
  have hsum : (∑ j ∈ Finset.Icc 1 (2*n), bad j) ≤ (2*B)*T := by
    calc
      _ ≤ ∑ _j ∈ Finset.Icc 1 (2*n), B * β^(-(d:ℝ)) :=
        Finset.sum_le_sum (fun j hj => hbad j (Finset.mem_Icc.mp hj).2)
      _ = (2*B) * ((n:ℝ) * β^(-(d:ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hn (by positivity)).trans hprod) (by positivity)
  have ht : tail ≤ R * T := by
    have hn' : (n:ℝ)^(1-s) ≤ R*err := (scale_bounds hd hb1 hl).2
    calc
      _ ≤ β^(-s) * (R*err) := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ = _ := by unfold T; ring
  have hmain :
      (∑ j ∈ Finset.Icc 1 (2*n), ((j:ℝ)*β)^(-s) * j * β^(1-s)) ≤ M*T := by
    rw [kernel_sum s β hp]
    have hw : β^(1-s) * partialSum s (2*n) ≤ M*err := hwindow β hb1 hl
    calc
      _ ≤ β^(-s) * (M*err) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by unfold T; ring
  have ht0 : 0 ≤ tail := by unfold tail; positivity
  have hEL := coupled_bound hK hE ht0 h1 h2
  rw [Finset.sum_add_distrib, mul_assoc _ (β^(-s)) err]
  change _ ≤ _ * T
  linarith only [hEL, hsum, hmain, mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ 4*K), mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 2*K^2+1)]
