import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Interface
import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Scale

/- The upper part of the correction table samples only the plateau.
   At every square root of an integer the leading sine vanishes. -/
noncomputable section
open scoped Real
namespace Mesh.Repair.Rescue

open Mix

variable {κ C T : ℝ} {M f : ℝ → ℝ} {N m : ℕ}

theorem coef_global (hC : 0 < C) (hN : (N:ℝ) = T^2) (ha : Approx κ M T C f)
    (hm : 1 ≤ m) : |coef N (sampled f) m| ≤ C*T^4 := by
  have he := coef_bound (N := N) (sampled f) (by positivity : 0 ≤ C*T^2)
    (fun k hmk _ => ha.1 k (hm.trans hmk)) hm
  rw [hN] at he
  exact he.trans_eq (by ring)

theorem coef_plateau (κ : ℝ) (htame : Tame M) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 2 ≤ T → ∀ N : ℕ, (N:ℝ) = T^2 →
      ∀ f, Approx κ M T C f → ∀ m : ℕ, 1 ≤ m → (9*T/10)^2 ≤ (m:ℝ) →
        |coef N (sampled f) m| ≤ D/T^40 := by
  obtain ⟨D,hD,hd⟩ := plain_plateau κ htame hC
  refine ⟨D, hD, fun T hT N hN f ha m hm hl => ?_⟩
  have ht : 0 < T := by linarith
  have hsample (k : ℕ) (hmk : m ≤ k) (hk : k ≤ N) :
      |sampled f k| ≤ D/T^42 := by
    have hl' := hl.trans (show (m:ℝ) ≤ k by exact_mod_cast hmk)
    have hu := (show (k:ℝ) ≤ N by exact_mod_cast hk).trans_eq hN
    have hx : 9*T/10 ≤ Real.sqrt (k:ℝ) := Real.le_sqrt_of_sq_le hl'
    have hy : Real.sqrt (k:ℝ) ≤ T := Real.sqrt_le_iff.mpr ⟨ht.le,hu⟩
    have he := hd T hT f ha (Real.sqrt k) hx (by linarith)
    rw [Real.sq_sqrt (Nat.cast_nonneg k), mul_comm π, Real.sin_nat_mul_pi,
      mul_zero, sub_zero] at he
    exact he
  refine (coef_bound (sampled f) (by positivity : 0 ≤ D/T^42) hsample hm).trans_eq ?_
  rw [hN]
  field_simp

end Mesh.Repair.Rescue

end

/- The loss from dividing by the amplitude can be absorbed by half of
   the exponential decay of a distant corrector. -/
noncomputable section
open scoped Real
namespace Mesh.Repair.Rescue

open Slow

private lemma loss {T x c : ℝ} (hT : 1 ≤ T) (hx : T ≤ x) (hc : 0 < c) :
    Slow.dist T x ^ 2 ≤ 1/c + c*x/2 := by
  have hd : Slow.dist T x ^ 4 ≤ 2*x := by
    refine (pow_le_pow_left₀ (dist_nn hT x) (dist_le hT x) 4).trans ?_
    exact (pow_le_pow_right₀ (rad_one hT x) (by decide : 4 ≤ (8:ℕ))).trans
      (rad_cost hT (by linarith))
  have h := mul_le_mul_of_nonneg_left hd (sq_nonneg c)
  rw [← sub_le_iff_le_add, le_div_iff₀ hc]
  nlinarith [sq_nonneg (c * Slow.dist T x ^ 2 - 2)]

private lemma exp_ratio (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 1 ≤ T → T ≤ x →
      Real.exp (-c*x) / amp T x ≤ K / x^50 := by
  obtain ⟨D,hD,hd⟩ := rapid_decay (c/2) (by positivity) 13
  refine ⟨Real.exp (1/c)*D, by positivity, fun T x hT hx => ?_⟩
  have hx1 := hT.trans hx
  have hxp : 0 < x := by linarith
  have he : Real.exp (-c*x) / amp T x ≤ Real.exp (1/c) * Real.exp (-(c/2)*x) := by
    rw [amp, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
    linarith [loss hT hx hc]
  have hu := hd (Real.sqrt x) (Real.sqrt_nonneg _)
  rw [show 8*13 = 2*52 from rfl, pow_mul, Real.sq_sqrt hxp.le] at hu
  have hv : Real.exp (-(c/2)*x) * x^50 ≤ D :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide : 50 ≤ (52:ℕ)))
      (Real.exp_pos _).le).trans hu
  refine he.trans ?_
  rw [le_div_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le

theorem far_bound {b : ℕ → ℝ → ℝ} (hb : Correctors b) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 1 ≤ T → T ≤ x →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ 19/20*x^2 →
        |observe (b m) x / amp T x| ≤ K/x^50 := by
  obtain ⟨A,c,hA,hc,ha⟩ := hb.far (19/20) (by norm_num) (by norm_num)
  obtain ⟨K,hK,hk⟩ := exp_ratio c hc
  refine ⟨A*K, by positivity, fun T x hT hx m hm hm' => ?_⟩
  have hx1 := hT.trans hx
  have hu := ha m hm (x^2) (one_le_pow₀ hx1) hm'
  rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_sq (by linarith : 0 ≤ x)] at hu
  have he : |observe (b m) x| ≤ A * Real.exp (-c*x) := by
    rw [observe, abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact hu
  rw [abs_div, abs_of_pos (amp_pos T x)]
  refine (div_le_div_of_nonneg_right he (amp_pos T x).le).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hk T x hT hx) hA.le

end Mesh.Repair.Rescue

end

noncomputable section
open Finset
open scoped Real
namespace Mesh.Repair.Rescue

open Slow Mix

variable {b : ℕ → ℝ → ℝ} {κ C T x : ℝ} {M f : ℝ → ℝ} {N m : ℕ}

def entry (f : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (N : ℕ) (T x : ℝ) (m : ℕ) : ℝ :=
  coef N (sampled f) m * (observe (b m) x / amp T x)

lemma normalized (f : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (N : ℕ) (T x : ℝ) :
    observe (restore f b N) x / amp T x = observe f x / amp T x -
      ∑ m ∈ Icc 1 N, entry f b N T x m := by
  rw [normalize_restore, sub_div, sum_div]
  simp only [entry, mul_div_assoc]

private lemma circle_le (hT : 2 ≤ T) (hm : (m:ℝ) ≤ T^2) (hx : T^2+1/2 ≤ x^2) :
    circleCost m (x^2) ≤ 128*T^12 := by
  have h1 : (m:ℝ)+1 ≤ 2*T^2 := by nlinarith
  have h2 : 1/2 ≤ x^2 - m := by linarith
  have he : ((m:ℝ)+1)^6 ≤ (2*T^2)^6 := pow_le_pow_left₀ (by positivity) h1 6
  rw [circleCost, div_le_iff₀ (by linarith : 0 < x^2 - m)]
  refine he.trans ?_
  calc
    _ = 128*T^12 * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem entry_near (hb : Correctors b) (κ : ℝ) (htame : Tame M) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T → ∀ N : ℕ, (N:ℝ) = T^2 →
      ∀ f, Approx κ M T C f → ∀ x : ℝ, T ≤ x → T^2+1/2 ≤ x^2 → x ≤ 6*T/5 →
      ∀ m ∈ Icc 1 N, (9*T/10)^2 ≤ (m:ℝ) → |entry f b N T x m| ≤ K/T^22 := by
  obtain ⟨D,hD,hd⟩ := coef_plateau κ htame hC
  obtain ⟨A,hA,ha⟩ := observe_near hb
  refine ⟨D*A*128, by positivity, fun T hT N hN f hf x hx hv hu m hm hl => ?_⟩
  have ht : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
  have hm' := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans_eq hN
  have hflat : |x| ≤ 3*T/2 := by rw [abs_of_pos (by linarith : 0 < x)]; linarith
  have ho := (ha m hm1 x (by linarith)).trans
    (mul_le_mul_of_nonneg_left (circle_le hT hm' hv) hA.le)
  rw [entry, amp_flat ht hflat, div_one, abs_mul]
  refine (mul_le_mul (hd T hT N hN f hf m hm1 hl) ho (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = D*A*128/T^28 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ht (by decide : 22 ≤ (28:ℕ)))

theorem entry_far (hb : Correctors b) (κ : ℝ) (M : ℝ → ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T → ∀ N : ℕ, (N:ℝ) = T^2 →
      ∀ f, Approx κ M T C f → ∀ x : ℝ, T ≤ x →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ 19/20*x^2 → |entry f b N T x m| ≤ K/x^46 := by
  obtain ⟨K,hK,hk⟩ := far_bound hb
  refine ⟨C*K, mul_pos hC hK, fun T hT N hN f hf x hx m hm hl => ?_⟩
  have ht : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hx0 := ht0.trans_le hx
  have hc := (coef_global hC hN hf hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hx 4) hC.le)
  rw [entry, abs_mul]
  refine (mul_le_mul hc (hk T x ht hx m hm hl) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end Mesh.Repair.Rescue

end

/- Sum at most T squared entries. On the late interval every entry
   satisfies the far estimate, including the final index N. -/
noncomputable section
open Finset
namespace Mesh.Repair.Rescue

open Mix

private lemma table_bound {N : ℕ} {F : ℕ → ℝ} {D : ℝ}
    (h : ∀ m ∈ Icc 1 N, |F m| ≤ D) : |∑ m ∈ Icc 1 N, F m| ≤ (N:ℝ)*D := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  simp [Nat.card_Icc]

private lemma early_far {T x m : ℝ} (hT : 2 ≤ T) (hx : T ≤ x) (hm : m ≤ (9*T/10)^2) :
    m ≤ 19/20*x^2 := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ T) hx 2
  nlinarith [sq_nonneg T]

private lemma late_far {T x m : ℝ} (hT : 2 ≤ T) (hx : 21*T/20 ≤ x) (hm : m ≤ T^2) :
    m ≤ 19/20*x^2 := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ 21*T/20) hx 2
  nlinarith [sq_nonneg T]

theorem sum_estimates {b : ℕ → ℝ → ℝ} {M : ℝ → ℝ} {C : ℝ}
    (hb : Correctors b) (κ : ℝ) (htame : Tame M) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T → ∀ N : ℕ, (N:ℝ) = T^2 →
      ∀ f, Approx κ M T C f →
        (∀ x : ℝ, T ≤ x → T^2+1/2 ≤ x^2 → x ≤ 6*T/5 →
          |∑ m ∈ Icc 1 N, entry f b N T x m| ≤ K/T^20) ∧
        (∀ x : ℝ, 21*T/20 ≤ x →
          |∑ m ∈ Icc 1 N, entry f b N T x m| ≤ K/x^44) := by
  obtain ⟨A,hA,hn⟩ := entry_near hb κ htame hC
  obtain ⟨B,hB,hf⟩ := entry_far hb κ M hC
  refine ⟨A+B, by positivity, fun T hT N hN f ha => ?_⟩
  have ht : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hn' := hn T hT N hN f ha
  have hf' := hf T hT N hN f ha
  constructor
  · intro x hx hv hu
    have he (m : ℕ) (hm : m ∈ Icc 1 N) : |entry f b N T x m| ≤ (A+B)/T^22 := by
      rcases le_total ((9*T/10)^2) (m:ℝ) with hl | hl
      · exact (hn' x hx hv hu m hm hl).trans
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity))
      have hp : T^22 ≤ x^46 :=
        (pow_le_pow_right₀ ht (by decide : 22 ≤ (46:ℕ))).trans (pow_le_pow_left₀ ht0.le hx 46)
      refine (hf' x hx m (mem_Icc.mp hm).1 (early_far hT hx hl)).trans ?_
      exact (div_le_div_of_nonneg_left hB.le (by positivity) hp).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))
    refine (table_bound he).trans_eq ?_
    rw [hN]
    field_simp
  · intro x hx
    have htx : T ≤ x := by linarith
    have hxp := ht0.trans_le htx
    have he (m : ℕ) (hm : m ∈ Icc 1 N) : |entry f b N T x m| ≤ (A+B)/x^46 := by
      obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
      have hmt := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans_eq hN
      exact (hf' x htx m hm1 (late_far hT hx hmt)).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))
    refine (table_bound he).trans ?_
    rw [hN]
    calc
      _ ≤ x^2 * ((A+B)/x^46) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le htx 2) (by positivity)
      _ = _ := by field_simp

end Mesh.Repair.Rescue

end

noncomputable section
open scoped Real
namespace Mesh.Repair

open Slow Rescue

set_option maxRecDepth 8192 in
theorem supplied {b : ℕ → ℝ → ℝ} {κ : ℝ} {M : ℝ → ℝ}
    (hb : Correctors b) (hm : Mix.Tame M) (hc : Candidate κ M) : Supplied κ M := by
  obtain ⟨C,hC,ha⟩ := hc
  obtain ⟨D,hD,hd⟩ := plain_plateau κ hm hC
  obtain ⟨K,hK,hk⟩ := sum_estimates hb κ hm hC
  let L := C + (C+K)*2^92
  have hL : 0 < L := by unfold L; positivity
  refine ⟨D+K+L, add_pos (add_pos hD hK) hL, fun T N hT hN => ?_⟩
  obtain ⟨f,hf,hfa⟩ := ha T hT
  obtain ⟨hlow,hlate⟩ := hk T hT N hN f hfa
  have ht : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  refine ⟨restore f b N, restore_ker hb hf N, fun n hn hnN => restore_hit hb f hn hnN, ?_, ?_⟩
  · intro x hx hv hu
    have hflat : amp T x = 1 :=
      amp_flat ht (by rw [abs_of_pos (ht0.trans_le hx)]; linarith)
    have he := normalized f b N T x
    rw [hflat, div_one, div_one] at he
    rw [he, sub_right_comm]
    have hp := hd T hT f hfa x (by linarith) hu
    have hsmall := hp.trans (div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_right₀ ht (by decide : 20 ≤ (42:ℕ))))
    refine (abs_sub _ _).trans ((add_le_add hsmall (hlow x hx hv hu)).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hL.le) (by positivity)
  · intro x hx
    have htx : T ≤ x := by linarith
    have hs := div_pos (size_pos ht x) (base_pos ht)
    have he := hfa.2 x (by linarith)
    rw [normalized, sub_right_comm]
    refine (abs_sub _ _).trans ((add_le_add he (hlate x hx)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_pos hD hK).le) hs.le)
    have hgain := mul_le_mul_of_nonneg_left (gain_large ht htx) (add_pos hC hK).le
    unfold L
    simp only [div_eq_mul_inv] at hgain ⊢
    linarith only [hgain]

end Mesh.Repair

end
