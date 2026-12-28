import Mathlib
import Conjectures.TriangleLogSaving.Dq01

/-!
WL02. Write the intensity as a Laurent polynomial in the phase of 3,
while the phase of 2 is held fixed. The final sections show that a
logarithmic observation window controls its values on the entire circle.
For this step, choose a closest return q of log 3 / log 2 among the
first m iterates. In a block of length q there is at most one point
requiring the elementary exponential gap estimate. The other points
give a factorial gain by separation, so the total cost is exponential
in m, hence polynomial in N. This uses only elementary separation of integer powers.

The preceding sections prove stability with unrestricted heights.
They use the verified half-plane transfer from Dq01, interpolation
and multiplicative twists. For two generators, a single circle in the
second prime variable gives a lower bound along the whole chain of
periods of the first prime.
-/

noncomputable section
namespace Conjectures.TriangleLogSaving.WindowProof
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

/-! ### Amplitudes and the two-point determinant -/

def Prob (N : ℕ) (a : ℕ → ℝ) :=
  (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1

def signal (N : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) * Complex.exp (z * Real.log n)

def powerAt (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) : ℝ :=
  ‖signal N a ((b:ℂ)+Complex.I*y)‖^2

def mirror (N : ℕ) (a : ℕ → ℝ) (b : ℝ) (z : ℂ) : ℂ :=
  signal N a z * signal N a (2*(b:ℂ)-z)

theorem signal_conj : conj (signal N a z) = signal N a (conj z) := by
  simp only [signal,map_sum,map_mul,←Complex.exp_conj,Complex.conj_ofReal]

theorem mirror_line :
    mirror N a b ((b:ℂ)+Complex.I*y) = (powerAt N a b y : ℂ) := by
  unfold mirror powerAt
  have he : 2*(b:ℂ)-((b:ℂ)+Complex.I*y) = conj ((b:ℂ)+Complex.I*y) := by
    simp
    ring
  rw [he,←signal_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem signal_diff : Differentiable ℂ (signal N a) := by
  unfold signal
  fun_prop

theorem mirror_diff : Differentiable ℂ (mirror N a b) := by
  unfold mirror
  exact signal_diff.mul (signal_diff.comp (differentiable_const _ |>.sub differentiable_id))

theorem signal_zero (h : Prob N a) : signal N a 0 = 1 := by
  simpa [signal] using congrArg (fun r : ℝ => (r:ℂ)) h.2

section
def bands : Finset ℝ := {0, 1/2, Real.sqrt 2/2}

def Reads (N : ℕ) (a c : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ b ∈ bands, ∀ t : ℝ, |powerAt N a b t - powerAt N c b t| ≤ δ

def S (N : ℕ) (a c : ℕ → ℝ) (z : ℂ) := signal N a z + signal N c z

def R (N : ℕ) (a c : ℕ → ℝ) (z : ℂ) :=
  (signal N a z - signal N c z) / S N a c z

variable {δ K : ℝ} {w : ℂ}

lemma bands_nonneg (h : b ∈ bands) : 0 ≤ b := by
  simp only [bands, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> positivity

lemma strip_aux (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hb : b ∈ bands)
    (he : z+w = 2*(b:ℂ)) (hz : z.re ≤ 4) (hle : w.re ≤ z.re) :
    ‖signal N a z * signal N a w - signal N c z * signal N c w‖ ≤ (N:ℝ)^4 * δ := by
  have hre := congrArg Complex.re he
  simp at hre
  have h0 := bands_nonneg hb
  have hp := Bands.transfer (N := N) (a := a) (c := c) hN ha hc h0 (hr b hb)
    (z := z-b) (by simp; linarith)
  unfold Bands.D at hp
  rw [show (b:ℂ)+(z-b) = z by ring, show (b:ℂ)-(z-b) = w by linear_combination -he] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ hd)
  have he4 : Real.exp ((4:ℕ)*Real.log N) = (N:ℝ)^4 := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hN : 0 < (N:ℝ))]
  rw [← he4]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hN))
  norm_num
  linarith

lemma strip (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hb : b ∈ bands)
    (he : z+w = 2*(b:ℂ)) (hz : z.re ≤ 4) (hw : w.re ≤ 4) :
    ‖signal N a z * signal N a w - signal N c z * signal N c w‖ ≤ (N:ℝ)^4 * δ := by
  rcases le_total w.re z.re with h|h
  · exact strip_aux hN ha hc hd hr hb he hz h
  · rw [mul_comm (signal N a z),mul_comm (signal N c z)]
    exact strip_aux hN ha hc hd hr hb ((add_comm _ _).trans he) hw h
end

section
variable {δ K : ℝ} {w : ℂ}

def cost (N : ℕ) (K δ : ℝ) := 2 * (N:ℝ)^4 * δ * K^2

lemma reflect (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hb : b ∈ bands)
    (he : z+w = 2*(b:ℂ)) (hz : z.re ≤ 4) (hw : w.re ≤ 4)
    (lz : 1 ≤ K*‖S N a c z‖) (lw : 1 ≤ K*‖S N a c w‖) :
    ‖R N a c z + R N a c w‖ ≤ cost N K δ := by
  have nz : S N a c z ≠ 0 := by intro e; norm_num [e] at lz
  have nw : S N a c w ≠ 0 := by intro e; norm_num [e] at lw
  have eq : (R N a c z + R N a c w) * S N a c z * S N a c w =
      2 * (signal N a z * signal N a w - signal N c z * signal N c w) := by
    unfold R
    field_simp
    unfold S
    ring
  have h := strip hN ha hc hd hr hb he hz hw
  calc
    _ ≤ ‖R N a c z + R N a c w‖ * (K * ‖S N a c z‖) * (K * ‖S N a c w‖) :=
      (le_mul_of_one_le_right (norm_nonneg _) lz).trans
        (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (zero_le_one.trans lz)) lw)
    _ = ‖(R N a c z + R N a c w) * S N a c z * S N a c w‖ * K^2 := by
      simp only [norm_mul]
      ring
    _ ≤ _ := by
      rw [eq,norm_mul,Complex.norm_ofNat,cost, mul_assoc (2:ℝ) ((N:ℝ)^4) δ]
      gcongr
end

def walk : ℕ → ℝ
  | 0 => 0
  | k+1 => if walk k ≤ Real.sqrt 2 then walk k+1 else walk k - Real.sqrt 2

lemma rt_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  constructor <;> norm_num

lemma walk_mem (i : ℕ) : 0 ≤ walk i ∧ walk i ≤ 1 + Real.sqrt 2 := by
  induction i with
  | zero => rw [walk]; constructor <;> linarith [rt_bounds.1]
  | succ i ih =>
    rw [walk]
    split <;> constructor <;> linarith [rt_bounds.1]

lemma walk_repr {i j : ℕ} (h : i ≤ j) :
    ∃ m : ℕ, m ≤ j-i ∧ walk j - walk i = ((j-i:ℕ):ℝ) - (1+Real.sqrt 2)*m := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨0,by omega,by simp⟩
  | succ j hij ih =>
    obtain ⟨m,hm,he⟩ := ih
    rw [walk,show j+1-i = j-i+1 by omega, Nat.cast_add, Nat.cast_one]
    split
    · exact ⟨m,by omega,by linarith⟩
    · refine ⟨m+1,by omega,?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      linarith

lemma gap_nat {r m : ℕ} (h : 0 < r + m) :
    1 ≤ |(r:ℝ) - Real.sqrt 2 * m| * (2*((r:ℝ)+m)) := by
  have hp : Real.sqrt 2 * (m:ℝ) < r ∨ (r:ℝ) < Real.sqrt 2 * m := by
    apply lt_or_gt_of_ne
    intro he
    by_cases hm : m = 0
    · subst m
      have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      rw [Nat.cast_zero,mul_zero] at he
      exact hr.ne he
    apply irrational_sqrt_two.ne_rational r m
    push_cast
    exact (eq_div_iff (by positivity)).mpr he
  have hs : (Real.sqrt 2 * (m:ℝ))^2 = 2 * (m:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he : 1 ≤ |(r:ℝ)^2-2*(m:ℝ)^2| := by
    rcases hp with h1|h1
    · have ht : 2*m^2 < r^2 := by
        exact_mod_cast (show 2*(m:ℝ)^2 < (r:ℝ)^2 by rw [← hs]; gcongr)
      have hl : 2*(m:ℝ)^2+1 ≤ (r:ℝ)^2 := by exact_mod_cast Nat.succ_le_of_lt ht
      exact le_trans (by linarith : 1 ≤ (r:ℝ)^2-2*(m:ℝ)^2) (le_abs_self _)
    · have ht : r^2 < 2*m^2 := by
        exact_mod_cast (show (r:ℝ)^2 < 2*(m:ℝ)^2 by rw [← hs]; gcongr)
      have hl : (r:ℝ)^2+1 ≤ 2*(m:ℝ)^2 := by exact_mod_cast Nat.succ_le_of_lt ht
      exact le_trans (by linarith : 1 ≤ -((r:ℝ)^2-2*(m:ℝ)^2)) (neg_le_abs _)
  rw [← hs, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)+Real.sqrt 2*m), mul_comm] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right rt_bounds.2 (Nat.cast_nonneg (α := ℝ) m)]

lemma walk_sep {i j : ℕ} (h : i < j) :
    1 ≤ |walk j - walk i| * (2*((j-i:ℕ):ℝ)) := by
  obtain ⟨m,hm,he⟩ := walk_repr h.le
  have hg := gap_nat (r := j-i-m) (m := m) (by omega)
  rw [Nat.cast_sub hm,sub_add_cancel] at hg
  rw [he,show ((j-i:ℕ):ℝ)-(1+Real.sqrt 2)*m = ((j-i:ℕ):ℝ)-m-Real.sqrt 2*m by ring]
  exact hg

section
variable {δ K : ℝ}

def Safe (N : ℕ) (a c : ℕ → ℝ) (K : ℝ) (z : ℂ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 + Real.sqrt 2 →
    1 ≤ K*‖S N a c (z+x)‖ ∧ 1 ≤ K*‖S N a c (-(z+x))‖

lemma along (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hz : |z.re| ≤ 1)
    (hl : Safe N a c K z) (i : ℕ) :
    ‖R N a c (z + walk (i+1)) - R N a c (z + walk i)‖ ≤ 2 * cost N K δ := by
  obtain ⟨hlz,huz⟩ := abs_le.mp hz
  have f (j : ℕ) := hl (walk j) (walk_mem j).1 (walk_mem j).2
  have up (j : ℕ) : (z + walk j).re ≤ 4 := by
    simp only [add_re, ofReal_re]
    linarith [(walk_mem j).2,rt_bounds.2]
  have low (j : ℕ) : (-(z + (walk j : ℂ))).re ≤ 4 := by
    simp only [neg_re,add_re, ofReal_re]
    linarith [(walk_mem j).1]
  have zero (j : ℕ) := reflect hN ha hc hd hr (b := 0) (by simp [bands])
    (by simp) (up j) (low j) (f j).1 (f j).2
  have sub {u v w : ℂ} (h1 : ‖u+w‖ ≤ cost N K δ) (h2 : ‖v+w‖ ≤ cost N K δ) :
      ‖u-v‖ ≤ 2 * cost N K δ := by
    rw [show u-v = (u+w)-(v+w) by ring, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  by_cases hi : walk i ≤ Real.sqrt 2
  · apply sub _ (zero i)
    apply reflect hN ha hc hd hr (b := 1/2) (by simp [bands]) _ (up (i+1)) (low i)
      (f (i+1)).1 (f i).2
    rw [walk,ite_eq_left hi]
    push_cast
    ring
  · apply sub (zero (i+1))
    apply reflect hN ha hc hd hr (b := Real.sqrt 2/2) (by simp [bands]) _ (up i)
      (low (i+1)) (f i).1 (f (i+1)).2
    rw [walk,ite_eq_right hi]
    push_cast
    ring

lemma orbit (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hz : |z.re| ≤ 1)
    (hl : Safe N a c K z) (i : ℕ) :
    ‖R N a c (z + walk i) - R N a c z‖ ≤ i * (2 * cost N K δ) := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*_)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (R N a c (z + walk i)) _).trans
      (add_le_add (along hN ha hc hd hr hz hl i) ih)
end

section
variable {δ K : ℝ} {w : ℂ}

def det (N : ℕ) (a c : ℕ → ℝ) (z w : ℂ) : ℂ :=
  signal N a z * signal N c w - signal N c z * signal N a w

lemma det_identity (hz : S N a c z ≠ 0) (hw : S N a c w ≠ 0) :
    2 * det N a c z w = (R N a c z - R N a c w) * S N a c z * S N a c w := by
  unfold R
  field_simp
  unfold S det
  ring

lemma sig_upper (hN : 1 ≤ N) (ha : Prob N a) (hz : z.re ≤ 4) :
    ‖signal N a z‖ ≤ (N:ℝ)^4 := by
  refine (Bands.ampnorm (N := N) (a := a) ha z).trans ?_
  have he : Real.exp ((4:ℕ)*Real.log N) = (N:ℝ)^4 := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hN : 0 < (N:ℝ))]
  rw [← he]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by norm_num; exact hz) (Real.log_nonneg (by exact_mod_cast hN)))

lemma upper (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c) (hz : z.re ≤ 4) :
    ‖S N a c z‖ ≤ 2*(N:ℝ)^4 := by
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (sig_upper hN ha hz) (sig_upper hN hc hz))

lemma det_walk (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hz : |z.re| ≤ 1)
    (hl : Safe N a c K z) (i : ℕ) :
    ‖det N a c (z + walk i) z‖ ≤ 8 * i * (N:ℝ)^12 * K^2 * δ := by
  have hn (j : ℕ) : S N a c (z + walk j) ≠ 0 := by
    have hu := (hl (walk j) (walk_mem j).1 (walk_mem j).2).1
    intro he
    norm_num [he] at hu
  have hz0 : S N a c z ≠ 0 := by simpa [walk] using hn 0
  have hi : (z + walk i).re ≤ 4 := by
    simp only [add_re, ofReal_re]
    linarith [(walk_mem i).2, rt_bounds.2, (abs_le.mp hz).2]
  have h4 : z.re ≤ 4 := by linarith [(abs_le.mp hz).2]
  suffices 2 * ‖det N a c (z + walk i) z‖ ≤ 2 * (8 * i * (N:ℝ)^12 * K^2 * δ) by linarith
  calc
    _ = ‖(R N a c (z+walk i) - R N a c z) * S N a c (z+walk i) * S N a c z‖ := by
      rw [← det_identity (hn i) hz0,norm_mul,Complex.norm_ofNat]
    _ ≤ (i * (2 * cost N K δ)) * (2*(N:ℝ)^4) * (2*(N:ℝ)^4) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (orbit hN ha hc hd hr hz hl i) (upper hN ha hc hi)
        (norm_nonneg _) (by unfold cost; positivity)) (upper hN ha hc h4)
        (norm_nonneg _) (by unfold cost; positivity)
    _ = _ := by unfold cost; ring
end

/-! ### Interpolation from separated nodes by the maximum modulus principle -/

section
open Metric

lemma zero_decay {s : Finset ℂ} (hs : ∀ t ∈ s, ‖t‖ ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ t ∈ s, f t = 0)
    {M : ℝ} (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M)
    (hz : ‖z‖ ≤ 4) : ‖f z‖ * 2^s.card ≤ M := by
  induction s using Finset.induction_on generalizing f M with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0:ℂ) 20) isBounded_ball hf.diffContOnCl ?_ ?_
    · intro w hw
      exact hb w (by simpa [mem_sphere] using frontier_ball_subset_sphere hw)
    · apply subset_closure
      rw [mem_ball,dist_zero_right]
      linarith
  | @insert x s hx ih =>
    have hfx := h0 x (mem_insert_self _ _)
    have hx4 := hs x (mem_insert_self _ _)
    have hg : Differentiable ℂ (dslope f x) :=
      fun w => ((hf.analyticAt w).dslope x).differentiableAt
    have eq (w : ℂ) : (w-x) * dslope f x w = f w := by
      simpa only [smul_eq_mul,hfx,sub_zero] using sub_smul_dslope f x w
    have hgz (w : ℂ) (hw : w ∈ s) : dslope f x w = 0 := by
      have hwx : w ≠ x := fun e => hx (e ▸ hw)
      exact (mul_eq_zero.mp ((eq w).trans (h0 w (mem_insert_of_mem hw)))).resolve_left
        (sub_ne_zero.mpr hwx)
    have hgb (w : ℂ) (hw : ‖w‖ = 20) : ‖dslope f x w‖ ≤ M / 16 := by
      have hu := hb w hw
      rw [← eq w, norm_mul] at hu
      have hl : 16 ≤ ‖w-x‖ := by linarith [norm_sub_norm_le w x]
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm]
      exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hu
    have hi := ih (fun w hw => hs w (mem_insert_of_mem hw)) hg hgz hgb
    have ht : ‖z-x‖ ≤ 8 := by linarith [norm_sub_le z x]
    rw [← eq z,norm_mul,card_insert_of_notMem hx,pow_succ]
    calc
      _ ≤ 8 * ‖dslope f x z‖ * (2^s.card * 2) := by gcongr
      _ ≤ M := by linarith
end

def weight (s : Finset ℂ) (x : ℂ) := ∏ y ∈ s.erase x, ‖x-y‖

def interp (s : Finset ℂ) (f : ℂ → ℂ) (t : ℂ) :=
  ∑ x ∈ s, f x * ∏ y ∈ s.erase x, (t-y)/(x-y)

lemma interp_diff (s : Finset ℂ) (f : ℂ → ℂ) :
    Differentiable ℂ (interp s f) := by
  unfold interp
  fun_prop

lemma interp_mem {s : Finset ℂ} (f : ℂ → ℂ) (hz : z ∈ s) :
    interp s f z = f z := by
  unfold interp
  rw [sum_eq_single_of_mem z hz]
  · have he : (∏ y ∈ s.erase z, (z-y)/(z-y)) = 1 := by
      exact prod_eq_one fun y hy => div_self (sub_ne_zero.mpr (ne_of_mem_erase hy).symm)
    rw [he,mul_one]
  · intro x hx hne
    rw [prod_eq_zero (mem_erase.mpr ⟨hne.symm,hz⟩) (by simp),mul_zero]

lemma weight_pos (s : Finset ℂ) (x : ℂ) : 0 < weight s x := by
  exact prod_pos fun y hy => norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_erase hy).symm)

lemma interp_bound {s : Finset ℂ} (hs : ∀ t ∈ s, ‖t‖ ≤ 4)
    {f : ℂ → ℂ} {B : ℝ} (hb : ∀ x ∈ s, ‖f x‖ ≤ B * weight s x)
    (hz : ‖z‖ ≤ 20) : ‖interp s f z‖ ≤ s.card * B * 24^(s.card-1) := by
  unfold interp
  calc
    _ ≤ ∑ _x ∈ s, B * 24^(s.card-1) := by
      refine norm_sum_le_of_le _ fun x hx => ?_
      have hw := weight_pos s x
      have hB := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb x hx)) hw
      rw [norm_mul, norm_prod]
      simp_rw [norm_div]
      unfold weight at hw
      rw [prod_div_distrib,← mul_div_assoc,div_le_iff₀ hw]
      have ht : (∏ y ∈ s.erase x, ‖z-y‖) ≤ 24^(s.card-1) := by
        calc
          _ ≤ ∏ _y ∈ s.erase x, (24:ℝ) := by
            apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            intro y hy
            linarith [norm_sub_le z y, hs y (mem_of_mem_erase hy)]
          _ = _ := by rw [prod_const,card_erase_of_mem hx]
      rw [mul_right_comm B]
      exact mul_le_mul (hb x hx) ht (by positivity) (mul_nonneg hB hw.le)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

theorem small_values {s : Finset ℂ} (hs : ∀ t ∈ s, ‖t‖ ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M B : ℝ} (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M)
    (hu : ∀ x ∈ s, ‖f x‖ ≤ B * weight s x) (hz : ‖z‖ ≤ 4) :
    ‖f z‖ ≤ M / 2^s.card + 2 * (s.card * B * 24^(s.card-1)) := by
  let L : ℝ := s.card * B * 24^(s.card-1)
  have hc : ‖interp s f z‖ ≤ L := interp_bound hs hu (by linarith)
  have hL : 0 ≤ L := (norm_nonneg _).trans hc
  have h := zero_decay hs (hf.sub (interp_diff s f))
    (fun x hx => sub_eq_zero.mpr (interp_mem f hx).symm)
    (M := M + L) (fun t ht => (norm_sub_le _ _).trans (add_le_add (hb t ht) (interp_bound hs hu ht.le))) hz
  change ‖f z - interp s f z‖ * 2^s.card ≤ M + L at h
  have hp : (1:ℝ) ≤ 2^s.card := one_le_pow₀ (by norm_num)
  have h1 := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^s.card)).mpr h
  rw [add_div] at h1
  have h2 := div_le_self hL hp
  change ‖f z‖ ≤ M / 2^s.card + 2 * L
  linarith [norm_sub_norm_le (f z) (interp s f z)]

/-! ### A factorial lower bound on the product of spacings -/

def Spaced (s : Finset ℂ) (p : ℂ → ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |p x - p y|

lemma Spaced.mono {s t : Finset ℂ} {p : ℂ → ℝ} (h : Spaced s p) (ht : t ⊆ s) :
    Spaced t p := fun x hx y hy => h x (ht hx) y (ht hy)

lemma pack {s : Finset ℂ} {p : ℂ → ℝ} (hs : Spaced s p)
    {l u : ℝ} (hl : ∀ x ∈ s, l ≤ p x) (hu : ∀ x ∈ s, p x ≤ u)
    (hne : s.Nonempty) : (s.card:ℝ) ≤ u - l + 1 := by
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image p hne
    have hc : ((s.erase x).card:ℝ)+1 = s.card := by exact_mod_cast card_erase_add_one hx
    by_cases h : (s.erase x).Nonempty
    · have hstep : ∀ y ∈ s.erase x, l+1 ≤ p y := by
        intro y hy
        obtain ⟨hne',hy'⟩ := mem_erase.mp hy
        have h1 := hs y hy' x hx hne'
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin y hy'))] at h1
        linarith [hl x hx]
      have h2 := ih (s.erase x) (erase_ssubset hx) (hs.mono (erase_subset _ _))
        hstep (fun y hy => hu y (mem_of_mem_erase hy)) h
      linarith
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero] at hc
      linarith [hl x hx, hu x hx]

lemma gap_product {s : Finset ℂ} {p : ℂ → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (hp : ∀ w ∈ s, |p z - p w| ≤ D * ‖z-w‖)
    (hs : Spaced (insert z s) p) (hz : z ∉ s) :
    (s.card.factorial:ℝ) ≤ (2*D)^s.card * ∏ w ∈ s, ‖z-w‖ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨x,hx,hmax⟩ := s.exists_max_image (fun w => ‖z-w‖) h
    have hrad (w : ℂ) (hw : w ∈ insert z s) : |p z - p w| ≤ D * ‖z-x‖ := by
      rcases mem_insert.mp hw with rfl|hw'
      · rw [sub_self,abs_zero]; positivity
      exact (hp w hw').trans (mul_le_mul_of_nonneg_left (hmax w hw') hd)
    have hcount := pack hs (l := p z - D * ‖z-x‖) (u := p z + D * ‖z-x‖)
      (fun w hw => by linarith [(abs_le.mp (hrad w hw)).2])
      (fun w hw => by linarith [(abs_le.mp (hrad w hw)).1]) (insert_nonempty _ _)
    rw [card_insert_of_notMem hz,Nat.cast_succ] at hcount
    have htop : (s.card:ℝ) ≤ 2*D*‖z-x‖ := by linarith
    have hi := ih (s.erase x) (erase_ssubset hx)
      (fun w hw => hp w (mem_of_mem_erase hw))
      (hs.mono (insert_subset_insert z (erase_subset _ _))) (fun he => hz (mem_of_mem_erase he))
    have hh := mul_le_mul htop hi (by positivity) (by positivity)
    rw [← card_erase_add_one hx,Nat.factorial_succ,Nat.cast_mul,pow_succ,
        ← mul_prod_erase s (fun w => ‖z-w‖) hx]
    rw [card_erase_add_one hx]
    convert hh using 1; ring

lemma weight_lower {s : Finset ℂ} {p : ℂ → ℝ} (hs : Spaced s p)
    (hp : ∀ x ∈ s, ∀ y ∈ s, |p x - p y| ≤ (2*s.card:ℝ) * ‖x-y‖)
    (hz : z ∈ s) : 1 ≤ (12:ℝ)^s.card * weight s z := by
  let m := s.card-1
  have hh : Spaced (insert z (s.erase z)) p := by rwa [insert_erase hz]
  have hi := gap_product (D := (2*s.card:ℝ)) (by positivity)
    (fun w hw => hp z hz w (mem_of_mem_erase hw)) hh (notMem_erase _ _)
  rw [card_erase_of_mem hz] at hi
  change (m.factorial:ℝ) ≤ (2*(2*s.card:ℝ))^m * weight s z at hi
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨z,hz⟩
  have h1 : (s.card:ℝ)^m ≤ 3^s.card * m.factorial := by
    rw [← div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))]
    refine (Real.pow_div_factorial_le_exp _ hc.le m).trans ?_
    rw [show Real.exp (s.card:ℝ) = Real.exp 1 ^ s.card by simp]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h2 : (4:ℝ)^m ≤ 4^s.card := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hw := weight_pos s z
  apply le_of_mul_le_mul_left _ (pow_pos hc m)
  calc
    _ = (s.card:ℝ)^m := mul_one _
    _ ≤ 3^s.card * m.factorial := h1
    _ ≤ 3^s.card * ((2*(2*s.card:ℝ))^m * weight s z) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (s.card:ℝ)^m * (3^s.card * 4^m * weight s z) := by
      rw [show (2*(2*s.card:ℝ)) = 4*s.card by ring,mul_pow]
      ring
    _ ≤ (s.card:ℝ)^m * (3^s.card * 4^s.card * weight s z) := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

def nodes (n : ℕ) : Finset ℂ := (range n).image (fun i => (walk i : ℂ))

def horizontal (n : ℕ) (x : ℂ) : ℝ := 2*n*x.re

lemma walk_inj : Function.Injective (fun i => (walk i : ℂ)) := by
  have aux {i j : ℕ} (h : i < j) : (walk i : ℂ) ≠ walk j := by
    intro he
    have hh := walk_sep h
    rw [Complex.ofReal_inj.mp he,sub_self,abs_zero,zero_mul] at hh
    norm_num at hh
  intro i j h
  rcases lt_trichotomy i j with hi|hi|hi
  · exact False.elim (aux hi h)
  · exact hi
  · exact False.elim (aux hi h.symm)

lemma nodes_card (n : ℕ) : (nodes n).card = n := by
  rw [nodes,card_image_of_injective _ walk_inj,card_range]

lemma nodes_bound (n : ℕ) : ∀ t ∈ nodes n, ‖t‖ ≤ 4 := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (walk_mem i).1]
  linarith [(walk_mem i).2,rt_bounds.2]

lemma nodes_space (n : ℕ) : Spaced (nodes n) (horizontal n) := by
  have aux {i j : ℕ} (h : i < j) (hj : j < n) :
      1 ≤ |horizontal n (walk j) - horizontal n (walk i)| := by
    unfold horizontal
    rw [ofReal_re,ofReal_re,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2*n:ℝ)),mul_comm]
    refine (walk_sep h).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show j-i ≤ n by omega)) (by norm_num)
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy i j with h|h|h
  · rw [abs_sub_comm]; exact aux h (mem_range.mp hj)
  · subst j; contradiction
  · exact aux h (mem_range.mp hi)

lemma horizontal_le (n : ℕ) (x y : ℂ) :
    |horizontal n x - horizontal n y| ≤ (2*(nodes n).card:ℝ) * ‖x-y‖ := by
  rw [nodes_card,horizontal,horizontal,← mul_sub,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (2*n:ℝ)),← Complex.sub_re]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

lemma extend_disk {δ K M : ℝ} (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hz : |z.re| ≤ 1)
    (hl : Safe N a c K z) (n : ℕ)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖det N a c (z+t) z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 4) :
    ‖det N a c (z+w) z‖ ≤ M / 2^n +
      2 * (n * ((8 * n * (N:ℝ)^12 * K^2 * δ) * 12^n) * 24^(n-1)) := by
  let f := fun t => det N a c (z+t) z
  have hf : Differentiable ℂ f := by
    have da : Differentiable ℂ (signal N a) := signal_diff
    have dc : Differentiable ℂ (signal N c) := signal_diff
    unfold f det
    fun_prop
  have hu (x : ℂ) (hx : x ∈ nodes n) :
      ‖f x‖ ≤ ((8 * n * (N:ℝ)^12 * K^2 * δ) * 12^n) * weight (nodes n) x := by
    have h1 := weight_lower (nodes_space n) (fun u _ v _ => horizontal_le n u v) hx
    rw [nodes_card] at h1
    rw [mul_assoc (8 * n * (N:ℝ)^12 * K^2 * δ)]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine (det_walk hN ha hc hd hr hz hl i).trans ?_
    have hi' := (mem_range.mp hi).le
    gcongr
  simpa only [nodes_card] using small_values (nodes_bound n) hf hb hu hw

/-! ### Bounds proportional to the distance between the tables -/

def L (N : ℕ) (a c : ℕ → ℝ) : ℝ := ∑ n ∈ Icc 1 N, |a n-c n|

def F (N : ℕ) (a c : ℕ → ℝ) (z : ℂ) := signal N a z - signal N c z

lemma L_nonneg : 0 ≤ L N a c := sum_nonneg fun _ _ => abs_nonneg _

lemma term_bound {n k : ℕ} (hn : n ∈ Icc 1 N) (hz : z.re ≤ k) :
    ‖Complex.exp (z * Real.log n)‖ ≤ (N:ℝ)^k := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hl
  have hn2 : (n:ℝ) ≤ N := by exact_mod_cast hu
  rw [Complex.norm_exp,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have he : Real.exp (k*Real.log N) = (N:ℝ)^k := by
    rw [Real.exp_nat_mul,Real.exp_log (by linarith : 0 < (N:ℝ))]
  rw [← he]
  exact Real.exp_le_exp.mpr (mul_le_mul hz (Real.log_le_log (by linarith) hn2)
    (Real.log_nonneg hn1) (by positivity))

lemma signal_size {k : ℕ} (hz : z.re ≤ k) :
    ‖signal N a z‖ ≤ (∑ n ∈ Icc 1 N, |a n|) * (N:ℝ)^k := by
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun n hn => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (term_bound hn hz) (abs_nonneg _)

lemma F_size {k : ℕ} (hz : z.re ≤ k) :
    ‖F N a c z‖ ≤ L N a c * (N:ℝ)^k := by
  have he : F N a c z = signal N (fun n => a n-c n) z := by
    simp only [F,signal,ofReal_sub,sub_mul,sum_sub_distrib]
  rw [he]
  exact signal_size hz

lemma prob_size {k : ℕ} (ha : Prob N a) (hz : z.re ≤ k) :
    ‖signal N a z‖ ≤ (N:ℝ)^k := by
  refine (signal_size hz).trans_eq ?_
  have h : (∑ n ∈ Icc 1 N, |a n|) = 1 :=
    (sum_congr rfl fun n hn => abs_of_nonneg (ha.1 n hn)).trans ha.2
  rw [h,one_mul]

lemma S_size {k : ℕ} (ha : Prob N a) (hc : Prob N c) (hz : z.re ≤ k) :
    ‖S N a c z‖ ≤ 2*(N:ℝ)^k := by
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (prob_size ha hz) (prob_size hc hz))

/-! ### Interpolation on horizontal translates and the alternative of small amplitude -/

def vertical (n : ℕ) (u : ℂ) : ℝ := 2*n*u.im

def gain (n : ℕ) : ℝ := 2 * n * 12^n * 24^(n-1)

lemma gain_nonneg (n : ℕ) : 0 ≤ gain n := by unfold gain; positivity

lemma vertical_sep {n : ℕ} {u : ℕ → ℂ} {s : Finset ℕ}
    (hu : ∀ i ∈ s, vertical n (u i) = i) : Spaced (s.image u) (vertical n) := by
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [hu i hi,hu j hj]
  rcases lt_trichotomy i j with h|h|h
  · have h1 : (i:ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [neg_le_abs ((i:ℝ)-j)]
  · subst j; contradiction
  · have h1 : (j:ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [le_abs_self ((i:ℝ)-j)]

lemma vertical_small {n : ℕ} {u : ℕ → ℂ} {s : Finset ℕ} (hs : s.card = n)
    (hu : ∀ i ∈ s, vertical n (u i) = i)
    (hr : ∀ i ∈ s, ‖u i‖ ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M B : ℝ} (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M)
    (hp : 0 ≤ B) (hv : ∀ i ∈ s, ‖f (u i)‖ ≤ B) (hz : ‖z‖ ≤ 4) :
    ‖f z‖ ≤ M / 2^n + gain n * B := by
  have hc : (s.image u).card = n := by
    refine (card_image_iff.mpr ?_).trans hs
    intro i hi j hj he
    have hh := congrArg (vertical n) he
    rw [hu i hi,hu j hj] at hh
    exact_mod_cast hh
  have ht : ∀ t ∈ s.image u, ‖t‖ ≤ 4 := by
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr i hi
  have hd : ∀ x ∈ s.image u, ∀ y ∈ s.image u,
      |vertical n x - vertical n y| ≤ (2*(s.image u).card:ℝ) * ‖x-y‖ := by
    intro x _ y _
    rw [hc,vertical,vertical,← mul_sub,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (2*n:ℝ)),← Complex.sub_im]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
  have he : ∀ x ∈ s.image u, ‖f x‖ ≤ B * 12^n * weight (s.image u) x := by
    intro x hx
    have h1 := weight_lower (vertical_sep hu) hd hx
    rw [hc] at h1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mul_assoc]
    exact (hv i hi).trans (le_mul_of_one_le_right hp h1)
  have ht' := small_values ht hf hb he hz
  rw [hc] at ht'
  refine ht'.trans_eq ?_
  unfold gain
  ring

lemma det_small_S {k : ℕ} {w : ℂ} {B : ℝ} (hz : z.re ≤ k) (hw : w.re ≤ k)
    (hu : ‖S N a c z‖ ≤ B) (hv : ‖S N a c w‖ ≤ B) :
    ‖det N a c z w‖ ≤ L N a c * (N:ℝ)^k * B := by
  have he : 2 * det N a c z w = F N a c z * S N a c w - S N a c z * F N a c w := by
    unfold F S det
    ring
  have hl : 0 ≤ L N a c := L_nonneg
  have hb := (norm_nonneg _).trans hu
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ = ‖2 * det N a c z w‖ := by rw [norm_mul,Complex.norm_ofNat]
    _ ≤ ‖F N a c z * S N a c w‖ + ‖S N a c z * F N a c w‖ := by rw [he]; exact norm_sub_le _ _
    _ ≤ L N a c * (N:ℝ)^k * B + B * (L N a c * (N:ℝ)^k) := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (F_size hz) hv (norm_nonneg _) (by positivity))
        (mul_le_mul hu (F_size hw) (norm_nonneg _) hb)
    _ = _ := by ring

def outer (N : ℕ) (a c : ℕ → ℝ) := 2 * (N:ℝ)^48 * L N a c

lemma outer_nonneg : 0 ≤ outer N a c := by
  unfold outer
  exact mul_nonneg (by positivity) L_nonneg

lemma det_outer {w : ℂ} (ha : Prob N a) (hc : Prob N c)
    (hz : z.re ≤ 24) (hw : w.re ≤ 24) : ‖det N a c z w‖ ≤ outer N a c := by
  have h1 : z.re ≤ ((24:ℕ):ℝ) := by norm_num; assumption
  have h2 : w.re ≤ ((24:ℕ):ℝ) := by norm_num; assumption
  refine (det_small_S h1 h2 (S_size ha hc h1) (S_size ha hc h2)).trans_eq ?_
  unfold outer
  ring

lemma det_diff (N : ℕ) (a c : ℕ → ℝ) (z w : ℂ) :
    Differentiable ℂ (fun u => det N a c (z+u+w) (z+u)) := by
  have da : Differentiable ℂ (signal N a) := signal_diff
  have dc : Differentiable ℂ (signal N c) := signal_diff
  unfold det
  fun_prop

def level (n i : ℕ) : ℂ := Complex.I * ((i:ℝ) / (2*n:ℝ) : ℝ)

lemma level_re (n i : ℕ) : (level n i).re = 0 := by
  simp only [level,Complex.mul_re,Complex.I_re,ofReal_im,zero_mul,mul_zero,sub_zero]

lemma level_vert {n i : ℕ} (hi : i < 2*n) : vertical n (level n i) = i := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [vertical,level,Complex.mul_im,Complex.I_re,Complex.I_im,
    ofReal_re,ofReal_im,zero_mul,one_mul,zero_add]
  field_simp

lemma level_size {n i : ℕ} (hi : i < 2*n) : ‖level n i‖ ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [level,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hi.le

lemma split_levels (n : ℕ) (P : ℕ → Prop) :
    (∃ s : Finset ℕ, s.card = n ∧ ∀ i ∈ s, i < 2*n ∧ P i) ∨
    (∃ s : Finset ℕ, s.card = n ∧ ∀ i ∈ s, i < 2*n ∧ ¬ P i) := by
  have he := card_filter_add_card_filter_not (s := range (2*n)) P
  rw [card_range] at he
  by_cases h : n ≤ ((range (2*n)).filter P).card
  · obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
    exact Or.inl ⟨s,hc,fun i hi =>
      ⟨mem_range.mp (mem_filter.mp (hs hi)).1,(mem_filter.mp (hs hi)).2⟩⟩
  · have hh : n ≤ ((range (2*n)).filter fun i => ¬ P i).card := by omega
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hh
    exact Or.inr ⟨s,hc,fun i hi =>
      ⟨mem_range.mp (mem_filter.mp (hs hi)).1,(mem_filter.mp (hs hi)).2⟩⟩

lemma S_conj : ‖S N a c (conj z)‖ = ‖S N a c z‖ := by
  unfold S
  rw [← signal_conj,← signal_conj,← map_add,Complex.norm_conj]

lemma failure {K : ℝ} (hk : 0 < K) (hz : z.re = 0)
    (h : ¬ Safe N a c K z) :
    ∃ r : ℝ, |r| ≤ 3 ∧ ‖S N a c (z+r)‖ ≤ 1/K := by
  unfold Safe at h
  push Not at h
  obtain ⟨x,hx,h2,hbad⟩ := h
  have hx3 : |x| ≤ 3 := by rw [abs_of_nonneg hx]; linarith [rt_bounds.2]
  by_cases he : 1 ≤ K*‖S N a c (z+x)‖
  · have hs : conj (-(z+x)) = z + ((-x:ℝ):ℂ) := by
      apply Complex.ext <;> simp [hz]
    refine ⟨-x,by simpa using hx3,?_⟩
    rw [← hs,S_conj,le_div_iff₀ hk,mul_comm]
    exact (hbad he).le
  · refine ⟨x,hx3,?_⟩
    rw [le_div_iff₀ hk,mul_comm]
    exact (not_le.mp he).le

lemma bad_point {K : ℝ} (hk : 0 < K) (hz : z.re = 0) {n i : ℕ} (hi : i < 2*n)
    (h : ¬ Safe N a c K (z+level n i)) :
    ∃ u : ℂ, vertical n u = i ∧ ‖u‖ ≤ 4 ∧ ‖S N a c (z+u)‖ ≤ 1/K := by
  obtain ⟨r,hr,hv⟩ := failure hk (by rw [add_re,hz,level_re,zero_add]) h
  refine ⟨level n i + r, ?_, ?_, by rwa [← add_assoc]⟩
  · simpa only [vertical,add_im,ofReal_im,add_zero] using level_vert hi
  · have he : ‖(r:ℂ)‖ ≤ 3 := by rwa [Complex.norm_real,Real.norm_eq_abs]
    linarith [level_size hi,norm_add_le (level n i) (r:ℂ)]

def goodErr (N : ℕ) (a c : ℕ → ℝ) (K δ : ℝ) (m n : ℕ) : ℝ :=
  outer N a c / 2^n + gain n * (outer N a c / 2^m +
    gain m * (8 * m * (N:ℝ)^12 * K^2 * δ))

lemma goodErr_nonneg {δ : ℝ} (hd : 0 ≤ δ) {K : ℝ} {m n : ℕ} :
    0 ≤ goodErr N a c K δ m n := by
  have ho : 0 ≤ outer N a c := outer_nonneg
  have hm := gain_nonneg m
  have hn := gain_nonneg n
  unfold goodErr
  positivity

lemma good_case {δ K : ℝ} {w : ℂ} (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hz : z.re = 0)
    (hw : ‖w‖ ≤ 4) (m : ℕ) {n : ℕ} {s : Finset ℕ} (hs : s.card = n)
    (hl : ∀ i ∈ s, i < 2*n ∧ Safe N a c K (z + level n i)) :
    ‖det N a c (z+w) z‖ ≤ goodErr N a c K δ m n := by
  let f := fun u => det N a c (z+u+w) (z+u)
  have hb (t : ℂ) (ht : ‖t‖ = 20) : ‖f t‖ ≤ outer N a c := by
    apply det_outer ha hc
    · simp only [add_re,hz]
      linarith [Complex.re_le_norm t,Complex.re_le_norm w]
    · simp only [add_re,hz]
      linarith [Complex.re_le_norm t]
  let B := outer N a c / 2^m + gain m * (8 * m * (N:ℝ)^12 * K^2 * δ)
  have hv (i : ℕ) (hi : i ∈ s) : ‖f (level n i)‖ ≤ B := by
    have hu : (z+level n i).re = 0 := by rw [add_re,level_re,hz,zero_add]
    have ht (t : ℂ) (h : ‖t‖ = 20) :
        ‖det N a c (z+level n i+t) (z+level n i)‖ ≤ outer N a c := by
      apply det_outer ha hc
      · rw [add_re,hu]; linarith [Complex.re_le_norm t]
      · linarith
    refine (extend_disk hN ha hc hd hr (by simp [hu]) (hl i hi).2 m ht hw).trans_eq ?_
    unfold B gain
    ring
  have hp : 0 ≤ B := by
    have hm := gain_nonneg m
    have ho : 0 ≤ outer N a c := outer_nonneg
    unfold B
    positivity
  have ht := vertical_small (u := level n) hs
    (fun i hi => level_vert (hl i hi).1)
    (fun i hi => (level_size (hl i hi).1).trans (by norm_num))
    (det_diff N a c z w) hb hp hv (z := 0) (by simp)
  simpa only [add_zero,goodErr,B] using ht

def badErr (N : ℕ) (a c : ℕ → ℝ) (K : ℝ) (n : ℕ) : ℝ :=
  L N a c * (N:ℝ)^4 * (2*(N:ℝ)^20 / 2^n + gain n * (1/K))

lemma badErr_nonneg {K : ℝ} (hk : 0 < K) {n : ℕ} : 0 ≤ badErr N a c K n := by
  have hn := gain_nonneg n
  have hl : 0 ≤ L N a c := L_nonneg
  unfold badErr
  positivity

lemma bad_case {K : ℝ} {w : ℂ} (ha : Prob N a) (hc : Prob N c)
    (hk : 0 < K) (hz : z.re = 0)
    (hw : ‖w‖ ≤ 4) {n : ℕ} {s : Finset ℕ} (hs : s.card = n)
    (hl : ∀ i ∈ s, i < 2*n ∧ ¬ Safe N a c K (z + level n i)) :
    ‖det N a c (z+w) z‖ ≤ badErr N a c K n := by
  have he (i : ℕ) (hi : i ∈ s) := bad_point hk hz (hl i hi).1 (hl i hi).2
  choose! u hu hr hv using he
  let f := fun t => S N a c (z+t)
  have hf : Differentiable ℂ f := by
    have da : Differentiable ℂ (signal N a) := signal_diff
    have dc : Differentiable ℂ (signal N c) := signal_diff
    unfold f S
    fun_prop
  have hb (t : ℂ) (ht : ‖t‖ = 20) : ‖f t‖ ≤ 2*(N:ℝ)^20 := by
    apply S_size ha hc
    rw [add_re,hz,zero_add]
    norm_num
    linarith [Complex.re_le_norm t]
  have h1 := vertical_small hs hu hr hf hb (by positivity) hv hw
  have h2 := vertical_small hs hu hr hf hb (by positivity) hv (z := 0) (by simp)
  have hrw : (z+w).re ≤ ((4:ℕ):ℝ) := by
    rw [add_re,hz,zero_add]
    norm_num
    exact (Complex.re_le_norm w).trans hw
  have hrz : z.re ≤ ((4:ℕ):ℝ) := by rw [hz]; positivity
  exact det_small_S hrw hrz h1 (by simpa only [f,add_zero] using h2)

lemma det_cases {δ K : ℝ} {w : ℂ} (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hk : 0 < K) (hz : z.re = 0)
    (hw : ‖w‖ ≤ 4) (m n : ℕ) :
    ‖det N a c (z+w) z‖ ≤ goodErr N a c K δ m n ∨
    ‖det N a c (z+w) z‖ ≤ badErr N a c K n := by
  rcases split_levels n (fun i => Safe N a c K (z + level n i)) with
    ⟨s,hs,hl⟩|⟨s,hs,hl⟩
  · exact Or.inl (good_case hN ha hc hd hr hz hw m hs hl)
  · exact Or.inr (bad_case ha hc hk hz hw hs hl)

/-! ### Numerical bounds for the two interpolation errors -/

lemma cast_le_pow (n : ℕ) : (n:ℝ) ≤ 2^n := by exact_mod_cast n.lt_two_pow_self.le

lemma gain_le_pow (n : ℕ) : gain n ≤ ((2:ℝ)^n)^11 := by
  by_cases hn : n = 0
  · simp [hn,gain]
  have h2 : (2:ℝ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ n)
  have h3 : (12:ℝ)^n ≤ (2^n)^4 := by
    rw [← pow_mul,mul_comm n, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 : (24:ℝ)^(n-1) ≤ (2^n)^5 := by
    rw [← pow_mul,mul_comm n,pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 24) (Nat.sub_le n 1)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  unfold gain
  calc
    _ ≤ 2^n * 2^n * ((2:ℝ)^n)^4 * (2^n)^5 := by
      exact mul_le_mul (mul_le_mul (mul_le_mul h2 (cast_le_pow n) (by positivity)
        (by positivity)) h3 (by positivity) (by positivity)) h4 (by positivity) (by positivity)
    _ = _ := by ring

lemma scale_exists (hN : 2 ≤ N) (d : ℕ) :
    ∃ n : ℕ, (N:ℝ)^(d+2) ≤ 2^n ∧ (2:ℝ)^n ≤ (N:ℝ)^(d+3) := by
  let k := N^(d+2)
  have hk : 1 < k := one_lt_pow₀ (show 1 < N by omega) (by omega)
  let n := Nat.clog 2 k
  have hn : 0 < n := Nat.clog_pos (by decide) hk
  have hl : k ≤ 2^n := Nat.le_pow_clog (by decide) k
  have hu : 2^(n-1) < k := Nat.pow_pred_clog_lt_self 2 hk
  have hh : 2^n ≤ N^(d+3) := by
    calc
      _ = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
      _ ≤ k * N := Nat.mul_le_mul hu.le hN
      _ = _ := (pow_succ N (d+2)).symm
  exact ⟨n,by unfold k at hl; exact_mod_cast hl,by exact_mod_cast hh⟩

section
variable {T δ : ℝ} {m n : ℕ}

lemma good_bound (hd : 0 ≤ δ) (et : (2:ℝ)^n = T) (em : (2:ℝ)^m = T^12) :
    goodErr N a c (T^12) δ m n ≤
      4 * (N:ℝ)^48 * L N a c / T + 8 * (N:ℝ)^12 * T^179 * δ := by
  have ht : 0 < T := by rw [← et]; positivity
  have hg := gain_le_pow n
  have hj := gain_le_pow m
  have hm := cast_le_pow m
  rw [et] at hg
  rw [em] at hj hm
  have ho : 0 ≤ outer N a c := outer_nonneg
  have hp := gain_nonneg m
  unfold goodErr
  rw [em,et]
  calc
    _ ≤ outer N a c / T + T^11 * (outer N a c / T^12 +
        (T^12)^11 * (8 * T^12 * (N:ℝ)^12 * (T^12)^2 * δ)) := by gcongr
    _ = _ := by
      rw [mul_add,show T^11 * (outer N a c / T^12) = outer N a c / T by field_simp]
      unfold outer
      ring

lemma bad_bound (hN : 1 ≤ N) (et : (2:ℝ)^n = T) :
    badErr N a c (T^12) n ≤ 4 * (N:ℝ)^48 * L N a c / T := by
  have ht : 0 < T := by rw [← et]; positivity
  have hg := gain_le_pow n
  rw [et] at hg
  have hl : 0 ≤ L N a c := L_nonneg
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold badErr
  rw [et]
  calc
    _ ≤ L N a c * (N:ℝ)^4 * (2*(N:ℝ)^20 / T + T^11 * (1/T^12)) := by gcongr
    _ = (2 * (N:ℝ)^24 + (N:ℝ)^4) * L N a c / T := by
      rw [show T^11 * (1/T^12) = 1/T by field_simp]
      ring
    _ ≤ _ := by
      have hh : 2 * (N:ℝ)^24 + (N:ℝ)^4 ≤ 4 * (N:ℝ)^48 := by
        linarith [pow_le_pow_right₀ hn (by decide : 24 ≤ 48),
          pow_le_pow_right₀ hn (by decide : 4 ≤ 48), pow_nonneg (by positivity : 0 ≤ (N:ℝ)) 48]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hl) ht.le
end

def exponent (d : ℕ) := 15 + (d+48+3)*179

theorem det_local {δ : ℝ} {w : ℂ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (hz : z.re = 0)
    (hw : ‖w‖ ≤ 4) (d : ℕ) :
    ‖det N a c (z+w) z‖ ≤ L N a c / (N:ℝ)^d + (N:ℝ)^exponent d * δ := by
  obtain ⟨n,hl,hu⟩ := scale_exists hN (d+48)
  let T := (2:ℝ)^n
  have ht : 0 < T := by unfold T; positivity
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0:ℝ) < N := by linarith
  have h1 : 1 ≤ N := by omega
  have hl' : 4 * (N:ℝ)^48 * L N a c / T ≤ L N a c / (N:ℝ)^d := by
    rw [div_le_div_iff₀ ht (by positivity)]
    calc
      _ = L N a c * ((N:ℝ)^(d+48) * 4) := by rw [pow_add]; ring
      _ ≤ L N a c * ((N:ℝ)^(d+48) * (N:ℝ)^2) := by
        have h4 : 4 ≤ (N:ℝ)^2 := by nlinarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) L_nonneg
      _ ≤ _ := by rw [← pow_add]; exact mul_le_mul_of_nonneg_left hl L_nonneg
  have hu' : 8 * (N:ℝ)^12 * T^179 * δ ≤ (N:ℝ)^exponent d * δ := by
    have h8 : 8 ≤ (N:ℝ)^3 := by
      exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hn _)
    have htu : T ≤ (N:ℝ)^(d+48+3) := hu
    calc
      _ ≤ (N:ℝ)^3 * (N:ℝ)^12 * ((N:ℝ)^(d+48+3))^179 * δ := by gcongr
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; rfl
  rcases det_cases h1 ha hc hd hr (pow_pos ht 12) hz hw (n*12) n with hg|hb
  · have hm : (2:ℝ)^(n*12) = T^12 := pow_mul _ _ _
    exact hg.trans ((good_bound hd (n := n) (T := T) rfl hm).trans (add_le_add hl' hu'))
  · exact hb.trans ((bad_bound h1 (n := n) (T := T) rfl).trans
      (hl'.trans (le_add_of_nonneg_right (by positivity))))

/-! ### Extraction of a single frequency by finite translations -/

section
def phase (r t : ℝ) : ℂ := Complex.exp ((t:ℂ) * I * r)

lemma phase_add (r t u : ℝ) : phase r (t+u) = phase r t * phase r u := by
  simp only [phase,ofReal_add,add_mul,Complex.exp_add]

lemma phase_sub (r s t : ℝ) : phase (r-s) t = phase r t * phase (-s) t := by
  simp only [phase,sub_eq_add_neg,ofReal_add,mul_add,Complex.exp_add]

lemma phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

lemma phase_norm (r t : ℝ) : ‖phase r t‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

lemma phase_flip {r : ℝ} (h : r ≠ 0) : phase r (Real.pi/r) = -1 := by
  unfold phase
  rw [Complex.ofReal_div,show (Real.pi:ℂ) / r * I * r = Real.pi * I by
      have hr : (r:ℂ) ≠ 0 := by exact_mod_cast h
      field_simp,Complex.exp_pi_mul_I]

variable {α : Type*}

def wave (t : Finset α) (r : α → ℝ) (u : α → ℂ) (x : ℝ) :=
  ∑ i ∈ t, u i * phase (r i) x

lemma wave_add (t : Finset α) (r : α → ℝ) (u : α → ℂ) (x y : ℝ) :
    wave t r (fun i => u i * (1 + phase (r i) y)/2) x =
      (wave t r u x + wave t r u (x+y))/2 := by
  unfold wave
  rw [← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [phase_add]
  ring

lemma wave_average {t : Finset α} {r : α → ℝ} {u : α → ℂ} {M : ℝ}
    (h : ∀ x : ℝ, ‖wave t r u x‖ ≤ M) (y x : ℝ) :
    ‖wave t r (fun i => u i * (1 + phase (r i) y)/2) x‖ ≤ M := by
  rw [wave_add,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (norm_add_le _ _).trans ((add_le_add (h x) (h (x+y))).trans_eq (by ring))
end

section
variable {α : Type*} {t : Finset α} {r : α → ℝ} {u : α → ℂ} {M : ℝ}

lemma wave_zero_aux (h : ∀ x : ℝ, ‖wave t r u x‖ ≤ M)
    (s : Finset ℝ) (hz : 0 ∉ s)
    (hs : ∀ i ∈ t, r i ≠ 0 → r i ∉ s → u i = 0) :
    ‖∑ i ∈ t with r i = 0, u i‖ ≤ M := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have he : (∑ i ∈ t with r i = 0, u i) = wave t r u 0 := by
      rw [wave,sum_filter]
      refine sum_congr rfl fun i hi => ?_
      by_cases h0 : r i = 0
      · simp [h0,phase_zero]
      · simp [h0,hs i hi h0 (notMem_empty _)]
    rw [he]; exact h 0
  | @insert x s _hx ih =>
    have hx0 : x ≠ 0 := fun e => hz (by rw [e]; exact mem_insert_self _ _)
    let v := fun i => u i * (1 + phase (r i) (Real.pi/x))/2
    have hh : ∀ i ∈ t, r i ≠ 0 → r i ∉ s → v i = 0 := by
      intro i hi h0 hn
      by_cases he : r i = x
      · simp [v,he,phase_flip hx0]
      · have hi0 := hs i hi h0 (by simp [he,hn])
        simp [v,hi0]
    have he : (∑ i ∈ t with r i = 0, u i) = ∑ i ∈ t with r i = 0, v i := by
      refine sum_congr rfl fun i hi => ?_
      unfold v
      rw [(mem_filter.mp hi).2,phase_zero]
      ring
    rw [he]
    exact ih (wave_average h _) (fun h0 => hz (mem_insert_of_mem h0)) hh

lemma wave_coeff (h : ∀ x : ℝ, ‖wave t r u x‖ ≤ M) (b : ℝ) :
    ‖∑ i ∈ t with r i = b, u i‖ ≤ M := by
  let q := fun i => r i - b
  have hh (x : ℝ) : ‖wave t q u x‖ ≤ M := by
    have he : wave t q u x = wave t r u x * phase (-b) x := by
      simp only [wave,q,phase_sub,sum_mul,mul_assoc]
    rw [he,norm_mul,phase_norm,mul_one]
    exact h x
  have hs : ∀ i ∈ t, q i ≠ 0 → q i ∉ (t.image q).erase 0 → u i = 0 := by
    intro i hi h0 hn
    exact False.elim (hn (mem_erase.mpr ⟨h0,mem_image_of_mem q hi⟩))
  simpa only [q,sub_eq_zero] using wave_zero_aux hh _ (notMem_erase _ _) hs
end

/-! ### Grouping the determinant by products of indices -/

def pairs (N : ℕ) := Icc 1 N ×ˢ Icc 1 N

def freq (p : ℕ × ℕ) := Real.log p.1 + Real.log p.2

def cross (a c : ℕ → ℝ) (p : ℕ × ℕ) := a p.1 * c p.2 - c p.1 * a p.2

def coeff (a c : ℕ → ℝ) (w : ℂ) (p : ℕ × ℕ) : ℂ :=
  (cross a c p : ℂ) * Complex.exp (w * Real.log p.1)

lemma pair_wave (w : ℂ) (y : ℝ) :
    det N a c ((y:ℂ)*I+w) ((y:ℂ)*I) =
      wave (pairs N) freq (coeff a c w) y := by
  unfold det signal wave pairs
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib,Finset.sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [coeff,cross,phase,freq,ofReal_sub,ofReal_mul,ofReal_add,add_mul,mul_add,
    Complex.exp_add]
  ring

lemma freq_log {p : ℕ × ℕ} (h : p ∈ pairs N) :
    freq p = Real.log ((p.1*p.2:ℕ):ℝ) := by
  obtain ⟨h1,h2⟩ := mem_product.mp h
  have ha : (0:ℝ) < p.1 := by exact_mod_cast (mem_Icc.mp h1).1
  have hb : (0:ℝ) < p.2 := by exact_mod_cast (mem_Icc.mp h2).1
  rw [freq,Nat.cast_mul, Real.log_mul ha.ne' hb.ne']

lemma freq_eq {p : ℕ × ℕ} {k : ℕ} (h : p ∈ pairs N) (hk : 0 < k) :
    freq p = Real.log k ↔ p.1*p.2 = k := by
  rw [freq_log h]
  obtain ⟨h1,h2⟩ := mem_product.mp h
  have ha : 0 < p.1 := (mem_Icc.mp h1).1
  have hb : 0 < p.2 := (mem_Icc.mp h2).1
  rw [Real.log_injOn_pos.eq_iff (by exact_mod_cast (Nat.mul_pos ha hb) : (0:ℝ) < ((p.1*p.2:ℕ):ℝ))
    (by exact_mod_cast hk : (0:ℝ) < k)]
  exact Nat.cast_inj

def fiber (N k : ℕ) := (pairs N).filter (fun p => p.1*p.2 = k)

def moment (N : ℕ) (a c : ℕ → ℝ) (k : ℕ) (w : ℂ) :=
  ∑ p ∈ fiber N k, coeff a c w p

def error (N : ℕ) (a c : ℕ → ℝ) (δ : ℝ) (d : ℕ) :=
  L N a c / (N:ℝ)^d + (N:ℝ)^exponent d * δ

lemma error_nonneg {δ : ℝ} (hd : 0 ≤ δ) {d : ℕ} : 0 ≤ error N a c δ d := by
  have hl : 0 ≤ L N a c := L_nonneg
  unfold error
  positivity

def finalExp (r : ℕ) := r + exponent (r+1)

lemma absorb {δ : ℝ} (hN : 2 ≤ N) (r : ℕ)
    (h : L N a c ≤ (N:ℝ)^r * error N a c δ (r+1)) :
    L N a c ≤ 2 * (N:ℝ)^finalExp r * δ := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hl : 0 ≤ L N a c := L_nonneg
  have he : (N:ℝ)^r * (L N a c / (N:ℝ)^(r+1)) = L N a c / N := by
    rw [pow_succ]
    field_simp
  have hh : L N a c / N ≤ L N a c / 2 := div_le_div_of_nonneg_left hl (by norm_num) hn
  rw [error,mul_add,he,← mul_assoc,← pow_add] at h
  unfold finalExp
  linarith

/-! ### Finite Vandermonde inversion -/

section
variable {α : Type*}

def samples (s : Finset α) (c x : α → ℂ) (j : ℕ) :=
  ∑ i ∈ s, c i * x i ^ j

lemma samples_step (s : Finset α) (c x : α → ℂ) (j : ℕ) (u : ℂ) :
    samples s (fun i => c i * (x i - u)) x j =
      samples s c x (j+1) - u * samples s c x j := by
  unfold samples
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring
end

lemma exp_gap {x y : ℝ} (_h : x ≤ y) :
    Real.exp y - Real.exp x ≤ Real.exp y * (y-x) ∧
    Real.exp x * (y-x) ≤ Real.exp y - Real.exp x := by
  constructor
  · have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
    rw [← Real.exp_add,add_sub_cancel] at hh
    linarith
  · have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,add_sub_cancel] at hh
    linarith

/-! ### Division on a circle with a uniform lower bound -/

def radial (n : ℕ) (u : ℂ) : ℝ := 2*n*‖u‖

lemma radial_sep {n : ℕ} {u : ℕ → ℂ} {s : Finset ℕ}
    (hu : ∀ i ∈ s, radial n (u i) = i) : Spaced (s.image u) (radial n) := by
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [hu i hi,hu j hj]
  rcases lt_trichotomy i j with h|h|h
  · have h1 : (i:ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [neg_le_abs ((i:ℝ)-j)]
  · subst j; contradiction
  · have h1 : (j:ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [le_abs_self ((i:ℝ)-j)]

lemma radial_small {n : ℕ} {u : ℕ → ℂ} {s : Finset ℕ} (hs : s.card = n)
    (hu : ∀ i ∈ s, radial n (u i) = i)
    (hr : ∀ i ∈ s, ‖u i‖ ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M B : ℝ} (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M)
    (hp : 0 ≤ B) (hv : ∀ i ∈ s, ‖f (u i)‖ ≤ B) (hz : ‖z‖ ≤ 4) :
    ‖f z‖ ≤ M / 2^n + gain n * B := by
  have hc : (s.image u).card = n := by
    refine (card_image_iff.mpr ?_).trans hs
    intro i hi j hj he
    have hh := congrArg (radial n) he
    rw [hu i hi,hu j hj] at hh
    exact_mod_cast hh
  have ht : ∀ t ∈ s.image u, ‖t‖ ≤ 4 := by
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr i hi
  have hd : ∀ x ∈ s.image u, ∀ y ∈ s.image u,
      |radial n x - radial n y| ≤ (2*(s.image u).card:ℝ) * ‖x-y‖ := by
    intro x _ y _
    rw [hc,radial,radial,← mul_sub,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (2*n:ℝ))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  have he : ∀ x ∈ s.image u, ‖f x‖ ≤ B * 12^n * weight (s.image u) x := by
    intro x hx
    have h1 := weight_lower (radial_sep hu) hd hx
    rw [hc] at h1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mul_assoc]
    exact (hv i hi).trans (le_mul_of_one_le_right hp h1)
  have ht' := small_values ht hf hb he hz
  rw [hc] at ht'
  refine ht'.trans_eq ?_
  unfold gain
  ring

lemma safe_circle_aux {f : ℂ → ℂ} {M B : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M) (hp : 0 ≤ B)
    (n : ℕ) (hn : 0 < n) (hl : M / 2^n + gain n * B < ‖f 1‖) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ z : ℂ, ‖z‖ = r → B ≤ ‖f z‖ := by
  by_contra! h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he (i : ℕ) (hi : i ∈ range n) :
      ∃ u : ℂ, radial n u = i ∧ ‖u‖ ≤ 4 ∧ ‖f u‖ ≤ B := by
    have hu : (i:ℝ)/(2*n) ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (show i ≤ 2*n by simp at hi; omega)
    obtain ⟨u,hr,ht⟩ := h ((i:ℝ)/(2*n)) (by positivity) hu
    exact ⟨u,by rw [radial,hr]; field_simp,by linarith,ht.le⟩
  choose! u hu hr hv using he
  exact hl.not_ge (radial_small (card_range n) hu hr hf hb hp hv (z := 1) (by norm_num))

set_option maxRecDepth 8000 in
lemma safe_circle {f : ℂ → ℂ} (hN : 2 ≤ N) (hf : Differentiable ℂ f)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ (N:ℝ)^6) (h1 : f 1 = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ z : ℂ, ‖z‖ = r → 1/(N:ℝ)^101 ≤ ‖f z‖ := by
  obtain ⟨n,hl,hu⟩ := scale_exists hN 6
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have h4 : 4 ≤ (N:ℝ)^2 := by nlinarith
  have h8 : 1 < (N:ℝ)^(6+2) := one_lt_pow₀ (by linarith) (by decide)
  have hn0 : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at hl
    linarith
  apply safe_circle_aux hf hb (by positivity) n hn0
  have hA : (N:ℝ)^6 / 2^n ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (N:ℝ)^6)).trans
      (by rw [← pow_add]; exact hl)
  have hB : gain n * (1/(N:ℝ)^101) ≤ 1/4 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have hG := (gain_le_pow n).trans (pow_le_pow_left₀ (by positivity) hu 11)
    exact (mul_le_mul hG h4 (by norm_num) (by positivity)).trans_eq (by rw [← pow_mul,← pow_add])
  rw [h1,norm_one]
  exact (add_le_add hA hB).trans_lt (by norm_num : (1:ℝ)/4+1/4 < 1)

section
open Metric

theorem division {f g : ℂ → ℂ} {B : ℝ} (hN : 2 ≤ N)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ (N:ℝ)^6) (h1 : f 1 = 1)
    (hp : ∀ t : ℂ, ‖t‖ ≤ 1 → ‖f t * g t‖ ≤ B) :
    ‖g 0‖ ≤ (N:ℝ)^101 * B := by
  obtain ⟨r,hl,hr,hu⟩ := safe_circle hN hf hb h1
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he (t : ℂ) (ht : ‖t‖ = r) : ‖g t‖ ≤ (N:ℝ)^101 * B := by
    have hh := hp t (ht.le.trans hr)
    rw [norm_mul] at hh
    have hv := (mul_le_mul_of_nonneg_right (hu t ht) (norm_nonneg _)).trans hh
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at hv
    exact hv
  rcases hl.eq_or_lt with h|h
  · exact he 0 (by rw [norm_zero,h])
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0:ℂ) r) isBounded_ball hg.diffContOnCl ?_ (subset_closure (mem_ball_self h))
  intro w hw
  exact he w (by simpa [mem_sphere] using frontier_ball_subset_sphere hw)
end

/-! ### Multiplicative interpolation through the prime factors -/

def charAt (t : ℝ) (n : ℕ) := phase (Real.log n) t

def factors (t : ℝ) (z : ℂ) (l : List ℕ) :=
  (l.map fun p => 1 + z * (charAt t p - 1)).prod

def twist (t : ℝ) (z : ℂ) (n : ℕ) := factors t z n.primeFactorsList

lemma char_mul {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (t : ℝ) :
    charAt t (i*j) = charAt t i * charAt t j := by
  simp only [charAt,phase,Nat.cast_mul,Real.log_mul
    (by exact_mod_cast hi.ne' : (i:ℝ) ≠ 0) (by exact_mod_cast hj.ne' : (j:ℝ) ≠ 0),
    ofReal_add,mul_add,Complex.exp_add]

lemma twist_mul {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (t : ℝ) (z : ℂ) :
    twist t z (i*j) = twist t z i * twist t z j := by
  have he := ((Nat.perm_primeFactorsList_mul hi.ne' hj.ne').map
      (fun p => 1 + z * (charAt t p - 1))).prod_eq
  simpa only [twist,factors,List.map_append,List.prod_append] using he

lemma factors_diff (t : ℝ) (l : List ℕ) :
    Differentiable ℂ (fun z => factors t z l) := by
  induction l with
  | nil => simp [factors]
  | cons x l ih =>
    simp only [factors,List.map_cons,List.prod_cons] at *
    exact (by fun_prop : Differentiable ℂ (fun z => 1+z*(charAt t x-1))).mul ih

lemma twist_zero (t : ℝ) (n : ℕ) : twist t 0 n = 1 := by
  unfold twist
  induction n.primeFactorsList with
  | nil => simp [factors]
  | cons x l ih => simp [factors] at *

lemma twist_one {n : ℕ} (hn : 0 < n) (t : ℝ) : twist t 1 n = charAt t n := by
  suffices hh : ∀ l : List ℕ, 0 < l.prod → factors t 1 l = charAt t l.prod by
    simpa only [twist,Nat.prod_primeFactorsList hn.ne'] using
      hh n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn.ne'])
  intro l
  induction l with
  | nil => simp [factors,charAt,phase_zero]
  | cons x l ih =>
    rw [List.prod_cons]
    intro hp
    have hx : 0 < x := Nat.pos_of_mul_pos_right hp
    have hl : 0 < l.prod := Nat.pos_of_mul_pos_left hp
    rw [char_mul hx hl,← ih hl]
    simp [factors]

lemma factors_bound (t : ℝ) (hz : ‖z‖ ≤ 20) (l : List ℕ)
    (hl : ∀ i ∈ l, Nat.Prime i) :
    ‖factors t z l‖ ≤ (l.prod:ℝ)^6 := by
  induction l with
  | nil => simp [factors]
  | cons i l ih =>
    have h2 : (2:ℝ) ≤ i := by exact_mod_cast (hl i List.mem_cons_self).two_le
    have hu : ‖charAt t i - 1‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by rw [charAt,phase_norm,norm_one]; norm_num)
    have h1 : ‖1 + z * (charAt t i - 1)‖ ≤ (i:ℝ)^6 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_mul]
      exact (add_le_add le_rfl (mul_le_mul hz hu (norm_nonneg _) (by norm_num))).trans
        ((by norm_num : (1:ℝ)+20*2 ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) h2 _))
    rw [show factors t z (i::l) = (1 + z*(charAt t i - 1))*factors t z l by
      simp only [factors,List.map_cons,List.prod_cons],norm_mul,List.prod_cons,
      Nat.cast_mul,mul_pow]
    exact mul_le_mul h1 (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))
      (norm_nonneg _) (by positivity)

lemma twist_bound (t : ℝ) (hz : ‖z‖ ≤ 20) {n : ℕ} (hn : 0 < n) :
    ‖twist t z n‖ ≤ (n:ℝ)^6 := by
  simpa only [twist,Nat.prod_primeFactorsList hn.ne'] using
    factors_bound t hz n.primeFactorsList (fun _ hi => Nat.prime_of_mem_primeFactorsList hi)

def poly (N : ℕ) (a : ℕ → ℝ) (t y : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 N, (a n:ℂ) * charAt y n * twist (-t) z n

lemma poly_zero (N : ℕ) (a : ℕ → ℝ) (t y : ℝ) :
    poly N a t y 0 = signal N a ((y:ℂ)*I) := by
  simp only [poly,twist_zero,mul_one,signal,charAt,phase]

lemma poly_one (ha : Prob N a) (t : ℝ) : poly N a t t 1 = 1 := by
  have he (n : ℕ) (hn : n ∈ Icc 1 N) :
      (a n:ℂ) * charAt t n * twist (-t) 1 n = (a n:ℂ) := by
    rw [twist_one (show 0 < n from (mem_Icc.mp hn).1),mul_assoc,charAt,charAt,
      ← phase_add,add_neg_cancel]
    simp [phase]
  rw [poly,sum_congr rfl he,← ofReal_sum,ha.2,ofReal_one]

lemma poly_diff (N : ℕ) (a : ℕ → ℝ) (t y : ℝ) :
    Differentiable ℂ (poly N a t y) := by
  unfold poly
  apply Differentiable.fun_sum
  intro i _
  exact (differentiable_const _).mul (factors_diff (-t) i.primeFactorsList)

lemma poly_norm (ha : Prob N a) (t y : ℝ) (hz : ‖z‖ ≤ 20) :
    ‖poly N a t y z‖ ≤ (N:ℝ)^6 := by
  calc
    _ ≤ ∑ i ∈ Icc 1 N, a i * (N:ℝ)^6 := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.1 i hi),
        charAt,phase_norm,mul_one]
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      apply mul_le_mul_of_nonneg_left _ (ha.1 i hi)
      exact (twist_bound (-t) hz hl).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hu) _)
    _ = _ := by rw [← sum_mul,ha.2,one_mul]

def H (N : ℕ) (a c : ℕ → ℝ) (t x y : ℝ) (z : ℂ) :=
  poly N a t x z * poly N c t y z - poly N c t x z * poly N a t y z

lemma H_diff (N : ℕ) (a c : ℕ → ℝ) (t x y : ℝ) :
    Differentiable ℂ (H N a c t x y) :=
  ((poly_diff _ _ _ _).mul (poly_diff _ _ _ _)).sub
    ((poly_diff _ _ _ _).mul (poly_diff _ _ _ _))

lemma H_zero (t x y : ℝ) :
    H N a c t x y 0 = det N a c ((x:ℂ)*I) ((y:ℂ)*I) := by
  simp only [H,poly_zero,det]

lemma H_sum (t x y : ℝ) :
    H N a c t x y z =
      ∑ p ∈ pairs N, coeff a c ((x-y:ℝ)*I) p *
        (charAt y (p.1*p.2) * twist (-t) z (p.1*p.2)) := by
  unfold H poly pairs
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib,Finset.sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hi' : 0 < i := (mem_Icc.mp hi).1
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have he : charAt x i = phase (Real.log i) (x-y) * charAt y i := by
    unfold charAt
    rw [← phase_add,sub_add_cancel]
  simp only [char_mul hi' hj',twist_mul hi' hj',he]
  simp only [charAt,phase,coeff,cross,ofReal_sub,ofReal_mul]
  ring

lemma H_fibers (t x y : ℝ) :
    H N a c t x y z = ∑ k ∈ Icc 1 (N*N), moment N a c k ((x-y:ℝ)*I) *
      (charAt y k * twist (-t) z k) := by
  have hm : ∀ p ∈ pairs N, p.1*p.2 ∈ Icc 1 (N*N) := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hl).1 (mem_Icc.mp hu).1,
      Nat.mul_le_mul (mem_Icc.mp hl).2 (mem_Icc.mp hu).2⟩
  rw [H_sum,← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1*p.2) hm]
  refine sum_congr rfl fun k _ => ?_
  rw [moment,fiber,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

/-! ### Doubling a bounded interval of height differences -/

def Band (N : ℕ) (a c : ℕ → ℝ) (T B : ℝ) :=
  ∀ x y : ℝ, |x-y| ≤ T → ‖det N a c ((x:ℂ)*I) ((y:ℂ)*I)‖ ≤ B

lemma band_local {δ : ℝ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) (d : ℕ) :
    Band N a c 4 (error N a c δ d) := by
  intro x y he
  rw [show (x:ℂ)*I = (y:ℂ)*I + ((x-y:ℝ):ℂ)*I by push_cast; ring]
  exact det_local hN ha hc hd hr (by simp)
    (by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact he) d

lemma Band.moment_le {B T : ℝ} (h : Band N a c T B)
    {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : |u| ≤ T) :
    ‖moment N a c k ((u:ℂ)*I)‖ ≤ B := by
  have hb (t : ℝ) : ‖wave (pairs N) freq (coeff a c ((u:ℂ)*I)) t‖ ≤ B := by
    rw [← pair_wave,← add_mul,← Complex.ofReal_add]
    exact h (t+u) t (by rwa [add_sub_cancel_left])
  have he : fiber N k = (pairs N).filter (fun p => freq p = Real.log k) := by
    exact filter_congr fun p hp => (freq_eq hp hk).symm
  rw [moment,he]
  exact wave_coeff hb (Real.log k)

lemma Band.H_bound {T B : ℝ} (h : Band N a c T B) (hb : 0 ≤ B)
    {x y : ℝ} (hxy : |x-y| ≤ T) (t : ℝ) (hz : ‖z‖ ≤ 1) :
    ‖H N a c t x y z‖ ≤ (N:ℝ)^14 * B := by
  rw [H_fibers]
  calc
    _ ≤ ∑ _k ∈ Icc 1 (N*N), B * ((N:ℝ)*N)^6 := by
      refine norm_sum_le_of_le _ fun k hk => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      rw [norm_mul,norm_mul,charAt,phase_norm,one_mul]
      refine mul_le_mul (h.moment_le hl hxy) ?_ (norm_nonneg _) hb
      exact (twist_bound (-t) (hz.trans (by norm_num)) hl).trans
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
      ring

lemma H_bridge {T B : ℝ} (ha : Prob N a) (h : Band N a c T B) (hb : 0 ≤ B)
    {x y t : ℝ} (hx : |x-t| ≤ T) (hy : |t-y| ≤ T) (hz : ‖z‖ ≤ 1) :
    ‖poly N a t t z * H N a c t x y z‖ ≤ 2 * (N:ℝ)^20 * B := by
  have he : poly N a t t z * H N a c t x y z =
      H N a c t x t z * poly N a t y z + H N a c t t y z * poly N a t x z := by
    unfold H
    ring
  have hu : ‖z‖ ≤ 20 := hz.trans (by norm_num)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h1 := mul_le_mul (h.H_bound hb hx t hz) (poly_norm ha t y hu) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (h.H_bound hb hy t hz) (poly_norm ha t x hu) (norm_nonneg _) (by positivity)
  exact (add_le_add h1 h2).trans_eq (by ring)

lemma Band.double {T B : ℝ} (h : Band N a c T B) (hN : 2 ≤ N) (ha : Prob N a)
    (hb : 0 ≤ B) : Band N a c (2*T) ((N:ℝ)^122 * B) := by
  intro x y he
  let t := (x+y)/2
  have hx : |x-t| ≤ T := by
    unfold t
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  have hy : |t-y| ≤ T := by
    unfold t
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  have hh := division hN (poly_diff N a t t) (H_diff N a c t x y)
    (fun z hz => poly_norm ha t t hz.le) (poly_one ha t)
    (fun z hz => H_bridge ha h hb hx hy hz)
  rw [H_zero] at hh
  refine hh.trans ?_
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ (N:ℝ)^101 * ((N:ℝ) * (N:ℝ)^20 * B) := by gcongr
    _ = _ := by ring

lemma Band.iterate {T B : ℝ} (h : Band N a c T B) (hN : 2 ≤ N) (ha : Prob N a)
    (hb : 0 ≤ B) (n : ℕ) : Band N a c (2^n*T) ((N:ℝ)^(122*n) * B) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc, Nat.mul_succ, Nat.add_comm (122*n),pow_add,mul_assoc]
    exact ih.double hN ha (by positivity)

/-! ### Coefficient recovery using a bounded range of heights -/

section
variable {α : Type*} [DecidableEq α] {t : Finset α} {r : α → ℝ} {u : α → ℂ} {M D : ℝ} {i : α}

lemma finite_coeff (hd : 0 ≤ D) (hi : i ∉ t) (h0 : r i = 0)
    (ht : ∀ j ∈ t, r j ≠ 0 ∧ |Real.pi/r j| ≤ D)
    (h : ∀ x : ℝ, |x| ≤ t.card * D → ‖wave (insert i t) r u x‖ ≤ M) :
    ‖u i‖ ≤ M := by
  induction t using Finset.induction_on generalizing u with
  | empty => simpa [wave,h0,phase_zero] using h 0 (by simp)
  | @insert k s hk ih =>
    have hik : i ≠ k := fun he => hi (he ▸ mem_insert_self _ _)
    have his : i ∉ s := fun hs => hi (mem_insert_of_mem hs)
    obtain ⟨hk0,hk1⟩ := ht k (mem_insert_self _ _)
    let y := Real.pi / r k
    let v := fun j => u j * (1 + phase (r j) y)/2
    have hv (x : ℝ) (hx : |x| ≤ s.card * D) : ‖wave (insert i s) r v x‖ ≤ M := by
      have he : wave (insert i s) r v x = wave (insert i (insert k s)) r v x := by
        rw [insert_comm i k s]
        have hki : k ∉ insert i s := by simp [hik.symm,hk]
        unfold wave
        rw [sum_insert hki]
        simp [v,y,phase_flip hk0]
      rw [he]
      unfold v
      rw [wave_add,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      have hy : |y| ≤ D := hk1
      rw [card_insert_of_notMem hk,Nat.cast_succ,add_mul,one_mul] at h
      have h1 := h x (by linarith)
      have h2 := h (x+y) ((abs_add_le _ _).trans (add_le_add hx hy))
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have he : v i = u i := by unfold v; rw [h0,phase_zero]; ring
    rw [← he]
    exact ih his (fun j hj => ht _ (mem_insert_of_mem hj)) hv
end

lemma log_gap_aux {i j : ℕ} (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N) (h : i < j) :
    1 ≤ (N:ℝ) * (Real.log j - Real.log i) := by
  have hp : (0:ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
  have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
  have hu : (j:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hj).2
  have hn : (0:ℝ) < N := by linarith
  have hl := Real.log_le_log hp (show (i:ℝ) ≤ j by linarith)
  have he := (exp_gap hl).1
  rw [Real.exp_log hp,Real.exp_log (by linarith : 0 < (j:ℝ))] at he

  exact (by linarith : 1 ≤ (j:ℝ) * (Real.log j - Real.log i)).trans
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl))

lemma log_shift {i j : ℕ} (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N) (h : i ≠ j) :
    Real.log j - Real.log i ≠ 0 ∧ |Real.pi/(Real.log j - Real.log i)| ≤ 4*N := by
  have hh : 1 ≤ (N:ℝ) * |Real.log j - Real.log i| := by
    rcases lt_or_gt_of_ne h with h1|h1
    · exact (log_gap_aux hi hj h1).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    · rw [abs_sub_comm]
      exact (log_gap_aux hj hi h1).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hn : Real.log j - Real.log i ≠ 0 := by
    intro he
    norm_num [he] at hh
  refine ⟨hn,?_⟩
  rw [abs_div,abs_of_pos Real.pi_pos,div_le_iff₀ (abs_pos.mpr hn),mul_assoc]
  exact Real.pi_lt_four.le.trans (le_mul_of_one_le_right (by norm_num) hh)

lemma wave_signal (N : ℕ) (a c : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    wave (Icc 1 N) (fun j => Real.log j - Real.log i) (fun j => (a j:ℂ) - c j) x =
      (signal N a ((x:ℂ)*I) - signal N c ((x:ℂ)*I)) * phase (-Real.log i) x := by
  rw [wave,signal,signal,← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [phase_sub,← mul_assoc,sub_mul]
  rfl

lemma point_coeff {u : ℕ → ℂ} {i : ℕ} {B : ℝ} (hi : i ∈ Icc 1 N)
    (hu : ∀ x : ℝ, |x| ≤ 4*(N:ℝ)^2 →
      ‖wave (Icc 1 N) (fun j => Real.log j - Real.log i) u x‖ ≤ B) :
    ‖u i‖ ≤ B := by
  let s := (Icc 1 N).erase i
  have hs : (s.card:ℝ) * (4*N) ≤ 4*(N:ℝ)^2 := by
    have hc' : (s.card:ℝ) ≤ N := by
      exact_mod_cast (show s.card ≤ N by unfold s; rw [card_erase_of_mem hi,Nat.card_Icc]; omega)
    exact (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (4:ℝ)*N)).trans_eq (by ring)
  refine finite_coeff (t := s) (r := fun j => Real.log j - Real.log i)
    (by positivity : (0:ℝ) ≤ 4*N) (notMem_erase _ _) (sub_self _)
    (fun j hj => log_shift hi (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm) ?_
  intro x hx
  unfold s
  rw [insert_erase hi]
  exact hu x (hx.trans hs)

/-! ### A circle around the unit disk on which the amplitude stays large -/

lemma outer_circle_aux {f : ℂ → ℂ} {M B : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M) (hp : 0 ≤ B)
    (n : ℕ) (hn : 0 < n) (hl : M / 2^n + gain n * B < ‖f 1‖) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ ∀ z : ℂ, ‖z‖ = r → B ≤ ‖f z‖ := by
  by_contra! h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let s := Ico (2*n) (3*n)
  have hc : s.card = n := by unfold s; rw [Nat.card_Ico]; omega
  have he (i : ℕ) (hi : i ∈ s) :
      ∃ u : ℂ, radial n u = i ∧ ‖u‖ ≤ 4 ∧ ‖f u‖ ≤ B := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hl' : 1 ≤ (i:ℝ)/(2*n) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast hl
    have hu' : (i:ℝ)/(2*n) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show i ≤ 2*(2*n) by omega)
    obtain ⟨u,hr,ht⟩ := h ((i:ℝ)/(2*n)) hl' hu'
    exact ⟨u,by rw [radial,hr]; field_simp,by linarith,ht.le⟩
  choose! u hu hr hv using he
  exact hl.not_ge (radial_small hc hu hr hf hb hp hv (z := 1) (by norm_num))

set_option maxRecDepth 8000 in
lemma outer_circle {f : ℂ → ℂ} (hN : 2 ≤ N) (hf : Differentiable ℂ f)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ (N:ℝ)^6) (h1 : f 1 = 1) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ ∀ z : ℂ, ‖z‖ = r → 1/(N:ℝ)^101 ≤ ‖f z‖ := by
  obtain ⟨n,hl,hu⟩ := scale_exists hN 6
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have h4 : 4 ≤ (N:ℝ)^2 := by nlinarith
  have h8 : 1 < (N:ℝ)^(6+2) := one_lt_pow₀ (by linarith) (by decide)
  have hn0 : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at hl
    linarith
  apply outer_circle_aux hf hb (by positivity) n hn0
  have hA : (N:ℝ)^6 / 2^n ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (N:ℝ)^6)).trans
      (by rw [← pow_add]; exact hl)
  have hB : gain n * (1/(N:ℝ)^101) ≤ 1/4 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have hG := (gain_le_pow n).trans (pow_le_pow_left₀ (by positivity) hu 11)
    exact (mul_le_mul hG h4 (by norm_num) (by positivity)).trans_eq (by rw [← pow_mul,← pow_add])
  rw [h1,norm_one]
  exact (add_le_add hA hB).trans_lt (by norm_num : (1:ℝ)/4+1/4 < 1)

/-! ### Twisting one prime exponent -/

section
def scaleChar (q : ℕ) (z : ℂ) (i : ℕ) : ℂ := z ^ i.factorization q

def line (N : ℕ) (a : ℕ → ℝ) (q : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ Icc 1 N, (a i:ℂ) * charAt y i * scaleChar q z i

variable {q : ℕ}

lemma scaleChar_mul {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (q : ℕ) (z : ℂ) :
    scaleChar q z (i*j) = scaleChar q z i * scaleChar q z j := by
  simp only [scaleChar,Nat.factorization_mul hi.ne' hj.ne',Finsupp.add_apply,pow_add]

lemma scaleChar_bound (hq : Nat.Prime q) (hz : ‖z‖ ≤ 20) {i : ℕ} (hi : 0 < i) :
    ‖scaleChar q z i‖ ≤ (i:ℝ)^6 := by
  have hh : q ^ i.factorization q ≤ i := Nat.ordProj_le q hi.ne'
  have hu : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hg : ‖z‖ ≤ (q:ℝ)^6 :=
    hz.trans ((by norm_num : (20:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hu _))
  rw [scaleChar,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hg _).trans ?_
  rw [← pow_mul,mul_comm (6:ℕ),pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _

lemma line_diff (N : ℕ) (a : ℕ → ℝ) (q : ℕ) (y : ℝ) :
    Differentiable ℂ (line N a q y) := by
  unfold line scaleChar
  fun_prop

lemma line_one (N : ℕ) (a : ℕ → ℝ) (q : ℕ) (y : ℝ) :
    line N a q y 1 = signal N a ((y:ℂ)*I) := by
  simp only [line,scaleChar,one_pow,mul_one,signal,charAt,phase]

lemma line_norm (ha : Prob N a) (hq : Nat.Prime q) (y : ℝ) (hz : ‖z‖ ≤ 20) :
    ‖line N a q y z‖ ≤ (N:ℝ)^6 := by
  calc
    _ ≤ ∑ i ∈ Icc 1 N, a i * (N:ℝ)^6 := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.1 i hi),
        charAt,phase_norm,mul_one]
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact mul_le_mul_of_nonneg_left ((scaleChar_bound hq hz hl).trans
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _)) (ha.1 i hi)
    _ = _ := by rw [← sum_mul,ha.2,one_mul]
end

/-! ### Summation of the changes of a quotient -/

section
variable {A C : ℝ → ℂ} {B K M : ℝ}

def wedge (A C : ℝ → ℂ) (x y : ℝ) := A x * C y - C x * A y

lemma ratio_step {x y : ℝ} (h : ‖wedge A C x y‖ ≤ B)
    (hx : 1 ≤ ‖A x‖ * K) (hy : 1 ≤ ‖A y‖ * K) :
    ‖C x / A x - C y / A y‖ ≤ K^2 * B := by
  have hn : A x ≠ 0 := by intro e; norm_num [e] at hx
  have hm : A y ≠ 0 := by intro e; norm_num [e] at hy
  have he : (C x/A x - C y/A y) * (A x * A y) = -wedge A C x y := by
    unfold wedge
    field_simp
    ring
  have hh : 1 ≤ ‖A x * A y‖ * K^2 := by
    rw [norm_mul,show ‖A x‖ * ‖A y‖ * K^2 = (‖A x‖ * K) * (‖A y‖ * K) by ring]
    exact one_le_mul_of_one_le_of_one_le hx hy
  calc
    _ ≤ ‖C x/A x - C y/A y‖ * (‖A x*A y‖ * K^2) := le_mul_of_one_le_right (norm_nonneg _) hh
    _ = ‖wedge A C x y‖ * K^2 := by rw [← mul_assoc,← norm_mul,he,norm_neg]
    _ ≤ _ := by rw [mul_comm (K^2)]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma ratio_steps (u : ℕ → ℝ)
    (hh : ∀ i, ‖wedge A C (u (i+1)) (u i)‖ ≤ B)
    (hl : ∀ i, 1 ≤ ‖A (u i)‖ * K) (n : ℕ) :
    ‖C (u n) / A (u n) - C (u 0) / A (u 0)‖ ≤ n * (K^2 * B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (C (u n) / A (u n)) _).trans
      (add_le_add (ratio_step (hh n) (hl _) (hl _)) ih)
end

def J (N : ℕ) (a c : ℕ → ℝ) (q : ℕ) (x y : ℝ) (z : ℂ) :=
  line N a q x z * line N c q y z - line N c q x z * line N a q y z

lemma J_diff (N : ℕ) (a c : ℕ → ℝ) (q : ℕ) (x y : ℝ) :
    Differentiable ℂ (J N a c q x y) :=
  ((line_diff _ _ _ _).mul (line_diff _ _ _ _)).sub
    ((line_diff _ _ _ _).mul (line_diff _ _ _ _))

lemma J_one (q : ℕ) (x y : ℝ) :
    J N a c q x y 1 = det N a c ((x:ℂ)*I) ((y:ℂ)*I) := by
  simp only [J,line_one,det]

lemma J_sum (q : ℕ) (x y : ℝ) :
    J N a c q x y z =
      ∑ p ∈ pairs N, coeff a c ((x-y:ℝ)*I) p *
        (charAt y (p.1*p.2) * scaleChar q z (p.1*p.2)) := by
  unfold J line pairs
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib,Finset.sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hi' : 0 < i := (mem_Icc.mp hi).1
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have he : charAt x i = phase (Real.log i) (x-y) * charAt y i := by
    unfold charAt
    rw [← phase_add,sub_add_cancel]
  simp only [char_mul hi' hj',scaleChar_mul hi' hj',he]
  simp only [charAt,phase,coeff,cross,ofReal_sub,ofReal_mul]
  ring

lemma J_fibers (q : ℕ) (x y : ℝ) :
    J N a c q x y z = ∑ k ∈ Icc 1 (N*N), moment N a c k ((x-y:ℝ)*I) *
      (charAt y k * scaleChar q z k) := by
  have hm : ∀ p ∈ pairs N, p.1*p.2 ∈ Icc 1 (N*N) := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hl).1 (mem_Icc.mp hu).1,
      Nat.mul_le_mul (mem_Icc.mp hl).2 (mem_Icc.mp hu).2⟩
  rw [J_sum,← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1*p.2) hm]
  refine sum_congr rfl fun k _ => ?_
  rw [moment,fiber,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

lemma Band.J_bound {T B : ℝ} (h : Band N a c T B) (hb : 0 ≤ B)
    {x y : ℝ} (hxy : |x-y| ≤ T) {q : ℕ} (hq : Nat.Prime q) (hz : ‖z‖ ≤ 20) :
    ‖J N a c q x y z‖ ≤ (N:ℝ)^14 * B := by
  rw [J_fibers]
  calc
    _ ≤ ∑ _k ∈ Icc 1 (N*N), B * ((N:ℝ)*N)^6 := by
      refine norm_sum_le_of_le _ fun k hk => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      rw [norm_mul,norm_mul,charAt,phase_norm,one_mul]
      refine mul_le_mul (h.moment_le hl hxy) ?_ (norm_nonneg _) hb
      exact (scaleChar_bound hq hz hl).trans
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
      ring

lemma end_step {A C : ℝ → ℂ} {B K M : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ M)
    (u : ℕ → ℝ) (x : ℝ) (n : ℕ)
    (hh : ∀ i, ‖wedge A C (u (i+1)) (u i)‖ ≤ B)
    (hl : ∀ i, 1 ≤ ‖A (u i)‖ * K)
    (hu : ∀ t, ‖A t‖ ≤ M)
    (he : ‖wedge A C x (u n)‖ ≤ B) :
    ‖wedge A C x (u 0)‖ ≤ M^2 * (n * (K^2 * B)) + M * K * B := by
  have hn : A (u n) ≠ 0 := by
    intro e
    have hh := hl n
    norm_num [e] at hh
  have h0 : A (u 0) ≠ 0 := by
    intro e
    have hh := hl 0
    norm_num [e] at hh
  have hv : ‖(A (u n))⁻¹‖ ≤ K := by
    rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)]
    simpa [mul_comm] using hl n
  have hid : wedge A C x (u 0) =
      -(A x * A (u 0)) * (C (u n) / A (u n) - C (u 0) / A (u 0)) +
      A (u 0) * (A (u n))⁻¹ * wedge A C x (u n) := by
    unfold wedge
    field_simp
    ring
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_neg,norm_mul,sq]
    exact mul_le_mul (mul_le_mul (hu x) (hu _) (norm_nonneg _) hm)
      (ratio_steps u hh hl n) (norm_nonneg _) (by positivity)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (hu _) hv (norm_nonneg _) hm) he (norm_nonneg _) (by positivity)

/-! ### Sampling at multiples of a period for the first prime -/

lemma prime_period {p : ℕ} (hp : Nat.Prime p) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ 32 ∧ charAt d p = 1 := by
  let l := Real.log p
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh : (1:ℝ)/2 ≤ l := by
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hu
    unfold l
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hp2]
  have hl : 0 < l := by linarith
  let m := ⌈l⌉₊
  have hm : l ≤ m := Nat.le_ceil l
  have ht : (m:ℝ) ≤ 3*l := by
    exact (Nat.ceil_lt_add_one hl.le).le.trans (by linarith)
  refine ⟨(m:ℝ)*(2*Real.pi)/l,?_,?_,?_⟩
  · rw [le_div_iff₀ hl,one_mul]
    exact hm.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three]))
  · rw [div_le_iff₀ hl]
    exact (mul_le_mul ht (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8)
      (by positivity) (by positivity)).trans (by linarith)
  · have hn : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    change Complex.exp ((((m:ℝ)*(2*Real.pi)/l:ℝ):ℂ) * I * (l:ℂ)) = 1
    rw [show (((m:ℝ)*(2*Real.pi)/l:ℝ):ℂ) * I * (l:ℂ) =
        (m:ℂ)*(2*Real.pi*I) by push_cast; field_simp,Complex.exp_nat_mul_two_pi_mul_I]

lemma char_nat (p : ℕ) {d : ℝ} (hd : charAt d p = 1) (i : ℕ) :
    charAt (i*d) p = 1 := by
  induction i with
  | zero => simp [charAt,phase]
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,charAt,phase_add]
    exact (congrArg₂ (· * ·) ih hd).trans (one_mul _)

lemma oriented {p : ℕ} (hp : Nat.Prime p) (x : ℝ) :
    ∃ d : ℝ, charAt d p = 1 ∧ |d| ≤ 32 ∧
      ∃ n : ℕ, (n:ℝ) ≤ |x| ∧ |x-n*d| ≤ 32 := by
  obtain ⟨t,ht,hu,he⟩ := prime_period hp
  have ht0 : 0 < t := by linarith
  let n := ⌊|x|/t⌋₊
  have h1 : (n:ℝ) ≤ |x|/t := Nat.floor_le (by positivity)
  have h2 : (n:ℝ) ≤ |x| := h1.trans (div_le_self (abs_nonneg _) ht)
  have h3 : n*t ≤ |x| := (le_div_iff₀ ht0).mp h1
  have h4 : |x| < ((n:ℝ)+1)*t := (div_lt_iff₀ ht0).mp (Nat.lt_floor_add_one _)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h3 h4
    exact ⟨t,he,by rwa [abs_of_pos ht0],n,h2,by rw [abs_le]; constructor <;> linarith⟩
  · have he' : charAt (-t) p = 1 := by
      unfold charAt phase at *
      rw [ofReal_neg,neg_mul,neg_mul,Complex.exp_neg,he,inv_one]
    rw [abs_of_nonpos hx] at h3 h4
    exact ⟨-t,he',by rwa [abs_neg,abs_of_pos ht0],n,h2,by rw [abs_le]; constructor <;> linarith⟩

def TwoGen (N : ℕ) (a : ℕ → ℝ) (p q : ℕ) :=
  ∀ i ∈ Icc 1 N, a i ≠ 0 → ∃ r s : ℕ, i = p^r*q^s

lemma char_power {n : ℕ} (hn : 0 < n) (t : ℝ) (r : ℕ) :
    charAt t (n^r) = charAt t n ^ r := by
  induction r with
  | zero => simp [charAt,phase_zero]
  | succ r ih => rw [pow_succ,char_mul (pow_pos hn _) hn,ih,pow_succ]

lemma tag {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (r s : ℕ) : (p^r*q^s).factorization q = s := by
  rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne',
    Finsupp.add_apply,Nat.factorization_pow_self hq,hp.factorization_pow]
  simp [hne]

lemma line_rotate {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (ha : TwoGen N a p q) {t : ℝ} (ht : charAt t p = 1) (z : ℂ) :
    line N a q t z = line N a q 0 (charAt t q * z) := by
  refine sum_congr rfl fun i hi => ?_
  by_cases hh : a i = 0
  · simp [hh]
  obtain ⟨r,s,rfl⟩ := ha i hi hh
  have he (j : ℕ) : charAt 0 j = 1 := by simp [charAt,phase]
  rw [he,char_mul (pow_pos hp.pos _) (pow_pos hq.pos _),char_power hp.pos,
    char_power hq.pos,ht,one_pow,one_mul,mul_one,scaleChar,scaleChar,tag hp hq hne,mul_pow,
    mul_assoc]

lemma line_circle (hN : 2 ≤ N) (ha : Prob N a) {p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hne : p ≠ q) (hs : TwoGen N a p q) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ ∀ z : ℂ, ‖z‖ = r →
      ∀ t : ℝ, charAt t p = 1 → 1 ≤ ‖line N a q t z‖ * (N:ℝ)^101 := by
  have hh : line N a q 0 1 = 1 := by
    rw [line_one,ofReal_zero,zero_mul,signal_zero ha]
  obtain ⟨r,h1,h2,hu⟩ := outer_circle hN (line_diff N a q 0)
    (fun z hz => line_norm ha hq 0 hz.le) hh
  refine ⟨r,h1,h2,?_⟩
  intro z hz t ht
  rw [line_rotate hp hq hne hs ht]
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^101)).mp
    (hu _ (by rw [norm_mul,charAt,phase_norm,one_mul,hz]))

set_option maxRecDepth 8000 in
lemma chain_cost {B : ℝ} (hb : 0 ≤ B) (hN : 2 ≤ N) {n : ℕ} (hn : (n:ℝ) ≤ 4*(N:ℝ)^2) :
    ((N:ℝ)^6)^2 * (n * (((N:ℝ)^101)^2 * ((N:ℝ)^14*B))) +
      (N:ℝ)^6 * (N:ℝ)^101 * ((N:ℝ)^14*B) ≤ (N:ℝ)^233 * B := by
  have hh : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (1:ℝ) ≤ N := by linarith
  have h4 : 4 ≤ (N:ℝ)^2 := by nlinarith
  have hh' : (n:ℝ) ≤ (N:ℝ)^4 := hn.trans
    ((mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (N:ℝ)^2)).trans_eq (by ring))
  calc
    _ ≤ ((N:ℝ)^6)^2 * ((N:ℝ)^4 * (((N:ℝ)^101)^2 * ((N:ℝ)^14*B))) +
      (N:ℝ)^6 * (N:ℝ)^101 * ((N:ℝ)^14*B) := by gcongr
    _ = ((N:ℝ)^232 + (N:ℝ)^121)*B := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hb
      rw [show (233:ℕ) = 232+1 by decide, pow_succ]
      exact (add_le_add le_rfl (pow_le_pow_right₀ hp (by decide : 121 ≤ 232))).trans
        ((by ring : (N:ℝ)^232 + (N:ℝ)^232 = (N:ℝ)^232 * 2).le.trans
        (mul_le_mul_of_nonneg_left hh (by positivity)))

lemma J_chain {B : ℝ} (hb : 0 ≤ B) (hN : 2 ≤ N) (ha : Prob N a)
    (h : Band N a c 32 B) {q : ℕ} (hq : Nat.Prime q) (hz : ‖z‖ ≤ 20)
    {d x : ℝ} (hd : |d| ≤ 32) {n : ℕ} (hn : (n:ℝ) ≤ 4*(N:ℝ)^2)
    (hx : |x - n*d| ≤ 32)
    (hl : ∀ i : ℕ, 1 ≤ ‖line N a q (i*d) z‖ * (N:ℝ)^101) :
    ‖J N a c q x 0 z‖ ≤ (N:ℝ)^233 * B := by
  let A := fun y => line N a q y z
  let C := fun y => line N c q y z
  let u := fun i : ℕ => (i:ℝ)*d
  have he (i : ℕ) : ‖wedge A C (u (i+1)) (u i)‖ ≤ (N:ℝ)^14 * B := by
    have hu : |u (i+1) - u i| ≤ 32 := by
      unfold u
      rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left]
      exact hd
    exact h.J_bound hb hu hq hz
  have hh := end_step (by positivity : 0 ≤ (N:ℝ)^101) (by positivity : 0 ≤ (N:ℝ)^6)
    u x n he hl (fun t => line_norm ha hq t hz) (h.J_bound hb hx hq hz)
  rw [show u 0 = 0 by simp [u]] at hh
  exact hh.trans (chain_cost hb hN hn)

/-! ### Returning to the original coefficients by the maximum modulus principle -/

section
open Metric

lemma circle_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r B : ℝ} (hr : 1 ≤ r)
    (hu : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ B) : ‖f 1‖ ≤ B := by
  rcases hr.eq_or_lt with h|h
  · exact hu 1 (by rwa [norm_one])
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0:ℂ) r) isBounded_ball hf.diffContOnCl ?_ ?_
  · intro w hw
    exact hu w (by simpa [mem_sphere] using frontier_ball_subset_sphere hw)
  · exact subset_closure (by simpa [mem_ball] using h)

def Route (N : ℕ) (a : ℕ → ℝ) (q : ℕ) : Prop :=
  ∃ r : ℝ, 1 ≤ r ∧ r ≤ 20 ∧ ∀ z : ℂ, ‖z‖ = r →
    ∀ x : ℝ, |x| ≤ 4*(N:ℝ)^2 →
      ∃ (d : ℝ) (n : ℕ), |d| ≤ 32 ∧ (n:ℝ) ≤ 4*(N:ℝ)^2 ∧ |x-n*d| ≤ 32 ∧
        ∀ i : ℕ, 1 ≤ ‖line N a q (i*d) z‖ * (N:ℝ)^101

lemma two_route (hN : 2 ≤ N) (ha : Prob N a) {p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hne : p ≠ q) (hs : TwoGen N a p q) :
    Route N a q := by
  obtain ⟨r,hl,hr,hu⟩ := line_circle hN ha hp hq hne hs
  refine ⟨r,hl,hr.trans (by norm_num),?_⟩
  intro z hz x hx
  obtain ⟨d,hd,hd',n,hn,he⟩ := oriented hp x
  exact ⟨d,n,hd',hn.trans hx,he,fun i => hu z hz _ (char_nat p hd i)⟩

lemma route_bound {B : ℝ} (hb : 0 ≤ B) (hN : 2 ≤ N) (ha : Prob N a)
    (h : Band N a c 32 B) {q : ℕ} (hq : Nat.Prime q) (hs : Route N a q)
    {x : ℝ} (hx : |x| ≤ 4*(N:ℝ)^2) :
    ‖det N a c ((x:ℂ)*I) 0‖ ≤ (N:ℝ)^233 * B := by
  obtain ⟨r,hl,hr,hu⟩ := hs
  have he : J N a c q x 0 1 = det N a c ((x:ℂ)*I) 0 := by
    rw [J_one,ofReal_zero,zero_mul]
  rw [← he]
  apply circle_one (J_diff N a c q x 0) hl
  intro z hz
  obtain ⟨d,n,hd,hn,hx',ht⟩ := hu z hz x hx
  exact J_chain hb hN ha h hq (hz.le.trans hr) hd hn hx' ht
end

lemma from_zero {B : ℝ} (ha : Prob N a) (hc : Prob N c)
    (ht : ∀ x : ℝ, |x| ≤ 4*(N:ℝ)^2 → ‖det N a c ((x:ℂ)*I) 0‖ ≤ B) :
    L N a c ≤ N * B := by
  have hh (i : ℕ) (hi : i ∈ Icc 1 N) : |a i - c i| ≤ B := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
    refine point_coeff (u := fun j => (a j:ℂ) - c j) hi ?_
    intro x hx
    rw [wave_signal,norm_mul,phase_norm,mul_one]
    have h := ht x hx
    rwa [det,signal_zero hc,signal_zero ha,mul_one,mul_one] at h
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

lemma route_inverse {B : ℝ} (hb : 0 ≤ B) (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (h : Band N a c 4 B) {q : ℕ} (hq : Nat.Prime q) (hs : Route N a q) :
    L N a c ≤ (N:ℝ)^600 * B := by
  have hu : Band N a c 32 ((N:ℝ)^(122*3) * B) := by
    rw [show (32:ℝ) = 2^3*4 by norm_num]
    exact h.iterate hN ha hb 3
  have ht := from_zero ha hc (fun _ hx => route_bound (by positivity) hN ha hu hq hs hx)
  refine ht.trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← pow_succ',← pow_add]

theorem route_stability {δ : ℝ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) {q : ℕ} (hq : Nat.Prime q) (hs : Route N a q) :
    L N a c ≤ 2 * (N:ℝ)^finalExp 600 * δ := by
  apply absorb hN 600
  exact route_inverse (error_nonneg hd) hN ha hc (band_local hN ha hc hd hr _) hq hs

theorem two_stability {δ : ℝ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : Reads N a c δ) {p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hne : p ≠ q) (hs : TwoGen N a p q) :
    L N a c ≤ 2 * (N:ℝ)^finalExp 600 * δ :=
  route_stability hN ha hc hd hr hq (two_route hN ha hp hq hne hs)

/-! ### Elementary lower bound for individual returns -/

def alpha23 : ℝ := Real.log 3 / Real.log 2

def rem23 (k : ℕ) : ℝ := k*alpha23 - round (k*alpha23)

def tempo : ℝ := 2*Real.pi/Real.log 2

lemma low_log_two : 1/2 ≤ Real.log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith

lemma alpha23_bounds : 1 ≤ alpha23 ∧ alpha23 ≤ 2 := by
  have h : 0 < Real.log 2 := by linarith [low_log_two]
  unfold alpha23
  rw [le_div_iff₀ h,div_le_iff₀ h,one_mul]
  have hu := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  exact ⟨Real.log_le_log (by norm_num) (by norm_num),hu⟩

lemma rem23_witness (k : ℕ) :
    ∃ m : ℕ, m ≤ 2*k ∧ rem23 k * Real.log 2 = Real.log (3^k) - Real.log (2^m) := by
  let j := round ((k:ℝ)*alpha23)
  have he : |(k:ℝ)*alpha23 - (j:ℝ)| ≤ 1/2 := abs_sub_round _
  have h1 := mul_le_mul_of_nonneg_left alpha23_bounds.1 (Nat.cast_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left alpha23_bounds.2 (Nat.cast_nonneg k)
  have hj : (-1:ℤ) < j := by
    exact_mod_cast (show (-1:ℝ) < (j:ℝ) by linarith [(abs_le.mp he).2])
  have hj' : j < (2:ℤ)*k+1 := by
    exact_mod_cast (show (j:ℝ) < 2*k+1 by linarith [(abs_le.mp he).1])
  have hm : (j.toNat:ℝ) = j := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ j))
  refine ⟨j.toNat,by omega,?_⟩
  rw [Real.log_pow,Real.log_pow,hm]
  change ((k:ℝ)*alpha23 - (j:ℝ))*Real.log 2 = _
  unfold alpha23
  have hp : Real.log 2 ≠ 0 := by linarith [low_log_two]
  field_simp

lemma log_gap_int {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j)
    {B : ℝ} (hu : (i:ℝ) ≤ B) (hv : (j:ℝ) ≤ B) :
    1 ≤ B * |Real.log i - Real.log j| := by
  wlog h : i < j
  · rw [abs_sub_comm]; exact this hj hi hne.symm hv hu (by omega)
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have h1 : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have he := Real.log_le_log hi' (show (i:ℝ) ≤ j by linarith)
  have ht := (exp_gap he).1
  rw [Real.exp_log hi',Real.exp_log (by linarith : 0 < (j:ℝ))] at ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
  exact (by linarith : 1 ≤ (j:ℝ)*(Real.log j-Real.log i)).trans
    (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr he))

lemma rem23_low {k : ℕ} (hk : 0 < k) : 1 ≤ (4:ℝ)^k * |rem23 k| := by
  obtain ⟨m,hm,he⟩ := rem23_witness k
  have hne : (3:ℕ)^k ≠ 2^m := by
    intro e
    have hh : 3 ∣ (3:ℕ)^k := dvd_pow_self 3 hk.ne'
    rw [e] at hh
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have h1 : (3:ℝ)^k ≤ 4^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (2:ℝ)^m ≤ 4^k :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans_eq (by rw [pow_mul]; norm_num)
  have hh := log_gap_int (by positivity) (by positivity) hne (B := (4:ℝ)^k)
    (by push_cast; exact h1) (by push_cast; exact h2)
  push_cast at hh
  rw [← he,abs_mul,abs_of_pos (by linarith [low_log_two] : 0 < Real.log 2)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg _) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])) (by positivity))

/-! ### Separation within a shortest return block -/

lemma rem23_pos {q : ℕ} (hq : 0 < q) : 0 < |rem23 q| := by
  exact pos_of_mul_pos_right (zero_lt_one.trans_le (rem23_low hq)) (by positivity)

lemma close_sep {j q : ℕ} (hj : 0 < j) (hlt : j < q)
    (hmin : |rem23 q| ≤ |rem23 j|) : 1 ≤ 2*(q:ℝ)*|rem23 j| := by
  let d : ℤ := (j:ℤ)*round (q*alpha23) - (q:ℤ)*round (j*alpha23)
  have he : (d:ℝ) = (q:ℝ)*rem23 j - j*rem23 q := by
    unfold d rem23
    push_cast
    ring
  have h1 : (j:ℝ)*|rem23 q| < (q:ℝ)*|rem23 j| := by
    exact (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg j)).trans_lt
      (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (rem23_pos hj))
  have hd : d ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,eq_comm,sub_eq_zero] at he
    have hh := congrArg (fun t : ℝ => |t|) he
    simp only [abs_mul,Nat.abs_cast] at hh
    exact h1.ne hh.symm
  have hl : (1:ℤ) ≤ |d| := by
    have : (0:ℤ) < |d| := abs_pos.mpr hd
    omega
  have hu : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast hl
  rw [he] at hu
  have hh := hu.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast] at hh
  linarith

lemma rem_diff {i j : ℕ} (h : i ≤ j) :
    |rem23 (j-i)| ≤ |rem23 j - rem23 i| := by
  have hh := round_le (((j-i:ℕ):ℝ)*alpha23) (round (j*alpha23) - round (i*alpha23))
  refine hh.trans_eq ?_
  rw [Nat.cast_sub h,Int.cast_sub]
  unfold rem23
  congr 1
  ring

lemma best_den {m : ℕ} (hm : 0 < m) :
    ∃ q ∈ Icc 1 m, (∀ j ∈ Icc 1 m, 1 ≤ (4:ℝ)^q * |rem23 j|) ∧
      ∀ i j : ℕ, i < j → j-i < q → 1 ≤ 2*(q:ℝ)*|rem23 j - rem23 i| := by
  obtain ⟨q,hq,hl⟩ := (Icc 1 m).exists_min_image (fun j => |rem23 j|)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp hq
  refine ⟨q,hq,fun j hj => (rem23_low (show 0 < q from h1)).trans
    (mul_le_mul_of_nonneg_left (hl j hj) (by positivity)),?_⟩
  intro i j hij hu
  exact (close_sep (show 0 < j-i by omega) hu (hl _ (mem_Icc.mpr ⟨by omega,by omega⟩))).trans
    (mul_le_mul_of_nonneg_left (rem_diff hij.le) (by positivity))

/-! ### Factorial gain from all but one point per block -/

def NatSpaced (s : Finset ℕ) (p : ℕ → ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |p x - p y|

lemma NatSpaced.mono {s t : Finset ℕ} {p : ℕ → ℝ} (h : NatSpaced s p) (ht : t ⊆ s) :
    NatSpaced t p := fun x hx y hy => h x (ht hx) y (ht hy)

lemma nat_pack {s : Finset ℕ} {p : ℕ → ℝ} (hs : NatSpaced s p)
    {l u : ℝ} (hl : ∀ x ∈ s, l ≤ p x) (hu : ∀ x ∈ s, p x ≤ u)
    (hne : s.Nonempty) : (s.card:ℝ) ≤ u - l + 1 := by
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image p hne
    have hc : ((s.erase x).card:ℝ)+1 = s.card := by exact_mod_cast card_erase_add_one hx
    by_cases h : (s.erase x).Nonempty
    · have hstep : ∀ y ∈ s.erase x, l+1 ≤ p y := by
        intro y hy
        obtain ⟨hne',hy'⟩ := mem_erase.mp hy
        have h1 := hs y hy' x hx hne'
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin y hy'))] at h1
        linarith [hl x hx]
      have h2 := ih (s.erase x) (erase_ssubset hx) (hs.mono (erase_subset _ _))
        hstep (fun y hy => hu y (mem_of_mem_erase hy)) h
      linarith
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero] at hc
      linarith [hl x hx, hu x hx]

lemma block_prod_aux {s : Finset ℕ} {a : ℕ → ℝ} {D : ℝ} (hd : 0 ≤ D)
    {j : ℕ} (hj : j ∉ s) (hmin : ∀ i ∈ s, |a j| ≤ |a i|)
    (hs : NatSpaced (insert j s) (fun i => D*a i)) :
    (s.card.factorial:ℝ) ≤ (2*D)^s.card * ∏ i ∈ s, |a i| := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨x,hx,hmax⟩ := s.exists_max_image (fun w => |a w|) h
    have hrad (w : ℕ) (hw : w ∈ insert j s) : |D*a w| ≤ D*|a x| := by
      rw [abs_mul,abs_of_nonneg hd]
      rcases mem_insert.mp hw with rfl|hw'
      · exact mul_le_mul_of_nonneg_left (hmin x hx) hd
      exact mul_le_mul_of_nonneg_left (hmax w hw') hd
    have hcount := nat_pack hs (l := -(D*|a x|)) (u := D*|a x|)
      (fun w hw => (abs_le.mp (hrad w hw)).1) (fun w hw => (abs_le.mp (hrad w hw)).2)
      (insert_nonempty _ _)
    rw [card_insert_of_notMem hj,Nat.cast_succ] at hcount
    have htop : (s.card:ℝ) ≤ 2*D*|a x| := by linarith
    have hi := ih (s.erase x) (erase_ssubset hx) (fun he => hj (mem_of_mem_erase he))
      (fun w hw => hmin w (mem_of_mem_erase hw))
      (hs.mono (insert_subset_insert j (erase_subset _ _)))
    have hh := mul_le_mul htop hi (by positivity) (by positivity)
    rw [← card_erase_add_one hx,Nat.factorial_succ,Nat.cast_mul,pow_succ,
        ← mul_prod_erase s (fun w => |a w|) hx]
    rw [card_erase_add_one hx]
    convert hh using 1; ring

lemma block_prod {s : Finset ℕ} {a : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hmin : ∀ i ∈ s, 1 ≤ (4:ℝ)^q * |a i|)
    (hs : NatSpaced s (fun i => 2*(q:ℝ)*a i)) :
    1 ≤ (2:ℝ)^(9*q) * ∏ i ∈ s, |a i| := by
  rcases s.eq_empty_or_nonempty with h|h
  · simpa only [h,prod_empty,mul_one] using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 9*q)
  obtain ⟨j,hj,hlo⟩ := s.exists_min_image (fun i => |a i|) h
  let m := (s.erase j).card
  have hh : (m.factorial:ℝ) ≤ (4*(q:ℝ))^m * ∏ i ∈ s.erase j, |a i| := by
    rw [show 4*(q:ℝ) = 2*(2*q) by ring]
    exact block_prod_aux (by positivity) (notMem_erase j s)
      (fun i hi => hlo i (mem_of_mem_erase hi)) (by rwa [insert_erase hj])
  have hg : (4*(q:ℝ))^m ≤ (2:ℝ)^(7*q) * m.factorial := by
    rw [← div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))]
    refine (Real.pow_div_factorial_le_exp _ (by positivity) m).trans ?_
    rw [mul_comm (4:ℝ),Real.exp_nat_mul,pow_mul]
    have he : Real.exp 4 ≤ (2:ℝ)^7 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 4).trans (by norm_num)
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hx : 1 ≤ (2:ℝ)^(7*q) * ∏ i ∈ s.erase j, |a i| := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4*(q:ℝ))^m)
    rw [mul_one]
    exact hg.trans ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(7*q))).trans_eq
      (by ring))
  rw [← mul_prod_erase s (fun i => |a i|) hj]
  refine (one_le_mul_of_one_le_of_one_le (hmin j hj) hx).trans_eq ?_
  rw [show 9*q = 2*q+7*q by omega,pow_add,pow_mul (2:ℝ) 2 q]
  ring

/-! ### Multiplying the consecutive blocks -/

lemma interval_prod {q m : ℕ} (hq : 0 < q)
    (hmin : ∀ j ∈ Icc 1 m, 1 ≤ (4:ℝ)^q * |rem23 j|)
    (hs : ∀ i j : ℕ, i < j → j-i < q → 1 ≤ 2*(q:ℝ)*|rem23 j - rem23 i|)
    {n : ℕ} (hn : n ≤ m) :
    1 ≤ (2:ℝ)^(9*(n+q)) * ∏ j ∈ Icc 1 n, |rem23 j| := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let k := n-q
    have hu : ∀ j ∈ Icc (k+1) n, 1 ≤ (4:ℝ)^q * |rem23 j| := by
      intro j hj
      obtain ⟨hl,hh⟩ := mem_Icc.mp hj
      exact hmin j (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hv : NatSpaced (Icc (k+1) n) (fun i => 2*(q:ℝ)*rem23 i) := by
      intro i hi j hj hne
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(q:ℝ))]
      rcases lt_or_gt_of_ne hne with hh|hh
      · rw [abs_sub_comm]
        exact hs i j hh (by unfold k at *; omega)
      · exact hs j i hh (by unfold k at *; omega)
    have hh := block_prod hq hu hv
    by_cases h : n ≤ q
    · have hk : k = 0 := by unfold k; omega
      rw [hk] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 9*q ≤ 9*(n+q))) (by positivity))
    have ht := ih k (by unfold k; omega) (by unfold k; omega)
    have hd : Disjoint (Icc 1 k) (Icc (k+1) n) := by
      rw [disjoint_left]
      intro i hi hj
      simp only [mem_Icc] at hi hj
      omega
    have he : Icc 1 n = Icc 1 k ∪ Icc (k+1) n := by
      ext i
      simp only [mem_union,mem_Icc]
      unfold k
      omega
    rw [he,prod_union hd,show 9*(n+q) = 9*(k+q)+9*q by unfold k; omega,pow_add]
    exact (one_le_mul_of_one_le_of_one_le ht hh).trans_eq (by ring)

lemma full_prod (n : ℕ) :
    1 ≤ (2:ℝ)^(18*n) * ∏ j ∈ Icc 1 n, |rem23 j| := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨q,hq,hl,hs⟩ := best_den (show 0 < n by omega)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hq
  exact (interval_prod h1 hl hs le_rfl).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 9*(n+q) ≤ 18*n)) (by positivity))

/-! ### Passing from angular distance to chords -/

def beat : ℂ := charAt tempo 3

lemma tempo_bound : 0 < tempo ∧ tempo ≤ 16 := by
  have hp : 0 < Real.log 2 := by linarith [low_log_two]
  unfold tempo
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hp]
  linarith [low_log_two,Real.pi_lt_four]

lemma tempo_period : charAt tempo 2 = 1 := by
  have h : ((Real.log 2:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show Real.log 2 ≠ 0 by linarith [low_log_two])
  unfold charAt phase tempo
  rw [Nat.cast_ofNat,show ((2*Real.pi/Real.log 2:ℝ):ℂ) * I * Real.log 2 =
    2 * Real.pi * I by push_cast; field_simp,Complex.exp_two_pi_mul_I]

lemma beat_norm : ‖beat‖ = 1 := phase_norm _ _

lemma beat_power (k : ℕ) :
    beat ^ k = Complex.exp (I * ((2*Real.pi*rem23 k:ℝ):ℂ)) := by
  have h : ((Real.log 2:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show Real.log 2 ≠ 0 by linarith [low_log_two])
  unfold beat charAt phase
  rw [← Complex.exp_nat_mul]
  have he : (k:ℂ) * ((tempo:ℂ)*I*Real.log (3:ℕ)) =
      I * ((2*Real.pi*rem23 k:ℝ):ℂ) + (round (k*alpha23):ℂ) * (2*Real.pi*I) := by
    unfold rem23 tempo
    generalize round (k*alpha23) = j
    unfold alpha23
    push_cast
    field_simp
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma beat_chord (k : ℕ) : |rem23 k| ≤ ‖beat^k - 1‖ := by
  have h : |rem23 k| ≤ 1/2 := abs_sub_round _
  have hp := Real.pi_pos
  have hu : |Real.pi*rem23 k| ≤ Real.pi / 2 := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by ring)
  have hh := Real.mul_abs_le_abs_sin hu
  rw [abs_mul,abs_of_pos hp,show 2/Real.pi * (Real.pi*|rem23 k|) =
    2 * |rem23 k| by field_simp] at hh
  rw [beat_power,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),show 2*Real.pi*rem23 k/2 = Real.pi*rem23 k by ring]
  linarith [abs_nonneg (rem23 k)]

lemma beat_prod (n : ℕ) :
    1 ≤ (2:ℝ)^(18*n) * ∏ j ∈ Icc 1 n, ‖beat^j - 1‖ := by
  exact (full_prod n).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => beat_chord j))
    (by positivity))

/-! ### Vandermonde inversion on the rotation orbit -/

lemma beat_sub {i j : ℕ} (hj : j ≤ i) :
    ‖beat^i - beat^j‖ = ‖beat^(i-j) - 1‖ := by
  have he : beat^i-beat^j = (beat^(i-j)-1)*beat^j := by
    rw [sub_mul,one_mul,← pow_add,Nat.sub_add_cancel hj]
  rw [he,norm_mul,norm_pow,beat_norm,one_pow,mul_one]

lemma beat_weight {i m : ℕ} (hi : i ≤ m) :
    1 ≤ (2:ℝ)^(18*m) * ∏ j ∈ (range (m+1)).erase i, ‖beat^i - beat^j‖ := by
  have hs : (range (m+1)).erase i = range i ∪ Ioc i m := by
    ext j
    simp only [mem_erase,mem_range,mem_union,mem_Ioc]
    omega
  have hd : Disjoint (range i) (Ioc i m) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_range.mp hj).not_ge (mem_Ioc.mp hj').1.le
  have hl : (∏ j ∈ range i, ‖beat^i-beat^j‖) = ∏ j ∈ Icc 1 i, ‖beat^j-1‖ := by
    refine prod_bij (fun j _ => i-j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro j hj k hk he
      simp only [mem_range] at hj hk
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨i-j,mem_range.mpr (by omega),by omega⟩
    · intro j hj
      exact beat_sub (mem_range.mp hj).le
  have hr : (∏ j ∈ Ioc i m, ‖beat^i-beat^j‖) = ∏ j ∈ Icc 1 (m-i), ‖beat^j-1‖ := by
    refine prod_bij (fun j _ => j-i) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Ioc] at hj
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro j hj k hk he
      simp only [mem_Ioc] at hj hk
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨i+j,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro j hj
      rw [norm_sub_rev]
      exact beat_sub (mem_Ioc.mp hj).1.le
  rw [hs,prod_union hd,hl,hr,show 18*m = 18*i+18*(m-i) by omega,pow_add]
  exact (one_le_mul_of_one_le_of_one_le (beat_prod i) (beat_prod (m-i))).trans_eq (by ring)

lemma beat_cancel {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x : ℕ → ℂ)
    {D : ℝ} (hd : 0 ≤ D) (hx : ∀ j ∈ s, ‖x j‖ ≤ D)
    {c : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ j ≤ s.card, ‖samples (insert i s) c x j‖ ≤ B) :
    ‖c i‖ * (∏ k ∈ s, ‖x i - x k‖) ≤ B * (1+D)^s.card := by
  induction s using Finset.induction_on generalizing c B with
  | empty => simpa [samples] using hu 0 (le_refl _)
  | @insert k s hk ih =>
    have hik : i ≠ k := fun he => hi (he ▸ mem_insert_self _ _)
    have his : i ∉ s := fun h => hi (mem_insert_of_mem h)
    let v := fun j => c j * (x j - x k)
    have hv (j : ℕ) (hj : j ≤ s.card) :
        ‖samples (insert i s) v x j‖ ≤ B * (1+D) := by
      have he : samples (insert i s) v x j = samples (insert i (insert k s)) v x j := by
        rw [insert_comm i k s]
        have hki : k ∉ insert i s := by simp [hik.symm,hk]
        unfold samples
        rw [sum_insert hki]
        simp [v]
      rw [he]
      unfold v
      rw [samples_step]
      have h1 := hu j (by rw [card_insert_of_notMem hk]; omega)
      have h2 := hu (j+1) (by rw [card_insert_of_notMem hk]; omega)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      exact (add_le_add h2 (mul_le_mul (hx k (mem_insert_self _ _)) h1 (norm_nonneg _) hd)).trans_eq (by ring)
    have ht := ih his (fun l hl => hx l (mem_insert_of_mem hl)) (by positivity) hv
    rw [prod_insert hk,card_insert_of_notMem hk,pow_succ]
    unfold v at ht
    rw [norm_mul] at ht
    convert ht using 1 <;> ring

lemma beat_coeff {m : ℕ} {u : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ j ≤ m, ‖samples (range (m+1)) u (fun i => beat^i) j‖ ≤ B)
    {i : ℕ} (hi : i ≤ m) : ‖u i‖ ≤ (2:ℝ)^(19*m) * B := by
  have hi' : i ∈ range (m+1) := mem_range.mpr (by omega)
  let s := (range (m+1)).erase i
  have hc : s.card = m := by unfold s; rw [card_erase_of_mem hi',card_range,Nat.add_sub_cancel]
  have hx : ∀ j ∈ s, ‖beat^j‖ ≤ 1 := fun j _ => by rw [norm_pow,beat_norm,one_pow]
  have hv : ∀ j ≤ s.card, ‖samples (insert i s) u (fun i => beat^i) j‖ ≤ B := by
    rw [hc,show insert i s = range (m+1) from insert_erase hi']
    exact hu
  have he : ‖u i‖ * (∏ j ∈ s, ‖beat^i-beat^j‖) ≤ B * (1+(1:ℝ))^s.card :=
    beat_cancel (s := s) (i := i) (c := u) (notMem_erase i (range (m+1)))
      (fun j => beat^j) zero_le_one hx hb hv
  rw [hc,one_add_one_eq_two] at he
  calc
    _ ≤ ‖u i‖ * ((2:ℝ)^(18*m) * ∏ j ∈ s, ‖beat^i-beat^j‖) :=
      le_mul_of_one_le_right (norm_nonneg _) (beat_weight hi)
    _ = (2:ℝ)^(18*m) * (‖u i‖ * ∏ j ∈ s, ‖beat^i-beat^j‖) := by ring
    _ ≤ (2:ℝ)^(18*m)*(B*2^m) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [show 19*m = 18*m+m by omega,pow_add]; ring

/-! ### Intensity as a Laurent polynomial -/

def v3 (i : ℕ) := i.factorization 3

def coeffAt (a : ℕ → ℝ) (b y : ℝ) (i : ℕ) :=
  (a i:ℂ) * Complex.exp (((b:ℂ)+I*y) * Real.log i)

def shiftIndex (k : ℕ) (p : ℕ × ℕ) := v3 p.1 + (k-v3 p.2)

lemma twist_signal (ha : TwoGen N a 2 3) {t : ℝ} (ht : charAt t 2 = 1) (b y : ℝ) :
    signal N a ((b:ℂ)+I*(y+t:ℝ)) =
      ∑ i ∈ Icc 1 N, coeffAt a b y i * charAt t 3 ^ v3 i := by
  refine sum_congr rfl fun i hi => ?_
  by_cases hh : a i = 0
  · simp [hh,coeffAt]
  have he : charAt t i = charAt t 3 ^ v3 i := by
    obtain ⟨r,s,rfl⟩ := ha i hi hh
    rw [v3,tag Nat.prime_two Nat.prime_three (by decide),char_mul (by positivity) (by positivity),
      char_power (by decide : 0 < 2),char_power (by decide : 0 < 3),ht,one_pow,one_mul]
  rw [← he,coeffAt,charAt,phase, mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

lemma unit_conj_pow {i k : ℕ} (hi : i ≤ k) (hz : ‖z‖ = 1) :
    z^k * conj (z^i) = z^(k-i) := by
  have hh : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have he : z^k = z^(k-i)*z^i := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [he,mul_assoc,map_pow,← mul_pow,hh,one_pow,mul_one]

lemma v3_le {i : ℕ} (hi : i ∈ Icc 1 N) : v3 i ≤ Nat.log 3 N := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact Nat.le_log_of_pow_le (by decide : 1 < 3)
    ((Nat.ordProj_le 3 (by omega : i ≠ 0)).trans hu)

lemma twisted_power (ha : TwoGen N a 2 3) {t : ℝ} (ht : charAt t 2 = 1) (b y : ℝ) :
    charAt t 3 ^ Nat.log 3 N * (powerAt N a b (y+t):ℂ) =
    ∑ p ∈ pairs N, (coeffAt a b y p.1 * conj (coeffAt a b y p.2)) *
      charAt t 3 ^ shiftIndex (Nat.log 3 N) p := by
  let z := charAt t 3
  have hz : ‖z‖ = 1 := phase_norm _ _
  rw [powerAt,twist_signal ha ht b y,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,
    sum_mul_sum,pairs,Finset.sum_product,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_mul,shiftIndex,pow_add,← unit_conj_pow (v3_le hj) hz]
  simp only [z]
  ring

def twiceLog (N : ℕ) := 2 * Nat.log 3 N

def rawPair (a : ℕ → ℝ) (b y : ℝ) (p : ℕ × ℕ) :=
  coeffAt a b y p.1 * conj (coeffAt a b y p.2)

def lag (N : ℕ) (a c : ℕ → ℝ) (b y : ℝ) (j : ℕ) :=
  ∑ p ∈ (pairs N).filter (fun p => shiftIndex (Nat.log 3 N) p = j),
    (rawPair a b y p - rawPair c b y p)

def atUnit (m : ℕ) (u : ℕ → ℂ) (z : ℂ) := ∑ j ∈ range (m+1), u j * z^j

lemma lag_identity (ha : TwoGen N a 2 3) (hc : TwoGen N c 2 3)
    {t : ℝ} (ht : charAt t 2 = 1) (b y : ℝ) :
    atUnit (twiceLog N) (lag N a c b y) (charAt t 3) =
      charAt t 3 ^ Nat.log 3 N * ((powerAt N a b (y+t) - powerAt N c b (y+t) : ℝ):ℂ) := by
  have hh : ∀ p ∈ pairs N, shiftIndex (Nat.log 3 N) p ∈ range (twiceLog N+1) := by
    intro p hp
    have hu := v3_le (mem_product.mp hp).1
    rw [shiftIndex,twiceLog,mem_range]
    omega
  rw [ofReal_sub,mul_sub,twisted_power ha ht,twisted_power hc ht,← sum_sub_distrib,
    ← sum_fiberwise_of_maps_to hh,atUnit]
  refine sum_congr rfl fun j _ => ?_
  rw [lag,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2,sub_mul]
  rfl

lemma lag_norm (ha : TwoGen N a 2 3) (hc : TwoGen N c 2 3)
    {t : ℝ} (ht : charAt t 2 = 1) (b y : ℝ) :
    ‖atUnit (twiceLog N) (lag N a c b y) (charAt t 3)‖ =
      |powerAt N a b (y+t) - powerAt N c b (y+t)| := by
  rw [lag_identity ha hc ht,norm_mul,norm_pow,charAt,phase_norm,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

lemma char_beat (j : ℕ) : charAt (j*tempo) 3 = beat^j := by
  induction j with
  | zero => simp [charAt,phase]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,charAt,phase_add,pow_succ]
    exact congrArg₂ (· * ·) ih rfl

lemma lag_samples (ha : TwoGen N a 2 3) (hc : TwoGen N c 2 3) (b y : ℝ) (j : ℕ) :
    ‖samples (range (twiceLog N+1)) (lag N a c b y) (fun i => beat^i) j‖ =
      |powerAt N a b (y+j*tempo) - powerAt N c b (y+j*tempo)| := by
  rw [← lag_norm ha hc (char_nat 2 tempo_period j),char_beat]
  unfold samples atUnit
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← pow_mul,← pow_mul,mul_comm i j]

/-! ### Choice of the observation window -/

lemma lg_three (hN : 2 ≤ N) : (2:ℝ)^(Nat.log 3 N) ≤ N ∧
    (Nat.log 3 N:ℝ) ≤ 2*Real.log N := by
  have hn := Nat.pow_log_le_self 3 (show N ≠ 0 by omega)
  have he : (2:ℝ)^(Nat.log 3 N) ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (Nat.log 3 N)).trans hn
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hh
  refine ⟨he,?_⟩
  linarith [mul_le_mul_of_nonneg_left low_log_two (Nat.cast_nonneg (α := ℝ) (Nat.log 3 N))]

lemma in_window (hN : 2 ≤ N) (hy : |y| ≤ 32) {j : ℕ} (hj : j ≤ twiceLog N) :
    |y+j*tempo| ≤ 128*Real.log N := by
  have hh : 1/2 ≤ Real.log N := low_log_two.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hj' : (j:ℝ) ≤ 2*(Nat.log 3 N:ℝ) := by unfold twiceLog at hj; exact_mod_cast hj
  have ht := mul_le_mul_of_nonneg_left tempo_bound.2 (Nat.cast_nonneg j)
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) tempo_bound.1.le)]
  linarith [(lg_three hN).2]

lemma sample_cost (hN : 2 ≤ N) :
    ((twiceLog N:ℝ)+1) * (2:ℝ)^(19*twiceLog N) ≤ (N:ℝ)^40 := by
  have hh : (twiceLog N:ℝ)+1 ≤ (2:ℝ)^twiceLog N := by
    exact_mod_cast (show twiceLog N+1 ≤ 2^twiceLog N from Nat.lt_two_pow_self)
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^(19*twiceLog N))).trans ?_
  rw [← pow_add,show twiceLog N+19*twiceLog N = Nat.log 3 N*40 by unfold twiceLog; omega,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (lg_three hN).1 _

/-! ### Extension to all heights and conclusion -/

lemma lag_max {m : ℕ} {u : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ j ≤ m, ‖samples (range (m+1)) u (fun i => beat^i) j‖ ≤ B)
    (hz : ‖z‖ = 1) : ‖atUnit m u z‖ ≤ ((m:ℝ)+1) * (2:ℝ)^(19*m) * B := by
  calc
    _ ≤ ∑ _i ∈ range (m+1), (2:ℝ)^(19*m)*B := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul,norm_pow,hz,one_pow,mul_one]
      exact beat_coeff hb hu (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,mul_assoc]

def Window (N : ℕ) (a c : ℕ → ℝ) (δ : ℝ) :=
  ∀ b ∈ bands, ∀ y : ℝ, |y| ≤ 128*Real.log N →
    |powerAt N a b y - powerAt N c b y| ≤ δ

lemma extend_window {δ : ℝ} (hN : 2 ≤ N) (hs : TwoGen N a 2 3) (ht : TwoGen N c 2 3)
    (hd : 0 ≤ δ) (hw : Window N a c δ) : Reads N a c ((N:ℝ)^40 * δ) := by
  intro b hb x
  obtain ⟨d,hd',_,n,_,he⟩ := oriented Nat.prime_two x
  let y := x-n*d
  have hx : x = y+n*d := by unfold y; ring
  have hu : ∀ j ≤ twiceLog N, ‖samples (range (twiceLog N+1))
      (lag N a c b y) (fun i => beat^i) j‖ ≤ δ := by
    intro j hj
    rw [lag_samples hs ht]
    exact hw b hb _ (in_window hN he hj)
  rw [hx,← lag_norm hs ht (char_nat 2 hd' n)]
  exact (lag_max hd hu (phase_norm _ _)).trans (mul_le_mul_of_nonneg_right (sample_cost hN) hd)

lemma window_stability {δ : ℝ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hs : TwoGen N a 2 3) (ht : TwoGen N c 2 3)
    (hd : 0 ≤ δ) (hw : Window N a c δ) :
    L N a c ≤ 2 * (N:ℝ)^(finalExp 600 + 40) * δ := by
  have hh := two_stability hN ha hc (by positivity : 0 ≤ (N:ℝ)^40 * δ) (extend_window hN hs ht hd hw)
    Nat.prime_two Nat.prime_three (by decide) hs
  exact hh.trans_eq (by rw [pow_add]; ring)

end Conjectures.TriangleLogSaving.WindowProof
end

open Conjectures.TriangleLogSaving.WindowProof

theorem Conjectures.TriangleLogSaving.Wl02 : (open scoped Classical in
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1
let I := fun (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 N,
   (a n:ℂ) * Complex.exp (((b:ℂ)+Complex.I*y) * Real.log n)‖^2
let on23 := fun (N : ℕ) (a : ℕ → ℝ) =>
 ∀ n ∈ Finset.Icc 1 N, a n ≠ 0 → ∃ r s : ℕ, n = 2^r*3^s
∃ A C H : ℝ, 0 < H ∧ 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a c, P N a → P N c →
 on23 N a → on23 N c →
 ∀ δ : ℝ, 0 < δ →
 (∀ b ∈ ({0,1/2,Real.sqrt 2/2} : Finset ℝ), ∀ y : ℝ, |y| ≤ H*Real.log N → |I N a b y - I N c b y| ≤ δ) →
 (∑ n ∈ Finset.Icc 1 N, |a n-c n|) ≤ C*(N:ℝ)^A * δ) := by
  intro P I on23
  refine ⟨((finalExp 600 + 40 : ℕ):ℝ), 2, 128, by norm_num, ?_, by norm_num, ?_⟩
  · exact Nat.cast_pos.mpr (by omega)
  · intro N hN a c ha hc hs ht δ hd hr
    rw [Real.rpow_natCast]
    exact window_stability hN ha hc hs ht hd.le hr
