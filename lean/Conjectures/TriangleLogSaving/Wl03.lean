import Mathlib
import Conjectures.TriangleLogSaving.Dq01

/-!
WL03. The two reflections give a progression of spacing 2/(1+log N)^2.
For large N a subsequence supplies enough separated interpolation nodes.
A second interpolation in the imaginary direction removes the lower bound
on the denominator. The determinant estimate is then propagated along
periods of log 2, twisting the exponent of 3 on one common circle.
A finite sample argument handles the remaining bounded range of N.

The half-plane transfer and the real sample estimates use the verified
Bands lemmas of Dq01. The recurrence for the varying step adapts Bands.recover.
-/

noncomputable section
namespace Conjectures.TriangleLogSaving.WLProof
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

theorem signal_conj : conj (signal N a z) = signal N a (conj z) := by
  simp only [signal,map_sum,map_mul,←Complex.exp_conj,Complex.conj_ofReal]

theorem signal_diff : Differentiable ℂ (signal N a) := by
  unfold signal
  fun_prop

theorem signal_zero (h : Prob N a) : signal N a 0 = 1 := by
  simpa [signal] using congrArg (fun r : ℝ => (r:ℂ)) h.2

section
def S (N : ℕ) (a c : ℕ → ℝ) (z : ℂ) := signal N a z + signal N c z

def R (N : ℕ) (a c : ℕ → ℝ) (z : ℂ) :=
  (signal N a z - signal N c z) / S N a c z

variable {δ K : ℝ} {w : ℂ}
end

section
variable {δ K : ℝ} {w : ℂ}

def cost (N : ℕ) (K δ : ℝ) := 2 * (N:ℝ)^4 * δ * K^2
end

lemma rt_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  constructor <;> norm_num

section
variable {δ K : ℝ}

def Safe (N : ℕ) (a c : ℕ → ℝ) (K : ℝ) (z : ℂ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 + Real.sqrt 2 →
    1 ≤ K*‖S N a c (z+x)‖ ∧ 1 ≤ K*‖S N a c (-(z+x))‖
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

def badErr (N : ℕ) (a c : ℕ → ℝ) (K : ℝ) (n : ℕ) : ℝ :=
  L N a c * (N:ℝ)^4 * (2*(N:ℝ)^20 / 2^n + gain n * (1/K))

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

lemma sample_cancel {s : Finset α} {i : α} (hi : i ∉ s) (x : α → ℂ)
    {D : ℝ} (hd : 0 ≤ D) (hx : ∀ j ∈ s, ‖x j‖ ≤ D)
    {c : α → ℂ} {B : ℝ} (hb : 0 ≤ B)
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

section
variable {α : Type*}

lemma sample_recover {s : Finset α} {i : α} (hi : i ∈ s) (x : α → ℂ)
    {D T : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T) (hx : ∀ j ∈ s, ‖x j‖ ≤ D)
    (hg : ∀ j ∈ s, j ≠ i → 1 ≤ T * ‖x i - x j‖)
    {c : α → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ j < s.card, ‖samples s c x j‖ ≤ B) :
    ‖c i‖ ≤ ((1+D)*T)^(s.card-1) * B := by
  have hp : 1 ≤ T^(s.erase i).card * ∏ k ∈ s.erase i, ‖x i - x k‖ := by
    have hh : (∏ _k ∈ s.erase i, (1:ℝ)) ≤ ∏ k ∈ s.erase i, T * ‖x i - x k‖ := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun k hk => hg k (mem_of_mem_erase hk) (ne_of_mem_erase hk))
    simpa only [prod_const_one,prod_mul_distrib,prod_const] using hh
  have huv (j : ℕ) (hj : j ≤ (s.erase i).card) :
      ‖samples (insert i (s.erase i)) c x j‖ ≤ B := by
    rw [insert_erase hi]
    exact hu j (by have := card_erase_add_one hi; omega)
  have he := sample_cancel (notMem_erase i s) x hd
    (fun j hj => hx j (mem_of_mem_erase hj)) hb huv
  rw [← card_erase_of_mem hi,mul_pow]
  calc
    _ ≤ ‖c i‖ * (T^(s.erase i).card * ∏ k ∈ s.erase i, ‖x i - x k‖) :=
      le_mul_of_one_le_right (norm_nonneg _) hp
    _ = (‖c i‖ * ∏ k ∈ s.erase i, ‖x i - x k‖) * T^(s.erase i).card := by ring
    _ ≤ B * (1+D)^(s.erase i).card * T^(s.erase i).card :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring
end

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

/-! ### Rotation of the second prime variable at each sampling time -/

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

/-! ### The two observation lines and their reflection identities -/

section
def width (N : ℕ) := 1/(1+Real.log N)^2

def mesh (N : ℕ) := 2 * width N

def WLRead (N : ℕ) (a c : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ b ∈ ({0,width N} : Finset ℝ), ∀ t : ℝ, |powerAt N a b t - powerAt N c b t| ≤ δ

lemma width_nonneg (N : ℕ) : 0 ≤ width N := by unfold width; positivity

lemma mesh_nonneg (N : ℕ) : 0 ≤ mesh N := by unfold mesh; exact mul_nonneg (by norm_num) (width_nonneg N)

lemma mesh_bounds (hN : 1 ≤ N) : 0 < mesh N ∧ mesh N ≤ 2 ∧ 1 ≤ (N:ℝ)^2 * mesh N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_nonneg hn
  have hu := Real.log_le_sub_one_of_pos (by linarith : 0 < (N:ℝ))
  have hs : (1+Real.log N)^2 ≤ (N:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold mesh width
  rw [← mul_div_assoc,mul_one]
  refine ⟨by positivity,?_,?_⟩
  · exact div_le_self (by norm_num) (one_le_pow₀ (by linarith))
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    linarith [sq_nonneg (N:ℝ)]

variable {δ K : ℝ} {w : ℂ}

lemma w_nonneg (h : b ∈ ({0,width N} : Finset ℝ)) : 0 ≤ b := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact le_rfl
  · exact width_nonneg N

lemma wstrip_aux (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hb : b ∈ ({0,width N} : Finset ℝ))
    (he : z+w = 2*(b:ℂ)) (hz : z.re ≤ 4) (hle : w.re ≤ z.re) :
    ‖signal N a z * signal N a w - signal N c z * signal N c w‖ ≤ (N:ℝ)^4 * δ := by
  have hre := congrArg Complex.re he
  simp at hre
  have h0 := w_nonneg hb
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

lemma wstrip (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hb : b ∈ ({0,width N} : Finset ℝ))
    (he : z+w = 2*(b:ℂ)) (hz : z.re ≤ 4) (hw : w.re ≤ 4) :
    ‖signal N a z * signal N a w - signal N c z * signal N c w‖ ≤ (N:ℝ)^4 * δ := by
  rcases le_total w.re z.re with h|h
  · exact wstrip_aux hN ha hc hd hr hb he hz h
  · rw [mul_comm (signal N a z),mul_comm (signal N c z)]
    exact wstrip_aux hN ha hc hd hr hb ((add_comm _ _).trans he) hw h

lemma wreflect (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hb : b ∈ ({0,width N} : Finset ℝ))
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
  have h := wstrip hN ha hc hd hr hb he hz hw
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

section
variable {δ K : ℝ}

def stair (N i : ℕ) := (i:ℝ) * mesh N

lemma stair_nonneg (N i : ℕ) : 0 ≤ stair N i := mul_nonneg (by positivity) (mesh_nonneg _)

lemma w_orbit (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hz : |z.re| ≤ 1)
    (hl : Safe N a c K z) (i : ℕ) (hi : stair N i ≤ 2) :
    ‖R N a c (z + stair N i) - R N a c z‖ ≤ i * (2 * cost N K δ) := by
  obtain ⟨hlz,huz⟩ := abs_le.mp hz
  have f (j : ℕ) (hj : stair N j ≤ 2) :=
    hl (stair N j) (stair_nonneg N j) (by linarith [rt_bounds.1])
  have up (j : ℕ) (hj : stair N j ≤ 2) : (z + stair N j).re ≤ 4 := by
    simp only [add_re, ofReal_re]
    linarith
  have low (j : ℕ) : (-(z + (stair N j : ℂ))).re ≤ 4 := by
    simp only [neg_re,add_re, ofReal_re]
    linarith [stair_nonneg N j]
  induction i with
  | zero => simp [stair]
  | succ i ih =>
    have he : stair N (i+1) = stair N i + 2 * width N := by
      unfold stair mesh
      rw [Nat.cast_succ,add_mul,one_mul]
    have hi0 : stair N i ≤ 2 := by linarith [width_nonneg N]
    have h1 := wreflect hN ha hc hd hr (b := 0) (by simp)
      (by simp) (up i hi0) (low i) (f i hi0).1 (f i hi0).2
    have h2 := wreflect hN ha hc hd hr (b := width N) (by simp)
      (by rw [he]; push_cast; ring) (up (i+1) hi) (low i) (f (i+1) hi).1 (f i hi0).2
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*_)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (R N a c (z + stair N i)) _).trans
      (add_le_add ?_ (ih hi0))
    have ht := (norm_sub_le _ _).trans (add_le_add h2 h1)
    rw [add_sub_add_right_eq_sub,← two_mul] at ht
    exact ht

lemma det_stair (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hz : |z.re| ≤ 1)
    (hl : Safe N a c K z) (i : ℕ) (hi : stair N i ≤ 2) :
    ‖det N a c (z + stair N i) z‖ ≤ 8 * i * (N:ℝ)^12 * K^2 * δ := by
  have hn (j : ℕ) (hj : stair N j ≤ 2) : S N a c (z + stair N j) ≠ 0 := by
    have hu := (hl (stair N j) (stair_nonneg N j) (by linarith [rt_bounds.1])).1
    intro he
    norm_num [he] at hu
  have hz0 : S N a c z ≠ 0 := by simpa [stair] using hn 0 (by norm_num [stair])
  have hi4 : (z + stair N i).re ≤ 4 := by
    simp only [add_re, ofReal_re]
    linarith [(abs_le.mp hz).2]
  have h4 : z.re ≤ 4 := by linarith [(abs_le.mp hz).2]
  suffices 2 * ‖det N a c (z + stair N i) z‖ ≤ 2 * (8 * i * (N:ℝ)^12 * K^2 * δ) by linarith
  calc
    _ = ‖(R N a c (z+stair N i) - R N a c z) * S N a c (z+stair N i) * S N a c z‖ := by
      rw [← det_identity (hn i hi) hz0,norm_mul,Complex.norm_ofNat]
    _ ≤ (i * (2 * cost N K δ)) * (2*(N:ℝ)^4) * (2*(N:ℝ)^4) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (w_orbit hN ha hc hd hr hz hl i hi) (upper hN ha hc hi4)
        (norm_nonneg _) (by unfold cost; positivity)) (upper hN ha hc h4)
        (norm_nonneg _) (by unfold cost; positivity)
    _ = _ := by unfold cost; ring
end

/-! ### Selecting widely spaced steps of the reflection sequence -/

lemma stride {m : ℕ} (hN : 1 ≤ N) (hm : 0 < m) (hh : (m:ℝ)*mesh N ≤ 1) :
    ∃ l : ℕ, (l:ℝ) ≤ (N:ℝ)^2 ∧ 1 ≤ (m:ℝ)*stair N l ∧ (m:ℝ)*stair N l ≤ 2 := by
  obtain ⟨hp,_,hb⟩ := mesh_bounds hN
  let t := (m:ℝ)*mesh N
  have ht : 0 < t := by unfold t; positivity
  let l := ⌈1/t⌉₊
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : mesh N ≤ t := le_mul_of_one_le_left hp.le hm1
  have h1 : 1/t ≤ (↑(N^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,div_le_iff₀ ht]
    exact hb.trans (mul_le_mul_of_nonneg_left h0 (sq_nonneg _))
  have hl : l ≤ N^2 := Nat.ceil_le.mpr h1
  have home : (m:ℝ)*stair N l = (l:ℝ)*t := by unfold stair t; ring
  refine ⟨l,by exact_mod_cast hl,?_⟩
  rw [home]
  refine ⟨(div_le_iff₀ ht).mp (Nat.le_ceil _),?_⟩
  have hu : (l:ℝ)*t ≤ (1/t+1)*t :=
    mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le ht.le
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at hu
  exact hu.trans (by unfold t; linarith)

lemma stair_mul (N l i : ℕ) : stair N (i*l) = (i:ℝ)*stair N l := by
  rw [stair,stair,Nat.cast_mul,mul_assoc]

lemma stair_le {l m i : ℕ} (hi : i < m) (hu : (m:ℝ)*stair N l ≤ 2) :
    stair N (i*l) ≤ 2 := by
  rw [stair_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (stair_nonneg N l)).trans hu

lemma spaced_small {n : ℕ} {u : ℕ → ℂ} {s : Finset ℕ} (hs : s.card = n)
    {d : ℝ} (hd0 : 0 < d) (hd1 : 1 ≤ n*d)
    (hu : ∀ i ∈ s, ‖u i‖ = i*d)
    (hr : ∀ i ∈ s, ‖u i‖ ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M B : ℝ} (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M)
    (hp : 0 ≤ B) (hv : ∀ i ∈ s, ‖f (u i)‖ ≤ B) (hz : ‖z‖ ≤ 4) :
    ‖f z‖ ≤ M / 2^n + gain n * B := by
  let p := fun w : ℂ => ‖w‖ / d
  have heq (i : ℕ) (hi : i ∈ s) : p (u i) = i := by
    unfold p
    rw [hu i hi,mul_div_cancel_right₀ _ hd0.ne']
  have hc : (s.image u).card = n := by
    refine (card_image_iff.mpr ?_).trans hs
    intro i hi j hj he
    have hh := congrArg p he
    rw [heq i hi,heq j hj] at hh
    exact_mod_cast hh
  have ht : ∀ t ∈ s.image u, ‖t‖ ≤ 4 := by
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr i hi
  have hd : ∀ x ∈ s.image u, ∀ y ∈ s.image u,
      |p x - p y| ≤ (2*(s.image u).card:ℝ) * ‖x-y‖ := by
    intro x _ y _
    unfold p
    rw [hc,← sub_div,abs_div,abs_of_pos hd0,div_le_iff₀ hd0,mul_right_comm]
    exact (abs_norm_sub_norm_le _ _).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have hs' : Spaced (s.image u) p := by
    intro x hx y hy hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [heq i hi,heq j hj]
    rcases lt_trichotomy i j with h|h|h
    · have h1 : (i:ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [neg_le_abs ((i:ℝ)-j)]
    · subst j; contradiction
    · have h1 : (j:ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [le_abs_self ((i:ℝ)-j)]
  have he : ∀ x ∈ s.image u, ‖f x‖ ≤ B * 12^n * weight (s.image u) x := by
    intro x hx
    have h1 := weight_lower hs' hd hx
    rw [hc] at h1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mul_assoc]
    exact (hv i hi).trans (le_mul_of_one_le_right hp h1)
  have ht' := small_values ht hf hb he hz
  rw [hc] at ht'
  refine ht'.trans_eq ?_
  unfold gain
  ring

lemma w_extend {δ K M : ℝ} (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hz : |z.re| ≤ 1)
    (hl : Safe N a c K z) (m : ℕ) (hm : 0 < m) (hh : (m:ℝ)*mesh N ≤ 1)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖det N a c (z+t) z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 4) :
    ‖det N a c (z+w) z‖ ≤ M / 2^m +
      gain m * (8 * m * (N:ℝ)^12 * K^2 * ((N:ℝ)^2*δ)) := by
  let f := fun t => det N a c (z+t) z
  have hf : Differentiable ℂ f := by
    have da : Differentiable ℂ (signal N a) := signal_diff
    have dc : Differentiable ℂ (signal N c) := signal_diff
    unfold f det
    fun_prop
  obtain ⟨l,h1,h2,h3⟩ := stride hN hm hh
  have hl0 : 0 < stair N l :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h2) (by positivity)
  let u := fun i : ℕ => (stair N (i*l) : ℂ)
  have he (i : ℕ) : ‖u i‖ = (i:ℝ)*stair N l := by
    unfold u
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (stair_nonneg _ _),stair_mul]
  have hu (i : ℕ) (hi : i ∈ range m) : ‖u i‖ ≤ 4 := by
    rw [he,← stair_mul]
    exact (stair_le (mem_range.mp hi) h3).trans (by norm_num)
  refine spaced_small (card_range m) hl0 h2 (fun i _ => he i) hu hf hb (by positivity) ?_ hw
  intro i hi
  have him := mem_range.mp hi
  refine (det_stair hN ha hc hd hr hz hl _ (stair_le him h3)).trans ?_
  rw [Nat.cast_mul]
  calc
    _ ≤ 8 * ((m:ℝ) * (N:ℝ)^2) * (N:ℝ)^12 * K^2 * δ := by gcongr
    _ = _ := by ring

/-! ### Controlling the determinant for the varying line spacing -/

lemma w_good {δ K : ℝ} {w : ℂ} (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hz : z.re = 0)
    (hw : ‖w‖ ≤ 4) (m : ℕ) (hm : 0 < m) (hmesh : (m:ℝ)*mesh N ≤ 1) {n : ℕ} {s : Finset ℕ} (hs : s.card = n)
    (hl : ∀ i ∈ s, i < 2*n ∧ Safe N a c K (z + level n i)) :
    ‖det N a c (z+w) z‖ ≤ goodErr N a c K ((N:ℝ)^2*δ) m n := by
  let f := fun u => det N a c (z+u+w) (z+u)
  have hb (t : ℂ) (ht : ‖t‖ = 20) : ‖f t‖ ≤ outer N a c := by
    apply det_outer ha hc
    · simp only [add_re,hz]
      linarith [Complex.re_le_norm t,Complex.re_le_norm w]
    · simp only [add_re,hz]
      linarith [Complex.re_le_norm t]
  let B := outer N a c / 2^m + gain m * (8 * m * (N:ℝ)^12 * K^2 * ((N:ℝ)^2*δ))
  have hv (i : ℕ) (hi : i ∈ s) : ‖f (level n i)‖ ≤ B := by
    have hu : (z+level n i).re = 0 := by rw [add_re,level_re,hz,zero_add]
    have ht (t : ℂ) (h : ‖t‖ = 20) :
        ‖det N a c (z+level n i+t) (z+level n i)‖ ≤ outer N a c := by
      apply det_outer ha hc
      · rw [add_re,hu]; linarith [Complex.re_le_norm t]
      · linarith
    exact w_extend hN ha hc hd hr (by simp [hu]) (hl i hi).2 m hm hmesh ht hw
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

lemma w_cases {δ K : ℝ} {w : ℂ} (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hk : 0 < K) (hz : z.re = 0)
    (hw : ‖w‖ ≤ 4) (m n : ℕ) (hm : 0 < m) (hmesh : (m:ℝ)*mesh N ≤ 1) :
    ‖det N a c (z+w) z‖ ≤ goodErr N a c K ((N:ℝ)^2*δ) m n ∨
    ‖det N a c (z+w) z‖ ≤ badErr N a c K n := by
  rcases split_levels n (fun i => Safe N a c K (z + level n i)) with
    ⟨s,hs,hl⟩|⟨s,hs,hl⟩
  · exact Or.inl (w_good hN ha hc hd hr hz hw m hm hmesh hs hl)
  · exact Or.inr (bad_case ha hc hk hz hw hs hl)

lemma wl_mesh_le (hN : 2 ≤ N) {n d : ℕ} (hbig : 48*((d:ℝ)+51) ≤ Real.log N)
    (hl : (N:ℝ)^(d+48+2) ≤ 2^n) (hu : (2:ℝ)^n ≤ (N:ℝ)^(d+48+3)) :
    0 < n*12 ∧ ((n*12:ℕ):ℝ)*mesh N ≤ 1 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 1 < (N:ℝ) := by linarith
  have h0 : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at hl
    exact (one_lt_pow₀ hn' (by omega : d+48+2 ≠ 0)).not_ge hl
  have hlog := Real.log_le_log (by positivity) hu
  rw [Real.log_pow,Real.log_pow] at hlog
  push_cast at hlog
  have ht : 1/2 ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hh
    linarith
  have hp := Real.log_pos hn'
  have he : (n:ℝ)/2 ≤ ((d:ℝ)+51)*Real.log N := by
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨by omega,?_⟩
  rw [mesh,width,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hbig hp.le]

theorem w_local {δ : ℝ} {w : ℂ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (hz : z.re = 0)
    (hw : ‖w‖ ≤ 4) (d : ℕ) (hbig : 48*((d:ℝ)+51) ≤ Real.log N) :
    ‖det N a c (z+w) z‖ ≤ L N a c / (N:ℝ)^d + (N:ℝ)^exponent d * ((N:ℝ)^2*δ) := by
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
  have hu' : 8 * (N:ℝ)^12 * T^179 * ((N:ℝ)^2*δ) ≤ (N:ℝ)^exponent d * ((N:ℝ)^2*δ) := by
    have h8 : 8 ≤ (N:ℝ)^3 := by
      exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hn _)
    have htu : T ≤ (N:ℝ)^(d+48+3) := hu
    calc
      _ ≤ (N:ℝ)^3 * (N:ℝ)^12 * ((N:ℝ)^(d+48+3))^179 * ((N:ℝ)^2*δ) := by gcongr
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; rfl
  obtain ⟨hm0,hmesh⟩ := wl_mesh_le hN hbig hl hu
  rcases w_cases h1 ha hc hd hr (pow_pos ht 12) hz hw (n*12) n hm0 hmesh with hg|hb
  · have hm : (2:ℝ)^(n*12) = T^12 := pow_mul _ _ _
    exact hg.trans ((good_bound (δ := (N:ℝ)^2*δ) (by positivity) (n := n) (T := T) rfl hm).trans (add_le_add hl' hu'))
  · exact hb.trans ((bad_bound h1 (n := n) (T := T) rfl).trans
      (hl'.trans (le_add_of_nonneg_right (by positivity))))

/-! ### Uniform power bound above the fixed cutoff -/

def wlPower := finalExp 600 + 2

lemma w_band {δ : ℝ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hd : 0 ≤ δ) (hr : WLRead N a c δ) (d : ℕ) (hbig : 48*((d:ℝ)+51) ≤ Real.log N) :
    Band N a c 4 (error N a c ((N:ℝ)^2*δ) d) := by
  intro x y he
  rw [show (x:ℂ)*I = (y:ℂ)*I + ((x-y:ℝ):ℂ)*I by push_cast; ring]
  exact w_local hN ha hc hd hr (by simp)
    (by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact he) d hbig

lemma w_large {δ : ℝ} (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (ha23 : TwoGen N a 2 3) (hd : 0 < δ) (hr : WLRead N a c δ)
    (hbig : 40000 ≤ Real.log N) :
    L N a c ≤ 2 * (N:ℝ)^wlPower * δ := by
  have hs := two_route hN ha Nat.prime_two Nat.prime_three (by decide) ha23
  have hb := w_band hN ha hc hd.le hr 601 ((by norm_num :
    48*((601:ℕ)+51:ℝ) ≤ 40000).trans hbig)
  have he := route_inverse (error_nonneg (by positivity)) hN ha hc hb Nat.prime_three hs
  have hl := absorb hN 600 (δ := (N:ℝ)^2 * δ) he
  refine hl.trans_eq ?_
  simp only [wlPower,pow_add,mul_assoc]

/-! ### Finite sizes via real samples and Vandermonde inversion -/

def expense (N : ℕ) := (2*((N:ℝ)^(2*N))^2)^(2*N)

lemma expense_nonneg (N : ℕ) : 0 ≤ expense N := by unfold expense; positivity

open Bands in
lemma staircase_masses (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    {δ : ℝ} (hd : 0 < δ) (hr : WLRead N a c δ) (j : ℕ) (hj : j ≤ N) :
    |mass N a (stair N j) - mass N c (stair N j)| ≤ expense N * δ := by
  let M := (N:ℝ)^(2*N)
  let D := 2*M^2
  have hm : 1 ≤ M := one_le_pow₀ (by exact_mod_cast hN)
  have hl : 1 ≤ D := by unfold D; nlinarith
  have hb (i : ℕ) (hi : i ≤ N) : |stair N i| ≤ ((2*N:ℕ):ℝ) := by
    rw [abs_of_nonneg (stair_nonneg _ _),stair,Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ)]
    exact mul_le_mul (by exact_mod_cast hi) (mesh_bounds hN).2.1 (mesh_nonneg _) (by positivity)
  suffices ∀ i : ℕ, i ≤ N → |mass N a (stair N i) - mass N c (stair N i)| ≤ D^(2*i)*δ ∧
      |mass N a (-(stair N i)) - mass N c (-(stair N i))| ≤ D^(2*i)*δ by
    exact (this j hj).1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hl (by omega : 2*j ≤ 2*N)) hd.le)
  intro i
  induction i with
  | zero =>
    intro _
    simp [stair,mass_zero ha,mass_zero hc,hd.le]
  | succ i ih =>
    intro hi
    have hu := hb (i+1) hi
    have hu' := (le_abs_self _).trans hu
    have hn : |-(stair N i)| ≤ ((2*N:ℕ):ℝ) := by rw [abs_neg]; exact hb i (by omega)
    have hsum : stair N (i+1) + -(stair N i) = 2*width N := by
      unfold stair mesh
      rw [Nat.cast_succ]; ring
    have he := estimate hN ha hc (width_nonneg N) (hr (width N) (by simp))
      hsum (by linarith [stair_nonneg N i,stair_nonneg N (i+1)]) hu' hd
    have hf := estimate hN ha hc (by norm_num : (0:ℝ) ≤ 0) (hr 0 (by simp))
      (x := stair N (i+1)) (y := -(stair N (i+1))) (by ring)
      (by linarith [stair_nonneg N (i+1)]) hu' hd
    have h1 := step hm (one_le_pow₀ hl) hd (mass_bounds ha hn).1
      (mass_abs hc hu) he (ih (by omega)).2
    rw [show 2*M^2 = D from rfl, ← pow_succ'] at h1
    have h2 := step hm (one_le_pow₀ hl) hd (mass_bounds ha hu).1
      (mass_abs hc (show |-stair N (i+1)| ≤ ((2*N:ℕ):ℝ) by rwa [abs_neg])) (by
        rw [mul_comm (mass N a _),mul_comm (mass N c _)]; exact hf) h1
    rw [show 2*M^2 = D from rfl,← pow_succ'] at h2
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by omega)) hd.le), h2⟩

def abscissa (N i : ℕ) : ℂ := (Real.exp (mesh N * Real.log i) : ℂ)

lemma abscissa_ne {i j : ℕ} (hN : 1 ≤ N) (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N)
    (h : i ≠ j) : abscissa N i ≠ abscissa N j := by
  intro he
  have hp := (mesh_bounds hN).1
  have h1 : (0:ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
  have h2 : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  have he' := mul_left_cancel₀ hp.ne' (Real.exp_injective (Complex.ofReal_inj.mp he))
  have eq := Real.log_injOn_pos h1 h2 he'
  exact h (by exact_mod_cast eq)

lemma abscissa_samples (N j : ℕ) (a c : ℕ → ℝ) :
    samples (Icc 1 N) (fun i => ((a i - c i:ℝ):ℂ)) (abscissa N) j =
      ((Bands.mass N a (stair N j) - Bands.mass N c (stair N j):ℝ):ℂ) := by
  unfold samples Bands.mass
  rw [← sum_sub_distrib,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [abscissa,← ofReal_pow,← Real.exp_nat_mul,← ofReal_mul,← sub_mul,stair,mul_assoc]

def distanceSum (N i : ℕ) := ∑ j ∈ Icc 1 N, ‖abscissa N i - abscissa N j‖⁻¹

def heightSum (N : ℕ) := ∑ j ∈ Icc 1 N, ‖abscissa N j‖

lemma fixed_coordinate (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    {δ : ℝ} (hd : 0 < δ) (hr : WLRead N a c δ) {i : ℕ} (hi : i ∈ Icc 1 N) :
    |a i - c i| ≤ ((1+heightSum N)*distanceSum N i)^((Icc 1 N).card-1) *
      (expense N * δ) := by
  have hx (j : ℕ) (hj : j ∈ Icc 1 N) : ‖abscissa N j‖ ≤ heightSum N :=
    single_le_sum (f := fun b => ‖abscissa N b‖) (fun _ _ => norm_nonneg _) hj
  have hg (j : ℕ) (hj : j ∈ Icc 1 N) (hne : j ≠ i) :
      1 ≤ distanceSum N i * ‖abscissa N i - abscissa N j‖ := by
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (abscissa_ne hN hi hj hne.symm))
    rw [← div_le_iff₀ hp,one_div]
    exact single_le_sum (f := fun b => ‖abscissa N i - abscissa N b‖⁻¹)
      (fun _ _ => by positivity) hj
  have hu (j : ℕ) (hj : j < (Icc 1 N).card) :
      ‖samples (Icc 1 N) (fun i => ((a i-c i:ℝ):ℂ)) (abscissa N) j‖ ≤ expense N * δ := by
    rw [abscissa_samples,Complex.norm_real,Real.norm_eq_abs]
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hj
    exact staircase_masses hN ha hc hd hr j hj.le
  have hh := sample_recover hi (abscissa N) (D := heightSum N) (T := distanceSum N i)
    (by unfold heightSum; positivity) (by unfold distanceSum; positivity) hx hg
    (mul_nonneg (expense_nonneg N) hd.le) hu
  rwa [Complex.norm_real,Real.norm_eq_abs] at hh

/-! ### Combining the two ranges -/

def fixedCost (N : ℕ) :=
  ∑ i ∈ Icc 1 N, ((1+heightSum N)*distanceSum N i)^((Icc 1 N).card-1) * expense N

lemma fixedCost_nonneg (N : ℕ) : 0 ≤ fixedCost N := by
  have he := expense_nonneg N
  unfold fixedCost heightSum distanceSum
  positivity

lemma fixed_bound (hN : 1 ≤ N) (ha : Prob N a) (hc : Prob N c)
    {δ : ℝ} (hd : 0 < δ) (hr : WLRead N a c δ) :
    L N a c ≤ fixedCost N * δ := by
  rw [fixedCost,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  exact fixed_coordinate hN ha hc hd hr hi

def universalCost : ℝ := 2 + ∑ j ∈ range (⌈Real.exp 40000⌉₊ + 1), fixedCost j

lemma cost_two : 2 ≤ universalCost := le_add_of_nonneg_right
  (sum_nonneg fun j _ => fixedCost_nonneg j)

lemma cost_small (hN : 2 ≤ N) (ht : Real.log N < 40000) : fixedCost N ≤ universalCost := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : (N:ℝ) < Real.exp 40000 := (Real.log_lt_iff_lt_exp hp).mp ht
  have hj : N ≤ ⌈Real.exp 40000⌉₊ := by
    exact_mod_cast he.le.trans (Nat.le_ceil _)
  have hm := mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (single_le_sum (f := fixedCost) (fun j _ => fixedCost_nonneg j) hm).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))

lemma wl_uniform (hN : 2 ≤ N) (ha : Prob N a) (hc : Prob N c)
    (hs : TwoGen N a 2 3) {δ : ℝ} (hd : 0 < δ) (hr : WLRead N a c δ) :
    L N a c ≤ universalCost * (N:ℝ)^wlPower * δ := by
  rcases le_or_gt 40000 (Real.log N) with h|h
  · exact (w_large hN ha hc hs hd hr h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cost_two (by positivity)) hd.le)
  · have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact (fixed_bound (by omega) ha hc hd hr).trans (mul_le_mul_of_nonneg_right
      ((cost_small hN h).trans (le_mul_of_one_le_right
        ((by norm_num : (0:ℝ) ≤ 2).trans cost_two) (one_le_pow₀ hn))) hd.le)

end Conjectures.TriangleLogSaving.WLProof
end

open Conjectures.TriangleLogSaving.WLProof

theorem Conjectures.TriangleLogSaving.Wl03 : (open scoped Classical in
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1
let I := fun (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 N,
   (a n:ℂ) * Complex.exp (((b:ℂ)+Complex.I*y) * Real.log n)‖^2
let on23 := fun (N : ℕ) (a : ℕ → ℝ) =>
 ∀ n ∈ Finset.Icc 1 N, a n ≠ 0 → ∃ r s : ℕ, n = 2^r*3^s
∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a c, P N a → P N c →
 on23 N a → on23 N c →
 ∀ δ : ℝ, 0 < δ →
 (∀ b ∈ ({0,1/(1+Real.log N)^2} : Finset ℝ), ∀ y : ℝ, |I N a b y - I N c b y| ≤ δ) →
 (∑ n ∈ Finset.Icc 1 N, |a n-c n|) ≤ C*(N:ℝ)^A * δ) := by
  intro P I on23
  refine ⟨(wlPower:ℝ), universalCost, ?_, ?_, ?_⟩
  · exact Nat.cast_pos.mpr (by unfold wlPower; omega)
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) cost_two
  · intro N hN a c ha hc ha23 _hc23 δ hd hr
    rw [Real.rpow_natCast]
    exact wl_uniform hN ha hc ha23 hd hr
