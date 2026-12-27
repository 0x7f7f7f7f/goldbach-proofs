import Mathlib
import Conjectures.Cuts.Refute22790c4de4d164e8e3bc0563

noncomputable section
namespace Bands
open Finset Complex Filter
open scoped ComplexConjugate Topology Classical

def amp (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :=
  ∑ n ∈ Icc 1 N, (a n:ℂ) * Complex.exp (z * Real.log n)

def D (N : ℕ) (a c : ℕ → ℝ) (b : ℝ) (z : ℂ) :=
  amp N a (b+z) * amp N a (b-z) - amp N c (b+z) * amp N c (b-z)

def good (N : ℕ) (a : ℕ → ℝ) :=
 (∀ n ∈ Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Icc 1 N, a n) = 1

variable {N : ℕ} {a c : ℕ → ℝ} {b : ℝ}

lemma ampdiff (N : ℕ) (a : ℕ → ℝ) : Differentiable ℂ (amp N a) := by
  unfold amp
  fun_prop

lemma ampconj (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) :
    amp N a (b - y * I) = conj (amp N a (b + y * I)) := by
  simp only [amp, map_sum, map_mul, ← Complex.exp_conj, map_add, conj_ofReal, conj_I,
    mul_neg, ← sub_eq_add_neg]

lemma energy (N : ℕ) (a c : ℕ → ℝ) (b y : ℝ) :
    ‖D N a c b (y*I)‖ =
      |‖amp N a (b+I*y)‖^2 - ‖amp N c (b+I*y)‖^2| := by
  rw [D, ampconj, ampconj, mul_conj, mul_conj, ← ofReal_sub, norm_real, Real.norm_eq_abs,
     normSq_eq_norm_sq, normSq_eq_norm_sq, mul_comm (y:ℂ)]

lemma ampnorm (ha : good N a) (z : ℂ) : ‖amp N a z‖ ≤ Real.exp (max z.re 0 * Real.log N) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, a n * Real.exp (max z.re 0 * Real.log N) := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.1 n hn), norm_exp,
        Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul (le_max_left _ _) (Real.log_le_log (by linarith) (by exact_mod_cast h2))
          (Real.log_nonneg h1') (le_max_right _ _))) (ha.1 n hn)
    _ = _ := by rw [← sum_mul, ha.2, one_mul]

lemma scaled (hN : 1 ≤ N) (ha : good N a) (hb : 0 ≤ b) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z * Real.log N)‖ * ‖amp N a (b+z) * amp N a (b-z)‖ ≤
      Real.exp (2*b*Real.log N) := by
  rw [norm_mul, norm_exp, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (ampnorm ha _) (ampnorm ha _) (norm_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Complex.add_re, Complex.sub_re, ofReal_re,
    ← add_mul, ← add_mul]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_
    (Real.log_nonneg (by exact_mod_cast hN)))
  rw [max_eq_left (show 0 ≤ b+z.re by linarith)]
  rcases le_total (b-z.re) 0 with h|h
  · rw [max_eq_right h]; linarith
  rw [max_eq_left h]; linarith

lemma transfer (hN : 1 ≤ N) (ha : good N a) (hc : good N c) (hb : 0 ≤ b)
    {δ : ℝ} (h : ∀ y : ℝ, |‖amp N a (b+I*y)‖^2 - ‖amp N c (b+I*y)‖^2| ≤ δ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖D N a c b z‖ ≤ Real.exp (z.re * Real.log N) * δ := by
  let F := fun z : ℂ => Complex.exp (-z * Real.log N) * D N a c b z
  let C := Real.exp (2*b*Real.log N) + Real.exp (2*b*Real.log N)
  have fb {z : ℂ} (hz : 0 ≤ z.re) : ‖F z‖ ≤ C := by
    unfold F D
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans
      (by rw [mul_add]; exact add_le_add (scaled hN ha hb hz) (scaled hN hc hb hz))
  have fd : Differentiable ℂ F := by
    unfold F D
    have fa := ampdiff N a
    have fc := ampdiff N c
    fun_prop
  have bound : ‖F z‖ ≤ δ := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real fd.diffContOnCl
      ⟨1, by norm_num, 0, .of_bound C ?_⟩ ⟨C, ?_⟩ (fun y => ?_) hz
    · refine eventually_inf_principal.mpr <| Eventually.of_forall fun w hw => ?_
      simpa using fb (show 0 < w.re from hw).le
    · change ∀ᶠ x : ℝ in atTop, ‖F (x:ℂ)‖ ≤ C
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using fb (by simpa using hx)
    · unfold F
      rw [norm_mul, energy, norm_exp]
      simpa only [Complex.mul_re, Complex.neg_re, ofReal_re, ofReal_im, Complex.I_re,
        mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul] using h y
  unfold F at bound
  rw [norm_mul, norm_exp, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re,
    neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at bound
  exact bound
def mass (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ n ∈ Icc 1 N, a n * Real.exp (t * Real.log n)

lemma amp_real (N : ℕ) (a : ℕ → ℝ) (t : ℝ) : amp N a t = (mass N a t : ℂ) := by
  simp only [mass, amp, ofReal_sum, ofReal_mul, ofReal_exp]

lemma mass_zero (ha : good N a) : mass N a 0 = 1 := by
  simpa only [mass, zero_mul, Real.exp_zero, mul_one] using ha.2

lemma mass_nat (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    mass N a k = ∑ n ∈ Icc 1 N, a n * n^k := by
  refine sum_congr rfl fun n hn => ?_
  rw [Real.exp_nat_mul, Real.exp_log (show (0:ℝ) < n by exact_mod_cast (mem_Icc.mp hn).1)]

lemma mass_bounds (ha : good N a) {t : ℝ} {k : ℕ} (ht : |t| ≤ k) :
    1 ≤ (N:ℝ)^k * mass N a t ∧ mass N a t ≤ (N:ℝ)^k := by
  by_cases hN : 1 ≤ N
  · have hpow : Real.exp (k*Real.log N) = (N:ℝ)^k := by
      rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hN)]
    have hm (n : ℕ) (hn : n ∈ Icc 1 N) :
        |t * Real.log n| ≤ k * Real.log N := by
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      have hr : (1:ℝ) ≤ n := by exact_mod_cast h1
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg hr)]
      exact mul_le_mul ht (Real.log_le_log (by linarith) (by exact_mod_cast h2))
        (Real.log_nonneg hr) (by positivity)
    constructor
    · unfold mass
      nth_rw 1 [← ha.2]
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [mul_left_comm, ← hpow, ← Real.exp_add]
      exact le_mul_of_one_le_right (ha.1 n hn)
        (Real.one_le_exp_iff.mpr (by linarith [(abs_le.mp (hm n hn)).1]))
    · calc
        _ ≤ ∑ n ∈ Icc 1 N, a n * (N:ℝ)^k := sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr
            (abs_le.mp (hm n hn)).2).trans_eq hpow) (ha.1 n hn)
        _ = _ := by rw [← sum_mul, ha.2, one_mul]
  have : N = 0 := by omega
  subst N
  simpa using ha.2

lemma estimate (hN : 1 ≤ N) (ha : good N a) (hc : good N c) (hb : 0 ≤ b)
    {δ : ℝ} (h : ∀ y : ℝ, |‖amp N a (b+I*y)‖^2 - ‖amp N c (b+I*y)‖^2| ≤ δ)
    {x y : ℝ} (he : x+y = 2*b) (hxy : y ≤ x) {k : ℕ} (hk : x ≤ k) (hd : 0 < δ) :
    |mass N a x * mass N a y - mass N c x * mass N c y| ≤ (N:ℝ)^k * δ := by
  have e := transfer hN ha hc hb h (z := ((x-b:ℝ):ℂ)) (by rw [ofReal_re]; linarith)
  rw [D, ← ofReal_add, ← ofReal_sub, show b+(x-b) = x by ring, show b-(x-b) = y by linarith,
    amp_real, amp_real, amp_real, amp_real, ← ofReal_mul, ← ofReal_mul, ← ofReal_sub, norm_real,
    Real.norm_eq_abs, ofReal_re] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ hd.le)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show x-b ≤ k by linarith)
    (Real.log_nonneg hN'))).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log (by linarith)])

lemma step {x y v w M B δ : ℝ} (hm : 1 ≤ M) (hb : 1 ≤ B) (hd : 0 < δ)
    (hl : 1 ≤ M*y) (hv : |v| ≤ M) (he : |x*y-v*w| ≤ M*δ)
    (h : |y-w| ≤ B*δ) : |x-v| ≤ (2*M^2)*B*δ := by
  have hm0 : 0 ≤ M := by linarith
  calc
    _ ≤ |x-v| * (M*y) := le_mul_of_one_le_right (abs_nonneg _) hl
    _ ≤ |x-v| * (M*|y|) := by gcongr; exact le_abs_self _
    _ = M * |(x*y-v*w) - v*(y-w)| := by
      rw [show (x*y-v*w)-v*(y-w)=(x-v)*y by ring,abs_mul]; ring
    _ ≤ M * (|x*y-v*w| + |v| * |y-w|) :=
      mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact abs_sub _ _) hm0
    _ ≤ M * (M*δ+M*(B*δ)) := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg M) (mul_nonneg (sub_nonneg.mpr hb) hd.le)]

lemma mass_abs (ha : good N a) {t : ℝ} {k : ℕ} (ht : |t| ≤ k) :
    |mass N a t| ≤ (N:ℝ)^k := by
  have hm : 0 ≤ mass N a t := sum_nonneg fun n hn =>
    mul_nonneg (ha.1 n hn) (Real.exp_pos _).le
  rw [abs_of_nonneg hm]
  exact (mass_bounds ha ht).2

lemma recover (hN : 1 ≤ N) (ha : good N a) (hc : good N c)
    {δ : ℝ} (hd : 0 < δ) (h : ∀ b ∈ ({0,1/2} : Finset ℝ), ∀ y : ℝ,
      |‖amp N a (b+I*y)‖^2 - ‖amp N c (b+I*y)‖^2| ≤ δ) (k : ℕ) :
    ∀ j : ℕ, j ≤ k → |mass N a j - mass N c j| ≤ (2*((N:ℝ)^k)^2)^(2*k)*δ := by
  let M := (N:ℝ)^k
  let L := 2*M^2
  have hm : 1 ≤ M := one_le_pow₀ (by exact_mod_cast hN)
  have hl : 1 ≤ L := by unfold L; nlinarith
  suffices ∀ j : ℕ, j ≤ k → |mass N a j - mass N c j| ≤ L^(2*j)*δ ∧
          |mass N a (-j) - mass N c (-j)| ≤ L^(2*j)*δ by
    exact fun j hj => (this j hj).1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hl (by omega : 2*j ≤ 2*k)) hd.le)
  intro j
  induction j with
  | zero =>
    intro _
    simp [mass_zero ha, mass_zero hc, hd.le]
  | succ j ih =>
    intro hj
    have hk : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have hn : |-(j:ℝ)| ≤ k := by rw [abs_neg, abs_of_nonneg hj0]; linarith
    have hp : |(j:ℝ)+1| ≤ k := by rw [abs_of_nonneg (by positivity)]; exact hk
    have he := estimate hN ha hc (by norm_num : (0:ℝ) ≤ 1/2)
      (h (1/2) (by simp)) (x := (j:ℝ)+1) (y := -(j:ℝ)) (by ring) (by linarith) hk hd
    have hf := estimate hN ha hc (by norm_num : (0:ℝ) ≤ 0)
      (h 0 (by simp)) (x := (j:ℝ)+1) (y := -((j:ℝ)+1)) (by ring) (by linarith) hk hd
    have h1 := step hm (one_le_pow₀ hl) hd (mass_bounds ha hn).1
      (mass_abs hc hp) he (ih (by omega)).2
    rw [show 2*M^2 = L from rfl, ← pow_succ'] at h1
    have h2 := step hm (one_le_pow₀ hl) hd (mass_bounds ha hp).1
      (mass_abs hc (show |-((j:ℝ)+1)| ≤ k by rwa [abs_neg])) (by
        rw [mul_comm (mass N a _), mul_comm (mass N c _)]; exact hf) h1
    rw [show 2*M^2 = L from rfl, ← pow_succ'] at h2
    rw [Nat.cast_succ, show 2*(j+1) = 2*j+1+1 by omega]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by omega)) hd.le), h2⟩

lemma inv_vander (hN : 1 ≤ N) (k : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 N) (hk : S.card ≤ k)
    (v : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ j : ℕ, j ≤ k → |∑ i ∈ S, v i * i^j| ≤ D) :
    ∀ n ∈ S, |v n| ≤ (2*(N:ℝ))^k * D := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  induction k generalizing S v D with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this]
  | succ k ih =>
    intro n hn
    by_cases hsingle : S = {n}
    · have e := h 0 (by omega)
      rw [hsingle, sum_singleton, pow_zero, mul_one] at e
      exact e.trans (le_mul_of_one_le_left hd (one_le_pow₀ (by linarith)))
    have ht : ∃ i ∈ S, i ≠ n := by
      by_contra! hh
      exact hsingle (Subset.antisymm (fun i hi => mem_singleton.mpr (hh i hi))
        (singleton_subset_iff.mpr hn))
    obtain ⟨i,hi,he⟩ := ht
    let w := fun m : ℕ => v m * ((m:ℝ)-i)
    have hb : ∀ j : ℕ, j ≤ k → |∑ m ∈ S.erase i, w m * m^j| ≤ 2*(N:ℝ)*D := by
      intro j hj
      rw [show (∑ m ∈ S.erase i, w m * m^j) = ∑ m ∈ S, w m * m^j from
        by simpa [w] using sum_erase_add S (fun m => w m * (m:ℝ)^j) hi]
      have hiN : (i:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp (hs hi)).2
      let M := fun j : ℕ => ∑ m ∈ S, v m * m^j
      have e : (∑ m ∈ S, w m * m^j) = M (j+1) - i*M j := by
        unfold M
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun m _ => ?_
        unfold w
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)]
      exact (add_le_add (h _ (by omega : j+1 ≤ k+1))
        (mul_le_mul hiN (h _ (by omega : j ≤ k+1)) (abs_nonneg _) (Nat.cast_nonneg _))).trans
        (by nlinarith)
    have e := ih (S.erase i) ((erase_subset i S).trans hs)
      (by rw [card_erase_of_mem hi]; omega) w (2*(N:ℝ)*D) (by positivity) hb n
      (mem_erase.mpr ⟨he.symm,hn⟩)
    have hg : 1 ≤ |(n:ℝ)-i| := by
      rcases lt_or_gt_of_ne he with h'|h'
      · have h'' : (i:ℝ)+1 ≤ n := by exact_mod_cast h'
        linarith [le_abs_self ((n:ℝ)-i)]
      · have h'' : (n:ℝ)+1 ≤ i := by exact_mod_cast h'
        linarith [neg_le_abs ((n:ℝ)-i)]
    rw [pow_succ, mul_assoc]
    refine le_trans ?_ e
    unfold w
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hg

theorem sparse (hN : 1 ≤ N) (ha : good N a) (hc : good N c)
    {δ : ℝ} (hd : 0 < δ) (h : ∀ b ∈ ({0,1/2} : Finset ℝ), ∀ y : ℝ,
      |‖amp N a (b+I*y)‖^2 - ‖amp N c (b+I*y)‖^2| ≤ δ)
    (k : ℕ) (hk : ((Icc 1 N).filter fun n => a n ≠ c n).card ≤ k) :
    (∑ n ∈ Icc 1 N, |a n-c n|) ≤ (N:ℝ) * ((2*N)^k * ((2*((N:ℝ)^k)^2)^(2*k)*δ)) := by
  let S := (Icc 1 N).filter fun n => a n ≠ c n
  have hs : S ⊆ Icc 1 N := filter_subset _ _
  let D := (2*((N:ℝ)^k)^2)^(2*k)*δ
  have e (j : ℕ) (hj : j ≤ k) : |∑ i ∈ S, (a i-c i) * i^j| ≤ D := by
    have q : (∑ i ∈ S, (a i-c i) * i^j) = mass N a j - mass N c j := by
      rw [mass_nat, mass_nat, ← sum_sub_distrib]
      simp_rw [← sub_mul]
      exact sum_subset hs fun n hn hf => by
        have hh : a n = c n := of_not_not fun hne => hf (mem_filter.mpr ⟨hn,hne⟩)
        simp [hh]
    rw [q]
    exact recover hN ha hc hd h k j hj
  have b := inv_vander hN k S hs hk (fun i => a i - c i) D (by unfold D; positivity) e
  calc
    _ ≤ ∑ _n ∈ Icc 1 N, (2*(N:ℝ))^k*D := by
      refine sum_le_sum fun n hn => ?_
      by_cases hn' : a n = c n
      · rw [hn', sub_self, abs_zero]
        unfold D
        positivity
      exact b n (mem_filter.mpr ⟨hn,hn'⟩)
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end Bands
end

/- Dilation of the two interlaced progressions of stardustlc666,
   verified ZF02 refutation (Apache-2.0). The dilation and padding allow
   an arbitrary unbounded budget, even on a very sparse subsequence. -/
noncomputable section
namespace Dilation
open Finset ZF
open scoped Classical ComplexConjugate
def energy (L : ℕ) (a : ℕ → ℝ) (b y : ℝ) :=
  ‖∑ n ∈ Icc 1 L, (a n:ℂ) * Complex.exp (((b:ℂ)+Complex.I*y) * Real.log n)‖^2

theorem data_energy (L : ℕ) (a : ℕ → ℝ) (b y : ℝ) :
    data L a b y 0 = (energy L a b y : ℂ) := by
  unfold energy
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, map_mul, ← Complex.exp_conj, map_add, Complex.conj_ofReal, Complex.conj_I,
    sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  simp only [pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_exp, Complex.ofReal_add]
  rw [mul_mul_mul_comm (a n : ℂ), ← Complex.exp_add, mul_assoc ((a n : ℂ)*a m),
    ← Complex.exp_add]
  congr 2
  ring

lemma diff_count (L m : ℕ) (f g : ℕ → ℕ) (q : ℕ → ℝ) :
    ((Icc 1 L).filter fun n => push m f q n ≠ push m g q n).card ≤ m+m := by
  have off (u : ℕ → ℕ) (n : ℕ) (h : n ∉ (range m).image u) : push m u q n = 0 := by
    exact sum_eq_zero fun i hi => ite_eq_right fun e => h (mem_image.mpr ⟨i,hi,e⟩)
  refine (card_le_card (t := (range m).image f ∪ (range m).image g) ?_).trans
    ((card_union_le _ _).trans (by simpa using Nat.add_le_add (card_image_le (s:=range m) (f:=f)) (card_image_le (s:=range m) (f:=g))))
  intro n hn
  by_contra ht
  exact (mem_filter.mp hn).2 ((off f n (fun h => ht (mem_union_left _ h))).trans
    (off g n (fun h => ht (mem_union_right _ h))).symm)

def l (k i : ℕ) := 2 ^ (k*u i)
def r (k d i : ℕ) := 2 ^ (k*v d i)

lemma align (d k i j s : ℕ) (hi : i < 2*d+1) (hj : j < 2*d+1)
    (q : ℕ → ℝ) (b y : ℝ)
    (ei : q (i+s) * Real.exp (b * coord (k*u (i+s))) = q i * Real.exp (b * coord (k*v d i)))
    (ej : q (j+s) * Real.exp (b * coord (k*u (j+s))) = q j * Real.exp (b * coord (k*v d j))) :
    kernel (l k (i+s)) (l k (j+s)) (q (i+s)) (q (j+s)) b y =
    kernel (r k d j) (r k d i) (q j) (q i) b y := by
  have e : coord (k*u (i+s)) - coord (k*u (j+s)) = coord (k*v d j) - coord (k*v d i) := by
    have h := coord_diff d i j s hi hj
    unfold coord at *
    push_cast
    linear_combination (k:ℝ) * h
  unfold l r
  rw [kernel_pow, kernel_pow, e, ei, ej, mul_comm (q i * _)]

lemma collision (L d k : ℕ) (hk : 1 ≤ k) (h : N d ^ k ≤ L) :
    ∃ a c, ok L a ∧ ok L c ∧
      ((Icc 1 L).filter fun n => a n ≠ c n).card ≤ 2*d+1+(2*d+1) ∧
      (∑ n ∈ Icc 1 L, |a n - c n|) = 2 ∧
      ∀ b ∈ ({0,1/2} : Finset ℝ), ∀ y : ℝ,
        |energy L a b y - energy L c b y| ≤ delta d ^ k := by
  have leftm (i : ℕ) (hi : i < 2*d+1) : l k i ∈ Icc 1 L := by
    rw [l, mul_comm, pow_mul]
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by positivity) _), (Nat.pow_le_pow_left (mem_Icc.mp (left_mem d i hi)).2 k).trans h⟩
  have rightm (i : ℕ) (hi : i < 2*d+1) : r k d i ∈ Icc 1 L := by
    rw [r, mul_comm, pow_mul]
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by positivity) _), (Nat.pow_le_pow_left (mem_Icc.mp (right_mem d i hi)).2 k).trans h⟩
  have sep' (i j : ℕ) : l k i ≠ r k d j := by
    intro he
    have t := Nat.mul_left_cancel (show 0 < k from hk)
      ((pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective he)
    exact sep d i j (congrArg (fun e : ℕ => 2^e) t)
  let S := ∑ i ∈ range (2*d+1), w d i ^ k
  have hs : 1 ≤ S := by
    have hi := single_le_sum (s:=range (2*d+1)) (f := fun i => w d i ^ k)
      (fun i _ => pow_nonneg (w_pos d i).le k) (mem_range.mpr (by omega : d < 2*d+1))
    simpa only [w_mid, one_pow] using hi
  have sp : 0 < S := lt_of_lt_of_le zero_lt_one hs
  let q := fun i => w d i ^ k / S
  have hq (i) : 0 ≤ q i := div_nonneg (pow_nonneg (w_pos d i).le k) sp.le
  have hqw (i) : q i ≤ w d i ^ k := div_le_self (pow_nonneg (w_pos d i).le k) hs
  have hq1 (i) : q i ≤ 1 := (hqw i).trans (pow_le_one₀ (w_pos d i).le (w_le d i))
  have hsum : ∑ i ∈ range (2*d+1), q i = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self sp.ne'
  have ha := push_ok leftm (fun i _ => hq i) hsum
  have hc := push_ok rightm (fun i _ => hq i) hsum
  refine ⟨_, _, ha, hc, diff_count .., push_l1 ha hc (fun i _ j _ => sep' i j), ?_⟩
  intro b hb y
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← data_energy,
    ← data_energy, push_data leftm, push_data rightm]
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · have eq : (∑ i ∈ range (2*d+1), ∑ j ∈ range (2*d+1),
          kernel (l k i) (l k j) (q i) (q j) 0 y) =
        (∑ i ∈ range (2*d+1), ∑ j ∈ range (2*d+1),
          kernel (r k d i) (r k d j) (q i) (q j) 0 y) := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
        align d k j i 0 (mem_range.mp hj) (mem_range.mp hi) q 0 y (by simp) (by simp)
    rw [eq, sub_self, norm_zero]
    unfold delta tail
    positivity
  have eq (i : ℕ) (hi : i < 2*d) :
      q (i+1) * Real.exp (1/2 * coord (k*u (i+1))) =
      q i * Real.exp (1/2 * coord (k*v d i)) := by
    have e (t : ℕ) : Real.exp (1/2 * coord (k*t)) =
        Real.exp (1/2 * ((t:ℝ)*Real.log 2)) ^ k := by
      rw [← Real.exp_nat_mul, coord, Nat.cast_mul]
      congr 1
      ring
    unfold q
    rw [e, e, div_mul_eq_mul_div (w d (i+1) ^ k) S, div_mul_eq_mul_div (w d i ^ k) S, ← mul_pow, ← mul_pow, w_shift d i hi]
  have ep (j i : ℕ) (t : w d j ≤ tail d) : q j * q i ≤ tail d ^ k :=
    (mul_le_of_le_one_right (hq j) (hq1 i)).trans ((hqw j).trans (pow_le_pow_left₀ (w_pos d j).le t _))
  have hsize : 4 * ((↑(2*d:ℕ):ℝ)+1) * ((↑(N d ^ k:ℕ):ℝ) * tail d ^ k) ≤ delta d ^ k := by
    unfold delta
    rw [mul_pow, mul_pow (N d:ℝ), Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by
      linarith [Nat.cast_nonneg (α:=ℝ) (2*d)]) (by omega)) (by unfold tail; positivity)
  refine le_trans (edge (2*d)
    (fun i j => kernel (l k i) (l k j) (q i) (q j) (1/2) y)
    (fun i j => kernel (r k d i) (r k d j) (q i) (q j) (1/2) y)
    ((↑(N d ^ k:ℕ):ℝ) * tail d ^ k) (by unfold tail; positivity) ?_ ?_ ?_) hsize
  · exact fun i hi j hj => align d k i j 1 (by omega) (by omega) q _ y (eq i hi) (eq j hj)
  · intro i hi
    have hh := ep 0 i (w_left d)
    have m : ∀ i < 2*d+1, l k i ∈ Icc 1 (N d ^ k) := by
      intro i hi
      rw [l,mul_comm,pow_mul]
      exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by positivity) _), Nat.pow_le_pow_left (mem_Icc.mp (left_mem d i hi)).2 k⟩
    exact ⟨kernel_bound (m 0 (by omega)) (m i hi) (hq _) (hq _) hh y,
      kernel_bound (m i hi) (m 0 (by omega)) (hq _) (hq _) ((mul_comm ..).trans_le hh) y⟩
  · intro i hi
    have hh := ep (2*d) i (w_right d)
    have m : ∀ i < 2*d+1, r k d i ∈ Icc 1 (N d ^ k) := by
      intro i hi
      rw [r,mul_comm,pow_mul]
      exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by positivity) _), Nat.pow_le_pow_left (mem_Icc.mp (right_mem d i hi)).2 k⟩
    exact ⟨kernel_bound (m (2*d) (by omega)) (m i hi) (hq _) (hq _) hh y,
      kernel_bound (m i hi) (m (2*d) (by omega)) (hq _) (hq _) ((mul_comm ..).trans_le hh) y⟩

lemma beat (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∃ B : ℕ, ∀ L : ℕ, B ≤ L →
    ∃ a c, ok L a ∧ ok L c ∧
      ((Icc 1 L).filter fun n => a n ≠ c n).card ≤ B ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ b ∈ ({0,1/2} : Finset ℝ), ∀ y : ℝ,
          |energy L a b y - energy L c b y| ≤ δ) ∧
       C*(L:ℝ)^A * δ < ∑ n ∈ Icc 1 L, |a n - c n| := by
  obtain ⟨d,hd⟩ := bound_small (2*A) (2*(C+1)) (by positivity) (by positivity)
  have hn := N_two d
  refine ⟨max (N d) (2*d+1+(2*d+1)),fun L hL => ?_⟩
  let k := Nat.log (N d) L
  have hk : 1 ≤ k := Nat.log_pos hn (le_trans (le_max_left ..) hL)
  have hl : N d ^ k ≤ L := Nat.pow_log_le_self _ (by omega)
  obtain ⟨a,c,ha,hc,hc',hs,hh⟩ := collision L d k hk hl
  have ht : 0 < delta d := by unfold delta N tail; positivity
  refine ⟨a,c,ha,hc,hc'.trans (le_max_right ..),delta d ^ k,pow_pos ht _,hh,?_⟩
  rw [hs]
  have hn' : (0:ℝ) < N d := by exact_mod_cast (by omega : 0 < N d)
  have hsmall : (C+1)*(N d:ℝ)^(2*A)*delta d < 1 := by linarith
  have hL' : (L:ℝ) ≤ ((N d:ℝ)^k)^2 := by
    have hh' : L < N d^(k*2) := (Nat.lt_pow_succ_log_self hn L).trans_le
      (Nat.pow_le_pow_right (by omega) (by change k+1 ≤ k*2; omega))
    rw [← pow_mul]
    exact_mod_cast hh'.le
  have hp : (L:ℝ)^A ≤ ((N d:ℝ)^(2*A))^k := by
    refine (Real.rpow_le_rpow (by positivity) hL' hA.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (N d:ℝ)^k),
        ← Real.rpow_natCast_mul hn'.le, ← Real.rpow_mul_natCast hn'.le]
    push_cast
    ring_nf
  calc
    _ ≤ (C+1)^k * ((N d:ℝ)^(2*A))^k * delta d ^ k := by
      have hc1 : C ≤ (C+1)^k := le_trans (by linarith : C ≤ C+1)
        (le_self_pow₀ (by linarith) (by omega))
      gcongr
    _ = ((C+1)*(N d:ℝ)^(2*A)*delta d)^k := by rw [mul_pow, mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) hsmall.le
    _ < 2 := by norm_num

end Dilation
end

theorem Conjectures.TriangleLogSaving.Dq01 : (open scoped Classical in
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1
let I := fun (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 N,
   (a n:ℂ) * Complex.exp (((b:ℂ)+Complex.I*y) * Real.log n)‖^2
∀ H : ℕ → ℕ, (∀ N : ℕ, 2 ≤ N → 2 ≤ H N ∧ H N ≤ N) →
 ((∃ h : ℕ, ∀ N : ℕ, 2 ≤ N → H N ≤ h) ↔
 (∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a c, P N a → P N c →
   ((Finset.Icc 1 N).filter fun n => a n ≠ c n).card ≤ H N →
   ∀ δ : ℝ, 0 < δ →
   (∀ b ∈ ({0,1/2} : Finset ℝ), ∀ y : ℝ, |I N a b y - I N c b y| ≤ δ) →
   (∑ n ∈ Finset.Icc 1 N, |a n-c n|) ≤ C*(N:ℝ)^A * δ))) := by
  intro P I H hH
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨(↑(k + (k*2)*(2*k) + 1 : ℕ):ℝ), (2:ℝ)^k * 2^(2*k), by positivity, by positivity, ?_⟩
    intro L hL a c ha hc hcount δ hd h
    refine (Bands.sparse (by omega : 1 ≤ L) ha hc hd h k (hcount.trans (hk L hL))).trans_eq ?_
    rw [Real.rpow_natCast, pow_succ (L:ℝ) (k+(k*2)*(2*k)), pow_add (L:ℝ) k, pow_mul (L:ℝ) (k*2), pow_mul (L:ℝ) k 2, mul_pow (2:ℝ) (L:ℝ), mul_pow (2:ℝ) (((L:ℝ)^k)^2)]
    ring
  · rintro ⟨A,C,hA,hC,h⟩
    obtain ⟨B,hB⟩ := Dilation.beat A C hA hC
    refine ⟨B,fun L hL => ?_⟩
    by_contra! hbig
    obtain ⟨a,c,ha,hc,hcount,δ,hd,hread,hlt⟩ := hB L (hbig.le.trans (hH L hL).2)
    exact hlt.not_ge (h L hL a c ha hc (hcount.trans hbig.le) δ hd hread)
