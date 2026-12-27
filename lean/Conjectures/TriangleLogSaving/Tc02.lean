import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

open Finset Filter Real
open scoped ComplexConjugate
namespace Tc
noncomputable section

def primes (p : ℕ) := (range p).filter Nat.Prime
def Sig (P : Finset ℕ) (u : ℕ → ℝ) := ∀ q ∈ P, u q = 1 ∨ u q = -1
def glue (S : Finset ℕ) (u w : ℕ → ℝ) (q : ℕ) := if q ∈ S then u q else w q
def e (p k q : ℕ) := Complex.exp (2 * (π : ℂ) * Complex.I * k * q / p)
def A (p : ℕ) (u : ℕ → ℝ) (k : ℕ) := ∑ q ∈ primes p, (u q : ℂ) * e p k q
def B (p : ℕ) (u : ℕ → ℝ) (k : ℕ) := A p u k ^ 2 * star (A p u (2*k))
def Good (p m : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a + m ≤ p ∧
  ∃ S : Finset ℕ, S ⊆ primes p ∧ 1 ≤ S.card ∧ 2*S.card ≤ (primes p).card ∧
  ∃ u v, Sig (primes p) u ∧ Sig (primes p) v ∧ (∃ q ∈ S, u q ≠ v q) ∧
  (∃ b : ℕ, b < p ∧ ∀ q ∈ S, u q ≠ v q → (q+p-b) % p ≤ (p-1)/2) ∧
  ∀ w, Sig (primes p) w → ∀ k ∈ Ico a (a+m),
   ‖B p (glue S u w) k - B p (glue S v w) k‖ ≤ 2/((primes p).card : ℝ)^3

variable {p k q r : ℕ} {S : Finset ℕ} {u v w : ℕ → ℝ}

lemma eform (p k q : ℕ) :
    e p k q = Complex.exp (↑(2 * π * k * q / p : ℝ) * Complex.I) := by
  unfold e
  push_cast
  congr 1
  ring

lemma en (p k q : ℕ) : ‖e p k q‖ = 1 := by
  rw [eform, Complex.norm_exp_ofReal_mul_I]

lemma eadd (p k q r : ℕ) : e p k (q+r) = e p k q * e p k r := by
  unfold e
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma epow (p k q j : ℕ) : e p k q ^ j = e p (j*k) q := by
  unfold e
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma emul (p k q : ℕ) : e p k q = e p 1 (k*q) := by
  unfold e
  push_cast
  congr 1
  ring

lemma emod (hp : 0 < p) (q : ℕ) : e p 1 (q % p) = e p 1 q := by
  have h : e p 1 p = 1 := by
    unfold e
    rw [Nat.cast_one, mul_one, mul_div_cancel_right₀ _ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne'), Complex.exp_two_pi_mul_I]
  have h' : e p 1 (p * (q / p)) = 1 := by
    rw [mul_comm, ← emul, ← mul_one (q / p), ← epow, h, one_pow]
  conv_rhs => rw [← Nat.mod_add_div q p, eadd, h', mul_one]

lemma eunit (p k q : ℕ) : e p k q * star (e p k q) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, en]
  simp

lemma sig_abs (h : Sig (primes p) u) (hq : q ∈ primes p) : |u q| = 1 := by
  rcases h q hq with h|h <;> simp [h]

lemma normA (h : Sig (primes p) u) (k : ℕ) : ‖A p u k‖ ≤ (primes p).card := by
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_card_nsmul _ _ (1 : ℝ) fun q hq => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sig_abs h hq, en, one_mul]).trans (by simp)

lemma sigGlue (hu : Sig (primes p) u) (hw : Sig (primes p) w) :
    Sig (primes p) (glue S u w) := by
  intro q hq
  by_cases h : q ∈ S
  · simpa [glue,h] using hu q hq
  · simpa [glue,h] using hw q hq

def vary (i j : ℕ) (s t : ℝ) (q : ℕ) : ℝ :=
  (if q = i then s else 0) + (if q = j then t else 0) +
    (if q = i ∨ q = j then 0 else 1)

lemma vary_sig {i j : ℕ} (hij : i ≠ j) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) : Sig (primes p) (vary i j s t) := by
  intro q _
  by_cases hi : q = i
  · subst q
    simpa [vary,hij] using hs
  by_cases hj : q = j
  · subst q
    simpa [vary,hi] using ht
  simp [vary,hi,hj]

lemma avary {i j : ℕ} (hi : i ∈ primes p \ S) (hj : j ∈ primes p \ S)
    (u : ℕ → ℝ) (k : ℕ) (s t : ℝ) :
    A p (glue S u (vary i j s t)) k =
    A p (glue S u (vary i j 0 0)) k + s * e p k i + t * e p k j := by
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hv (q : ℕ) :
      (glue S u (vary i j s t) q : ℂ) * e p k q =
      (glue S u (vary i j 0 0) q : ℂ) * e p k q +
      (if q = i then (s : ℂ) * e p k i else 0) +
      (if q = j then (t : ℂ) * e p k j else 0) := by
    by_cases hq : q ∈ S
    · have hqi : q ≠ i := fun h => hi' (h ▸ hq)
      have hqj : q ≠ j := fun h => hj' (h ▸ hq)
      simp [glue,hq,hqi,hqj]
    by_cases hqi : q = i
    · subst i
      by_cases hqj : q = j
      · subst j; simp [glue,hq,vary,add_mul]
      · simp [glue,hq,vary,hqj]
    by_cases hqj : q = j
    · subst j; simp [glue,hq,vary,hqi]
    · simp [glue,hq,vary,hqi,hqj]
  unfold A
  simp only [hv,sum_add_distrib]
  simp [hi,hj]

def diff (p : ℕ) (S : Finset ℕ) (u v : ℕ → ℝ) (k : ℕ) :=
  ∑ q ∈ S, ((u q : ℂ) - v q) * e p k q

lemma adiff (hs : S ⊆ primes p) (u v w : ℕ → ℝ) (k : ℕ) :
    A p (glue S u w) k - A p (glue S v w) k = diff p S u v k := by
  unfold A diff
  rw [← sum_sub_distrib, ← sum_subset hs (f := fun q =>
      (glue S u w q : ℂ) * e p k q - (glue S v w q : ℂ) * e p k q)
      (fun q _ hq => by simp [glue,hq])]
  exact sum_congr rfl fun q hq => by simp [glue,hq,sub_mul]

def mix (F : ℝ → ℝ → ℂ) := (F 1 1 - F 1 (-1)) - (F (-1) 1 - F (-1) (-1))

set_option maxHeartbeats 800000 in
lemma bmix {i j : ℕ} (hi : i ∈ primes p \ S) (hj : j ∈ primes p \ S)
    (u : ℕ → ℝ) (k : ℕ) :
    mix (fun s t => B p (glue S u (vary i j s t)) k) =
      8 * e p k i * e p k j * (star (A p (glue S u (vary i j 0 0)) (2*k)) +
      A p (glue S u (vary i j 0 0)) k * (star (e p k i ^ 3) + star (e p k j ^ 3))) := by
  have lc (q : ℕ) : star (e p (2*k) q) = e p k q * star (e p k q ^ 3) := by
    rw [← epow, star_pow, star_pow, pow_succ' _ 2, ← mul_assoc, eunit, one_mul]
  have h (s t : ℝ) : B p (glue S u (vary i j s t)) k =
      (A p (glue S u (vary i j 0 0)) k + s * e p k i + t * e p k j)^2 *
      (star (A p (glue S u (vary i j 0 0)) (2*k)) +
      s * (e p k i * star (e p k i ^ 3)) + t * (e p k j * star (e p k j ^ 3))) := by
    unfold B
    rw [avary hi hj, avary hi hj u (2*k) s t, star_add, star_add, star_mul, star_mul, lc, lc]
    simp [mul_comm]
  unfold mix
  simp only [h, Complex.ofReal_neg, Complex.ofReal_one]
  ring

lemma walsh {i j : ℕ} (hs : S ⊆ primes p) (hi : i ∈ primes p \ S)
    (hj : j ∈ primes p \ S) (hij : i ≠ j) {δ : ℝ}
    (hb : ∀ w, Sig (primes p) w →
      ‖B p (glue S u w) k - B p (glue S v w) k‖ ≤ δ) :
    ‖star (diff p S u v (2*k)) + diff p S u v k *
      (star (e p k i ^ 3) + star (e p k j ^ 3))‖ ≤ δ / 2 := by
  let F := fun (w : ℕ → ℝ) (s t : ℝ) => B p (glue S w (vary i j s t)) k
  have h (s t : ℝ) (hs' : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
      ‖F u s t - F v s t‖ ≤ δ := hb _ (vary_sig hij hs' ht)
  have hm : ‖mix (F u) - mix (F v)‖ ≤ 4 * δ := by
    rw [show mix (F u) - mix (F v) =
        ((F u 1 1 - F v 1 1) - (F u 1 (-1) - F v 1 (-1))) -
        ((F u (-1) 1 - F v (-1) 1) - (F u (-1) (-1) - F v (-1) (-1))) by
          unfold mix; abel]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
    linarith only [h 1 1 (.inl rfl) (.inl rfl), h 1 (-1) (.inl rfl) (.inr rfl),
      h (-1) 1 (.inr rfl) (.inl rfl), h (-1) (-1) (.inr rfl) (.inr rfl)]
  dsimp only [F] at hm
  rw [bmix hi hj, bmix hi hj, ← mul_sub, add_sub_add_comm, ← sub_mul, ← star_sub,
    adiff hs, adiff hs, norm_mul, norm_mul, norm_mul, en, en, Complex.norm_ofNat] at hm
  linarith

lemma chord (hp : 0 < p) (hd : 2*q ≤ p) : 4 * (q : ℝ) / p ≤ ‖e p 1 q - 1‖ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hd' : 2 * (q : ℝ) ≤ p := by exact_mod_cast hd
  have ha : π * (q : ℝ) / p ≤ π / 2 := by
    rw [div_le_div_iff₀ hp' (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hd' pi_pos.le]
  have hb := Real.mul_le_sin (by positivity) ha
  rw [eform, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * (1 : ℕ) * (q : ℝ) / p / 2 = π * q / p by push_cast; ring]
  refine le_trans ?_ (le_abs_self _)
  calc
    _ = 2 * (2 / π * (π * q / p)) := by field_simp; ring
    _ ≤ _ := by linarith

lemma gap (hp : 0 < p) {a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    4 / (p : ℝ) ≤ ‖e p 1 a - e p 1 b‖ := by
  have aux (x y : ℕ) (hxy : x < y) (hy : y ≤ x + p/2) :
      4 / (p : ℝ) ≤ ‖e p 1 y - e p 1 x‖ := by
    have h := chord (q := y-x) hp (by omega)
    have h1 : (1 : ℝ) ≤ ↑(y-x) := by exact_mod_cast (show 1 ≤ y-x by omega)
    have he : e p 1 y = e p 1 x * e p 1 (y-x) := by rw [← eadd, Nat.add_sub_of_le hxy.le]
    rw [he, ← mul_sub_one, norm_mul, en, one_mul]
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans h
  have hpq (x : ℕ) : e p 1 (x+p) = e p 1 x := by
    rw [← emod hp, Nat.add_mod_right, emod hp]
  rcases lt_or_gt_of_ne hne with h|h
  · by_cases hh : b ≤ a + p/2
    · rw [norm_sub_rev]; exact aux a b h hh
    · rw [← hpq a]; exact aux b (a+p) (by omega) (by omega)
  · by_cases hh : a ≤ b + p/2
    · exact aux b a h hh
    · rw [norm_sub_rev, ← hpq b]; exact aux a (b+p) (by omega) (by omega)

lemma extract (hp : p.Prime) (hp' : 11 ≤ p) (hk : 1 ≤ k) (hk' : k < p)
    (hn : 6 ≤ (primes p).card) (hs : S ⊆ primes p) (hc : 2*S.card ≤ (primes p).card)
    {δ : ℝ} (hb : ∀ w, Sig (primes p) w →
      ‖B p (glue S u w) k - B p (glue S v w) k‖ ≤ δ) :
    ‖diff p S u v k‖ * (4 / (p : ℝ)) ≤ δ := by
  have hcard : 2 < (primes p \ S).card := by rw [card_sdiff_of_subset hs]; omega
  obtain ⟨i,hi,j,hj,l,hl,hij,hil,hjl⟩ := two_lt_card.mp hcard
  have h1 := walsh hs hi hj hij hb
  have h2 := walsh hs hi hl hil hb
  have h := (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [add_sub_add_left_eq_sub, ← mul_sub, add_sub_add_left_eq_sub, ← star_sub,
    norm_mul, norm_star, epow, epow, emul p (3*k) j, emul p (3*k) l,
    ← emod hp.pos (3*k*j), ← emod hp.pos (3*k*l)] at h
  have hjp := (mem_range.mp (mem_filter.mp (mem_sdiff.mp hj).1).1)
  have hlp := (mem_range.mp (mem_filter.mp (mem_sdiff.mp hl).1).1)
  have hcop : p.Coprime (3*k) := hp.coprime_iff_not_dvd.mpr fun hd =>
    (hp.dvd_mul.mp hd).elim (fun h3 => by have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega)
      (fun hk0 => by have := Nat.le_of_dvd hk hk0; omega)
  have hne : 3*k*j % p ≠ 3*k*l % p := fun he =>
    hjl ((Nat.ModEq.cancel_left_of_coprime hcop (show Nat.ModEq p (3*k*j) (3*k*l) from he)
      ).eq_of_lt_of_lt hjp hlp)
  exact (mul_le_mul_of_nonneg_left
    (gap hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos) hne) (norm_nonneg _)).trans
    (h.trans (by linarith))

-- Multiplication by f costs H in the bound and w frequencies at either end.
def Band (z f : ℕ → ℂ) (w : ℕ) (H : ℝ) : Prop :=
  ∀ (T : Finset ℕ) (c : ℕ → ℂ) (ε : ℝ), 0 ≤ ε →
    (∀ j ≤ 2*w, ‖∑ q ∈ T, c q * z q ^ j‖ ≤ ε) →
    ‖∑ q ∈ T, c q * z q ^ w * f q‖ ≤ ε * H

section
variable {z f g : ℕ → ℂ} {w l : ℕ} {H G : ℝ}

lemma Band.mono (hf : Band z f w H) (h : H ≤ G) : Band z f w G := by
  intro T c ε he hc
  exact (hf T c ε he hc).trans (mul_le_mul_of_nonneg_left h he)

lemma Band.one (z : ℕ → ℂ) (w : ℕ) : Band z (fun _ => 1) w 1 := by
  intro T c ε _ hc
  simpa only [mul_one] using hc w (by omega)

lemma Band.mul (hf : Band z f w H) (hg : Band z g l G) (hh : 0 ≤ H) :
    Band z (fun q => f q * g q) (w+l) (H*G) := by
  intro T c ε he hc
  have h (j : ℕ) (hj : j ≤ 2*l) : ‖∑ q ∈ T, c q * z q ^ w * f q * z q ^ j‖ ≤ ε*H := by
    have hh' := hf T (fun q => c q * z q ^ j) ε he (by
      intro i hi
      simpa only [pow_add,mul_assoc] using hc (j+i) (by omega))
    convert hh' using 2
    exact sum_congr rfl fun q _ => by ring
  have h' := hg T (fun q => c q * z q ^ w * f q) (ε*H) (mul_nonneg he hh) h
  rw [← mul_assoc ε]
  convert h' using 2
  exact sum_congr rfl fun q _ => by rw [pow_add]; ring

lemma Band.comp (hf : Band z f w H) :
    Band z (fun q => 1 - f q) w (1+H) := by
  intro T c ε he hc
  simp only [mul_sub,mul_one,sum_sub_distrib]
  exact (norm_sub_le _ _).trans ((add_le_add (hc w (by omega)) (hf T c ε he hc)).trans
    (by linarith))

lemma Band.four (hf : Band z f w H) :
    Band z (fun q => 4 * f q) w (4*H) := by
  intro T c ε he hc
  simp only [mul_left_comm _ (4 : ℂ), ← mul_sum,norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (hf T c ε he hc) (by norm_num : (0:ℝ) ≤ 4)).trans
    (by linarith)

lemma Band.pow (hf : Band z f w H) (hh : 0 ≤ H) (n : ℕ) :
    Band z (fun q => f q ^ n) (n*w) (H^n) := by
  induction n with
  | zero => simpa using Band.one z 0
  | succ n ih =>
    simp only [pow_succ,Nat.succ_mul]
    exact ih.mul hf (by positivity)

lemma Band.point (hf : Band z f w H) (hz : ∀ q, ‖z q‖ = 1) (q : ℕ) : ‖f q‖ ≤ H := by
  simpa [norm_mul,norm_pow,hz] using hf {q} (fun _ => 1) 1 zero_le_one
    (by intro j _; simp [norm_pow,hz])

lemma Band.sine (p t : ℕ) :
    Band (e p 1) (fun q => ↑(sin (2*π*t*q/p))) t 1 := by
  intro T c ε _ hc
  have hq (q : ℕ) :
      e p 1 q ^ t * (sin (2*π*t*q/p) : ℂ) * (2 * Complex.I) =
      e p 1 q ^ (2*t) - 1 := by
    rw [epow, mul_one, mul_comm 2 t, pow_mul, epow, mul_one, eform, Complex.ofReal_sin]
    generalize (↑(2*π*t*q/p : ℝ) : ℂ) = a
    have h := Complex.sin_sq_add_cos_sq a
    rw [Complex.exp_mul_I]
    linear_combination -h + (Complex.sin a)^2 * Complex.I_sq
  have hsum : (∑ q ∈ T, c q * e p 1 q ^ t * (sin (2*π*t*q/p) : ℂ)) * (2 * Complex.I) =
      (∑ q ∈ T, c q * e p 1 q ^ (2*t)) - ∑ q ∈ T, c q * e p 1 q ^ 0 := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by
      rw [mul_assoc (c q),mul_assoc (c q),hq,pow_zero,mul_sub]
  have h := (norm_sub_le _ _).trans (add_le_add (hc (2*t) le_rfl) (hc 0 (by omega)))
  rw [← hsum, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat] at h
  linarith

def avg (l : ℕ) (z : ℂ) := (∑ i ∈ range l, z^i) / l

lemma Band.avg (z : ℕ → ℂ) {l : ℕ} (hl : 0 < l) :
    Band z (fun q => Tc.avg l (z q)) l 1 := by
  intro T c ε _ hc
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  simp only [Tc.avg, ← mul_div_assoc, mul_sum, ← sum_div,mul_one]
  rw [sum_comm, norm_div, Complex.norm_natCast, div_le_iff₀ hl']
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ε ?_).trans (by simp [mul_comm])
  intro i hi
  have := mem_range.mp hi
  simpa only [pow_add, mul_assoc] using hc (l+i) (by omega)

lemma avg_decay {z : ℂ} (hz : ‖z‖ = 1) (hl : (4:ℝ) ≤ l * ‖z - 1‖) :
    ‖avg l z‖ ≤ 1/2 := by
  have hl' : (0 : ℝ) < l := by
    by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (z - 1))]
  have hz' : 0 < ‖z - 1‖ := by nlinarith
  have h := norm_sub_le (z^l) 1
  rw [← geom_sum_mul, norm_mul, norm_pow, hz, one_pow, norm_one] at h
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ hl']
  apply le_of_mul_le_mul_right _ hz'
  linarith
end

-- The doubling formula keeps d² x f in the unit interval when x lies there.
lemma doubling {z : ℕ → ℂ} {x : ℕ → ℝ} {t : ℕ}
    (hx : Band z (fun q => (x q : ℂ)) t 1) (hx0 : x 0 = 0)
    (hx1 : ∀ q, x q ≤ 1) (r : ℕ) :
    ∃ f : ℕ → ℝ, f 0 = 1 ∧
    Band z (fun q => (f q : ℂ)) (2^r*t) (8^(2^r-1)) ∧
    Band z (fun q => ↑(((2:ℝ)^r)^2 * x q * f q)) (2^r*t) (8^(2^r-1)) ∧
    ∀ q, 0 ≤ x q → 0 ≤ f q ∧ ((2:ℝ)^r)^2 * x q * f q ≤ 1 := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1,rfl,?_,?_,?_⟩
    · simpa using Band.one z t
    · simpa using hx
    · intro q _
      simpa using hx1 q
  | succ r ih =>
    obtain ⟨f,h0,hf,hg,h⟩ := ih
    let g := fun q => ((2:ℝ)^r)^2 * x q * f q
    let F := fun q => f q * (1-g q)
    have hi (q : ℕ) : ((2:ℝ)^(r+1))^2 * x q * F q = 4 * (g q * (1-g q)) := by
      unfold F g; ring
    have hw : 2^(r+1)*t = 2^r*t + 2^r*t := by ring
    let H : ℝ := 8^(2^r-1)
    have hH : 1 ≤ H := one_le_pow₀ (by norm_num)
    have he : (8:ℝ)^(2^(r+1)-1) = 8 * H^2 := by
      unfold H
      rw [← pow_mul,show 2^(r+1)-1 = 1 + (2^r-1)*2 by
        rw [pow_succ]
        have : 0 < (2:ℕ)^r := by positivity
        omega,pow_add,pow_one]
    have h1 : H*(1+H) ≤ 8*H^2 := by nlinarith
    have h2 : 4*(H*(1+H)) ≤ 8*H^2 := by nlinarith
    change Band z (fun q => (g q : ℂ)) _ _ at hg
    refine ⟨F,by simp [F,g,hx0,h0],?_,?_,?_⟩
    · rw [hw,he]
      simp only [F,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
      exact ((hf.mul hg.comp (by positivity)).mono h1)
    · rw [hw,he]
      simp only [hi,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
      exact ((hg.mul hg.comp (by positivity)).four.mono h2)
    · intro q hq
      obtain ⟨ha,hb⟩ := h q hq
      rw [hi]
      exact ⟨mul_nonneg ha (sub_nonneg.mpr hb), by nlinarith [sq_nonneg (2*g q-1)]⟩

def width (d t : ℕ) := 2*(d*t) + (400*d)*(4*t)

lemma kernel (hp : 0 < p) {r d t : ℕ} (hd : d = 2^r)
    (ht : 0 < t) (hl : 4*(p:ℝ) ≤ (d:ℝ)^2*t)
    (hb : (2:ℝ)^(6*d) ≤ p) (hc : (p:ℝ)^3 ≤ 2^(400*d)) :
    ∃ K : ℕ → ℂ, K 0 = 1 ∧ Band (e p 1) K (width d t) p ∧
      ∀ q : ℕ, 0 < q → 2*q ≤ p → ‖K q‖ ≤ 1 / (16 * (q:ℝ)^2) + 1 / (p:ℝ)^2 := by
  let x := fun q : ℕ => sin (2*π*t*q/p)
  obtain ⟨f,hf0,hf,_,hf1⟩ := doubling (x := x) (Band.sine p t)
    (by simp [x]) (fun q => sin_le_one _) r
  rw [← hd] at hf
  have hf' := hf.pow (by positivity) 2
  have hcost : ((8:ℝ)^(d-1))^2 ≤ p := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, ← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 3*((d-1)*2) ≤ 6*d)).trans hb
  have ha := (Band.avg (e p 1) (show 0 < 4*t by omega)).pow zero_le_one (400*d)
  rw [one_pow] at ha
  let K := fun q => (f q : ℂ)^2 * avg (4*t) (e p 1 q)^(400*d)
  have hz := en p 1
  refine ⟨K,?_,(hf'.mul ha (by positivity)).mono (by rwa [mul_one]),?_⟩
  · have he : e p 1 0 = 1 := by simp [e]
    have hz' : ((4*t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 4*t ≠ 0 by omega)
    simp only [K,hf0,he,Complex.ofReal_one,one_pow,one_mul,avg]
    rw [sum_const, card_range, nsmul_eq_mul,mul_one,div_self hz',one_pow]
  intro q hq hqp
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  unfold K
  rw [norm_mul]
  by_cases hsmall : 4*(t:ℝ)*q ≤ p
  · have hx : 4*(t:ℝ)*q/p ≤ x q := by
      have h0 : 2*π*t*q/p ≤ π/2 := by
        rw [div_le_div_iff₀ hp' (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hsmall pi_pos.le]
      calc
        _ = 2/π * (2*π*t*q/p) := by field_simp; ring
        _ ≤ _ := Real.mul_le_sin (by positivity) h0
    have hx' : 0 ≤ x q := le_trans (by positivity) hx
    obtain ⟨h0,h1⟩ := hf1 q hx'
    have he : (2:ℝ)^r = d := by exact_mod_cast hd.symm
    rw [he] at h1
    have hx2 : 4*(q:ℝ) ≤ (d:ℝ)^2*x q := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (sq_nonneg (d:ℝ)))
      rw [← mul_div_assoc,le_div_iff₀ hp']
      nlinarith [mul_le_mul_of_nonneg_right hl hq'.le, mul_pos hp' hq']
    have hfq : f q ≤ 1/(4*(q:ℝ)) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hx2 h0).trans h1
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (ha.point hz q)) ?_
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg h0]
    refine le_trans (pow_le_pow_left₀ h0 hfq 2) ?_
    rw [div_pow,one_pow,mul_pow,show (4:ℝ)^2 = 16 by norm_num]
    exact le_add_of_nonneg_right (by positivity)
  · have hdec : ‖avg (4*t) (e p 1 q)‖ ≤ 1/2 := by
      apply avg_decay (hz q)
      push_cast
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (chord hp hqp) (by positivity : (0:ℝ) ≤ 4*t))
      rw [← mul_div_assoc,le_div_iff₀ hp']
      linarith
    refine le_trans (mul_le_mul ((hf'.point hz q).trans hcost)
      (show ‖avg (4*t) (e p 1 q)^(400*d)‖ ≤ (1/2:ℝ)^(400*d) by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hdec (400*d))
      (norm_nonneg _) hp'.le) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

lemma remainder (hp : 11 ≤ p) {T : Finset ℕ} {c K : ℕ → ℂ} (w : ℕ)
    (ht : ∀ q ∈ T, 2*q ≤ p) (hc : ∀ q ∈ T, ‖c q‖ = 2)
    (hk : ∀ q : ℕ, 0 < q → 2*q ≤ p → ‖K q‖ ≤ 1/(16*(q:ℝ)^2) + 1/(p:ℝ)^2) :
    ‖∑ q ∈ T.erase 0, c q * e p 1 q ^ w * K q‖ ≤ 3/2 := by
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  let g (i : ℕ) : ℝ := 1/(i+1:ℝ)
  let f (i : ℕ) : ℝ := (g i - g (i+1)) + 2/(p:ℝ)^2
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ q ∈ T.erase 0, f q) ?_ ?_)
  · refine sum_le_sum fun q hq => ?_
    obtain ⟨hn,hm⟩ := mem_erase.mp hq
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hq0 : (0:ℝ) < q := by linarith
    rw [norm_mul,norm_mul,norm_pow,en,one_pow,mul_one,hc q hm]
    refine (mul_le_mul_of_nonneg_left (hk q (by omega) (ht q hm)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold f g
    push_cast
    rw [mul_add,← mul_div_assoc (2:ℝ) 1 ((p:ℝ)^2),mul_one]
    apply add_le_add_left
    field_simp
    nlinarith
  have hsub : T.erase 0 ⊆ range p := fun q hq =>
    mem_range.mpr (by have := ht q (mem_erase.mp hq).2; omega)
  refine (sum_le_sum_of_subset_of_nonneg hsub (f := f) ?_).trans ?_
  · intro i _ _
    refine add_nonneg (sub_nonneg.mpr ?_) (by positivity)
    unfold g
    push_cast
    gcongr
    linarith
  unfold f
  rw [sum_add_distrib,sum_range_sub',sum_const,card_range,nsmul_eq_mul]
  have : (p:ℝ)*(2/(p:ℝ)^2) ≤ 1/2 := by field_simp; linarith
  have h0 : 0 ≤ g p := by unfold g; positivity
  rw [show g 0 = 1 by simp [g]]
  linarith

lemma detect {m a : ℕ} {T : Finset ℕ} {c K : ℕ → ℂ}
    (hp : 11 ≤ p) (ht : ∀ q ∈ T, 2*q ≤ p) (h0 : 0 ∈ T)
    (hc : ∀ q ∈ T, ‖c q‖ = 2) (hk0 : K 0 = 1)
    (hk : ∀ q : ℕ, 0 < q → 2*q ≤ p → ‖K q‖ ≤ 1/(16*(q:ℝ)^2) + 1/(p:ℝ)^2)
    (hband : Band (e p 1) K a p)
    (hsmall : ∀ j < m, ‖∑ q ∈ T, c q * e p 1 q ^ j‖ ≤ 1/(4*(p:ℝ))) :
    m ≤ 2*a := by
  by_contra! h
  have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hu := hband T c _ (by positivity : (0:ℝ) ≤ 1/(4*(p:ℝ)))
    (fun j hj => hsmall j (by omega))
  have he := remainder (K := K) hp a ht hc hk
  have hs := (norm_sub_le _ _).trans (add_le_add hu he)
  rw [sum_erase_eq_sub h0,sub_sub_cancel,norm_mul,norm_mul,hc 0 h0,norm_pow,en,hk0,
    norm_one,one_pow] at hs
  rw [show (1:ℝ)/(4*p)*p = 1/4 by field_simp] at hs
  norm_num at hs

lemma move {m a b : ℕ} {D : Finset ℕ} (hp : 0 < p) (hb : b < p)
    (hD : D.Nonempty) (hlt : ∀ q ∈ D, q < p)
    (hd : ∀ q ∈ D, (q+p-b) % p ≤ (p-1)/2)
    (hu : ∀ q ∈ D, ‖(u q : ℂ) - v q‖ = 2)
    (h : ∀ j < m, ‖diff p D u v (a+j)‖ ≤ 1/(4*(p:ℝ))) :
    ∃ (T : Finset ℕ) (c : ℕ → ℂ), (∀ q ∈ T, 2*q ≤ p) ∧ 0 ∈ T ∧
    (∀ q ∈ T, ‖c q‖ = 2) ∧
    ∀ j < m, ‖∑ q ∈ T, c q * e p 1 q ^ j‖ ≤ 1/(4*(p:ℝ)) := by
  let y := fun q => (q+p-b) % p
  obtain ⟨q0,hq0,hmin⟩ := D.exists_min_image y hD
  let d := fun q => y q - y q0
  have hh (q : ℕ) (hq : q ∈ D) : Nat.ModEq p (q0 + d q) q := by
    have eq : q0+p-b + d q ≡ q+p-b [MOD p] := by
      refine ((Nat.mod_modEq (q0+p-b) p).symm.add_right (d q)).trans ?_
      change y q0 + (y q-y q0) ≡ q+p-b [MOD p]
      rw [Nat.add_sub_of_le (hmin q hq)]
      exact Nat.mod_modEq _ _
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (p-b))
    rwa [show q0+d q+(p-b) = q0+p-b+d q by omega, show q+(p-b)=q+p-b by omega]
  have hinj : Set.InjOn d ↑D := by
    intro i hi j hj he
    have h1 := hh i hi
    rw [he] at h1
    exact (h1.symm.trans (hh j hj)).eq_of_lt_of_lt (hlt i hi) (hlt j hj)
  let C := fun q => ((u q : ℂ) - v q) * e p a q
  classical
  let c := fun i => if h : ∃ q ∈ D, d q = i then C h.choose else 0
  have hC (i) (hi : i ∈ D) : c (d i) = C i := by
    have ht : ∃ q ∈ D, d q = d i := ⟨i,hi,rfl⟩
    unfold c
    rw [dite_eq_left ht,hinj ht.choose_spec.1 hi ht.choose_spec.2]
  refine ⟨D.image d,c,?_,mem_image.mpr ⟨q0,hq0, by simp [d]⟩,?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    have : y q ≤ (p-1)/2 := hd q hq
    unfold d
    omega
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    rw [hC q hq]
    unfold C
    rw [norm_mul,en,hu q hq,mul_one]
  intro j hj
  have he : diff p D u v (a+j) =
      (∑ i ∈ D.image d, c i * e p 1 i ^ j) * e p j q0 := by
    unfold diff
    rw [sum_image hinj,sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have h1 : e p 1 q0 * e p 1 (d q) = e p 1 q := by
      rw [← eadd,← emod hp (q0+d q), show (q0+d q) % p = q % p from hh q hq,emod hp]
    have h2 : e p (a+j) q = e p a q * e p j q := by
      unfold e
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    have hej (i : ℕ) : e p j i = e p 1 i ^ j := by rw [epow,mul_one]
    rw [h2,hC q hq,hej,hej,← h1,mul_pow]
    unfold C
    ring
  have hu' := h j hj
  rwa [he,norm_mul,en,mul_one] at hu'



lemma tiny {p n : ℝ} (hp : 0 < p) (hn : 0 < n) (hs : 2*p^2 ≤ n^3)
    {x : ℝ} (h : x*(4/p) ≤ 2/n^3) : x ≤ 1/(4*p) := by
  have h1 : 2/n^3 ≤ 1/p^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine le_of_mul_le_mul_right ((h.trans h1).trans ?_) (by positivity : 0 < 4/p)
  field_simp
  norm_num

lemma upper_aux (hp : p.Prime) (hp' : 11 ≤ p) (hn : 6 ≤ (primes p).card)
    (hs : 2*(p:ℝ)^2 ≤ ((primes p).card:ℝ)^3)
    {r d t : ℕ} (hd : d = 2^r)
    (ht : 0 < t) (hl : 4*(p:ℝ) ≤ (d:ℝ)^2*t)
    (hb : (2:ℝ)^(6*d) ≤ p) (hc : (p:ℝ)^3 ≤ 2^(400*d))
    {m : ℕ} (hm : Good p m) : m ≤ 2 * width d t := by
  obtain ⟨a,ha,ham,S,hS,_,hsize,u,v,hu,hv,⟨q,hq,hne⟩,⟨b,hb',hD⟩,hok⟩ := hm
  let D := S.filter fun i => u i ≠ v i
  have hn' : (0 : ℝ) < (primes p).card := by
    exact_mod_cast (show 0 < (primes p).card by omega)
  have hdiff (j : ℕ) (hj : j < m) : ‖diff p D u v (a+j)‖ ≤ 1/(4*(p:ℝ)) := by
    have he : diff p D u v (a+j) = diff p S u v (a+j) := by
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hi'
      have h : u i = v i := by
        by_contra h
        exact hi' (mem_filter.mpr ⟨hi,h⟩)
      simp [h]
    rw [he]
    exact tiny (by positivity) hn' hs (extract hp hp' (by omega) (by omega) hn hS hsize
      fun w hw => hok w hw (a+j) (mem_Ico.mpr (by omega)))
  have hval (i : ℕ) (hi : i ∈ D) : ‖(u i : ℂ) - v i‖ = 2 := by
    obtain ⟨hi,hne⟩ := mem_filter.mp hi
    rcases hu i (hS hi) with hu|hu <;> rcases hv i (hS hi) with hv|hv <;>
      simp [hu,hv] at hne ⊢ <;> norm_num
  obtain ⟨T,c,ht',h0,hc',hsmall⟩ := move hp.pos hb'
    (show D.Nonempty from ⟨q,mem_filter.mpr ⟨hq,hne⟩⟩)
    (fun i hi => mem_range.mp (mem_filter.mp (hS (mem_filter.mp hi).1)).1)
    (fun i hi => hD i (mem_filter.mp hi).1 (mem_filter.mp hi).2) hval hdiff
  obtain ⟨K,hk0,hband,hk⟩ := kernel hp.pos hd ht hl hb hc
  exact detect hp' ht' h0 hc' hk0 hk hband hsmall

lemma upper (hp : p.Prime) (hp' : 11 ≤ p) (hn : 6 ≤ (primes p).card)
    (hs : 2*(p:ℝ)^2 ≤ ((primes p).card:ℝ)^3) (hlog : 20 ≤ log p)
    (hpl : log p ^ 2 ≤ (p:ℝ)) (hnl : (p:ℝ) ≤ 4*(primes p).card * log p)
    (m : ℕ) (hm : Good p m) : (m:ℝ) ≤ 2000000*(primes p).card := by
  let r := Nat.log 2 ⌊log p / 10⌋₊
  let d : ℕ := 2^r
  have hd0 : (0:ℝ) < d := by unfold d; positivity
  have hp0 : (0:ℝ) < p := by positivity
  have hn0 : 0 < ⌊log p/10⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hd : (d:ℝ) ≤ log p/10 :=
    (show (d:ℝ) ≤ ↑⌊log p/10⌋₊ by exact_mod_cast Nat.pow_log_le_self 2 hn0.ne').trans
      (Nat.floor_le (by linarith))
  have hd' : log p ≤ 20*(d:ℝ) := by
    have h : ⌊log p/10⌋₊ + 1 ≤ d*2 := by
      simpa [d,r,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊log p/10⌋₊
    have h' : (⌊log p/10⌋₊:ℝ) + 1 ≤ d*2 := by exact_mod_cast h
    linarith [Nat.lt_floor_add_one (log p / 10)]
  have hb : (2:ℝ)^(6*d) ≤ p := by
    rw [← log_le_log_iff (by positivity) hp0,log_pow]
    push_cast
    nlinarith [log_two_lt_d9]
  have hc : (p:ℝ)^3 ≤ 2^(400*d) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    nlinarith [log_two_gt_d9]
  let t := ⌈4*(p:ℝ)/d^2⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have h1 : 4*(p:ℝ) ≤ (d:ℝ)^2*t := by
    rw [mul_comm ((d:ℝ)^2)]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h2 : (d:ℝ)^2*t ≤ 5*p := by
    have h := (lt_div_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2)).mp
      (show (t:ℝ)-1 < 4*p/d^2 by
        linarith [show (t:ℝ) < 4*p/d^2+1 from Nat.ceil_lt_add_one (by positivity)])
    nlinarith [pow_le_pow_left₀ hd0.le hd 2]
  have h3 : (m:ℝ) ≤ 2*(2*(d*t)+(400*d)*(4*(t:ℝ))) := by
    exact_mod_cast (upper_aux hp hp' hn hs (d := d) (r := r) rfl ht h1 hb hc hm)
  have h4 : (d:ℝ)*t*log p ≤ 100*p := by
    linarith [mul_le_mul_of_nonneg_left hd' (by positivity : (0:ℝ) ≤ d*t)]
  apply le_of_mul_le_mul_right _ (show 0 < log p by linarith)
  linarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ log p by linarith)]

variable {L d m : ℕ}

def mom (L : ℕ) (T : Finset ℕ) (j : ℕ) : ℝ := ∑ q ∈ T, ((q:ℝ)/L)^j

lemma collide (hp : 2 ≤ p) (hL : 0 < L)
    (hS : ∀ q ∈ S, q ≤ L) (hcard : S.card ≤ p)
    (hsize : (p^14)^d < 2^S.card) :
    ∃ U ⊆ S, ∃ V ⊆ S, U ≠ V ∧ ∀ j < d, |mom L U j - mom L V j| ≤ 1/(p:ℝ)^12 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let W := {T // T ∈ S.powerset}
  have hn (U : W) (j : ℕ) : 0 ≤ mom L U.val j * (p:ℝ)^12 := by
    unfold mom
    positivity
  have ht (U : W) (j : ℕ) : mom L U.val j ≤ (p:ℝ) := by
    have hs := mem_powerset.mp U.property
    have hh := (card_le_card hs).trans hcard
    refine (sum_le_card_nsmul U.val (fun q => ((q:ℝ)/L)^j) 1 ?_).trans ?_
    · intro q hq
      exact pow_le_one₀ (by positivity)
        ((div_le_one hL').mpr (by exact_mod_cast hS q (hs hq)))
    · simpa using (show (U.val.card:ℝ) ≤ p by exact_mod_cast hh)
  let code : W → Fin d → Fin (p^14) := fun U j =>
    ⟨⌊mom L U.val j * (p:ℝ)^12⌋₊, by
      rw [Nat.floor_lt (hn U j)]
      push_cast
      calc
        _ ≤ (p:ℝ) * p^12 := by gcongr; exact ht U j
        _ < _ := by
          have := mul_lt_mul_of_pos_right (show (1:ℝ) < p by linarith)
            (by positivity : 0 < (p:ℝ)^13)
          linarith⟩
  have hc : Fintype.card (Fin d → Fin (p^14)) < Fintype.card W := by
    simpa [W,Fintype.card_fun] using hsize
  obtain ⟨U,V,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  refine ⟨U.val,mem_powerset.mp U.property,V.val,mem_powerset.mp V.property,
    (fun h => hne (Subtype.ext h)),?_⟩
  intro j hj
  have h := congrArg Fin.val (congrFun he ⟨j,hj⟩)
  change ⌊mom L U.val j * (p:ℝ)^12⌋₊ = ⌊mom L V.val j * (p:ℝ)^12⌋₊ at h
  have hu := Nat.floor_le (hn U j)
  have huv := Nat.lt_floor_add_one (mom L U.val j * (p:ℝ)^12)
  rw [h] at hu huv
  have hv := Nat.floor_le (hn V j)
  have hvu := Nat.lt_floor_add_one (mom L V.val j * (p:ℝ)^12)
  rw [le_div_iff₀ (by positivity),show |mom L U.val j - mom L V.val j| * (p:ℝ)^12 =
      |(mom L U.val j - mom L V.val j) * (p:ℝ)^12| by
      rw [abs_mul,abs_of_pos (by positivity : 0 < (p:ℝ)^12)]]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma tail_exp (x : ℂ) (d : ℕ) :
    ‖Complex.exp x - ∑ j ∈ range d, x^j / j.factorial‖ * 2^d ≤ exp (2*‖x‖) := by
  refine (mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum x d)
    (by positivity : (0:ℝ) ≤ 2^d)).trans ?_
  rw [congrFun Real.exp_eq_exp_ℝ ‖x‖]
  refine le_of_tendsto ((((NormedSpace.expSeries_div_hasSum_exp ‖x‖).tendsto_sum_nat).sub_const
    (∑ j ∈ range d, ‖x‖^j / j.factorial)).mul_const (2^d)) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [← sum_range_add_sum_Ico _ hn, add_sub_cancel_left, sum_mul]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2*‖x‖) n)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico d n)
    (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) (by intros; positivity))
  refine sum_le_sum fun j hj => ?_
  rw [mul_pow,div_mul_eq_mul_div,mul_comm (‖x‖^j)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (mem_Ico.mp hj).1)
    (by positivity)) (by positivity)

lemma exp_error (hp : 0 < p) (hd : (p:ℝ)^12 ≤ 2^d)
    (x : ℂ) (hx : ‖x‖ ≤ log p) :
    ‖Complex.exp x - ∑ j ∈ range d, x^j / j.factorial‖ ≤ 1/(p:ℝ)^10 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hh := (tail_exp x d).trans (exp_monotone (show 2*‖x‖ ≤ 2*log p by linarith))
  rw [two_mul,exp_add,exp_log hp'] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (p:ℝ)^2 by positivity)
  linarith only [(mul_le_mul_of_nonneg_left hd
    (norm_nonneg (Complex.exp x - ∑ j ∈ range d, x^j / j.factorial))).trans hh]

def wave (p k : ℕ) (T : Finset ℕ) : ℂ := ∑ q ∈ T, e p k q
def approxSum (d L : ℕ) (y : ℂ) (T : Finset ℕ) : ℂ :=
  ∑ j ∈ range d, y^j / j.factorial * (mom L T j : ℂ)

lemma approx_le (hp : 0 < p) (hL : 0 < L) (hd : (p:ℝ)^12 ≤ 2^d)
    {y : ℂ} (hy : ‖y‖ ≤ log p)
    (he : ∀ q : ℕ, e p k q = Complex.exp (y * ↑((q:ℝ)/L)))
    {T : Finset ℕ} (hc : T.card ≤ p) (ht : ∀ q ∈ T, q ≤ L) :
    ‖wave p k T - approxSum d L y T‖ ≤ 1/(p:ℝ)^9 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hA : approxSum d L y T =
      ∑ q ∈ T, ∑ j ∈ range d, (y * ↑((q:ℝ)/L))^j / j.factorial := by
    unfold approxSum mom
    rw [sum_comm (s := T)]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [Complex.ofReal_pow,mul_pow]
    ring
  rw [hA,wave,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1/(p:ℝ)^10) ?_).trans ?_)
  · intro q hq
    rw [he]
    refine exp_error hp hd _ (le_trans ?_ hy)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((div_le_one hL0).mpr (by exact_mod_cast ht q hq))
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ p by exact_mod_cast hc)
      (by positivity : 0 ≤ 1/(p:ℝ)^10)).trans ?_
    field_simp
    norm_num

lemma waves_near (hp : 2 ≤ p) (hL : 0 < L) (hd : (p:ℝ)^12 ≤ 2^d)
    {U V : Finset ℕ} (hU : U ⊆ S) (hV : V ⊆ S) (hc : S.card ≤ p)
    (ht : ∀ q ∈ S, q ≤ L) (hm : ∀ j < d, |mom L U j - mom L V j| ≤ 1/(p:ℝ)^12)
    (hk : 2*π*k*L/p ≤ log p) :
    ‖wave p k U - wave p k V‖ ≤ 3/(p:ℝ)^9 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  let y := (↑(2*π*k*L/p : ℝ) : ℂ) * Complex.I
  have hy : ‖y‖ ≤ log p := by
    unfold y
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact hk
  have he (q : ℕ) : e p k q = Complex.exp (y * ↑((q:ℝ)/L)) := by
    rw [eform]
    unfold y
    congr 1
    push_cast
    have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have h1 := approx_le (by omega : 0 < p) hL hd hy he ((card_le_card hU).trans hc)
    (fun q hq => ht q (hU hq))
  have h2 := approx_le (by omega : 0 < p) hL hd hy he ((card_le_card hV).trans hc)
    (fun q hq => ht q (hV hq))
  have h3 : ‖approxSum d L y U - approxSum d L y V‖ ≤ 1/(p:ℝ)^9 := by
    unfold approxSum
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ range d, ‖y‖^j / (j.factorial:ℝ) * (1/(p:ℝ)^12) := by
        refine sum_le_sum fun j hj => ?_
        rw [← mul_sub,norm_mul,norm_div,norm_pow,Complex.norm_natCast,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hm j (mem_range.mp hj)) (by positivity)
      _ ≤ (p:ℝ)*(1/(p:ℝ)^12) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_exp_of_nonneg (norm_nonneg _) d).trans
          ((exp_monotone hy).trans_eq (exp_log hp0))) (by positivity)
      _ ≤ _ := by field_simp; nlinarith
  rw [show wave p k U - wave p k V =
       (wave p k U - approxSum d L y U) + (approxSum d L y U - approxSum d L y V) -
       (wave p k V - approxSum d L y V) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h3)) h2).trans
    (le_of_eq (by ring)))

def table (T : Finset ℕ) (q : ℕ) : ℝ := if q ∈ T then 1 else -1

lemma tableSig (P T : Finset ℕ) : Sig P (table T) := by
  intro q _
  by_cases h : q ∈ T <;> simp [table,h]

lemma table_diff {U V : Finset ℕ} (hU : U ⊆ S) (hV : V ⊆ S) (p k : ℕ) :
    diff p S (table U) (table V) k = 2*(wave p k U - wave p k V) := by
  have hw (T : Finset ℕ) (hT : T ⊆ S) :
      wave p k T = ∑ q ∈ S, if q ∈ T then e p k q else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hT]
    rfl
  unfold diff
  rw [hw U hU, hw V hV, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun q _ => by
    unfold table
    split_ifs <;> push_cast <;> ring

lemma cube {X Y U V : ℂ} {p ε : ℝ} (hx : ‖X‖ ≤ p) (hy : ‖Y‖ ≤ p)
    (hu : ‖U‖ ≤ p) (hxy : ‖X-Y‖ ≤ ε) (huv : ‖U-V‖ ≤ ε) :
    ‖X^2*star U - Y^2*star V‖ ≤ 3*p^2*ε := by
  have hp := (norm_nonneg _).trans hx
  have he := (norm_nonneg _).trans hxy
  rw [show X^2*star U - Y^2*star V =
    (X-Y)*(X+Y)*star U + Y^2*star (U-V) by rw [star_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_star,norm_pow]
  calc
    _ ≤ ε*(p+p)*p + p^2*ε := by
      have hh := (norm_add_le _ _).trans (add_le_add hx hy)
      gcongr
    _ = _ := by ring

lemma pcard (p : ℕ) : (primes p).card ≤ p :=
  (card_filter_le _ _).trans_eq (card_range _)

lemma good_of_size (hp : 2 ≤ p) (hn : 0 < (primes p).card) (hL : 0 < L)
    (hLp : 2*L < p) (hc : 2*(primes (L+1)).card ≤ (primes p).card)
    (hd : (p:ℝ)^12 ≤ 2^d) (hsize : (p^14)^d < 2^(primes (L+1)).card)
    (hm : 1+m ≤ p) (hk : 2*π*(2*(m:ℝ))*L/p ≤ log p) : Good p m := by
  let S := primes (L+1)
  have hs (q : ℕ) (hq : q ∈ S) : q ≤ L := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
  have hS : S ⊆ primes p := by
    intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hs q hq; omega),(mem_filter.mp hq).2⟩
  have hsc := (card_le_card hS).trans (pcard p)
  obtain ⟨U,hU,V,hV,hne,hmom⟩ := collide hp hL hs hsc hsize
  have hdiff : ∃ q ∈ S, table U q ≠ table V q := by
    by_contra! h
    apply hne
    ext q
    constructor
    · intro hq
      by_contra h'
      have he := h q (hU hq)
      norm_num [table,hq,h'] at he
    · intro hq
      by_contra h'
      have he := h q (hV hq)
      norm_num [table,hq,h'] at he
  have hpos : S.Nonempty := by obtain ⟨q,hq,_⟩ := hdiff; exact ⟨q,hq⟩
  refine ⟨1,le_rfl,hm,S,hS,card_pos.mpr hpos,hc,table U,table V,tableSig _ _,
    tableSig _ _,hdiff,⟨0,by omega,?_⟩,?_⟩
  · intro q hq _
    have hq' := hs q hq
    rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : q < p)]
    omega
  intro w hw k hk'
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hnp : ((primes p).card:ℝ) ≤ p := by exact_mod_cast pcard p
  have hnn : (0:ℝ) < (primes p).card := by exact_mod_cast hn
  have hh (j : ℕ) (hj : j ≤ 2*m) :
      ‖A p (glue S (table U) w) j - A p (glue S (table V) w) j‖ ≤ 6/(p:ℝ)^9 := by
    have hh' : 2 * π * j * L / p ≤ log p := by
      refine le_trans ?_ hk
      have : (j:ℝ) ≤ 2*m := by exact_mod_cast hj
      gcongr
    rw [adiff hS,table_diff hU hV,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (waves_near hp hL hd hU hV hsc hs hmom hh')
      (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
  have hnA (T : Finset ℕ) (j : ℕ) : ‖A p (glue S (table T) w) j‖ ≤ (p:ℝ) :=
    (normA (sigGlue (tableSig _ _) hw) j).trans hnp
  have hkk := (mem_Ico.mp hk').2
  refine (cube (hnA U k) (hnA V k) (hnA U (2*k)) (hh k (by omega))
    (hh (2*k) (by omega))).trans ?_
  calc
    _ ≤ 2/(p:ℝ)^3 := by
      have h4 := pow_le_pow_left₀ (by norm_num) hp' 4
      field_simp
      linarith
    _ ≤ _ := by gcongr

lemma pc_eq (p : ℕ) : (primes p).card = p.primeCounting' :=
  (Nat.count_eq_card_filter_range Nat.Prime p).symm

lemma prime_lower (hp : 11 ≤ p) : (p:ℝ) ≤ 4*(primes p).card*log p := by
  have hpm : (4:ℝ) ≤ ↑(p-1) := by exact_mod_cast (show 4 ≤ p-1 by omega)
  have hlog : 0 < log ↑(p-1) := log_pos (by linarith)
  have h := Chebyshev.pi_ge_of_four_le (n := p-1) (by omega)
  rw [Nat.primeCounting_sub_one,← pc_eq,div_le_iff₀ hlog] at h
  have h1 := log_le_log (show (0:ℝ) < ↑(p-1) by linarith)
    (show ((p-1:ℕ):ℝ) ≤ p by exact_mod_cast Nat.sub_le p 1)
  have h2 := h.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega),Nat.cast_one] at h2
  nlinarith [log_two_gt_d9]

lemma enough {L d : ℕ} {x : ℝ} (hx : 10002 ≤ x)
    (hl : 2 ≤ log x) (hx' : log p = x)
    (hL : 10000*x^2*log x ≤ L) (hL' : (L:ℝ) ≤ 10001*x^2*log x)
    (hd : (d:ℝ) ≤ 25*x) (hp : 0 < p) :
    (p^14)^d < 2^(primes (L+1)).card := by
  have hx0 : 0 < x := by linarith
  have hx2 : 1 ≤ x^2 := by nlinarith
  have hL4 : 4 ≤ L := by
    have : (4:ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  have hlogL : 0 < log L := log_pos (by exact_mod_cast (show 1 < L by omega))
  have hupper : log L ≤ 4 * log x := by
    have hh : (L:ℝ) ≤ x^4 := by
      have ht : 10001*log x ≤ x^2 := by nlinarith [log_le_sub_one_of_pos hx0]
      linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg x)]
    simpa [log_pow] using log_le_log (by positivity : (0:ℝ) < L) hh
  have hpi := (div_le_iff₀ hlogL).mp (Chebyshev.pi_ge_of_four_le hL4)
  have he : L.primeCounting = (primes (L+1)).card := (pc_eq _).symm
  rw [he] at hpi
  have hcnt : 1200*x^2 ≤ (primes (L+1)).card := by
    apply le_of_mul_le_mul_right _ (show 0 < log x by linarith)
    linarith [mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg (α := ℝ) (primes (L+1)).card),
      mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
        (Nat.cast_nonneg (α := ℝ) L),mul_pos (sq_pos_of_pos hx0) (show 0 < log x by linarith)]
  suffices h : ((p:ℝ)^14)^d < 2^(primes (L+1)).card by exact_mod_cast h
  rw [← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow,log_pow,hx']
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) (primes (L+1)).card),
    mul_le_mul_of_nonneg_right hd hx0.le,sq_pos_of_pos hx0]



lemma lower (hp : 11 ≤ p) (hn : 6 ≤ (primes p).card)
    {x : ℝ} (he : log p = x) (hx : 10002 ≤ x) (hl : 2 ≤ log x)
    (hbig : 1000000*x^4 ≤ p)
    (hnx : 100000*x^3 ≤ (primes p).card)
    (hpn : (p:ℝ) ≤ ((primes p).card:ℝ)^2)
    (hup : ((primes p).card:ℝ)*x ≤ 4*p) :
    ∃ m, Good p m ∧ (1/4000000:ℝ)*(primes p).card/log (log (primes p).card) ≤ m := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl0 : 0 < log x := by linarith
  have hp0 : (0:ℝ) < p := by positivity
  have hlog := log_le_sub_one_of_pos hx0
  have hx2 := one_le_pow₀ hx1 (n := 2)
  have hx3 := one_le_pow₀ hx1 (n := 3)
  let L := ⌈10000*x^2*log x⌉₊
  let d := ⌈24*x⌉₊
  have hL : 10000*x^2*log x ≤ L := Nat.le_ceil _
  have hL0 : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL' : (L:ℝ) ≤ 10001*x^2*log x := by
    have : (L:ℝ) < 10000*x^2*log x+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hd : 24*x ≤ d := Nat.le_ceil _
  have hd' : (d:ℝ) ≤ 25*x := by
    have : (d:ℝ) < 24*x+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsize := enough hx hl he hL hL' hd' (by omega : 0 < p)
  have hdexp : (p:ℝ)^12 ≤ 2^d := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,he]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) d)]
  have hc : 2*(L+1) ≤ (primes p).card := by
    have hh : 2*((L:ℝ)+1) ≤ (primes p).card := by
      linarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg x)]
    exact_mod_cast hh
  have hpL : 2*L < p := by have := pcard p; omega
  let m := ⌊(p:ℝ)/(200000*x*log x)⌋₊
  have hm : (m:ℝ)*(200000*x*log x) ≤ p :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hm' : (p:ℝ) ≤ 2*m*(200000*x*log x) := by
    have ht : (p:ℝ) < (m+1:ℝ)*(200000*x*log x) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    linarith [mul_le_mul_of_nonneg_left hlog hx0.le,
      pow_le_pow_right₀ hx1 (by decide : 2 ≤ 4)]
  have hmp : 1+m ≤ p := by
    have hden : 2 ≤ 200000*x*log x := by nlinarith
    have : (m:ℝ) < p := by
      linarith [mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℝ) m)]
    have hm'' : m < p := by exact_mod_cast this
    omega
  have hphase : 2*π*(2*(m:ℝ))*L/p ≤ log p := by
    rw [he,div_le_iff₀ hp0]
    calc
      _ ≤ 2*4*(2*(m:ℝ))*(10001*x^2*log x) := by gcongr; exact pi_lt_four.le
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left hm hx0.le,
          show (0:ℝ) ≤ m*x^2*log x by positivity]
  refine ⟨m,good_of_size (by omega) (by omega) hL0 hpL
    ((Nat.mul_le_mul_left 2 (pcard (L+1))).trans hc) hdexp hsize hmp hphase,?_⟩
  have h1 := log_le_log hp0 hpn
  rw [he,log_pow] at h1
  push_cast at h1
  have h2 : x/2 ≤ log (primes p).card := by linarith
  have h3 := log_le_log (by positivity) h2
  rw [log_div hx0.ne' (by norm_num)] at h3
  have h4 : log x ≤ 2*log (log (primes p).card) := by linarith [log_two_lt_d9]
  rw [div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_right _ hx0
  linarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ m*x),
    show 0 ≤ (m:ℝ)*x*log x by positivity]

lemma asymptotic :
    ∀ᶠ p : ℕ in atTop, p.Prime →
    (∃ m, Good p m ∧ (1/4000000:ℝ)*(primes p).card/log (log (primes p).card) ≤ m) ∧
    (∀ m, Good p m → (m:ℝ) ≤ 2000000*(primes p).card) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := tendsto_log_atTop.comp ht
  have hs := (isLittleO_pow_log_id_atTop (n := 4)).bound
    (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [eventually_ge_atTop 11, hlog.eventually (eventually_ge_atTop 10002),
    (tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop 2),
    ht.eventually hs,ht.eventually (Chebyshev.eventually_primeCounting_le one_pos)]
    with p hp hx hl hbig hpi
  intro hprime
  let x := log p
  change 10002 ≤ x at hx
  change 2 ≤ log x at hl
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hp0 : (0:ℝ) < p := by positivity
  change ‖x^4‖ ≤ 1/1000000 * ‖(p:ℝ)‖ at hbig
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hp0.le] at hbig
  have hbig' : 1000000*x^4 ≤ (p:ℝ) := by linarith
  have hpl : (p:ℝ) ≤ 4*(primes p).card*x := prime_lower hp
  have hnx : 100000*x^3 ≤ (primes p).card := by
    apply le_of_mul_le_mul_right _ hx0
    linarith [show 0 ≤ x^4 by positivity]
  have hxx : x^2 ≤ x^3 := pow_le_pow_right₀ hx1 (by decide)
  have hx3 : x ≤ x^3 := by simpa using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 3)
  have hn : 6 ≤ (primes p).card := by
    have hn' : (6:ℝ) ≤ (primes p).card := by linarith
    exact_mod_cast hn'
  have hpn : (p:ℝ) ≤ ((primes p).card:ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_left (show 4*x ≤ (primes p).card by linarith)
      (Nat.cast_nonneg (α := ℝ) (primes p).card)]
  have hnc : 2*(p:ℝ)^2 ≤ ((primes p).card:ℝ)^3 := by
    linarith [pow_le_pow_left₀ hp0.le hpl 2, mul_le_mul_of_nonneg_left
      (show 32*x^2 ≤ (primes p).card by linarith) (sq_nonneg ((primes p).card:ℝ))]
  have hupp : ((primes p).card:ℝ)*x ≤ 4*p := by
    rw [Nat.floor_natCast] at hpi
    have hle : (primes p).card ≤ p.primeCounting := by
      rw [pc_eq,← Nat.primeCounting_sub_one]
      exact Nat.monotone_primeCounting (Nat.sub_le _ _)
    have h1 := (le_div_iff₀ hx0).mp ((show ((primes p).card:ℝ) ≤ p.primeCounting by
      exact_mod_cast hle).trans hpi)
    linarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) hp0.le]
  have hpx : x^2 ≤ (p:ℝ) := by
    linarith [pow_le_pow_right₀ hx1 (by decide : 2 ≤ 4),sq_nonneg x]
  exact ⟨lower hp hn rfl hx hl hbig' hnx hpn hupp,
    upper hprime hp hn hnc (show 20 ≤ x by linarith) hpx hpl⟩

end
end Tc

theorem Conjectures.TriangleLogSaving.Tc02 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ p₀ : ℕ, 11 ≤ p₀ ∧
 ∀ p : ℕ, p₀ ≤ p → Nat.Prime p →
let P := (Finset.range p).filter Nat.Prime
let sig := fun a : ℕ → ℝ => ∀ q ∈ P, a q = 1 ∨ a q = -1
let A := fun (a : ℕ → ℝ) (k : ℕ) =>
 ∑ q ∈ P, (a q : ℂ) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * k * q / p)
let B := fun (a : ℕ → ℝ) (k : ℕ) => (A a k)^2 * (star (A a (2*k)))
let n : ℝ := P.card
let join := fun (S : Finset ℕ) (u w : ℕ → ℝ) (q : ℕ) =>
  if q ∈ S then u q else w q
let ok := fun m : ℕ => ∃ a : ℕ, 1 ≤ a ∧ a + m ≤ p ∧
 ∃ S : Finset ℕ, S ⊆ P ∧ 1 ≤ S.card ∧ 2*S.card ≤ P.card ∧
 ∃ u v, sig u ∧ sig v ∧ (∃ q ∈ S, u q ≠ v q) ∧
  (∃ b : ℕ, b < p ∧ ∀ q ∈ S, u q ≠ v q → (q+p-b) % p ≤ (p-1)/2) ∧
  ∀ w, sig w → ∀ k ∈ Finset.Ico a (a+m),
   ‖B (join S u w) k - B (join S v w) k‖ ≤ 2/n^3
(∃ m, ok m ∧ c*n/Real.log (Real.log n) ≤ m) ∧
(∀ m, ok m → (m:ℝ) ≤ C*n)) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 Tc.asymptotic
  refine ⟨1/4000000,2000000,by norm_num,by norm_num,max 11 N,le_max_left _ _,?_⟩
  intro p hp hprime
  exact hN p ((le_max_right _ _).trans hp) hprime
