import Mathlib
import Conjectures.TriangleLogSaving.SM12.Setup
import Conjectures.TriangleLogSaving.SM12.Regular
import Conjectures.TriangleLogSaving.SM12.JWindow
import Conjectures.TriangleLogSaving.SM12.JTrace
import Conjectures.TriangleLogSaving.Zi01

section
open scoped ComplexConjugate
open Mesh12

noncomputable section
namespace ZIArc

private def phase (K n : ℕ) (x : Fin (K+1) → ℝ) :=
  ∑ p : Fin (K+1), (n.factorization p.val:ℝ) * (if K < p.val^2 then 2*Real.pi*x p else 0)

private lemma phase_cases {K n : ℕ} (hn : n ∈ Finset.Icc 1 K) :
    (∀ x, phase K n x = 0) ∨ ∃ p, ∀ x, phase K n x = 2*Real.pi*x p := by
  obtain ⟨hn0,hnK⟩ := Finset.mem_Icc.mp hn
  have pr (p : Fin (K+1)) (h : n.factorization p.val ≠ 0) : p.val.Prime := by
    by_contra h'
    exact h (Nat.factorization_eq_zero_of_not_prime _ h')
  by_cases H : ∃ p : Fin (K+1), K < p.val^2 ∧ n.factorization p.val ≠ 0
  · obtain ⟨p,hp,hpn⟩ := H
    have hp1 : n.factorization p.val = 1 := by
      by_contra h
      have hd : p.val^2 ∣ n :=
        ((pr p hpn).pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr (by omega)
      exact (not_lt.mpr ((Nat.le_of_dvd hn0 hd).trans hnK)) hp
    refine Or.inr ⟨p,fun x => ?_⟩
    unfold phase
    rw [Finset.sum_eq_single p]
    · simp [hp,hp1]
    · intro q _ hne
      by_cases hq : K < q.val^2
      · have hqn : n.factorization q.val = 0 := by
          by_contra hqn
          have co := (Nat.coprime_primes (pr q hqn) (pr p hpn)).mpr (fun h => hne (Fin.ext h))
          have hd := co.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_factorization_pos hqn)
            (Nat.dvd_of_factorization_pos hpn)
          have hle := (Nat.le_of_dvd hn0 hd).trans hnK
          rcases le_total p.val q.val with h|h
          · nlinarith
          nlinarith
        simp [hqn]
      simp [hq]
    simp
  left
  intro x
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : K < p.val^2
  · have hn : n.factorization p.val = 0 := Classical.byContradiction fun h => H ⟨p,hp,h⟩
    simp [hn]
  simp [hp]

private def E (u : ℝ) := e (2*Real.pi*u)

private lemma E_add (u v : ℝ) : E (u+v) = E u * E v := by
  unfold E e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma E_fract (x : ℝ) : E x = E (Int.fract x) := by
  have h : E (⌊x⌋:ℝ) = 1 := by
    unfold E e
    push_cast
    rw [show Complex.I * (2 * (Real.pi:ℂ) * (⌊x⌋:ℂ)) =
      (⌊x⌋:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  exact (congrArg E (Int.fract_add_floor x)).symm.trans (by rw [E_add,h,mul_one])

theorem per (K : ℕ) (G : ℂ → ℂ) (x : Fin (K+1) → ℝ) :
    ∃ y ∈ cube (Fin (K+1)), Y G K x = Y G K y := by
  let y := fun p => Int.fract (x p)
  refine ⟨y, ⟨fun p => Int.fract_nonneg _, fun p => (Int.fract_lt_one _).le⟩, ?_⟩
  have hf : F K x = F K y := by
    funext z
    apply Finset.sum_congr rfl
    intro n hn
    have h : e (phase K n x) = e (phase K n y) := by
      rcases phase_cases hn with h|⟨p,h⟩
      · rw [h,h]
      rw [h,h]
      exact E_fract (x p)
    exact congrArg (fun t => t * (n:ℂ)^(-1/2-Complex.I*z)) h
  funext z
  simp only [Y,hf]

private def Harmonic (f : ℝ → ℂ) : Prop :=
  ∃ a b c : ℂ, ∀ u : ℝ, f u = a + b * E u + c * E (-u)

private lemma hconst (d : ℂ) : Harmonic (fun _ => d) := by
  exact ⟨d,0,0,fun _ => by simp⟩

private lemma hadd {f g : ℝ → ℂ} (hf : Harmonic f) (hg : Harmonic g) :
    Harmonic (fun u => f u + g u) := by
  obtain ⟨a,b,c,hf⟩ := hf
  obtain ⟨d,e',z,hg⟩ := hg
  exact ⟨a+d,b+e',c+z,fun u => by simp only [hf,hg];ring⟩

private lemma hmul (d : ℂ) {f : ℝ → ℂ} (hf : Harmonic f) :
    Harmonic (fun u => d * f u) := by
  obtain ⟨a,b,c,hf⟩ := hf
  exact ⟨d*a,d*b,d*c,fun u => by simp only [hf];ring⟩

private lemma hstar {f : ℝ → ℂ} (hf : Harmonic f) :
    Harmonic (fun u => star (f u)) := by
  have he (u : ℝ) : conj (E u) = E (-u) := by
    unfold E e
    rw [← Complex.exp_conj, map_mul,Complex.conj_I,Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  obtain ⟨a,b,c,hf⟩ := hf
  refine ⟨conj a,conj c,conj b,fun u => ?_⟩
  change conj (f u) = _
  rw [hf,map_add,map_add,map_mul,map_mul,he,he,neg_neg]
  ring

private lemma hsum (s : Finset ℕ) (f : ℕ → ℝ → ℂ) (hf : ∀ n ∈ s, Harmonic (f n)) :
    Harmonic (fun u => ∑ n ∈ s, f n u) := by
  induction s using Finset.induction_on with
  | empty => simpa using hconst 0
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact hadd (hf n (Finset.mem_insert_self ..))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma hpure (x : ℝ) (m : ℤ) (hm : |m| ≤ 1) :
    Harmonic (fun u => E (x + (m:ℝ)*u)) := by
  have h := abs_le.mp hm
  have t : m = 0 ∨ m = 1 ∨ m = -1 := by omega
  rcases t with rfl | rfl | rfl
  · simpa using hconst (E x)
  · exact ⟨0,E x,0,fun u => by simp [E_add]⟩
  exact ⟨0,0,E x,fun u => by simp [E_add]⟩

private lemma hF (K : ℕ) (σ : Fin (K+1) → ℤ) (hs : ∀ p, |σ p| ≤ 1)
    (x : Fin (K+1) → ℝ) (z : ℂ) :
    Harmonic (fun u => F K (fun p => x p + (σ p:ℝ)*u) z) := by
  let y := fun (u : ℝ) p => x p + (σ p:ℝ)*u
  apply hsum (Finset.Icc 1 K)
    (fun n u => e (phase K n (y u)) * (n:ℂ)^(-1/2-Complex.I*z))
  intro n hn
  have hp : Harmonic (fun u => e (phase K n (y u))) := by
    rcases phase_cases hn with h|⟨p,h⟩
    · simp only [h]
      exact hconst _
    simp only [h]
    exact hpure (x p) (σ p) (hs p)
  simpa only [mul_comm] using hmul ((n:ℂ)^(-1/2-Complex.I*z)) hp

theorem arc (K : ℕ) (G : ℂ → ℂ) (σ : Fin (K+1) → ℤ) (hs : ∀ p, |σ p| ≤ 1)
    (x : Fin (K+1) → ℝ) (z : ℂ) :
    ∃ a b c : ℂ, ∀ u : ℝ,
      Y G K (fun p => x p + (σ p:ℝ)*u) z =
        a + b * Complex.exp (Complex.I * ((2*Real.pi*u:ℝ):ℂ)) +
          c * Complex.exp (Complex.I * ((2*Real.pi*(-u):ℝ):ℂ)) :=
  hadd (hadd (hconst (SM23.Rr K z))
    (hmul (Complex.exp (Complex.I*SM23.th G z)) (hF K σ hs x z)))
    (hmul (Complex.exp (-Complex.I*SM23.th G z)) (hstar (hF K σ hs x (star z))))

end ZIArc
end
end

section
namespace ZIWeight

open Mesh12
noncomputable section

-- Apply the verified SM12 weight estimate just once, at the fixed scale (1,0,1).
-- A bound on second differences at this scale also controls first differences.
private lemma first_diff (f : ℂ → ℂ) (B : ℝ) (hB : 0 < B) (hf : ∀ z, ‖f z‖ ≤ B)
    (h₂ : ∀ z u, ‖f (z+u) + f (z-u) - 2*f z‖ ≤ B * ‖u‖^2) :
    ∀ z u, ‖f (z+u) - f z‖ ≤ 5*B*‖u‖ := by
  have step (n : ℕ) (z u : ℂ) (hs : ‖u‖ ≤ 1) (hn : 1/2 ≤ (2:ℝ)^n * ‖u‖) :
      ‖f (z+u) - f z‖ ≤ 5*B*‖u‖ - B*‖u‖^2 := by
    induction n generalizing u with
    | zero =>
      rw [pow_zero, one_mul] at hn
      refine (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans ?_)
      have ht : (2:ℝ) ≤ 5*‖u‖ - ‖u‖^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left ht hB.le]
    | succ n ih =>
      by_cases hu : 1/2 ≤ ‖u‖
      · refine (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans ?_)
        have ht : (2:ℝ) ≤ 5*‖u‖ - ‖u‖^2 := by nlinarith
        linarith only [mul_le_mul_of_nonneg_left ht hB.le]
      have hdu : ‖u+u‖ = 2*‖u‖ := by rw [← two_mul, norm_mul]; norm_num
      rw [pow_succ, mul_assoc] at hn
      have hh := ih (u+u) (by rw [hdu]; linarith) (by rw [hdu]; exact hn)
      rw [hdu] at hh
      have hc := h₂ (z+u) u
      rw [add_sub_cancel_right, add_assoc] at hc
      have ht : ‖2*(f (z+u) - f z)‖ ≤
          ‖f (z+(u+u)) - f z‖ + ‖f (z+(u+u)) + f z - 2*f (z+u)‖ := by
        convert norm_sub_le (f (z+(u+u)) - f z) (f (z+(u+u)) + f z - 2*f (z+u)) using 2
        ring
      rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num] at ht
      linarith only [ht, hh, hc, mul_nonneg hB.le (sq_nonneg ‖u‖)]
  intro z u
  by_cases hu : u = 0
  · simp [hu]
  by_cases hs : ‖u‖ ≤ 1
  · have hp := norm_pos_iff.mpr hu
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/2 / ‖u‖) (by norm_num : (1:ℝ)<2)
    exact (step n z u hs ((div_lt_iff₀ hp).mp hn).le).trans (sub_le_self _ (by positivity))
  · refine (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans ?_)
    nlinarith

private lemma fixed :
    ∃ B : ℝ, 0 < B ∧ (∀ z, ‖w 1 0 1 z‖ ≤ B) ∧
      (∀ z u, ‖w 1 0 1 (z+u) - w 1 0 1 z‖ ≤ 5*B*‖u‖) ∧
      (∀ z u, ‖w 1 0 1 (z+u) + w 1 0 1 (z-u) - 2*w 1 0 1 z‖ ≤ B * ‖u‖^2) := by
  obtain ⟨hw, hsup, C, hC, hquad⟩ := weight 1 0 1 one_pos one_pos
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    hw.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by norm_num)))
  have hbd (z : ℂ) : ‖w 1 0 1 z‖ ≤ M := by
    by_cases hz : 1 < |z.re-0| ∨ 1/1 < |z.im|
    · rw [hsup z hz, norm_zero]
      exact hm
    push Not at hz
    apply hM z
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    norm_num at hz
    linarith [hz.1,hz.2]
  let B := 4*M+C
  have hB : 0 < B := by unfold B; positivity
  have hb (z : ℂ) : ‖w 1 0 1 z‖ ≤ B := by unfold B; linarith [hbd z]
  have h₂ (z u : ℂ) : ‖w 1 0 1 (z+u) + w 1 0 1 (z-u) - 2*w 1 0 1 z‖ ≤ B * ‖u‖^2 := by
    by_cases h : ‖u‖ ≤ 1
    · exact (hquad z u h).trans (mul_le_mul_of_nonneg_right (by unfold B; linarith) (sq_nonneg _))
    have h' : B ≤ B * ‖u‖^2 := le_mul_of_one_le_right hB.le (by nlinarith)
    refine (norm_sub_le _ _).trans (le_trans ?_ h')
    rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    unfold B
    linarith only [norm_add_le (w 1 0 1 (z+u)) (w 1 0 1 (z-u)), hbd (z+u), hbd (z-u), hbd z, hC]
  exact ⟨B, hB, hb, first_diff _ B hB hb h₂, h₂⟩

private def cis (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))

private lemma cis_add (t d : ℝ) : cis (t+d) = cis t * cis d := by
  simp [cis, mul_add, Complex.exp_add]

private lemma cis_near (t : ℝ) : ‖cis t - 1‖ ≤ |t| := by
  simpa only [cis, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)

private lemma weighted (B : ℝ) (hB : 0 < B)
    (hb : ∀ z, ‖w 1 0 1 z‖ ≤ B)
    (h₁ : ∀ z u, ‖w 1 0 1 (z+u) - w 1 0 1 z‖ ≤ 5*B*‖u‖)
    (h₂ : ∀ z u, ‖w 1 0 1 (z+u) + w 1 0 1 (z-u) - 2*w 1 0 1 z‖ ≤ B * ‖u‖^2)
    (x y : ℂ) (t d R : ℝ) (hy : ‖y‖ ≤ R) (hd : |d| ≤ R) :
    ‖w 1 0 1 (x+y)*cis (t+d) + w 1 0 1 (x-y)*cis (t+ -d) - 2*(w 1 0 1 x*cis t)‖ ≤
    12*B*R^2 := by
  have hR := (norm_nonneg _).trans hy
  have he : cis d * cis (-d) = 1 := by rw [← cis_add, add_neg_cancel]; simp [cis]
  have hp : ‖cis d - 1‖ ≤ R := (cis_near _).trans hd
  have hm : ‖cis (-d) - 1‖ ≤ R := (cis_near _).trans (by simpa using hd)
  let F := w 1 0 1
  have hpl : ‖F (x+y) - F x‖ ≤ 5*B*R :=
    (h₁ x y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hmi : ‖F (x-y) - F x‖ ≤ 5*B*R := by
    simpa only [F, sub_eq_add_neg, norm_neg] using
      (h₁ x (-y)).trans (mul_le_mul_of_nonneg_left (show ‖-y‖ ≤ R by simpa) (by positivity))
  have hquad := (h₂ x y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hB.le)
  have hx : ‖(F (x+y) - F x)*(cis d - 1)‖ ≤ 5*B*R*R := by
    rw [norm_mul]
    exact mul_le_mul hpl hp (norm_nonneg _) (by positivity)
  have hy' : ‖(F (x-y) - F x)*(cis (-d) - 1)‖ ≤ 5*B*R*R := by
    rw [norm_mul]
    exact mul_le_mul hmi hm (norm_nonneg _) (by positivity)
  have hz : ‖F x * ((cis d - 1)*(cis (-d) - 1))‖ ≤ B*(R*R) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hb x) (mul_le_mul hp hm (norm_nonneg _) hR) (by positivity) hB.le
  rw [cis_add, cis_add]
  have hident :
      F (x+y)*(cis t*cis d) + F (x-y)*(cis t*cis (-d)) - 2*(F x*cis t) =
      (F (x+y) + F (x-y) - 2*F x + (F (x+y)-F x)*(cis d-1) +
       (F (x-y)-F x)*(cis (-d)-1) - F x*((cis d-1)*(cis (-d)-1)))*cis t := by
    linear_combination F x * cis t * he
  rw [hident, norm_mul, show ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal t, mul_one]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hquad hx)) hy')) hz).trans
      (by right; ring))

private lemma scaled (a c L : ℝ) (z : ℂ) :
    w a c L z = w 1 0 1 ⟨(z.re-c)/a,L*z.im⟩ * cis (L*z.re - (z.re-c)/a) := by
  simp only [w, sub_zero, div_one, one_mul, cis, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem uniform : ∃ C : ℝ, 0 < C ∧ ∀ a c L : ℝ, 1 ≤ a → 100 ≤ L → ∀ z u : ℂ, ‖u‖ ≤ 1 →
    ‖w a c L (z+u) + w a c L (z-u) - 2*w a c L z‖ ≤ (C * L^2) * ‖u‖^2 := by
  obtain ⟨B,hB,hb,h₁,h₂⟩ := fixed
  refine ⟨48*B, by positivity, ?_⟩
  intro a c L ha hL z u _
  have hL' : 1 ≤ L := by linarith
  have hL₀ : 0 ≤ L := by linarith
  let x : ℂ := ⟨(z.re-c)/a, L*z.im⟩
  let y : ℂ := ⟨u.re/a, L*u.im⟩
  let t := L*z.re - (z.re-c)/a
  let d := L*u.re - u.re/a
  have hu : |u.re/a| ≤ L*‖u‖ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < a)]
    exact ((div_le_self (abs_nonneg _) ha).trans (Complex.abs_re_le_norm u)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hL')
  have hy : ‖y‖ ≤ 2*L*‖u‖ := by
    refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
    change |u.re/a| + |L*u.im| ≤ _
    rw [abs_mul, abs_of_nonneg hL₀]
    linarith only [hu, mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm u) hL₀]
  have hd : |d| ≤ 2*L*‖u‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hL₀]
    linarith only [hu, mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) hL₀]
  have hp : w a c L (z+u) = w 1 0 1 (x+y) * cis (t+d) := by
    rw [scaled]
    congr 2
    · apply Complex.ext <;> simp [x,y] <;> ring
    · simp [t,d]; ring
  have hm : w a c L (z-u) = w 1 0 1 (x-y) * cis (t+ -d) := by
    rw [scaled]
    congr 2
    · apply Complex.ext <;> simp [x,y] <;> ring
    · simp [t,d]; ring
  rw [hp, hm, scaled a c L z]
  exact (weighted B hB hb h₁ h₂ x y t d _ hy hd).trans (by right; ring)

end
end ZIWeight
end

section
namespace ZICost
open Mesh12 MeasureTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {D V : Set ℂ} {Y : (ι → ℝ) → ℂ → ℂ}

-- Periodic representatives extend the negative moment bound from the compact cube.
private lemma moments (hD : IsCompact D) (hi : D ⊆ interior V) (hy : Mesh12.Regular V Y)
    (hp : ∀ x, ∃ y ∈ Mesh12.cube ι, Y x = Y y) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ x,
      IntegrableOn (fun z => ‖Y x z‖^(-δ)) D ∧ (∫ z in D, ‖Y x z‖^(-δ)) ≤ C := by
  obtain ⟨δ,C,hd,h1,hC,h⟩ := Jensen.moment hD hi hy
  refine ⟨δ,C,hd,h1,hC,fun x => ?_⟩
  obtain ⟨y,hy',he⟩ := hp x
  rw [he]
  exact h y hy'

theorem cost (hD : IsCompact D) (hi : D ⊆ interior V) (hy : Mesh12.Regular V Y)
    (hp : ∀ x, ∃ y ∈ Mesh12.cube ι, Y x = Y y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, IntegrableOn (fun z => Real.log ‖Y x z‖) D ∧
      (∫ z in D, |Real.log ‖Y x z‖|) ≤ C := by
  obtain ⟨δ,C,hd,h1,hC,h⟩ := moments hD hi hy hp
  have hcomp : IsCompact (cube ι ×ˢ D) := isCompact_Icc.prod hD
  have hc : ContinuousOn (Function.uncurry Y) (cube ι ×ˢ D) :=
    hy.1.mono fun _ hz => ⟨Set.mem_univ _, interior_subset (hi hz.2)⟩
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn (hc.sub (continuousOn_const (c := (1:ℂ))))
  have hne : ∀ z ∈ D, AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z ∧
      analyticOrderAt (fun _ : ℂ => (1:ℂ)) z ≠ ⊤ := by
    intro z _
    refine ⟨analyticAt_const, ?_⟩
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (by exact one_ne_zero))]
    simp
  let T := 1/δ * |B|^δ * (C + ∫ _ : ℂ in D, (1:ℝ))
  refine ⟨|T|+1, by positivity, fun x => ?_⟩
  have hreg := fun z (hz : z ∈ D) => hy.2.1 x z (interior_subset (hi hz))
  refine ⟨Jensen.int_log hD (fun z hz => (hreg z hz).1.continuousAt.continuousWithinAt)
    hd h1 (h x).1, ?_⟩
  have hle (z : ℂ) (hz : z ∈ D) : ‖Y x z - 1‖ ≤ |B| := by
    obtain ⟨y,hy',he⟩ := hp x
    rw [he]
    exact (hB (y,z) ⟨hy',hz⟩).trans (le_abs_self _)
  have hone : IntegrableOn (fun _ : ℂ => ‖(1:ℂ)‖^(-δ)) D :=
    integrableOn_const hD.measure_lt_top.ne
  have hest := Jensen.cost_est hD (Y x) (fun _ => 1) hreg hne hd h1.le
    (abs_nonneg B) hle (h x).1 hone
  simp only [Jensen.cost, norm_one, Real.log_one, sub_zero, Real.one_rpow] at hest
  exact hest.trans (le_trans (b := T)
    (mul_le_mul_of_nonneg_left (add_le_add_left (h x).2 _) (by positivity))
    ((le_abs_self T).trans (le_add_of_nonneg_right zero_le_one)))

-- Use uniform convergence on D, avoiding any continuity assumption on the
-- selection of representatives in the cube.
theorem cont (hD : IsCompact D) (hi : D ⊆ interior V) (hy : Mesh12.Regular V Y)
    (hp : ∀ x, ∃ y ∈ Mesh12.cube ι, Y x = Y y)
    {w : ℂ → ℂ} (hw : Mesh12.Jensen.Test D w) :
    Continuous (fun x => Mesh12.Jensen.trace D w (Y x)) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hreg := fun x z (hz : z ∈ D) => hy.2.1 x z (interior_subset (hi hz))
  let F : (ι → ℝ) → C(D,ℂ) := fun x => ⟨fun z => Y x z,
    continuous_iff_continuousAt.mpr fun z =>
      (hreg x z z.property).1.continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hy.1.comp_continuous
      (f := fun p : (ι → ℝ) × D => (p.1,(p.2 : ℂ)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨Set.mem_univ _, interior_subset (hi p.2.property)⟩)
  obtain ⟨δ,C,hd,h1,hC,h⟩ := moments hD hi hy hp
  obtain ⟨B,hB,he⟩ := Jensen.compare hD hw
  have hlog (x) : IntegrableOn (fun z => Real.log ‖Y x z‖) D :=
    Jensen.int_log hD (fun z hz => (hreg x z hz).1.continuousAt.continuousWithinAt)
      hd h1 (h x).1
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : ContinuousAt (fun y => B * (1/δ * ‖F y-F x‖^δ * (C+C))) x := by
    exact continuousAt_const.mul ((continuousAt_const.mul
      ((hF.continuousAt.sub continuousAt_const).norm.rpow_const
        (Or.inr hd.le))).mul continuousAt_const)
  have ht' : Tendsto (fun y => B * (1/δ * ‖F y-F x‖^δ * (C+C))) (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self, norm_zero, Real.zero_rpow hd.ne', mul_zero, zero_mul] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
  apply Eventually.of_forall
  intro y
  have hclose (z : ℂ) (hz : z ∈ D) : ‖Y y z - Y x z‖ ≤ ‖F y-F x‖ :=
    (F y-F x).norm_coe_le_norm ⟨z,hz⟩
  refine (he _ _ (hlog y) (hlog x) (Jensen.approach hD hw (hreg y))
    (Jensen.approach hD hw (hreg x))).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  refine (Jensen.cost_est hD _ _ (hreg y) (hreg x) hd h1.le (norm_nonneg _)
    hclose (h y).1 (h x).1).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (h y).2 (h x).2) (by positivity)

end ZICost
end

section
open Mesh12 MeasureTheory Set Metric
open scoped ENNReal

namespace ZIArea

theorem area (a c L : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 10) (hL : 100 ≤ L) :
    ∃ R : Set ℂ, MeasurableSet R ∧ volume R < ⊤ ∧ volume.real R ≤ 100/L ∧
      ∀ r : ℝ, 0 < r → r ≤ 1/L → ∀ z : ℂ, z ∉ R →
        Real.circleAverage (w a c L) z r - w a c L z = 0 := by
  have hL' : 0 < L := by linarith
  have hsmall : 1/L ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  let S := Icc (c-11) (c+11) ×ˢ Icc (-(2/L)) (2/L)
  let R := Complex.measurableEquivRealProd ⁻¹' S
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hR : MeasurableSet R := hS.preimage Complex.measurableEquivRealProd.measurable
  have vol : volume R = ENNReal.ofReal (88/L) := by
    unfold R
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet,
      Measure.volume_eq_prod ℝ ℝ]
    unfold S
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ c + 11 - (c - 11))]
    congr 1
    ring
  refine ⟨R,hR,by rw [vol]; exact ENNReal.ofReal_lt_top,?_,?_⟩
  · rw [measureReal_def,vol,ENNReal.toReal_ofReal (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hL'.le
  obtain ⟨_,hzero,_⟩ := weight a c L (by linarith) hL'
  intro r hr hr' z hz
  have hh (u : ℂ) (hu : u ∈ closedBall z r) : w a c L u = 0 := by
    apply hzero
    by_contra! h
    apply hz
    have hdist : ‖u-z‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hu
    have hre : |u.re-z.re| ≤ r := (Complex.abs_re_le_norm (u-z)).trans hdist
    have him : |u.im-z.im| ≤ r := (Complex.abs_im_le_norm (u-z)).trans hdist
    obtain ⟨h₁,h₂⟩ := abs_le.mp hre
    obtain ⟨h₃,h₄⟩ := abs_le.mp him
    obtain ⟨h₅,h₆⟩ := abs_le.mp h.1
    obtain ⟨h₇,h₈⟩ := abs_le.mp h.2
    change (c-11 ≤ z.re ∧ z.re ≤ c+11) ∧ (-(2/L) ≤ z.im ∧ z.im ≤ 2/L)
    rw [show 2/L = 1/L + 1/L by ring]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [hh z (mem_closedBall_self hr.le), sub_zero]
  apply Real.circleAverage_const_on_circle
  intro u hu
  rw [abs_of_pos hr] at hu
  exact hh u (sphere_subset_closedBall hu)

end ZIArea
end

section
namespace ZIFub

open Set MeasureTheory

theorem bound {D R : Set ℂ} (hD : IsCompact D) (hR : MeasurableSet R)
    (hfin : volume R < ⊤) {f : ℝ → ℂ → ℂ}
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict D)))
    {B A M : ℝ} (hB : 0 < B) (hA : 0 < A) (hM : 0 ≤ M)
    (hL : ∀ u, IntegrableOn (f u) D ∧ (∫ z in D, ‖f u z‖) ≤ B)
    (hF : ∀ z, M * ‖∫ u in Icc (0:ℝ) 1, f u z‖ ≤ 1)
    {k : ℂ → ℂ} (hk : AEStronglyMeasurable k (volume.restrict D))
    (hkA : ∀ z, ‖k z‖ ≤ A) (hkR : ∀ z, z ∉ R → k z = 0) :
    AEStronglyMeasurable (fun u => ∫ z in D, f u z * k z)
      (volume.restrict (Icc (0:ℝ) 1)) ∧
    (∀ u, ‖∫ z in D, f u z * k z‖ ≤ B * A) ∧
    M * ‖∫ u in Icc (0:ℝ) 1, ∫ z in D, f u z * k z‖ ≤ A * volume.real R := by
  let I := Icc (0:ℝ) 1
  have hi : Integrable (Function.uncurry f) ((volume.restrict I).prod (volume.restrict D)) := by
    refine (integrable_prod_iff hf).2 ⟨ae_of_all _ (fun u => (hL u).1), ?_⟩
    have hc : IntegrableOn (fun _ => B) I := integrableOn_const isCompact_Icc.measure_lt_top.ne
    apply hc.integrable.mono hf.norm.integral_prod_right'
    refine ae_of_all _ fun u => ?_
    change ‖∫ z in D, ‖f u z‖‖ ≤ ‖B‖
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
      Real.norm_of_nonneg hB.le]
    exact (hL u).2
  have hfk : Integrable (Function.uncurry (fun u z => f u z * k z))
      ((volume.restrict I).prod (volume.restrict D)) :=
    hi.mul_bdd (hk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      (ae_of_all _ fun p => hkA p.2)
  refine ⟨hfk.integral_prod_left.aestronglyMeasurable, ?_, ?_⟩
  · intro u
    have hu := (hL u).1.integrable
    have hu' := hu.mul_bdd hk (ae_of_all _ hkA)
    calc
      ‖∫ z in D, f u z * k z‖ ≤ ∫ z in D, ‖f u z * k z‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z in D, ‖f u z‖ * A := by
        apply integral_mono hu'.norm (hu.norm.mul_const A)
        intro z
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (hkA z) (norm_nonneg _)
      _ ≤ B * A := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hL u).2 hA.le
  · have hc : IntegrableOn (fun _ => A) D := integrableOn_const hD.measure_lt_top.ne
    rw [integral_integral_swap hfk]
    calc
      M * ‖∫ z in D, ∫ u in I, f u z * k z‖ ≤
          M * ∫ z in D, ‖∫ u in I, f u z * k z‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hM
      _ ≤ ∫ z in D, R.indicator (fun _ => A) z := by
        rw [← integral_const_mul]
        apply integral_mono (hfk.integral_prod_right.norm.const_mul M)
          (hc.integrable.indicator hR)
        intro z
        change M * ‖∫ u in I, f u z * k z‖ ≤ R.indicator (fun _ => A) z
        rw [integral_mul_const, norm_mul, ← mul_assoc]
        by_cases hz : z ∈ R
        · rw [Set.indicator_of_mem hz]
          exact (mul_le_mul_of_nonneg_right (hF z) (norm_nonneg _)).trans
            (by simpa using hkA z)
        · simp [hz, hkR z hz]
      _ ≤ A * volume.real R := by
        rw [integral_indicator hR, setIntegral_const, smul_eq_mul, mul_comm]
        apply mul_le_mul_of_nonneg_left _ hA.le
        unfold Measure.real
        rw [Measure.restrict_apply hR]
        exact ENNReal.toReal_mono hfin.ne (measure_mono inter_subset_left)

end ZIFub
end

section
namespace ZIFlow

open MeasureTheory Set Filter Mesh12 Mesh12.Jensen
open scoped Topology
noncomputable section

def ker (w : ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (Real.circleAverage w z r - w z) / (mass r:ℂ)

theorem ker_meas {D : Set ℂ} (hD : IsCompact D) {w : ℂ → ℂ}
    (hw : Test D w) (r : ℝ) : AEStronglyMeasurable (ker w r) (volume.restrict D) := by
  have hb : IntegrableOn (fun _ => (1:ℝ)) D := integrableOn_const hD.measure_lt_top.ne
  have hi := shift_int w hw.1 hw.2.1 _ (hb.integrable_indicator hD.measurableSet) r
  have he : IntegrableOn (ker w r) D := by
    rw [← integrable_indicator_iff hD.measurableSet]
    refine (hi.div_const (mass r:ℂ)).congr (ae_of_all _ ?_)
    intro z
    by_cases hz : z ∈ D <;> simp [hz, ker]
  exact he.1

theorem ker_est {D : Set ℂ} {w : ℂ → ℂ} (hw : Test D w)
    {C b : ℝ} (hb : 0 < b) (hC : 0 < C)
    (h : ∀ z u : ℂ, ‖u‖ ≤ 1 → ‖w (z+u)+w (z-u)-2*w z‖ ≤ C * ‖u‖^2)
    (hm : ∀ r : ℝ, 0 < r → r ≤ 1 → b*r^2 ≤ mass r)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (z : ℂ) : ‖ker w r z‖ ≤ C/b := by
  have hrm := hm r hr hr1
  have hh : 0 < mass r := (show 0 < b*r^2 by positivity).trans_le hrm
  rw [ker, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  apply (div_le_div_iff₀ hh hb).2
  exact (mul_le_mul_of_nonneg_right (second hw.1 h hr hr1 z) hb.le).trans
    ((le_of_eq (by ring : C*r^2*b = C*(b*r^2))).trans (mul_le_mul_of_nonneg_left hrm hC.le))

theorem limit {D : Set ℂ} (hD : IsCompact D) {w f : ℂ → ℂ} (hw : Test D w)
    (hf : ∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤)
    (hi : IntegrableOn (fun z => Real.log ‖f z‖) D) (e : ℂ) :
    Tendsto (fun r : ℝ => ∫ z in D, (Real.log ‖f z‖:ℂ) * e * ker w r z)
      (𝓝[>] 0) (𝓝 (trace D w f * e)) := by
  have ht := approach hD hw hf
  refine (ht.mul_const e).congr' (Eventually.of_forall ?_)
  intro r
  dsimp only
  rw [(shift w hw.1 hw.2.1 _ (hi.integrable_indicator hD.measurableSet) r).2,
    ← integral_div, ← integral_mul_const, ← integral_indicator hD.measurableSet]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro z
  by_cases hz : z ∈ D <;> simp [hz, ker]; ring

def wave (m : ℕ) (u : ℝ) : ℂ := Complex.exp (Complex.I * ((-2*Real.pi*m*u:ℝ):ℂ))

theorem point (f : ℝ → ℂ) (m : ℕ) (hm : 1 ≤ m)
    (h : ∃ a b c : ℂ, ∀ u : ℝ,
      f u = a + b * Complex.exp (Complex.I * ((2*Real.pi*u:ℝ):ℂ)) +
        c * Complex.exp (Complex.I * ((2*Real.pi*(-u):ℝ):ℂ))) :
    (m:ℝ) * ‖∫ u in Icc (0:ℝ) 1, (Real.log ‖f u‖:ℂ) * wave m u‖ ≤ 1 := by
  obtain ⟨a,b,c,h⟩ := h
  have he : ∀ u, wave m u = Complex.exp (Complex.I * ((2*Real.pi*(-(m:ℝ)*u):ℝ):ℂ)) := by
    intro u
    unfold wave
    rw [show -2*Real.pi*(m:ℝ)*u = 2*Real.pi*(-(m:ℝ)*u) by ring]
  by_cases hn : 0 < ‖a‖+‖b‖+‖c‖
  · simp_rw [he, h]
    exact (Conjectures.TriangleLogSaving.Zi01.1 a b c m hm hn).2.1
  · have ha : a = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
    have hb : b = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
    have hc : c = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
    simp [h, ha, hb, hc]

end
end ZIFlow
end

section
namespace ZIFlow

open MeasureTheory Set Filter Mesh12 Mesh12.Jensen
open scoped Topology

theorem proj {D R : Set ℂ} (hD : IsCompact D)
    {w : ℂ → ℂ} (hw : Test D w)
    {C b : ℝ} (hb : 0 < b) (hC : 0 < C)
    (h : ∀ z u : ℂ, ‖u‖ ≤ 1 → ‖w (z+u)+w (z-u)-2*w z‖ ≤ C * ‖u‖^2)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ 1 → b*r^2 ≤ mass r)
    (hR : MeasurableSet R) (hfin : volume R < ⊤) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ∀ r : ℝ, 0 < r → r ≤ ρ → ∀ z : ℂ, z ∉ R → Real.circleAverage w z r - w z = 0)
    {Y : ℝ → ℂ → ℂ}
    (hc : ContinuousOn (Function.uncurry Y) (Icc (0:ℝ) 1 ×ˢ D))
    (hy : ∀ u, ∀ z ∈ D, AnalyticAt ℂ (Y u) z ∧ analyticOrderAt (Y u) z ≠ ⊤)
    {B : ℝ} (hB : 0 < B) (hi : ∀ u, IntegrableOn (fun z => Real.log ‖Y u z‖) D ∧
      (∫ z in D, |Real.log ‖Y u z‖|) ≤ B) (m : ℕ)
    (hF : ∀ z, (m:ℝ)*‖∫ u in Icc (0:ℝ) 1, (Real.log ‖Y u z‖:ℂ)*wave m u‖ ≤ 1) :
    (m:ℝ) * ‖∫ u in Icc (0:ℝ) 1, trace D w (Y u) * wave m u‖ ≤ C/b * volume.real R := by
  let I := Icc (0:ℝ) 1
  let μ := volume.restrict I
  let f := fun (u : ℝ) (z : ℂ) => (Real.log ‖Y u z‖:ℂ) * wave m u
  have hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict D)) := by
    dsimp only [μ, I]
    rw [Measure.prod_restrict]
    have hwave : Continuous (fun p : ℝ × ℂ => wave m p.1) := by unfold wave; fun_prop
    exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable
      (hc.aemeasurable (measurableSet_Icc.prod hD.measurableSet)).norm.log).mul
        hwave.aemeasurable).aestronglyMeasurable
  have hfI (u : ℝ) : IntegrableOn (f u) D ∧ (∫ z in D, ‖f u z‖) ≤ B := by
    refine ⟨(Complex.ofRealCLM.integrable_comp (hi u).1.integrable).mul_const _, ?_⟩
    simpa only [f, wave, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_eq_abs] using (hi u).2
  let F := fun r u => ∫ z in D, f u z * ker w r z
  have haux : ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F r) μ ∧
      (∀ u, ‖F r u‖ ≤ B * (C/b)) ∧ (m:ℝ)*‖∫ u, F r u ∂μ‖ ≤ C/b * volume.real R := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hρ)] with r hr
    exact ZIFub.bound hD hR hfin hf hB (div_pos hC hb) (Nat.cast_nonneg m) hfI hF
      (ker_meas hD hw r) (ker_est hw hb hC h hmass hr.1 (le_min_iff.mp hr.2.le).1)
      (fun z hz => by rw [ker,hs r hr.1 (le_min_iff.mp hr.2.le).2 z hz,zero_div])
  have ht : Tendsto (fun r => ∫ u, F r u ∂μ) (𝓝[>] 0)
      (𝓝 (∫ u, trace D w (Y u) * wave m u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B * (C/b))
      (haux.mono fun _ hr => hr.1) (haux.mono fun _ hr => ae_of_all _ hr.2.1)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    exact ae_of_all _ fun u => limit hD hw (hy u) (hi u).1 _
  exact le_of_tendsto (ht.norm.const_mul (m:ℝ)) (haux.mono fun _ hr => hr.2.2)

end ZIFlow
end

section
namespace ZIFlow

open Filter Mesh12 Set MeasureTheory Real

set_option maxHeartbeats 950000 in
theorem uniform : ∃ C : ℝ, 0 < C ∧
    ∀ {K : ℕ} {G : ℂ → ℂ} {V : Set ℂ} {t l a c L : ℝ},
    1 ≤ a → a ≤ 10 → 100 ≤ L → t+a+2 ≤ c → c+a+2 ≤ t+l →
    box t l ⊆ interior V → Regular V (Y G K) →
    ∀ (σ : Fin (K+1) → ℤ), (∀ p, |σ p| ≤ 1) → ∀ x : Fin (K+1) → ℝ,
      let q := fun u : ℝ => Y G K (fun p => x p + (σ p:ℝ)*u)
      Continuous (fun u => W t l a c L (q u)) ∧
        ∀ m : ℕ, 1 ≤ m →
          (m:ℝ) * ‖∫ u in Icc (0:ℝ) 1, W t l a c L (q u) * wave m u‖ ≤ C * L := by
  obtain ⟨C,hC,hC'⟩ := ZIWeight.uniform
  obtain ⟨b,hb,hb'⟩ := Jensen.mass_lower
  refine ⟨C/b*100,by positivity,?_⟩
  intro K G V t l a c L ha ha' hL hl hr hi hy σ hs x q
  obtain ⟨hD,hw,he⟩ := window (show 0 < a by linarith) hL hl hr
  let sh : ℝ → Fin (K+1) → ℝ := fun u p => x p + (σ p:ℝ)*u
  have hsh : Continuous sh := by unfold sh; fun_prop
  simp_rw [he]
  refine ⟨(ZICost.cont hD hi hy (ZIArc.per K G) hw).comp hsh, ?_⟩
  intro m hm
  have hLp : 0 < L := by linarith
  have hc : ContinuousOn (Function.uncurry q) (Icc (0:ℝ) 1 ×ˢ box t l) := by
    have hsc : Continuous (fun p : ℝ × ℂ => (sh p.1, p.2)) := by fun_prop
    exact ContinuousOn.comp (f := fun p : ℝ × ℂ => (sh p.1, p.2)) (g := Function.uncurry (Y G K)) hy.1 hsc.continuousOn (fun p hp => ⟨mem_univ _, interior_subset (hi hp.2)⟩)
  obtain ⟨R,hRm,hRf,hvol,hR⟩ := ZIArea.area a c L ha ha' hL
  obtain ⟨B,hB,hiB⟩ := ZICost.cost hD hi hy (ZIArc.per K G)
  have hq : ∀ u, ∀ z ∈ box t l, AnalyticAt ℂ (q u) z ∧ analyticOrderAt (q u) z ≠ ⊤ :=
    fun u z hz => hy.2.1 (sh u) z (interior_subset (hi hz))
  apply (proj hD hw hb (by positivity : 0 < C*L^2) (hC' a c L ha hL) hb'
    hRm hRf (by positivity : 0 < 1/L) hR hc hq hB (fun u => hiB (sh u)) m
    (fun z => point (fun u => q u z) m hm (ZIArc.arc K G σ hs x z))).trans
  calc
    _ ≤ C*L^2/b * (100/L) := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = C/b * 100 * L := by field_simp

theorem scales : ∀ᶠ K : ℕ in atTop, 1000 ≤ K ∧ ∀ (t : ℝ), 0 < t →
    let l := 2 * Real.sqrt t
    (∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    let L := 2 * (deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re + 11/5
    let a := l / K
    1 ≤ a ∧ a ≤ 10 ∧ L ≤ 3 * Real.log K := by
  have hq : Tendsto (fun K : ℕ => (log K)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [Mesh24.q_parameter, hq.eventually Mesh24.gamma_bounds, Mesh12.setup]
    with K hK hγ hS
  obtain ⟨hK₀,_,hlog⟩ := hK
  refine ⟨hK₀,?_⟩
  intro t ht l hwin G hG L a
  have hl : 0 < l := by unfold l; positivity
  have ha : 4 ≤ a ∧ a ≤ 6 := Mesh24.scale_a hK₀ ht (hwin t ⟨le_rfl, by linarith⟩)
  refine ⟨by linarith [ha.1], by linarith [ha.2], ?_⟩
  let u := t+l/2
  have hu : 0 < u := by dsimp [u]; linarith
  have huf : Mesh24.Fits K u := hwin u ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  obtain ⟨hu₁,hu₂,hu₃⟩ := Mesh24.coord hK₀ hlog hu huf
  have hv := (hγ G hG u hu₂ hu₃ (by linarith)).1.2
  have hL : 100 ≤ L := (hS t ht hwin G hG).2.1
  change 2 * (deriv (SM23.th G) (u:ℂ)).re + 11/5 ≤ 3 * Real.log K
  change 100 ≤ 2 * (deriv (SM23.th G) (u:ℂ)).re + 11/5 at hL
  linarith

end ZIFlow
end


theorem Conjectures.TriangleLogSaving.Zi02 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let sh := fun (σ : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) (u : ℝ) (p : Fin (K+1)) =>
  x p + (σ p:ℝ)*u
let traceCoeff := fun (σ : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) (j m : ℕ) =>
  ∫ u in Set.Icc (0:ℝ) 1, W (Y (sh σ x u)) j * e (-2*Real.pi*m*u)
∀ (σ : Fin (K+1) → ℤ), (∀ p, |σ p| ≤ 1) →
  ∀ (x : Fin (K+1) → ℝ) (j : ℕ), j ∈ J →
    Continuous (fun u => W (Y (sh σ x u)) j) ∧
    ∀ m : ℕ, 1 ≤ m → (m:ℝ)*‖traceCoeff σ x j m‖ ≤ C*Real.log K) := by
  obtain ⟨C,hC,hbound⟩ := ZIFlow.uniform
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Mesh12.setup.and ZIFlow.scales)
  refine ⟨C*3,by positivity,max N 100,by omega,?_⟩
  intro K t hK ht l hwin G hg₀ hg θ v a R e F Y g L J c h w W sh traceCoeff σ hs x j hj
  obtain ⟨hSetup,hk,hscale⟩ := hN K (by omega)
  have hG : SM23.IsLogGamma G := ⟨hg₀,hg⟩
  obtain ⟨_,hL,⟨V,hV,hi,hDom⟩,hcen⟩ := hSetup t ht hwin G hG
  obtain ⟨ha,ha',hU⟩ := hscale t ht hwin G hG
  obtain ⟨hl,hr⟩ := hcen j hj
  obtain ⟨hc,hb⟩ := hbound ha ha' hL hl hr hi (Mesh12.regular K hk G hG V hV hDom) σ hs x
  refine ⟨hc,fun m hm => (hb m hm).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hU hC.le
