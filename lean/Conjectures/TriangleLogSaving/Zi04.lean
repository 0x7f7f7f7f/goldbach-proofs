import Mathlib
import Conjectures.TriangleLogSaving.SM12.Regular
import Conjectures.TriangleLogSaving.SM12.JWindow
import Conjectures.TriangleLogSaving.SM12.JTrace
import Conjectures.TriangleLogSaving.Zi01
import Conjectures.TriangleLogSaving.SM12.Setup
import Conjectures.TriangleLogSaving.SM12.Update
import Conjectures.TriangleLogSaving.Zi03
import Conjectures.TriangleLogSaving.SM12.RealDefs
import Conjectures.TriangleLogSaving.Zi01.Base
import Conjectures.TriangleLogSaving.Zy02

-- Retain the required local lemmas of our accepted ZI02 until it is indexed.

section
open scoped ComplexConjugate
open Mesh12

noncomputable section
namespace ZIArc

private def phase (K n: ℕ) (x: Fin (K+1) → ℝ) :=
  ∑ p: Fin (K+1), (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)

private lemma phase_cases {K n: ℕ} (hn: n ∈ Finset.Icc 1 K) :
    (∀ x, phase K n x = 0) ∨ ∃ p, ∀ x, phase K n x = 2*Real.pi*x p := by
  obtain ⟨hn0,hnK⟩ := Finset.mem_Icc.mp hn
  have pr (p: Fin (K+1)) (h: n.factorization p.val ≠ 0): p.val.Prime := by
    by_contra h'
    exact h (Nat.factorization_eq_zero_of_not_prime _ h')
  by_cases H: ∃ p: Fin (K+1), K < p.val^2 ∧ n.factorization p.val ≠ 0
  · obtain ⟨p,hp,hpn⟩ := H
    have hp1: n.factorization p.val = 1 := by
      by_contra h
      have hd: p.val^2 ∣ n :=
        ((pr p hpn).pow_dvd_iff_le_factorization (by omega: n ≠ 0)).mpr (by omega)
      exact (not_lt.mpr ((Nat.le_of_dvd hn0 hd).trans hnK)) hp
    refine Or.inr ⟨p,fun x => ?_⟩
    unfold phase
    rw [Finset.sum_eq_single p]
    · simp [hp,hp1]
    · intro q _ hne
      by_cases hq: K < q.val^2
      · have hqn: n.factorization q.val = 0 := by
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
  by_cases hp: K < p.val^2
  · have hn: n.factorization p.val = 0 := Classical.byContradiction fun h => H ⟨p,hp,h⟩
    simp [hn]
  simp [hp]

private def E (u: ℝ) := e (2*Real.pi*u)

private lemma E_add (u v: ℝ): E (u+v) = E u*E v := by
  unfold E e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma E_fract (x: ℝ): E x = E (Int.fract x) := by
  have h: E (⌊x⌋:ℝ) = 1 := by
    unfold E e
    push_cast
    rw [show Complex.I*(2*(Real.pi:ℂ)*(⌊x⌋:ℂ)) =
      (⌊x⌋:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  exact (congrArg E (Int.fract_add_floor x)).symm.trans (by rw [E_add,h,mul_one])

theorem per (K: ℕ) (G: ℂ → ℂ) (x: Fin (K+1) → ℝ) :
    ∃ y ∈ cube (Fin (K+1)), Y G K x = Y G K y := by
  let y := fun p => Int.fract (x p)
  refine ⟨y,⟨fun p => Int.fract_nonneg _,fun p => (Int.fract_lt_one _).le⟩,?_⟩
  have hf: F K x = F K y := by
    funext z
    apply Finset.sum_congr rfl
    intro n hn
    have h: e (phase K n x) = e (phase K n y) := by
      rcases phase_cases hn with h|⟨p,h⟩
      · rw [h,h]
      rw [h,h]
      exact E_fract (x p)
    exact congrArg (fun t => t*(n:ℂ)^(-1/2-Complex.I*z)) h
  funext z
  simp only [Y,hf]

private def Harmonic (f: ℝ → ℂ): Prop :=
  ∃ a b c: ℂ, ∀ u: ℝ, f u = a+b*E u+c*E (-u)

private lemma hconst (d: ℂ): Harmonic (fun _ => d) := by
  exact ⟨d,0,0,fun _ => by simp⟩

private lemma hadd {f g: ℝ → ℂ} (hf: Harmonic f) (hg: Harmonic g) :
    Harmonic (fun u => f u+g u) := by
  obtain ⟨a,b,c,hf⟩ := hf
  obtain ⟨d,e',z,hg⟩ := hg
  exact ⟨a+d,b+e',c+z,fun u => by simp only [hf,hg];ring⟩

private lemma hmul (d: ℂ) {f: ℝ → ℂ} (hf: Harmonic f) :
    Harmonic (fun u => d*f u) := by
  obtain ⟨a,b,c,hf⟩ := hf
  exact ⟨d*a,d*b,d*c,fun u => by simp only [hf];ring⟩

private lemma hstar {f: ℝ → ℂ} (hf: Harmonic f) :
    Harmonic (fun u => star (f u)) := by
  have he (u: ℝ): conj (E u) = E (-u) := by
    unfold E e
    rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  obtain ⟨a,b,c,hf⟩ := hf
  refine ⟨conj a,conj c,conj b,fun u => ?_⟩
  change conj (f u) = _
  rw [hf,map_add,map_add,map_mul,map_mul,he,he,neg_neg]
  ring

private lemma hsum (s: Finset ℕ) (f: ℕ → ℝ → ℂ) (hf: ∀ n ∈ s, Harmonic (f n)) :
    Harmonic (fun u => ∑ n ∈ s, f n u) := by
  induction s using Finset.induction_on with
  | empty => simpa using hconst 0
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact hadd (hf n (Finset.mem_insert_self ..))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma hpure (x: ℝ) (m: ℤ) (hm: |m| ≤ 1) :
    Harmonic (fun u => E (x+(m:ℝ)*u)) := by
  have h := abs_le.mp hm
  have t: m = 0 ∨ m = 1 ∨ m = -1 := by omega
  rcases t with rfl | rfl | rfl
  · simpa using hconst (E x)
  · exact ⟨0,E x,0,fun u => by simp [E_add]⟩
  exact ⟨0,0,E x,fun u => by simp [E_add]⟩

private lemma hF (K: ℕ) (σ: Fin (K+1) → ℤ) (hs: ∀ p, |σ p| ≤ 1)
    (x: Fin (K+1) → ℝ) (z: ℂ) :
    Harmonic (fun u => F K (fun p => x p+(σ p:ℝ)*u) z) := by
  let y := fun (u: ℝ) p => x p+(σ p:ℝ)*u
  apply hsum (Finset.Icc 1 K)
    (fun n u => e (phase K n (y u))*(n:ℂ)^(-1/2-Complex.I*z))
  intro n hn
  have hp: Harmonic (fun u => e (phase K n (y u))) := by
    rcases phase_cases hn with h|⟨p,h⟩
    · simp only [h]
      exact hconst _
    simp only [h]
    exact hpure (x p) (σ p) (hs p)
  simpa only [mul_comm] using hmul ((n:ℂ)^(-1/2-Complex.I*z)) hp

theorem arc (K: ℕ) (G: ℂ → ℂ) (σ: Fin (K+1) → ℤ) (hs: ∀ p, |σ p| ≤ 1)
    (x: Fin (K+1) → ℝ) (z: ℂ) :
    ∃ a b c: ℂ, ∀ u: ℝ,
      Y G K (fun p => x p+(σ p:ℝ)*u) z =
        a+b*Complex.exp (Complex.I*((2*Real.pi*u:ℝ):ℂ)) +
          c*Complex.exp (Complex.I*((2*Real.pi*(-u):ℝ):ℂ)) :=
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
private lemma first_diff (f: ℂ → ℂ) (B: ℝ) (hB: 0 < B) (hf: ∀ z, ‖f z‖ ≤ B)
    (h₂: ∀ z u, ‖f (z+u)+f (z-u) - 2*f z‖ ≤ B*‖u‖^2) :
    ∀ z u, ‖f (z+u) - f z‖ ≤ 5*B*‖u‖ := by
  have step (n: ℕ) (z u: ℂ) (hs: ‖u‖ ≤ 1) (hn: 1/2 ≤ (2:ℝ)^n*‖u‖) :
      ‖f (z+u) - f z‖ ≤ 5*B*‖u‖ - B*‖u‖^2 := by
    induction n generalizing u with
    | zero =>
      rw [pow_zero,one_mul] at hn
      refine (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans ?_)
      have ht: (2:ℝ) ≤ 5*‖u‖ - ‖u‖^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left ht hB.le]
    | succ n ih =>
      by_cases hu: 1/2 ≤ ‖u‖
      · refine (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans ?_)
        have ht: (2:ℝ) ≤ 5*‖u‖ - ‖u‖^2 := by nlinarith
        linarith only [mul_le_mul_of_nonneg_left ht hB.le]
      have hdu: ‖u+u‖ = 2*‖u‖ := by rw [← two_mul,norm_mul]; norm_num
      rw [pow_succ,mul_assoc] at hn
      have hh := ih (u+u) (by rw [hdu]; linarith) (by rw [hdu]; exact hn)
      rw [hdu] at hh
      have hc := h₂ (z+u) u
      rw [add_sub_cancel_right,add_assoc] at hc
      have ht: ‖2*(f (z+u) - f z)‖ ≤
          ‖f (z+(u+u)) - f z‖+‖f (z+(u+u))+f z - 2*f (z+u)‖ := by
        convert norm_sub_le (f (z+(u+u)) - f z) (f (z+(u+u))+f z - 2*f (z+u)) using 2
        ring
      rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at ht
      linarith only [ht, hh, hc, mul_nonneg hB.le (sq_nonneg ‖u‖)]
  intro z u
  by_cases hu: u = 0
  · simp [hu]
  by_cases hs: ‖u‖ ≤ 1
  · have hp := norm_pos_iff.mpr hu
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/2/‖u‖) (by norm_num: (1:ℝ)<2)
    exact (step n z u hs ((div_lt_iff₀ hp).mp hn).le).trans (sub_le_self _ (by positivity))
  · refine (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans ?_)
    nlinarith

private lemma fixed :
    ∃ B: ℝ, 0 < B ∧ (∀ z, ‖w 1 0 1 z‖ ≤ B) ∧
      (∀ z u, ‖w 1 0 1 (z+u) - w 1 0 1 z‖ ≤ 5*B*‖u‖) ∧
      (∀ z u, ‖w 1 0 1 (z+u)+w 1 0 1 (z-u) - 2*w 1 0 1 z‖ ≤ B*‖u‖^2) := by
  obtain ⟨hw,hsup,C,hC,hquad⟩ := weight 1 0 1 one_pos one_pos
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    hw.continuousOn
  have hm: 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by norm_num)))
  have hbd (z: ℂ): ‖w 1 0 1 z‖ ≤ M := by
    by_cases hz: 1 < |z.re-0| ∨ 1/1 < |z.im|
    · rw [hsup z hz,norm_zero]
      exact hm
    push Not at hz
    apply hM z
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    norm_num at hz
    linarith [hz.1,hz.2]
  let B := 4*M+C
  have hB: 0 < B := by unfold B; positivity
  have hb (z: ℂ): ‖w 1 0 1 z‖ ≤ B := by unfold B; linarith [hbd z]
  have h₂ (z u: ℂ): ‖w 1 0 1 (z+u)+w 1 0 1 (z-u) - 2*w 1 0 1 z‖ ≤ B*‖u‖^2 := by
    by_cases h: ‖u‖ ≤ 1
    · exact (hquad z u h).trans (mul_le_mul_of_nonneg_right (by unfold B; linarith) (sq_nonneg _))
    have h': B ≤ B*‖u‖^2 := le_mul_of_one_le_right hB.le (by nlinarith)
    refine (norm_sub_le _ _).trans (le_trans ?_ h')
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    unfold B
    linarith only [norm_add_le (w 1 0 1 (z+u)) (w 1 0 1 (z-u)), hbd (z+u), hbd (z-u), hbd z, hC]
  exact ⟨B,hB,hb,first_diff _ B hB hb h₂,h₂⟩

private def cis (t: ℝ) := Complex.exp (Complex.I*(t:ℂ))

private lemma cis_add (t d: ℝ): cis (t+d) = cis t*cis d := by
  simp [cis,mul_add,Complex.exp_add]

private lemma cis_near (t: ℝ): ‖cis t - 1‖ ≤ |t| := by
  simpa only [cis,Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)

private lemma weighted (B: ℝ) (hB: 0 < B)
    (hb: ∀ z, ‖w 1 0 1 z‖ ≤ B)
    (h₁: ∀ z u, ‖w 1 0 1 (z+u) - w 1 0 1 z‖ ≤ 5*B*‖u‖)
    (h₂: ∀ z u, ‖w 1 0 1 (z+u)+w 1 0 1 (z-u) - 2*w 1 0 1 z‖ ≤ B*‖u‖^2)
    (x y: ℂ) (t d R: ℝ) (hy: ‖y‖ ≤ R) (hd: |d| ≤ R) :
    ‖w 1 0 1 (x+y)*cis (t+d)+w 1 0 1 (x-y)*cis (t+ -d) - 2*(w 1 0 1 x*cis t)‖ ≤
    12*B*R^2 := by
  have hR := (norm_nonneg _).trans hy
  have he: cis d*cis (-d) = 1 := by rw [← cis_add,add_neg_cancel]; simp [cis]
  have hp: ‖cis d - 1‖ ≤ R := (cis_near _).trans hd
  have hm: ‖cis (-d) - 1‖ ≤ R := (cis_near _).trans (by simpa using hd)
  let F := w 1 0 1
  have hpl: ‖F (x+y) - F x‖ ≤ 5*B*R :=
    (h₁ x y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hmi: ‖F (x-y) - F x‖ ≤ 5*B*R := by
    simpa only [F,sub_eq_add_neg,norm_neg] using
      (h₁ x (-y)).trans (mul_le_mul_of_nonneg_left (show ‖-y‖ ≤ R by simpa) (by positivity))
  have hquad := (h₂ x y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hB.le)
  have hx: ‖(F (x+y) - F x)*(cis d - 1)‖ ≤ 5*B*R*R := by
    rw [norm_mul]
    exact mul_le_mul hpl hp (norm_nonneg _) (by positivity)
  have hy': ‖(F (x-y) - F x)*(cis (-d) - 1)‖ ≤ 5*B*R*R := by
    rw [norm_mul]
    exact mul_le_mul hmi hm (norm_nonneg _) (by positivity)
  have hz: ‖F x*((cis d - 1)*(cis (-d) - 1))‖ ≤ B*(R*R) := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (hb x) (mul_le_mul hp hm (norm_nonneg _) hR) (by positivity) hB.le
  rw [cis_add,cis_add]
  have hident :
      F (x+y)*(cis t*cis d)+F (x-y)*(cis t*cis (-d)) - 2*(F x*cis t) =
      (F (x+y)+F (x-y) - 2*F x+(F (x+y)-F x)*(cis d-1) +
       (F (x-y)-F x)*(cis (-d)-1) - F x*((cis d-1)*(cis (-d)-1)))*cis t := by
    linear_combination F x*cis t*he
  rw [hident,norm_mul,show ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal t,mul_one]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hquad hx)) hy')) hz).trans
      (by right; ring))

private lemma scaled (a c L: ℝ) (z: ℂ) :
    w a c L z = w 1 0 1 ⟨(z.re-c)/a,L*z.im⟩*cis (L*z.re - (z.re-c)/a) := by
  simp only [w,sub_zero,div_one,one_mul,cis,mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem uniform: ∃ C: ℝ, 0 < C ∧ ∀ a c L: ℝ, 1 ≤ a → 100 ≤ L → ∀ z u: ℂ, ‖u‖ ≤ 1 →
    ‖w a c L (z+u)+w a c L (z-u) - 2*w a c L z‖ ≤ (C*L^2)*‖u‖^2 := by
  obtain ⟨B,hB,hb,h₁,h₂⟩ := fixed
  refine ⟨48*B,by positivity,?_⟩
  intro a c L ha hL z u _
  have hL': 1 ≤ L := by linarith
  have hL₀: 0 ≤ L := by linarith
  let x: ℂ := ⟨(z.re-c)/a,L*z.im⟩
  let y: ℂ := ⟨u.re/a,L*u.im⟩
  let t := L*z.re - (z.re-c)/a
  let d := L*u.re - u.re/a
  have hu: |u.re/a| ≤ L*‖u‖ := by
    rw [abs_div,abs_of_pos (by linarith: 0 < a)]
    exact ((div_le_self (abs_nonneg _) ha).trans (Complex.abs_re_le_norm u)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hL')
  have hy: ‖y‖ ≤ 2*L*‖u‖ := by
    refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
    change |u.re/a|+|L*u.im| ≤ _
    rw [abs_mul,abs_of_nonneg hL₀]
    linarith only [hu, mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm u) hL₀]
  have hd: |d| ≤ 2*L*‖u‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hL₀]
    linarith only [hu, mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) hL₀]
  have hp: w a c L (z+u) = w 1 0 1 (x+y)*cis (t+d) := by
    rw [scaled]
    congr 2
    · apply Complex.ext <;> simp [x,y] <;> ring
    · simp [t,d]; ring
  have hm: w a c L (z-u) = w 1 0 1 (x-y)*cis (t+ -d) := by
    rw [scaled]
    congr 2
    · apply Complex.ext <;> simp [x,y] <;> ring
    · simp [t,d]; ring
  rw [hp,hm,scaled a c L z]
  exact (weighted B hB hb h₁ h₂ x y t d _ hy hd).trans (by right; ring)

end
end ZIWeight
end

section
namespace ZICost
open Mesh12 MeasureTheory Filter
open scoped Topology

variable {ι: Type} [Fintype ι] {D V: Set ℂ} {Y: (ι → ℝ) → ℂ → ℂ}

-- Periodic representatives extend the negative moment bound from the compact cube.
private lemma moments (hD: IsCompact D) (hi: D ⊆ interior V) (hy: Mesh12.Regular V Y)
    (hp: ∀ x, ∃ y ∈ Mesh12.cube ι, Y x = Y y) :
    ∃ δ C: ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ x,
      IntegrableOn (fun z => ‖Y x z‖^(-δ)) D ∧ (∫ z in D, ‖Y x z‖^(-δ)) ≤ C := by
  obtain ⟨δ,C,hd,h1,hC,h⟩ := Jensen.moment hD hi hy
  refine ⟨δ,C,hd,h1,hC,fun x => ?_⟩
  obtain ⟨y,hy',he⟩ := hp x
  rw [he]
  exact h y hy'

theorem cost (hD: IsCompact D) (hi: D ⊆ interior V) (hy: Mesh12.Regular V Y)
    (hp: ∀ x, ∃ y ∈ Mesh12.cube ι, Y x = Y y) :
    ∃ C: ℝ, 0 < C ∧ ∀ x, IntegrableOn (fun z => Real.log ‖Y x z‖) D ∧
      (∫ z in D, |Real.log ‖Y x z‖|) ≤ C := by
  obtain ⟨δ,C,hd,h1,hC,h⟩ := moments hD hi hy hp
  have hcomp: IsCompact (cube ι ×ˢ D) := isCompact_Icc.prod hD
  have hc: ContinuousOn (Function.uncurry Y) (cube ι ×ˢ D) :=
    hy.1.mono fun _ hz => ⟨Set.mem_univ _,interior_subset (hi hz.2)⟩
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn (hc.sub (continuousOn_const (c := (1:ℂ))))
  have hne: ∀ z ∈ D, AnalyticAt ℂ (fun _: ℂ => (1:ℂ)) z ∧
      analyticOrderAt (fun _: ℂ => (1:ℂ)) z ≠ ⊤ := by
    intro z _
    refine ⟨analyticAt_const,?_⟩
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (by exact one_ne_zero))]
    simp
  let T := 1/δ*|B|^δ*(C+∫ _: ℂ in D, (1:ℝ))
  refine ⟨|T|+1,by positivity,fun x => ?_⟩
  have hreg := fun z (hz: z ∈ D) => hy.2.1 x z (interior_subset (hi hz))
  refine ⟨Jensen.int_log hD (fun z hz => (hreg z hz).1.continuousAt.continuousWithinAt)
    hd h1 (h x).1, ?_⟩
  have hle (z: ℂ) (hz: z ∈ D): ‖Y x z - 1‖ ≤ |B| := by
    obtain ⟨y,hy',he⟩ := hp x
    rw [he]
    exact (hB (y,z) ⟨hy',hz⟩).trans (le_abs_self _)
  have hone: IntegrableOn (fun _: ℂ => ‖(1:ℂ)‖^(-δ)) D :=
    integrableOn_const hD.measure_lt_top.ne
  have hest := Jensen.cost_est hD (Y x) (fun _ => 1) hreg hne hd h1.le
    (abs_nonneg B) hle (h x).1 hone
  simp only [Jensen.cost,norm_one,Real.log_one,sub_zero,Real.one_rpow] at hest
  exact hest.trans (le_trans (b := T)
    (mul_le_mul_of_nonneg_left (add_le_add_left (h x).2 _) (by positivity))
    ((le_abs_self T).trans (le_add_of_nonneg_right zero_le_one)))

-- Use uniform convergence on D, avoiding any continuity assumption on the
-- selection of representatives in the cube.
theorem cont (hD: IsCompact D) (hi: D ⊆ interior V) (hy: Mesh12.Regular V Y)
    (hp: ∀ x, ∃ y ∈ Mesh12.cube ι, Y x = Y y)
    {w: ℂ → ℂ} (hw: Mesh12.Jensen.Test D w) :
    Continuous (fun x => Mesh12.Jensen.trace D w (Y x)) := by
  let: CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hreg := fun x z (hz: z ∈ D) => hy.2.1 x z (interior_subset (hi hz))
  let F: (ι → ℝ) → C(D,ℂ) := fun x => ⟨fun z => Y x z,
    continuous_iff_continuousAt.mpr fun z =>
      (hreg x z z.property).1.continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hF: Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hy.1.comp_continuous
      (f := fun p: (ι → ℝ) × D => (p.1,(p.2: ℂ)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨Set.mem_univ _,interior_subset (hi p.2.property)⟩)
  obtain ⟨δ,C,hd,h1,hC,h⟩ := moments hD hi hy hp
  obtain ⟨B,hB,he⟩ := Jensen.compare hD hw
  have hlog (x): IntegrableOn (fun z => Real.log ‖Y x z‖) D :=
    Jensen.int_log hD (fun z hz => (hreg x z hz).1.continuousAt.continuousWithinAt)
      hd h1 (h x).1
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht: ContinuousAt (fun y => B*(1/δ*‖F y-F x‖^δ*(C+C))) x := by
    exact continuousAt_const.mul ((continuousAt_const.mul
      ((hF.continuousAt.sub continuousAt_const).norm.rpow_const
        (Or.inr hd.le))).mul continuousAt_const)
  have ht': Tendsto (fun y => B*(1/δ*‖F y-F x‖^δ*(C+C))) (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt,sub_self,norm_zero,Real.zero_rpow hd.ne',mul_zero,zero_mul] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
  apply Eventually.of_forall
  intro y
  have hclose (z: ℂ) (hz: z ∈ D): ‖Y y z - Y x z‖ ≤ ‖F y-F x‖ :=
    (F y-F x).norm_coe_le_norm ⟨z,hz⟩
  refine (he _ _ (hlog y) (hlog x) (Jensen.approach hD hw (hreg y))
    (Jensen.approach hD hw (hreg x))).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  refine (Jensen.cost_est hD _ _ (hreg y) (hreg x) hd h1.le (norm_nonneg _)
    hclose (h y).1 (h x).1).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (h y).2 (h x).2) (by positivity)

end ZICost
end

section
namespace ZIFlow

open MeasureTheory Set Filter Mesh12 Mesh12.Jensen
open scoped Topology
noncomputable section

def ker (w: ℂ → ℂ) (r: ℝ) (z: ℂ): ℂ :=
  (Real.circleAverage w z r - w z)/(mass r:ℂ)

theorem ker_meas {D: Set ℂ} (hD: IsCompact D) {w: ℂ → ℂ}
    (hw: Test D w) (r: ℝ): AEStronglyMeasurable (ker w r) (volume.restrict D) := by
  have hb: IntegrableOn (fun _ => (1:ℝ)) D := integrableOn_const hD.measure_lt_top.ne
  have hi := shift_int w hw.1 hw.2.1 _ (hb.integrable_indicator hD.measurableSet) r
  have he: IntegrableOn (ker w r) D := by
    rw [← integrable_indicator_iff hD.measurableSet]
    refine (hi.div_const (mass r:ℂ)).congr (ae_of_all _ ?_)
    intro z
    by_cases hz: z ∈ D <;> simp [hz,ker]
  exact he.1

theorem ker_est {D: Set ℂ} {w: ℂ → ℂ} (hw: Test D w)
    {C b: ℝ} (hb: 0 < b) (hC: 0 < C)
    (h: ∀ z u: ℂ, ‖u‖ ≤ 1 → ‖w (z+u)+w (z-u)-2*w z‖ ≤ C*‖u‖^2)
    (hm: ∀ r: ℝ, 0 < r → r ≤ 1 → b*r^2 ≤ mass r)
    {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1) (z: ℂ): ‖ker w r z‖ ≤ C/b := by
  have hrm := hm r hr hr1
  have hh: 0 < mass r := (show 0 < b*r^2 by positivity).trans_le hrm
  rw [ker,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  apply (div_le_div_iff₀ hh hb).2
  exact (mul_le_mul_of_nonneg_right (second hw.1 h hr hr1 z) hb.le).trans
    ((le_of_eq (by ring: C*r^2*b = C*(b*r^2))).trans (mul_le_mul_of_nonneg_left hrm hC.le))

theorem limit {D: Set ℂ} (hD: IsCompact D) {w f: ℂ → ℂ} (hw: Test D w)
    (hf: ∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤)
    (hi: IntegrableOn (fun z => Real.log ‖f z‖) D) (e: ℂ) :
    Tendsto (fun r: ℝ => ∫ z in D, (Real.log ‖f z‖:ℂ)*e*ker w r z)
      (𝓝[>] 0) (𝓝 (trace D w f*e)) := by
  have ht := approach hD hw hf
  refine (ht.mul_const e).congr' (Eventually.of_forall ?_)
  intro r
  dsimp only
  rw [(shift w hw.1 hw.2.1 _ (hi.integrable_indicator hD.measurableSet) r).2,
    ← integral_div, ← integral_mul_const, ← integral_indicator hD.measurableSet]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro z
  by_cases hz: z ∈ D <;> simp [hz,ker]; ring

def wave (m: ℕ) (u: ℝ): ℂ := Complex.exp (Complex.I*((-2*Real.pi*m*u:ℝ):ℂ))

theorem point (f: ℝ → ℂ) (m: ℕ) (hm: 1 ≤ m)
    (h: ∃ a b c: ℂ, ∀ u: ℝ,
      f u = a+b*Complex.exp (Complex.I*((2*Real.pi*u:ℝ):ℂ)) +
        c*Complex.exp (Complex.I*((2*Real.pi*(-u):ℝ):ℂ))) :
    (m:ℝ)*‖∫ u in Icc (0:ℝ) 1, (Real.log ‖f u‖:ℂ)*wave m u‖ ≤ 1 := by
  obtain ⟨a,b,c,h⟩ := h
  have he: ∀ u, wave m u = Complex.exp (Complex.I*((2*Real.pi*(-(m:ℝ)*u):ℝ):ℂ)) := by
    intro u
    unfold wave
    rw [show -2*Real.pi*(m:ℝ)*u = 2*Real.pi*(-(m:ℝ)*u) by ring]
  by_cases hn: 0 < ‖a‖+‖b‖+‖c‖
  · simp_rw [he,h]
    exact (Conjectures.TriangleLogSaving.Zi01.1 a b c m hm hn).2.1
  · have ha: a = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
    have hb: b = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
    have hc: c = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
    simp [h,ha,hb,hc]

end
end ZIFlow
end

section
namespace ZIFlow

open Filter Mesh12 Set MeasureTheory Real

theorem scales: ∀ᶠ K: ℕ in atTop, 1000 ≤ K ∧ ∀ (t: ℝ), 0 < t →
    let l := 2*Real.sqrt t
    (∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G: ℂ → ℂ), SM23.IsLogGamma G →
    let L := 2*(deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re+11/5
    let a := l/K
    1 ≤ a ∧ a ≤ 10 ∧ L ≤ 3*Real.log K := by
  have hq: Tendsto (fun K: ℕ => (log K)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [Mesh24.q_parameter, hq.eventually Mesh24.gamma_bounds, Mesh12.setup]
    with K hK hγ hS
  obtain ⟨hK₀,_,hlog⟩ := hK
  refine ⟨hK₀,?_⟩
  intro t ht l hwin G hG L a
  have hl: 0 < l := by unfold l; positivity
  have ha: 4 ≤ a ∧ a ≤ 6 := Mesh24.scale_a hK₀ ht (hwin t ⟨le_rfl,by linarith⟩)
  refine ⟨by linarith [ha.1],by linarith [ha.2],?_⟩
  let u := t+l/2
  have hu: 0 < u := by dsimp [u]; linarith
  have huf: Mesh24.Fits K u := hwin u ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  obtain ⟨hu₁,hu₂,hu₃⟩ := Mesh24.coord hK₀ hlog hu huf
  have hv := (hγ G hG u hu₂ hu₃ (by linarith)).1.2
  have hL: 100 ≤ L := (hS t ht hwin G hG).2.1
  change 2*(deriv (SM23.th G) (u:ℂ)).re+11/5 ≤ 3*Real.log K
  change 100 ≤ 2*(deriv (SM23.th G) (u:ℂ)).re+11/5 at hL
  linarith

end ZIFlow

end

section
namespace ZIWindow
open Mesh12 Set MeasureTheory Real Filter
open scoped Topology
noncomputable section

abbrev Angle (K: ℕ) := Fin (K+1) → ℝ
abbrev Dir (K: ℕ) := Fin (K+1) → ℤ

def sh {K: ℕ} (σ: Dir K) (x: Angle K) (u: ℝ): Angle K :=
  fun p => x p+(σ p:ℝ)*u

def support {K: ℕ} (σ: Dir K) := Finset.univ.filter (fun p => σ p ≠ 0)
def top (K: ℕ) := Finset.univ.filter (fun p: Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
def factor {K: ℕ} (σ: Dir K): ℝ :=
  @ite ℝ (support σ ⊆ top K) (Classical.propDecidable _)
    (min 1 (Real.sqrt (((support σ).card:ℝ)*Real.log K/K))) 1

def Modes {K: ℕ} (F: Angle K → ℂ) (σ: Dir K) (γ C: ℝ): Prop :=
  (∀ m: ℕ, 1 ≤ m →
    let H := fun x => (m:ℝ)*‖∫ u in Icc (0:ℝ) 1,
      (log ‖F (sh σ x u)‖:ℂ)*ZIFlow.wave m u‖
    IntegrableOn (fun x => H x^2) (cube (Fin (K+1))) ∧
    (∫ x in cube (Fin (K+1)), H x^2) ≤ C*γ) ∧
  (∀ h: ℝ, 0 < h → h ≤ 1/2 →
    let D := fun x => |log ‖F (sh σ x h)‖ - log ‖F x‖|
    let B := cube (Fin (K+1))
    IntegrableOn D B ∧ IntegrableOn (fun x => D x^2) B ∧
    (∫ x in B, D x) ≤ C*(γ*h)*log (2/(γ*h)) ∧
    (∫ x in B, D x^2) ≤ C*(γ*h))

def Kern (L: ℝ) (w: ℂ → ℂ) (J: ℝ): Prop :=
  ∃ (R: Set ℂ) (A v: ℝ), MeasurableSet R ∧ volume R < ⊤ ∧
    (∀ z ∈ R, |z.im| ≤ 2/L) ∧ 0 < v ∧ volume.real R ≤ v ∧ 0 < A ∧ A*v ≤ J ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∀ z, ‖ZIFlow.ker w r z‖ ≤ A) ∧
      (∀ z, z ∉ R → ZIFlow.ker w r z = 0)

end
end ZIWindow
end

section
namespace ZIProb

open MeasureTheory Real Set Filter
open scoped ENNReal

variable {α: Type} [MeasurableSpace α] {μ: Measure α} [IsProbabilityMeasure μ]
    {F G: α → ℂ} {r M: ℝ}

private theorem radius_zero (hM: 0 < M)
    (hF: ∀ s: ℝ, 0 < s → μ.real {x | ‖F x‖ ≤ s} ≤ M*s)
    {s: ℝ} (hs: 0 ≤ s): μ.real {x | ‖F x‖ ≤ s} ≤ M*s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ht: 0 < ε/M := by positivity
  exact (measureReal_mono (show {x | ‖F x‖ ≤ s} ⊆ {x | ‖F x‖ ≤ s+ε/M} from
    fun _ hx => le_trans hx (le_add_of_nonneg_right ht.le))).trans
      ((hF _ (by positivity)).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hM.ne']))

private theorem log_ratio {x y r t: ℝ} (hr: 0 ≤ r) (ht: 0 < t)
    (hx: r/(exp t - 1) < x) (hy: r/(exp t - 1) < y)
    (hxy: x - y ≤ r): log x - log y < t := by
  have he: 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have hx': 0 < x := lt_of_le_of_lt (by positivity) hx
  have hy': 0 < y := lt_of_le_of_lt (by positivity) hy
  have hr' := (div_lt_iff₀ he).mp hy
  rw [← log_div hx'.ne' hy'.ne',log_lt_iff_lt_exp (by positivity),div_lt_iff₀ hy']
  nlinarith

private theorem tail_log (hM: 0 < M) (hr: 0 ≤ r) (hfg: ∀ x, ‖F x - G x‖ ≤ r)
    (hF: ∀ s: ℝ, 0 < s → μ.real {x | ‖F x‖ ≤ s} ≤ M*s)
    (hG: ∀ s: ℝ, 0 < s → μ.real {x | ‖G x‖ ≤ s} ≤ M*s)
    (t: ℝ) (ht: 0 < t) :
    μ.real {x | t ≤ |log ‖F x‖ - log ‖G x‖|}*(2*t) ≤ 24*M*r*(1+t^2)⁻¹ := by
  have he: 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  let s := r/(exp t - 1)
  have hs: 0 ≤ s := by unfold s; positivity
  have sub: {x | t ≤ |log ‖F x‖ - log ‖G x‖|} ⊆
      {x | ‖F x‖ ≤ s} ∪ {x | ‖G x‖ ≤ s} := by
    intro x hx
    by_contra hn
    simp only [mem_union,mem_ofPred_eq,not_or,not_le] at hn
    have h := (abs_norm_sub_norm_le (F x) (G x)).trans (hfg x)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    change t ≤ |log ‖F x‖ - log ‖G x‖| at hx
    apply not_lt_of_ge hx
    apply abs_lt.mpr
    constructor
    · linarith [log_ratio hr ht hn.2 hn.1 (by linarith)]
    · exact log_ratio hr ht hn.1 hn.2 h₂
  have h := (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (radius_zero hM hF hs) (radius_zero hM hG hs)))
  have hker: 2*t/(exp t - 1) ≤ 12*(1+t^2)⁻¹ := by
    have hex := sum_le_exp_of_nonneg ht.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hex
    rw [← div_eq_mul_inv,div_le_div_iff₀ he (by positivity)]
    nlinarith [sq_nonneg t]
  calc
    _ ≤ (M*s+M*s)*(2*t) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2*M*r*(2*t/(exp t - 1)) := by unfold s; ring
    _ ≤ 2*M*r*(12*(1+t^2)⁻¹) := mul_le_mul_of_nonneg_left hker (by positivity)
    _ = _ := by ring

private theorem tail_ratio (hM: 0 < M) (hr: 0 ≤ r)
    (hF: ∀ s: ℝ, 0 < s → μ.real {x | ‖F x‖ ≤ s} ≤ M*s)
    (H: α → ℝ) (h1: ∀ x, H x ≤ 1)
    (h2: ∀ x, 2*r ≤ ‖F x‖ → 0 < ‖F x‖ → H x ≤ (2*r/‖F x‖)^2)
    (t: ℝ) (ht: 0 < t) :
    μ.real {x | t ≤ √(H x)}*(2*t) ≤ 24*M*r*(1+t^2)⁻¹ := by
  by_cases ht1: t ≤ 1
  · have hs: 0 ≤ 2*r/t := by positivity
    have sub: {x | t ≤ √(H x)} ⊆ {x | ‖F x‖ ≤ 2*r/t} := by
      intro x hx
      change t ≤ √(H x) at hx
      change ‖F x‖ ≤ 2*r/t
      by_contra! hn
      have hp: 0 < ‖F x‖ := hs.trans_lt hn
      have hq := (div_lt_iff₀ ht).mp hn
      have hh := h2 x (hq.le.trans (mul_le_of_le_one_right hp.le ht1)) hp
      have hn': 2*r/‖F x‖ < t := (div_lt_iff₀ hp).mpr (by simpa [mul_comm] using hq)
      exact lt_irrefl t (hx.trans_lt ((sqrt_le_sqrt hh).trans_lt (by
        rw [sqrt_sq (by positivity)]
        exact hn')))
    calc
      _ ≤ M*(2*r/t)*(2*t) := mul_le_mul_of_nonneg_right
        ((measureReal_mono sub).trans (radius_zero hM hF hs)) (by positivity)
      _ = 4*M*r := by field_simp; ring
      _ ≤ _ := by
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
        have tt: 1+t^2 ≤ 6 := by nlinarith
        exact (mul_le_mul_of_nonneg_left tt (by positivity: 0 ≤ 4*M*r)).trans_eq (by ring)
  · have hzero: {x | t ≤ √(H x)} = ∅ := by
      exact eq_empty_of_forall_notMem fun x hx =>
        ht1 (le_trans hx ((sqrt_le_sqrt (h1 x)).trans_eq sqrt_one))
    rw [hzero,measureReal_empty,zero_mul]
    positivity

omit [IsProbabilityMeasure μ] in
private theorem transfer {f: α → ℝ} {B: ℝ} (hb: 0 ≤ B)
    (hf: AEMeasurable f μ) (hn: 0 ≤ᵐ[μ] f)
    (hi: (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hm := hf.aestronglyMeasurable
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (hi.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq (ENNReal.toReal_ofReal hb)

-- The same weighted layer-cake formula as in Zj01.Layer also applies to absolute
-- log increments. The tail estimate includes all zero values in both variables.
private theorem second {f: α → ℝ} (hM: 0 < M) (hr: 0 ≤ r)
    (hf: AEMeasurable f μ) (hn: 0 ≤ᵐ[μ] f)
    (htail: ∀ t: ℝ, 0 < t → μ.real {x | t ≤ f x}*(2*t) ≤ 24*M*r*(1+t^2)⁻¹) :
    Integrable (fun x => f x^2) μ ∧ (∫ x, f x^2 ∂μ) ≤ 64*M*r := by
  refine transfer (by positivity) (hf.pow_const 2) (ae_of_all _ fun _ => sq_nonneg _) ?_
  have hsq: ∀ y: ℝ, (∫ t in (0:ℝ)..y, 2*t) = y^2 := by
    intro y
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  have heq := lintegral_comp_eq_lintegral_meas_le_mul (g := fun t => 2*t) μ hn
    hf (fun t _ => (by fun_prop: Continuous (fun x: ℝ => 2*x)).intervalIntegrable _ _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) (le_of_lt ht))
  simp only [hsq] at heq
  rw [heq]
  calc
    _ ≤ ∫⁻ t: ℝ in Ioi 0, ENNReal.ofReal (24*M*r*(1+t^2)⁻¹) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have h := ENNReal.ofReal_le_ofReal (htail t ht)
      rw [ENNReal.ofReal_mul measureReal_nonneg,Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
      exact h
    _ ≤ _ := by
      have hi: IntegrableOn (fun t: ℝ => 24*M*r*(1+t^2)⁻¹) (Ioi 0) :=
        (integrable_inv_one_add_sq.const_mul (24*M*r)).integrableOn
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => by
        change 0 ≤ 24*M*r*(1+t^2)⁻¹; positivity), integral_const_mul,
        integral_Ioi_inv_one_add_sq, arctan_zero]
      apply ENNReal.ofReal_le_ofReal
      have hπ: π/2 - 0 ≤ 8/3 := by linarith [pi_lt_four]
      exact (mul_le_mul_of_nonneg_left hπ (by positivity: 0 ≤ 24*M*r)).trans_eq (by ring)

private theorem first {f: α → ℝ} {d: ℝ} (hM: 0 < M) (hr: 0 ≤ r)
    (hd: 0 < d) (hd1: d ≤ 1)
    (hf: AEMeasurable f μ) (hn: 0 ≤ᵐ[μ] f)
    (htail: ∀ t: ℝ, 0 < t → μ.real {x | t ≤ f x}*(2*t) ≤ 24*M*r*(1+t^2)⁻¹) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 64*(M*r*log (2/d)+d) := by
  have hlog: 0 ≤ log (2/d) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  refine transfer (by positivity) hf hn ?_
  let low := (Ioc 0 d).indicator (fun _ => (1:ℝ))
  let mid := (Ioc d 1).indicator (fun t => 12*M*r*t⁻¹)
  let high := fun t: ℝ => 12*M*r*(1+t^2)⁻¹
  have hlow: IntegrableOn low (Ioi 0) :=
    ((integrableOn_const (C := (1:ℝ)) (s := Ioc 0 d) (μ := volume)
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have h0: 0 ∉ uIcc d 1 := by
    rw [uIcc_of_le hd1]
    exact fun h => hd.not_ge h.1
  have hmid: IntegrableOn mid (Ioi 0) := by
    have hi := (intervalIntegrable_inv_iff.mpr (Or.inr h0)).1
    have hm: IntegrableOn (fun t => 12*M*r*t⁻¹) (Ioc d 1) := hi.integrable.const_mul _
    exact (hm.integrable_indicator measurableSet_Ioc).integrableOn
  have hhigh: IntegrableOn high (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul (12*M*r)).integrableOn
  have hbound (t: ℝ) (ht: 0 < t) :
      μ.real {x | t ≤ f x} ≤ low t+mid t+high t := by
    have hl: 0 ≤ low t := indicator_nonneg (fun _ _ => zero_le_one) _
    have hm: 0 ≤ mid t := indicator_nonneg (fun x hx => by
      have: 0 < x := hd.trans hx.1
      positivity) _
    have hh: 0 ≤ high t := by unfold high; positivity
    by_cases hd': t ≤ d
    · have he: low t = 1 := indicator_of_mem (show t ∈ Ioc 0 d from ⟨ht,hd'⟩) _
      exact (measureReal_le_one (μ := μ)).trans (by linarith)
    by_cases ht': t ≤ 1
    · have he: mid t = 12*M*r*t⁻¹ :=
        indicator_of_mem (show t ∈ Ioc d 1 from ⟨not_le.mp hd',ht'⟩) _
      have hb: μ.real {x | t ≤ f x} ≤ 12*M*r*t⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ ht]
        have h1: (1+t^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have h2 := (htail t ht).trans (mul_le_of_le_one_right (by positivity) h1)
        linarith
      linarith
    · have h2 := htail t ht
      have h3 := mul_le_mul_of_nonneg_left (not_le.mp ht').le
        (measureReal_nonneg (μ := μ) (s := {x | t ≤ f x}))
      unfold high at *
      linarith
  have hul: ∫ t in Ioi 0, low t = d := by
    unfold low
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (show Ioc 0 d ⊆ Ioi 0 from fun _ h => h.1),
      setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hd.le, smul_eq_mul, mul_one]
  have hum: (∫ t in Ioi 0, mid t) = 12*M*r*log (1/d) := by
    unfold mid
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (show Ioc d 1 ⊆ Ioi 0 from fun _ h => hd.trans h.1),
      integral_const_mul, ← intervalIntegral.integral_of_le hd1, integral_inv h0]
  have huh: (∫ t in Ioi 0, high t) = 12*M*r*(π/2 - 0) := by
    unfold high
    rw [integral_const_mul,integral_Ioi_inv_one_add_sq,arctan_zero]
  rw [lintegral_eq_lintegral_meas_le μ hn hf]
  calc
    _ ≤ ∫⁻ t: ℝ in Ioi 0, ENNReal.ofReal (low t+mid t+high t) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have hh := ENNReal.ofReal_le_ofReal (hbound t ht)
      rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    _ ≤ _ := by
      have hi: IntegrableOn (fun t => low t+mid t+high t) (Ioi 0) :=
        (hlow.integrable.add hmid.integrable).add hhigh.integrable
      have hn': 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => low t+mid t+high t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact measureReal_nonneg.trans (hbound t ht)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn',
        integral_add (f := fun t => low t+mid t) (hlow.integrable.add hmid.integrable) hhigh.integrable,
        integral_add hlow.integrable hmid.integrable, hul, hum, huh]
      apply ENNReal.ofReal_le_ofReal
      have haux: 12*log (1/d)+12*(π/2 - 0) ≤ 64*log (2/d) := by
        rw [log_div one_ne_zero hd.ne',log_one,log_div (by norm_num) hd.ne']
        linarith [Real.log_two_gt_d9, pi_lt_four, log_nonpos hd.le hd1]
      linarith [mul_le_mul_of_nonneg_left haux (by positivity: 0 ≤ M*r)]

theorem logMoments :
    ∃ C: ℝ, 0 < C ∧ ∀ {α: Type} [MeasurableSpace α] (μ: Measure α)
    [IsProbabilityMeasure μ] (F G: α → ℂ) (M r d: ℝ),
    0 < M → 0 ≤ r → 0 < d → d ≤ 1 → AEMeasurable F μ → AEMeasurable G μ →
    (∀ x, ‖F x - G x‖ ≤ r) →
    (∀ s: ℝ, 0 < s → μ.real {x | ‖F x‖ ≤ s} ≤ M*s) →
    (∀ s: ℝ, 0 < s → μ.real {x | ‖G x‖ ≤ s} ≤ M*s) →
    (∫ x, |log ‖F x‖ - log ‖G x‖| ∂μ) ≤ C*(M*r*log (2/d)+d) ∧
    (∫ x, |log ‖F x‖ - log ‖G x‖|^2 ∂μ) ≤ C*M*r ∧
    (∀ H: α → ℝ, Integrable H μ → (∀ x, H x ≤ 1) →
      (∀ x, 2*r ≤ ‖F x‖ → 0 < ‖F x‖ → H x ≤ (2*r/‖F x‖)^2) →
      (∫ x, H x ∂μ) ≤ C*M*r) ∧
    Integrable (fun x => |log ‖F x‖ - log ‖G x‖|) μ ∧
    Integrable (fun x => |log ‖F x‖ - log ‖G x‖|^2) μ := by
  refine ⟨64,by norm_num,?_⟩
  intro α _ μ _ F G M r d hM hr hd hd1 hmF hmG hfg hF hG
  have hm: AEMeasurable (fun x => |log ‖F x‖ - log ‖G x‖|) μ :=
    (hmF.norm.log.sub hmG.norm.log).abs
  have hn: 0 ≤ᵐ[μ] (fun x => |log ‖F x‖ - log ‖G x‖|) := ae_of_all _ fun x => abs_nonneg _
  have ht := tail_log hM hr hfg hF hG
  obtain ⟨hi1,h1⟩ := first hM hr hd hd1 hm hn ht
  obtain ⟨hi2,h2⟩ := second hM hr hm hn ht
  refine ⟨h1,h2,?_,hi1,hi2⟩
  intro H hH hH1 hH2
  have hhn: 0 ≤ᵐ[μ] (fun x => √(H x)) := ae_of_all _ fun x => sqrt_nonneg _
  obtain ⟨hi,hh⟩ := second hM hr hH.aemeasurable.sqrt hhn (tail_ratio hM hr hF H hH1 hH2)
  refine (integral_mono hH hi ?_).trans hh
  intro x
  by_cases hx: 0 ≤ H x
  · exact (sq_sqrt hx).symm.le
  · exact (not_le.mp hx).le.trans (sq_nonneg _)

end ZIProb
end

section
namespace ZIMix
open Mesh12 Set MeasureTheory Real Filter

theorem preserving {ι: Type} [Fintype ι] [DecidableEq ι] (P: Finset ι) :
    MeasurePreserving (fun z: (ι → ℝ) × (ι → ℝ) => fun i => if i ∈ P then z.2 i else z.1 i)
      ((cubeMeasure ι).prod (cubeMeasure ι)) (cubeMeasure ι) := by
  let T := fun z: (ι → ℝ) × (ι → ℝ) => fun i => if i ∈ P then z.2 i else z.1 i
  have hT: Measurable T := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi: i ∈ P
    · simp only [T,ite_eq_left hi]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [T,ite_eq_right hi]
      exact (measurable_pi_apply i).comp measurable_fst
  rw [cube_measure_eq]
  refine ⟨hT,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hT (MeasurableSet.univ_pi hS)]
  let A := fun i => if i ∈ P then (univ: Set ℝ) else S i
  let B := fun i => if i ∈ P then S i else univ
  have he: T ⁻¹' (univ.pi S) = univ.pi A ×ˢ univ.pi B := by
    ext z
    simp only [mem_preimage,mem_prod,mem_univ_pi]
    constructor
    · intro h
      constructor
      · intro i
        by_cases hi: i ∈ P
        · simp [A,hi]
        · simpa [T,A,hi] using h i
      · intro i
        by_cases hi: i ∈ P
        · simpa [T,B,hi] using h i
        · simp [B,hi]
    · rintro ⟨h₁,h₂⟩ i
      by_cases hi: i ∈ P
      · simpa [T,B,hi] using h₂ i
      · simpa [T,A,hi] using h₁ i
  rw [he,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hu: unitMeasure univ = 1 := by simp [unitMeasure,unitSeg,Real.volume_Icc]
  by_cases hi: i ∈ P <;> simp [A,B,hi,hu]

theorem mix {ι: Type} [Fintype ι] [DecidableEq ι] (P: Finset ι)
    (H g: (ι → ℝ) → ℝ) (hH: Measurable H) (hp: ∀ x, 0 ≤ H x)
    (hg: IntegrableOn g (cube ι))
    (hm : ∀ x, let f := fun y: ι → ℝ => H (fun i => if i ∈ P then y i else x i)
               IntegrableOn f (cube ι) ∧ (∫ y in cube ι, f y) ≤ g x) :
    IntegrableOn H (cube ι) ∧ (∫ x in cube ι, H x) ≤ ∫ x in cube ι, g x := by
  let T := fun z: (ι → ℝ) × (ι → ℝ) => fun i => if i ∈ P then z.2 i else z.1 i
  have hT: MeasurePreserving T ((cubeMeasure ι).prod (cubeMeasure ι)) (cubeMeasure ι) :=
    preserving P
  have hM: AEStronglyMeasurable (H ∘ T) ((cubeMeasure ι).prod (cubeMeasure ι)) :=
    (hH.comp hT.measurable).aestronglyMeasurable
  have hi: Integrable (H ∘ T) ((cubeMeasure ι).prod (cubeMeasure ι)) := by
    refine (integrable_prod_iff hM).2 ⟨ae_of_all _ (fun x => (hm x).1),?_⟩
    apply hg.integrable.mono' hM.norm.integral_prod_right'
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hp _)]
    exact (hm x).2
  refine ⟨(hT.integrable_comp hH.aestronglyMeasurable).mp hi,?_⟩
  have he := integral_map (μ := (cubeMeasure ι).prod (cubeMeasure ι)) hT.measurable.aemeasurable (f := H) hH.aestronglyMeasurable
  rw [hT.map_eq] at he
  change (∫ x, H x ∂cubeMeasure ι) ≤ _
  rw [he,integral_prod (fun z => H (T z)) hi]
  exact integral_mono hi.integral_prod_left hg.integrable (fun x => (hm x).2)

theorem balls :
    ∃ C: ℝ, 0 < C ∧ ∀ᶠ K: ℕ in Filter.atTop, ∀ (t: ℝ), 0 < t →
    let l := 2*Real.sqrt t
    (∀ u ∈ Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G: ℂ → ℂ), SM23.IsLogGamma G →
    let top := Finset.univ.filter (fun p: Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
    ∀ P: Finset (Fin (K+1)), P ⊆ top → top.card ≤ 2*P.card →
    ∀ (x: Fin (K+1) → ℝ) (z a: ℂ) (s: ℝ), 0 < s →
    (volume.restrict (cube (Fin (K+1)))).real
      {y | ‖Y G K (fun p => if p ∈ P then y p else x p) z+a‖ ≤ s} ≤
      (C*Real.sqrt (Real.log K))*s := by
  obtain ⟨C,hC,N,hN,h⟩ := Conjectures.TriangleLogSaving.Zi03
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N] with K hK
  intro t ht l hwin G hG top P hP hcard x z a s hs
  let R := fun y: Fin (K+1) → ℝ =>
    (Y G K (fun p => if p ∈ P then y p else x p) z).re
  have hbound: (∫ y in cube (Fin (K+1)), if |R y - (-a.re)| ≤ s then (1:ℝ) else 0) ≤
      C*s*Real.sqrt (Real.log K) :=
    (h K t hK ht hwin G hG.1 hG.2 P hP hcard x z (-a.re) s hs).2
  have hc: Continuous R := by
    obtain ⟨u,A,φ,_,he⟩ := AntiThree.decomp K (hN.trans hK) P
      (fun i hi => (Finset.mem_filter.mp (hP hi)).2) G x z
    rw [show R = fun y => u+∑ p ∈ P,A p*cos (2*π*y p+φ p) from funext he]
    exact continuous_const.add (continuous_finsetSum P fun p _ => by fun_prop)
  let S := {y | |R y - (-a.re)| ≤ s}
  have hS: MeasurableSet S :=
    measurableSet_le (hc.sub continuous_const).abs.measurable measurable_const
  have hsub: {y | ‖Y G K (fun p => if p ∈ P then y p else x p) z+a‖ ≤ s} ⊆ S := by
    intro y hy
    change |R y - (-a.re)| ≤ s
    rw [sub_neg_eq_add]
    unfold R
    rw [← Complex.add_re]
    exact (Complex.abs_re_le_norm _).trans hy
  refine (measureReal_mono hsub (by
    rw [Measure.restrict_apply hS]
    exact (lt_of_le_of_lt (measure_mono inter_subset_right) measure_Icc_lt_top).ne)).trans ?_
  rw [← integral_indicator_one hS,mul_right_comm]
  simpa [S,Set.indicator] using hbound

theorem probability (ι: Type) [Fintype ι]: IsProbabilityMeasure (volume.restrict (cube ι)) := by
  constructor
  simp [cube,Real.volume_Icc_pi]

end ZIMix
end

section
namespace ZIGamma

open Filter Set Mesh12 Real
open AnalyticNumberTheory.AnalyticTools.Gamma

private theorem ratio {x c C E a b u v: ℝ}
    (hx: 1 ≤ x) (hc: 0 < c) (hC: 0 < C) (hE: 0 < E)
    (ha: a ≤ C*E*x^u) (hb: c*E*x^v ≤ b) (hu: log x*(u-v) ≤ 6) :
    a/b ≤ (C/c)*exp 6 := by
  have hx': 0 < x := by linarith
  have hb': 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [div_le_iff₀ hb']
  calc
    a ≤ C*E*x^u := ha
    _ = C/c*x^(u-v)*(c*E*x^v) := by
      rw [Real.rpow_sub hx']
      field_simp
    _ ≤ _ := by
      have hp: x^(u-v) ≤ exp 6 := by rw [rpow_def_of_pos hx']; exact exp_le_exp.mpr hu
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hb (by positivity)
        (by positivity)

-- Apply the strip bounds of SM23 on the smaller, logarithmic window.
private theorem phase: ∃ A: ℝ, 0 < A ∧ ∀ (G: ℂ → ℂ), SM23.IsLogGamma G →
    ∀ z: ℂ, 2 ≤ z.re → |z.im| < 1/3 → |z.im| * log z.re ≤ 6 →
    ‖Complex.exp (Complex.I*SM23.th G z)‖ ≤ A ∧
      ‖Complex.exp (-Complex.I*SM23.th G z)‖ ≤ A := by
  obtain ⟨c,C,hc,hcC,h⟩ := norm_complex_gamma_strip_bounds (1/12) (5/12)
  have hC := hc.trans_le hcC
  refine ⟨Real.sqrt (C/c*exp 6)*π,by positivity,fun G hG z hx hy hl => ?_⟩
  have hy' := abs_lt.mp hy
  have e1: (1/4+Complex.I*z/2) =
      (((1/4 - z.im/2: ℝ)): ℂ)+((z.re/2: ℝ): ℂ)*Complex.I := by
    apply Complex.ext <;> simp; ring
  have e2: (1/4-Complex.I*z/2) =
      (((1/4+z.im/2: ℝ)): ℂ)+((-(z.re/2): ℝ): ℂ)*Complex.I := by
    apply Complex.ext <;> simp; ring
  have ht0: (0:ℝ) < z.re/2 := by linarith
  have ht: 1 ≤ |z.re/2| := by rw [abs_of_pos ht0]; linarith
  have ht': 1 ≤ |-(z.re/2)| := by rwa [abs_neg]
  have b1 := h (σ := 1/4 - z.im/2) (t := z.re/2) ⟨by linarith,by linarith⟩ ht
  have b2 := h (σ := 1/4+z.im/2) (t := -(z.re/2)) ⟨by linarith,by linarith⟩ ht'
  rw [← e1] at b1
  rw [← e2,abs_neg] at b2
  rw [abs_of_pos ht0] at b1 b2
  have ht1: (1:ℝ) ≤ z.re/2 := by linarith
  have hE: 0 < Real.exp (-(Real.pi/2)*(z.re/2)) := Real.exp_pos _
  have hpos := log_nonneg ht1
  have hlim: log (z.re/2)*|z.im| ≤ 6 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log ht0 (by linarith: z.re/2 ≤ z.re))
      (abs_nonneg _)).trans hl
  have h1 := ratio ht1 hc hC hE b1.2 b2.1 ((mul_le_mul_of_nonneg_left
    (by linarith [neg_le_abs z.im]: 1/4-z.im/2-1/2-(1/4+z.im/2-1/2) ≤ |z.im|) hpos).trans hlim)
  have h2 := ratio ht1 hc hC hE b2.2 b1.1 ((mul_le_mul_of_nonneg_left
    (by linarith [le_abs_self z.im]: 1/4+z.im/2-1/2-(1/4-z.im/2-1/2) ≤ |z.im|) hpos).trans hlim)
  have hp (s: ℝ) (hs: s ≤ 1): π^s ≤ π := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]: 1 ≤ π) hs
  rw [neg_mul,Complex.exp_neg,norm_inv,SM23.norm_exp_I_th G hG z (by linarith)]
  constructor
  · exact mul_le_mul (Real.sqrt_le_sqrt h1) (hp _ (by linarith)) (by positivity) (by positivity)
  · rw [mul_inv,← Real.sqrt_inv,inv_div,← Real.rpow_neg (by positivity: 0 ≤ π)]
    exact mul_le_mul (Real.sqrt_le_sqrt h2) (hp _ (by linarith)) (by positivity) (by positivity)

theorem bounds: ∃ A: ℝ, 0 < A ∧ ∀ᶠ K: ℕ in atTop, ∀ (t: ℝ), 0 < t →
    let l := 2*Real.sqrt t
    (∀ u ∈ Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G: ℂ → ℂ), SM23.IsLogGamma G →
    let L := 2*(deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re+11/5
    Real.log K ≤ L ∧ ∀ z ∈ box t l, |z.im| ≤ 2/L →
      |z.im| * Real.log K ≤ 2 ∧ ‖Complex.exp (Complex.I*SM23.th G z)‖ ≤ A ∧
        ‖Complex.exp (-Complex.I*SM23.th G z)‖ ≤ A := by
  obtain ⟨A,hA,h⟩ := phase
  refine ⟨A,hA,?_⟩
  have hq: Tendsto (fun K: ℕ => (log K)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [Mesh24.q_parameter, hq.eventually Mesh24.gamma_bounds, Mesh12.setup]
    with K hK hγ hS
  obtain ⟨hK₀,_,hlog⟩ := hK
  intro t ht l hwin G hG L
  have hl: 0 < l := by unfold l; positivity
  let u := t+l/2
  have hu: 0 < u := by dsimp [u]; linarith
  have huf: Mesh24.Fits K u := hwin u ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  obtain ⟨hu₁,hu₂,hu₃⟩ := Mesh24.coord hK₀ hlog hu huf
  have hv := (hγ G hG u hu₂ hu₃ (by linarith)).1.1
  have hL: 100 ≤ L := (hS t ht hwin G hG).2.1
  have hlL: log K ≤ L := by
    change Real.log K ≤ 2*(deriv (SM23.th G) (u:ℂ)).re+11/5
    linarith [log_nonneg (by exact_mod_cast (show 1 ≤ K by omega): (1:ℝ) ≤ K)]
  refine ⟨hlL,?_⟩
  intro z hz hy
  have hzy := hz.2.2
  have hzz := (le_div_iff₀ (show 0 < L by linarith)).mp hy
  obtain ⟨hx,_,hxl⟩ := Mesh24.coord hK₀ hlog (ht.trans_le hz.1) (hwin z.re ⟨hz.1,hz.2.1⟩)
  refine ⟨(mul_le_mul_of_nonneg_left hlL (abs_nonneg z.im)).trans hzz,
    h G hG z (by linarith) (by linarith) ?_⟩
  exact (mul_le_mul_of_nonneg_left (by linarith: Real.log z.re ≤ 3*L)
    (abs_nonneg z.im)).trans (by linarith)

end ZIGamma
end

section
open Set MeasureTheory Mesh12
open scoped ComplexConjugate
noncomputable section

namespace ZITop

private lemma e_neg (t: ℝ): conj (ZI.e t) = ZI.e (-t) := by
  unfold ZI.e
  rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private lemma e_int: (∫ t in Icc (0:ℝ) 1, ZI.e t) = 0 := by
  let c: ℂ := 2*Real.pi*Complex.I
  have hc: c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have he: ZI.e = fun t: ℝ => Complex.exp (c*t) := by
    funext t
    unfold ZI.e c
    congr 1
    push_cast
    ring
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp [c,Complex.exp_two_pi_mul_I]

private lemma e_int': (∫ t in Icc (0:ℝ) 1, ZI.e (-t)) = 0 := by
  simp_rw [← e_neg,integral_conj,e_int,map_zero]

section
variable {ι: Type} [Fintype ι]

private lemma unit_cube: IsProbabilityMeasure (cubeMeasure ι) := by
  constructor
  simp [cubeMeasure,cube,Real.volume_Icc_pi]

private lemma energy (s: Finset ι) (f: ι → ℝ → ℂ)
    (hc: ∀ i ∈ s, Continuous (f i))
    (hz: ∀ i ∈ s, (∫ t in Icc (0:ℝ) 1, f i t) = 0) :
    (∫ x in cube ι, ‖∑ i ∈ s, f i (x i)‖^2) =
    ∑ i ∈ s, ∫ x in cube ι, ‖f i (x i)‖^2 := by
  classical
  let g (i j: ι) (x: ι → ℝ) := f i (x i)*conj (f j (x j))
  have hgc (i j: ι) (hi: i ∈ s) (hj: j ∈ s): Continuous (g i j) :=
    ((hc i hi).comp (continuous_apply i)).mul ((hc j hj).comp (continuous_apply j)).star
  have hgi (i: ι) (hi: i ∈ s) (j: ι) (hj: j ∈ s) :
      Integrable (g i j) (cubeMeasure ι) :=
    (hgc i j hi hj).continuousOn.integrableOn_compact isCompact_Icc
  have hv (i: ι) (hi: i ∈ s) (j: ι) (hj: j ∈ s) (hne: j ≠ i) :
      (∫ x in cube ι, g i j x) = 0 := by
    rw [cube_update_integral _ (hgc i j hi hj) i]
    simp only [g,Function.update_self,Function.update_of_ne hne,integral_mul_const,hz i hi,
      zero_mul, integral_zero]
  have hsq (z: ℂ): ((‖z‖^2:ℝ):ℂ) = z*conj z := by rw [Complex.mul_conj,Complex.sq_norm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← integral_complex_ofReal,hsq,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  change (∫ x in cube ι, ∑ i ∈ s, ∑ j ∈ s, g i j x) =
    ∑ i ∈ s, ∫ x in cube ι, g i i x
  rw [integral_finsetSum s (fun i hi => integrable_finsetSum _ (hgi i hi))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum s (hgi i hi),Finset.sum_eq_single_of_mem i hi (hv i hi)]

private lemma L1 (s: Finset ι) (f: ι → ℝ → ℂ) (M: ℝ) (K: ℕ)
    (hc: ∀ i ∈ s, Continuous (f i))
    (hz: ∀ i ∈ s, (∫ t in Icc (0:ℝ) 1, f i t) = 0)
    (hb: ∀ i ∈ s, ∀ u, ‖f i u‖^2 ≤ M/K) (hM: 0 < M) :
    (∫ x in cube ι, ‖∑ i ∈ s, f i (x i)‖) ≤
      Real.sqrt M*Real.sqrt ((s.card:ℝ)/K) := by
  let: IsProbabilityMeasure (cubeMeasure ι) := unit_cube
  have H: Continuous (fun x: ι → ℝ => ‖∑ i ∈ s, f i (x i)‖) :=
    (continuous_finsetSum _ fun i hi => (hc i hi).comp (continuous_apply i)).norm
  have hsq := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (μ := cubeMeasure ι)
    (f := fun x => ‖∑ i ∈ s, f i (x i)‖) (continuous_id.pow 2).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (H.continuousOn.integrableOn_compact isCompact_Icc)
    ((H.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  rw [← Real.sqrt_mul hM.le]
  apply Real.le_sqrt_of_sq_le
  refine hsq.trans ?_
  change (∫ x in cube ι, ‖∑ i ∈ s, f i (x i)‖^2) ≤ _
  rw [energy s f hc hz]
  calc
    _ ≤ ∑ _i ∈ s, M/(K:ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hv := integral_mono_of_nonneg (μ := cubeMeasure ι)
        (f := fun x => ‖f i (x i)‖^2) (g := fun _ => M/(K:ℝ))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
        (Filter.Eventually.of_forall fun _ => hb i hi _)
      simpa only [integral_const,probReal_univ,one_smul] using hv
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end

private lemma cpow_bound {K p: ℕ} (hp: 1 ≤ p) (hpk: p ≤ K) (hk: K < 2*p)
    (z: ℂ) (hz: |z.im| * Real.log K ≤ 2) :
    ‖(p:ℂ)^(-1/2-Complex.I*z)‖^2 ≤ 2*Real.exp 4/(K:ℝ) := by
  have hp': 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0: 0 < (p:ℝ) := by linarith
  have hk': (K:ℝ) < 2*p := by exact_mod_cast hk
  have hpk': (p:ℝ) ≤ K := by exact_mod_cast hpk
  have hK: 0 < (K:ℝ) := hp0.trans_le hpk'
  have hl := Real.log_nonneg hp'
  have hup: Real.log p*z.im ≤ 2 := calc
    _ ≤ Real.log p*|z.im| := mul_le_mul_of_nonneg_left (le_abs_self _) hl
    _ ≤ Real.log K*|z.im| :=
      mul_le_mul_of_nonneg_right (Real.log_le_log hp0 hpk') (abs_nonneg _)
    _ ≤ 2 := by rwa [mul_comm]
  rw [Complex.norm_natCast_cpow_of_pos hp,Real.rpow_def_of_pos hp0,sq,← Real.exp_add]
  norm_num [Complex.I_mul_re]
  calc
    _ ≤ Real.exp (4 - Real.log p) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 4/p := by rw [Real.exp_sub,Real.exp_log hp0]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hp0 hK]
      linarith only [mul_le_mul_of_nonneg_left hk'.le (Real.exp_pos 4).le]

private def plus (G: ℂ → ℂ) (z: ℂ) (n: ℕ) :=
  Complex.exp (Complex.I*SM23.th G z)*(n:ℂ)^(-1/2-Complex.I*z)
private def minus (G: ℂ → ℂ) (z: ℂ) (n: ℕ) :=
  Complex.exp (-Complex.I*SM23.th G z)*conj ((n:ℂ)^(-1/2-Complex.I*star z))

private def wave (a b: ℂ) (s: ℤ) (t: ℝ) :=
  if s = 1 then a*ZI.e t else b*ZI.e (-t)

private lemma wave_shift (a b: ℂ) (s: ℤ) (hs: |s| ≤ 1) (hne: s ≠ 0) (t u: ℝ) :
    let h := fun v => a*ZI.e v+b*ZI.e (-v)
    h (t+(s:ℝ)*u) - h t =
      wave a b s t*ZI.e u+wave a b (-s) t*ZI.e (-u) - wave a b s t - wave a b (-s) t := by
  have := abs_le.mp hs
  rcases (by omega: s = 1 ∨ s = -1) with rfl|rfl <;>
    norm_num [wave, neg_add, ZI.e_add] <;> ring

private def amp {ι: Type} (s: Finset ι) (a b: ι → ℂ) (σ: ι → ℤ) (x: ι → ℝ) :=
  ∑ p ∈ s, wave (a p) (b p) (σ p) (x p)

private lemma amp_est {ι: Type} [Fintype ι] (s: Finset ι) (a b: ι → ℂ)
    (σ: ι → ℤ) (M: ℝ) (K: ℕ) (hM: 0 < M)
    (ha: ∀ p ∈ s, ‖a p‖^2 ≤ M/K) (hb: ∀ p ∈ s, ‖b p‖^2 ≤ M/K) :
    Continuous (amp s a b σ) ∧
    (∀ x y, (∀ p ∈ s, x p = y p) → amp s a b σ x = amp s a b σ y) ∧
    (∫ x in cube ι, ‖amp s a b σ x‖) ≤ Real.sqrt M*Real.sqrt ((s.card:ℝ)/K) := by
  let f := fun p => wave (a p) (b p) (σ p)
  have hcont (p: ι) (_: p ∈ s): Continuous (f p) := by
    unfold f wave
    by_cases h: σ p = 1
    · simp only [h,↓reduceIte]; unfold ZI.e; fun_prop
    · simp only [h,↓reduceIte]; unfold ZI.e; fun_prop
  refine ⟨continuous_finsetSum s (fun p hp => (hcont p hp).comp (continuous_apply p)),?_,
    L1 s f M K hcont ?_ ?_ hM⟩
  · intro x y h
    exact Finset.sum_congr rfl fun p hp => congrArg (f p) (h p hp)
  · intro p hp
    by_cases h: σ p = 1 <;> simp [f,wave,h,integral_const_mul,e_int,e_int']
  · intro p hp u
    by_cases h: σ p = 1
    · simpa [f,wave,h,norm_mul] using ha p hp
    · simpa [f,wave,h,norm_mul] using hb p hp

private def base {K: ℕ} (n: ℕ) (x: Fin (K+1) → ℝ) :=
  Mesh12.e (∑ p: Fin (K+1), (n.factorization p.val:ℝ) *
    (if K < p.val^2 then 2*Real.pi*x p else 0))

private def term {K: ℕ} (G: ℂ → ℂ) (z: ℂ) (n: ℕ) (x: Fin (K+1) → ℝ) :=
  plus G z n*base n x+minus G z n*conj (base n x)

private lemma Y_sum {K: ℕ} (G: ℂ → ℂ) (z: ℂ) (x: Fin (K+1) → ℝ) :
    Y G K x z = SM23.Rr K z+∑ n ∈ Finset.Icc 1 K, term G z n x := by
  simp only [Y,F,term,base,plus,minus,star_sum,star_mul',Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_assoc]
  congr 2 <;> apply Finset.sum_congr rfl <;> intro n hn
  · ring
  · simp only [Complex.star_def]; ring

-- The top-prime split uses the same support observation as Zi03.Decomp, now
-- preserving both exponentials and the complex value of the sum.
private lemma term_prime {K: ℕ} (G: ℂ → ℂ) (z: ℂ) (p: Fin (K+1))
    (hp: p.val.Prime) (ht: K < 2*p.val) (x: Fin (K+1) → ℝ) :
    term G z p.val x = plus G z p.val*ZI.e (x p)+minus G z p.val*ZI.e (-(x p)) := by
  have hK: K < p.val^2 := by nlinarith [hp.two_le]
  have hx: base p.val x = ZI.e (x p) := by
    unfold base
    rw [Finset.sum_eq_single p]
    · simp [hp.factorization_self,hK]
      rfl
    · intro q _ hne
      have hne': q.val ≠ p.val := fun h => hne (Fin.ext h)
      simp [hp.factorization,Finsupp.single_eq_of_ne hne']
    · simp
  rw [term,hx,e_neg]

private lemma shift {K: ℕ} (G: ℂ → ℂ) (z: ℂ) (σ: Fin (K+1) → ℤ)
    (hs: ∀ p, |σ p| ≤ 1) (S: Finset (Fin (K+1))) (hS: ∀ p, p ∈ S ↔ σ p ≠ 0)
    (ht: ∀ p ∈ S, p.val.Prime ∧ K < 2*p.val) (x: Fin (K+1) → ℝ) (u: ℝ) :
    let b := amp S (fun p => plus G z p.val) (fun p => minus G z p.val) σ x
    let c := amp S (fun p => plus G z p.val) (fun p => minus G z p.val) (-σ) x
    Y G K (fun p => x p+(σ p:ℝ)*u) z = Y G K x z - b - c+b*ZI.e u+c*ZI.e (-u) := by
  intro b c
  let y := fun p => x p+(σ p:ℝ)*u
  have hsub: S.image Fin.val ⊆ Finset.Icc 1 K := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨(ht p hp).1.pos,Nat.le_of_lt_succ p.isLt⟩
  have hzero (n: ℕ) (hn: n ∈ Finset.Icc 1 K) (hne: n ∉ S.image Fin.val) :
      term G z n y - term G z n x = 0 := by
    have hy: base n y = base n x := by
      apply congrArg Mesh12.e
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp: p ∈ S
      · have hd: ¬p.val ∣ n := by
          obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
          have hlt := (ht p hp).2
          rintro ⟨m,hm⟩
          have hne': n ≠ p.val := fun h => hne (Finset.mem_image.mpr ⟨p,hp,h.symm⟩)
          have h₀: m ≠ 0 := by rintro rfl; simp at hm; omega
          have h₁: m ≠ 1 := by rintro rfl; simp at hm; omega
          have hm': 2*p.val ≤ n := by
            rw [hm,mul_comm 2]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        simp [Nat.factorization_eq_zero_of_not_dvd hd]
      · have hσ: σ p = 0 := by by_contra h; exact hp ((hS _).mpr h)
        simp [y,hσ]
    simp only [term,hy,sub_self]
  have he: Y G K y z - Y G K x z = b*ZI.e u+c*ZI.e (-u) - b - c := by
    rw [Y_sum,Y_sum,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← Finset.sum_subset hsub hzero,
      Finset.sum_image (Fin.val_injective.injOn)]
    simp only [b,c,amp,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [term_prime G z p (ht p hp).1 (ht p hp).2,term_prime G z p (ht p hp).1 (ht p hp).2]
    exact wave_shift _ _ (σ p) (hs p) ((hS p).mp hp) (x p) u
  change Y G K y z = _
  rw [sub_eq_iff_eq_add.mp he]
  ring

theorem top (A: ℝ) (hA: 0 < A) :
    ∃ C: ℝ, 0 < C ∧ ∀ (K: ℕ), 100 ≤ K → ∀ (G: ℂ → ℂ) (z: ℂ),
    |z.im| * Real.log K ≤ 2 →
    ‖Complex.exp (Complex.I*SM23.th G z)‖ ≤ A →
    ‖Complex.exp (-Complex.I*SM23.th G z)‖ ≤ A →
    ∀ (σ: Fin (K+1) → ℤ), (∀ p, |σ p| ≤ 1) →
    let S := Finset.univ.filter (fun p => σ p ≠ 0)
    (∀ p ∈ S, p.val.Prime ∧ K < 2*p.val) →
    ∃ b c: (Fin (K+1) → ℝ) → ℂ, Continuous b ∧ Continuous c ∧
    (∀ x y, (∀ p ∈ S, x p = y p) → b x = b y ∧ c x = c y) ∧
    (∀ x (u: ℝ), Y G K (fun p => x p+(σ p:ℝ)*u) z =
      Y G K x z - b x - c x+b x*ZI.e u+c x*ZI.e (-u)) ∧
    (∫ x in cube (Fin (K+1)), (‖b x‖+‖c x‖)) ≤ C*Real.sqrt ((S.card:ℝ)/K) := by
  let M := A^2*(2*Real.exp 4)
  have hM: 0 < M := by unfold M; positivity
  refine ⟨2*Real.sqrt M,by positivity,?_⟩
  intro K _ G z hz hp hm σ hs S ht
  let a := fun p: Fin (K+1) => plus G z p.val
  let d := fun p: Fin (K+1) => minus G z p.val
  have ha (p: Fin (K+1)) (h: p ∈ S): ‖a p‖^2 ≤ M/K := by
    unfold a plus
    rw [norm_mul,mul_pow]
    unfold M
    rw [mul_div_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 2)
      (cpow_bound (ht p h).1.pos (Nat.le_of_lt_succ p.isLt) (ht p h).2 z hz)
      (sq_nonneg _) (sq_nonneg _)
  have hd (p: Fin (K+1)) (h: p ∈ S): ‖d p‖^2 ≤ M/K := by
    have hz': |(star z).im| * Real.log K ≤ 2 := by simpa using hz
    unfold d minus
    rw [norm_mul,RCLike.norm_conj,mul_pow]
    unfold M
    rw [mul_div_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm 2)
      (cpow_bound (ht p h).1.pos (Nat.le_of_lt_succ p.isLt) (ht p h).2 (star z) hz')
      (sq_nonneg _) (sq_nonneg _)
  obtain ⟨hb,hb',hb''⟩ := amp_est S a d σ M K hM ha hd
  obtain ⟨hc,hc',hc''⟩ := amp_est S a d (-σ) M K hM ha hd
  refine ⟨_,_,hb,hc,fun x y h => ⟨hb' x y h,hc' x y h⟩,
    shift G z σ hs S (fun p => by simp [S]) ht,?_⟩
  rw [cube,integral_add (hb.norm.continuousOn.integrableOn_compact isCompact_Icc)
    (hc.norm.continuousOn.integrableOn_compact isCompact_Icc)]
  exact (add_le_add hb'' hc'').trans (by right; ring)

end ZITop
end
end

section
open MeasureTheory Set Real
noncomputable section
namespace ZICircle

private lemma chord (x y: ℝ) (h: |x-y| ≤ 1/2) :
    4*|x-y| ≤ ‖ZI.e x-ZI.e y‖ := by
  have eq: ZI.e x-ZI.e y = (ZI.e (x-y)-1)*ZI.e y := by
    rw [sub_mul,← ZI.e_add,sub_add_cancel,one_mul]
  rw [eq,norm_mul,ZI.e_norm,mul_one,ZI.e,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num: (0:ℝ) < 2)]
  have h₁: |2*π*(x-y)/2| = π/2*(2*|x-y|) := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity: 0 < 2*π),abs_of_pos (by norm_num: (0:ℝ) < 2)]
    ring
  have h₂: |2*π*(x-y)/2| ≤ π := by
    rw [h₁]
    nlinarith [pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi h₂,h₁]
  linarith [Real.le_sin_mul (by positivity: 0 ≤ 2*|x-y|) (by linarith)]

private def root (z: ℂ) (x: ℝ) := 1-z*ZI.e x

private lemma interval (z: ℂ) (s l r: ℝ) (hs: 0 < s) (hlr: r-l ≤ 1/2) :
    volume.real ({x | ‖root z x‖ ≤ s} ∩ Icc l r) ≤ s := by
  let S := {x | ‖root z x‖ ≤ s} ∩ Icc l r
  change volume.real S ≤ s
  rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,measureReal_empty]
    exact hs.le
  have sub: S ⊆ Icc (x-s/2) (x+s/2) := by
    intro y hy
    obtain ⟨hx,hxl,hxr⟩ := hx
    obtain ⟨hy,hyl,hyr⟩ := hy
    change ‖root z x‖ ≤ s at hx
    change ‖root z y‖ ≤ s at hy
    have h := chord x y (abs_le.mpr ⟨by linarith,by linarith⟩)
    have eq: ZI.e x - ZI.e y = root z y*ZI.e x - root z x*ZI.e y := by
      unfold root
      ring
    have hd := norm_sub_le (root z y*ZI.e x) (root z x*ZI.e y)
    rw [← eq,norm_mul,norm_mul,ZI.e_norm,ZI.e_norm,mul_one,mul_one] at hd
    have hxy: |x-y| ≤ s/2 := by linarith
    obtain ⟨g,g'⟩ := abs_le.mp hxy
    exact ⟨by linarith,by linarith⟩
  refine (measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith

private lemma small (z: ℂ) (s: ℝ) (hs: 0 < s) :
    (volume.restrict (Icc (0:ℝ) 1)).real {x | ‖root z x‖ ≤ s} ≤ 2*s := by
  rw [measureReal_restrict_apply' measurableSet_Icc]
  let S := {x | ‖root z x‖ ≤ s}
  have eq: S ∩ Icc 0 1 = S ∩ Icc 0 (1/2) ∪ S ∩ Icc (1/2) 1 := by
    rw [← inter_union_distrib_left,Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [eq,two_mul]
  exact (measureReal_union_le _ _).trans
    (add_le_add (interval z s 0 (1/2) hs (by norm_num)) (interval z s (1/2) 1 hs (by norm_num)))

private lemma close_root (z: ℂ) (hz: ‖z‖ ≤ 1) (h: ℝ) (hh: 0 < h) (x: ℝ) :
    ‖root (z*ZI.e h) x - root z x‖ ≤ 8*h := by
  have hb: ‖ZI.e h-1‖ ≤ 8*h := by
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    nlinarith [pi_le_four]
  rw [show root (z*ZI.e h) x - root z x = -(z*(ZI.e h-1)*ZI.e x) by unfold root;ring,
    norm_neg,norm_mul,norm_mul,ZI.e_norm,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hb

private def modRoot (h: ℝ) (z: ℂ) (x: ℝ) :=
  |log ‖root (z*ZI.e h) x‖ - log ‖root z x‖|

private lemma shift (z: ℂ) (h t: ℝ): root z (t+h) = root (z*ZI.e h) t := by
  unfold root
  rw [add_comm,ZI.e_add,mul_assoc]

private lemma compare (a b c: ℂ) (D: ℝ) (r s: ℂ) (h: ℝ)
    (hD: 0 < D) (he: ∀ t: ℝ, ‖a+b*ZI.e t+c*ZI.e (-t)‖ =
      D*‖1-r*ZI.e t‖*‖1-s*ZI.e t‖) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
      |ZI.form a b c (t+h) - ZI.form a b c t| ≤ modRoot h r t+modRoot h s t := by
  have l (t: ℝ) (hr: root r t ≠ 0) (hs: root s t ≠ 0) :
      ZI.form a b c t = log D+log ‖root r t‖+log ‖root s t‖ := by
    unfold ZI.form
    rw [he]
    change log (D*‖root r t‖*‖root s t‖) = _
    rw [Real.log_mul (mul_ne_zero hD.ne' (norm_ne_zero_iff.mpr hr)) (norm_ne_zero_iff.mpr hs),
        Real.log_mul hD.ne' (norm_ne_zero_iff.mpr hr)]
  filter_upwards [ZI.neL r,ZI.neL s,ZI.neL (r*ZI.e h),ZI.neL (s*ZI.e h)] with t hr hs hr' hs'
  rw [l _ (by rw [shift];exact hr') (by rw [shift];exact hs'),l t hr hs,shift,shift]
  unfold modRoot
  rw [show log D+log ‖root (r*ZI.e h) t‖+log ‖root (s*ZI.e h) t‖ -
        (log D+log ‖root r t‖+log ‖root s t‖) =
      (log ‖root (r*ZI.e h) t‖ - log ‖root r t‖) +
        (log ‖root (s*ZI.e h) t‖ - log ‖root s t‖) by ring]
  exact abs_add_le _ _

private lemma dominate {d f: ℝ → ℝ} (hd: Measurable d) (hp: ∀ x, 0 ≤ d x)
    (hf: IntegrableOn f (Icc (0:ℝ) 1))
    (hle: ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), d x ≤ f x) :
    IntegrableOn d (Icc (0:ℝ) 1) ∧ (∫ x in Icc (0:ℝ) 1, d x) ≤ ∫ x in Icc (0:ℝ) 1, f x := by
  have hdi := Integrable.mono_nonneg hf hd.aestronglyMeasurable
    (Filter.Eventually.of_forall hp) hle
  exact ⟨hdi,integral_mono_ae hdi hf hle⟩

private lemma combine (C h: ℝ) (hC: 0 < C) (hh: 0 < h) (hl: 1/2 ≤ log (2/h))
    (d f g: ℝ → ℝ) (hd: Measurable d) (hp: ∀ x, 0 ≤ d x)
    (hle: ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), d x ≤ f x+g x)
    (hf: IntegrableOn f (Icc (0:ℝ) 1)) (hg: IntegrableOn g (Icc (0:ℝ) 1))
    (hf2: IntegrableOn (fun t => f t^2) (Icc (0:ℝ) 1))
    (hg2: IntegrableOn (fun t => g t^2) (Icc (0:ℝ) 1))
    (hf₁: (∫ x in Icc (0:ℝ) 1, f x) ≤ C*(2*(8*h)*log (2/h)+h))
    (hg₁: (∫ x in Icc (0:ℝ) 1, g x) ≤ C*(2*(8*h)*log (2/h)+h))
    (hf₂: (∫ x in Icc (0:ℝ) 1, f x^2) ≤ C*2*(8*h))
    (hg₂: (∫ x in Icc (0:ℝ) 1, g x^2) ≤ C*2*(8*h)) :
    IntegrableOn d (Icc (0:ℝ) 1) ∧ IntegrableOn (fun t => (d t)^2) (Icc (0:ℝ) 1) ∧
    (∫ t in Icc (0:ℝ) 1, d t) ≤ 64*C*h*log (2/h) ∧
    (∫ t in Icc (0:ℝ) 1, (d t)^2) ≤ 64*C*h := by
  obtain ⟨hd',h₁⟩ := dominate (f := fun x => f x+g x) hd hp (Integrable.add hf hg) hle
  have hle': ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), d x^2 ≤ 2*(f x^2+g x^2) := by
    filter_upwards [hle] with x hx
    exact (pow_le_pow_left₀ (hp x) hx 2).trans (by nlinarith [sq_nonneg (f x - g x)])
  obtain ⟨hd'',h₂⟩ := dominate (d := fun x => d x^2) (f := fun x => 2*(f x^2+g x^2))
    (hd.pow_const 2) (fun x => sq_nonneg _)
    (by simpa only [IntegrableOn,Pi.add_apply] using (Integrable.add hf2 hg2).const_mul (2:ℝ)) hle'
  refine ⟨hd',hd'',?_,?_⟩
  · rw [integral_add hf hg] at h₁
    linarith only [h₁,hf₁,hg₁,mul_le_mul_of_nonneg_left hl (mul_pos hC hh).le, mul_pos hC hh]
  rw [integral_const_mul,integral_add hf2 hg2] at h₂
  linarith only [h₂,hf₂,hg₂]

theorem diff
    (hlog: ∃ C: ℝ, 0<C ∧ ∀ (F G: ℝ → ℂ) (M r d: ℝ), 0<M → 0≤r → 0<d → d≤1 →
      Measurable F → Measurable G → (∀ x, ‖F x-G x‖ ≤ r) →
      (∀ s: ℝ, 0<s → (volume.restrict (Icc (0:ℝ) 1)).real {x | ‖F x‖ ≤ s} ≤ M*s) →
      (∀ s: ℝ, 0<s → (volume.restrict (Icc (0:ℝ) 1)).real {x | ‖G x‖ ≤ s} ≤ M*s) →
      let D := fun x => |log ‖F x‖-log ‖G x‖|
      IntegrableOn D (Icc (0:ℝ) 1) ∧ IntegrableOn (fun x => D x^2) (Icc (0:ℝ) 1) ∧
      (∫ x in Icc (0:ℝ) 1, D x) ≤ C*(M*r*log (2/d)+d) ∧
      (∫ x in Icc (0:ℝ) 1, D x^2) ≤ C*M*r) :
    ∃ C: ℝ, 0 < C ∧ ∀ (a b c: ℂ) (h: ℝ), 0 < h → h ≤ 1/2 →
      let f := fun t => Real.log ‖a+b*ZI.e t+c*ZI.e (-t)‖
      let d := fun t => |f (t+h) - f t|
      IntegrableOn d (Icc (0:ℝ) 1) ∧ IntegrableOn (fun t => (d t)^2) (Icc (0:ℝ) 1) ∧
      (∫ t in Icc (0:ℝ) 1, d t) ≤ C*h*Real.log (2/h) ∧
      (∫ t in Icc (0:ℝ) 1, (d t)^2) ≤ C*h := by
  obtain ⟨C,hC,hlog⟩ := hlog
  refine ⟨64*C,by positivity,?_⟩
  intro a b c h hh hh'
  have hl: 1/2 ≤ log (2/h) := by
    have htwo: (2:ℝ) ≤ 2/h := (le_div_iff₀ hh).mpr (by linarith)
    exact (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) htwo)
  by_cases hc: 0 < ‖a‖+‖b‖+‖c‖
  · obtain ⟨D,r,s,hD,hr,hs,he,_⟩ := ZI.decompose a b c hc
    have m (z: ℂ): Measurable (root z) :=
      (continuous_const.sub (continuous_const.mul ZI.e_cont)).measurable
    have one (z: ℂ) (hz: ‖z‖ ≤ 1) :=
      hlog (root (z*ZI.e h)) (root z) 2 (8*h) h (by norm_num) (by positivity)
        hh (by linarith) (m _) (m _) (close_root z hz h hh) (small _) (small _)
    obtain ⟨hr1,hr2,hr₁,hr₂⟩ := one r hr
    obtain ⟨hs1,hs2,hs₁,hs₂⟩ := one s hs
    have mform: Measurable (ZI.form a b c) := by
      have me := ZI.e_cont.measurable
      unfold ZI.form
      fun_prop
    exact combine C h hC hh hl (fun t => |ZI.form a b c (t+h)-ZI.form a b c t|)
      (modRoot h r) (modRoot h s)
      ((mform.comp (measurable_id.add_const h)).sub mform).abs (fun _ => abs_nonneg _)
      (compare a b c D r s h hD he) hr1 hs1 hr2 hs2 hr₁ hs₁ hr₂ hs₂
  have ha: a = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
  have hb: b = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
  have hc': c = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c])
  have hp: 0 < log (2/h) := by linarith
  simp [ha,hb,hc']
  constructor <;> positivity

end ZICircle
end
end

section
noncomputable section
namespace ZICube
open Mesh12 MeasureTheory Set Real
open Dyadic

private theorem add_rep {d: ℕ} (x y: Rn d): πT (x+y) = πT x+πT y := by
  funext p
  change ((x p+y p: ℝ): UnitAddCircle) = (x p: UnitAddCircle)+(y p: UnitAddCircle)
  rw [QuotientAddGroup.mk_add]

private theorem root_exp (n: ℕ) (x y: ℝ) (h: (x: UnitAddCircle) = (y: UnitAddCircle)) :
    e (n*(2*π*x)) = e (n*(2*π*y)) := by
  have hper: Function.Periodic (fun t: ℝ => e (n*(2*π*t))) 1 := by
    intro t
    simp only [e]
    have he: Complex.I*((n*(2*π*(t+1)): ℝ): ℂ) =
        Complex.I*((n*(2*π*t): ℝ): ℂ)+(n:ℂ)*(2*(π:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [he,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I]
    ring
  exact congrArg hper.lift h

private theorem Y_rep {K: ℕ} {G: ℂ → ℂ} {x y: Rn (K+1)} (h: πT x = πT y) :
    Y G K x = Y G K y := by
  have he: F K x = F K y := by
    funext z
    apply Finset.sum_congr rfl
    intro n _
    refine congrArg (fun u: ℂ => u*(n:ℂ)^(-1/2-Complex.I*z)) ?_
    simp only [e,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp: K < p.val^2
    · simp only [ite_eq_left hp]
      exact root_exp _ _ _ (congrFun h p)
    simp only [ite_eq_right hp]
  funext z
  simp only [Y,he]

private lemma transport {d: ℕ} (g: Rn d → ℝ)
    (hg: ∀ x y, πT x = πT y → g x = g y) (v: Rn d) :
    ((∫ x in cube (Fin d), g (x+v)) = ∫ x in cube (Fin d), g x) ∧
    (IntegrableOn (fun x => g (x+v)) (cube (Fin d)) ↔ IntegrableOn g (cube (Fin d))) := by
  letI := Dyadic.dyCircle
  letI := Dyadic.dyHaar
  letI := Dyadic.dyProb
  let f: Tor d → ℝ := g ∘ rep
  have eq (t: Tor d): g (rep t+v) = f (t+πT v) := by
    apply hg
    rw [add_rep,rep_eq,rep_eq]
  constructor
  · change (∫ x in B d, g (x+v)) = ∫ x in B d, g x
    rw [← rep_int,← rep_int]
    simp only [eq]
    exact integral_add_right_eq_self f _
  · change Integrable (fun x => g (x+v)) (volume.restrict (B d)) ↔
        Integrable g (volume.restrict (B d))
    rw [← rep_mp.integrable_comp_emb rep_embed,← rep_mp.integrable_comp_emb rep_embed]
    simp only [Function.comp_def,eq]
    exact (measurePreserving_add_right volume (πT v)).integrable_comp_emb
      (MeasurableEquiv.addRight (πT v)).measurableEmbedding (g := f)

theorem shift {K: ℕ} {G: ℂ → ℂ} (σ: Fin (K+1) → ℤ) (h: ℝ) (F: (ℂ → ℂ) → ℝ) :
    (∫ x in cube (Fin (K+1)), F (Y G K (fun p => x p+(σ p:ℝ)*h))) =
      ∫ x in cube (Fin (K+1)), F (Y G K x) :=
  (transport (fun x => F (Y G K x)) (fun _ _ h => congrArg F (Y_rep h))
    (fun p => (σ p:ℝ)*h)).1

private lemma average {d: ℕ} (g: Rn d → ℝ) (mg: Measurable g) (gp: ∀ x, 0 ≤ g x)
    (hg: ∀ x y, πT x = πT y → g x = g y) (v: ℝ → Rn d) (mv: Continuous v) (A: ℝ)
    (h: ∀ x, IntegrableOn (fun t => g (x+v t)) unitSeg ∧
      (∫ t in unitSeg, g (x+v t)) ≤ A) :
    IntegrableOn g (cube (Fin d)) ∧ (∫ x in cube (Fin d), g x) ≤ A := by
  let μ := cubeMeasure (Fin d)
  let ν := unitMeasure
  have pm: IsProbabilityMeasure μ := by
    constructor
    simp [μ,cubeMeasure,cube,Real.volume_Icc_pi]
  have pn: IsProbabilityMeasure ν := by
    constructor
    simp [ν,unitMeasure,unitSeg,Real.volume_Icc]
  let f := fun q: Rn d × ℝ => g (q.1+v q.2)
  have mf: Measurable f :=
    mg.comp (measurable_fst.add (mv.measurable.comp measurable_snd))
  have fp (x: Rn d) (t: ℝ): 0 ≤ f (x,t) := gp _
  have int: Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun x => (h x).1),?_⟩
    apply (integrable_const A).mono' mf.norm.aestronglyMeasurable.integral_prod_right'
    apply Filter.Eventually.of_forall
    intro x
    have hp: 0 ≤ ∫ t, f (x,t) ∂ν := integral_nonneg (fp x)
    simp only [Real.norm_eq_abs,abs_of_nonneg (fp x _),abs_of_nonneg hp]
    exact (h x).2
  obtain ⟨t,ht⟩ := int.prod_left_ae.exists
  refine ⟨(transport g hg (v t)).2.mp ht,?_⟩
  have id: (∫ q, f q ∂μ.prod ν) = ∫ x, g x ∂μ := by
    rw [integral_prod_symm _ int]
    have eq (u: ℝ): (∫ x, f (x,u) ∂μ) = ∫ x, g x ∂μ := (transport g hg (v u)).1
    simp only [eq,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ x, g x ∂μ) ≤ A
  rw [← id,integral_prod _ int]
  refine (integral_mono int.integral_prod_left (integrable_const A) (fun x => (h x).2)).trans ?_
  simp [integral_const,measureReal_def]

theorem large (hcircle :
    ∃ C: ℝ, 0 < C ∧ ∀ (a b c: ℂ) (h: ℝ), 0 < h → h ≤ 1/2 →
      let f := fun t => Real.log ‖a+b*ZI.e t+c*ZI.e (-t)‖
      let d := fun t => |f (t+h) - f t|
      IntegrableOn d (Icc (0:ℝ) 1) ∧ IntegrableOn (fun t => (d t)^2) (Icc (0:ℝ) 1) ∧
      (∫ t in Icc (0:ℝ) 1, d t) ≤ C*h*Real.log (2/h) ∧
      (∫ t in Icc (0:ℝ) 1, (d t)^2) ≤ C*h) :
    ∃ C: ℝ, 0 < C ∧ ∀ (K: ℕ) (G: ℂ → ℂ) (z: ℂ), Continuous (fun x => Y G K x z) →
      ∀ (σ: Fin (K+1) → ℤ), (∀ p, |σ p| ≤ 1) → ∀ h: ℝ, 0 < h → h ≤ 1/2 →
      let d := fun x => |log ‖Y G K (fun p => x p+(σ p:ℝ)*h) z‖ - log ‖Y G K x z‖|
      let B := cube (Fin (K+1))
      IntegrableOn d B ∧ IntegrableOn (fun x => d x^2) B ∧
      (∫ x in B, d x) ≤ C*h*Real.log (2/h) ∧ (∫ x in B, d x^2) ≤ C*h := by
  obtain ⟨C,hC,circle⟩ := hcircle
  refine ⟨C,hC,?_⟩
  intro K G z hy σ hs h hh hh'
  let v: ℝ → Rn (K+1) := fun t p => (σ p:ℝ)*t
  have mv: Continuous v := continuous_pi (fun p => continuous_const.mul continuous_id)
  have va (t: ℝ): v t+v h = v (t+h) := by
    funext i
    exact (mul_add (σ i:ℝ) t h).symm
  let d := fun x: Rn (K+1) => |log ‖Y G K (x+v h) z‖ - log ‖Y G K x z‖|
  have md: Measurable d := by
    have m := hy.measurable.norm.log
    exact ((m.comp (measurable_id.add_const (v h))).sub m).abs
  have hd (x y: Rn (K+1)) (e: πT x = πT y): d x = d y := by
    have e': πT (x+v h) = πT (y+v h) := by rw [add_rep,add_rep,e]
    unfold d
    rw [Y_rep e',Y_rep e]
  have line (x: Rn (K+1)) :
      IntegrableOn (fun t => d (x+v t)) unitSeg ∧
      IntegrableOn (fun t => d (x+v t)^2) unitSeg ∧
      (∫ t in unitSeg, d (x+v t)) ≤ C*h*log (2/h) ∧
      (∫ t in unitSeg, d (x+v t)^2) ≤ C*h := by
    obtain ⟨a,b,c,eq⟩ := ZIArc.arc K G σ hs x z
    have he (u: ℝ): Y G K (x+v u) z = a+b*ZI.e u+c*ZI.e (-u) := eq u
    have de (t: ℝ): d (x+v t) =
        |log ‖a+b*ZI.e (t+h)+c*ZI.e (-(t+h))‖ - log ‖a+b*ZI.e t+c*ZI.e (-t)‖| := by
      unfold d
      rw [show x+v t+v h = x+v (t+h) from (add_assoc x (v t) (v h)).trans
        (congrArg (fun y => x+y) (va t)),he,he]
    simp only [de]
    exact circle a b c h hh hh'
  obtain ⟨hi,h₁⟩ := average d md (fun _ => abs_nonneg _) hd v mv (C*h*log (2/h))
    (fun x => ⟨(line x).1,(line x).2.2.1⟩)
  obtain ⟨hi',h₂⟩ := average (fun x => d x^2) (md.pow_const 2) (fun _ => sq_nonneg _)
    (fun x y e => congrArg (fun r: ℝ => r^2) (hd x y e)) v mv (C*h)
    (fun x => ⟨(line x).2.1,(line x).2.2.2⟩)
  exact ⟨hi,hi',h₁,h₂⟩

end ZICube
end
end

section
namespace ZIWeak
open Set MeasureTheory Real Mesh12

private theorem decay (a b c: ℂ) (m: ℕ) (hm: 1 ≤ m)
    (h: 2*(‖b‖+‖c‖) ≤ ‖a‖) (ha: 0 < ‖a‖) :
    (m:ℝ)*‖∫ u in Icc (0:ℝ) 1,
      (log ‖a+b*ZI.e u+c*ZI.e (-u)‖:ℂ)*ZIFlow.wave m u‖ ≤
      2*(‖b‖+‖c‖)/‖a‖ := by
  have hw (u: ℝ): ZIFlow.wave m u = ZI.e (-(m:ℝ)*u) := by
    unfold ZIFlow.wave ZI.e
    rw [show -2*π*(m:ℝ)*u = 2*π*(-(m:ℝ)*u) by ring]
  simp_rw [hw]
  exact ((Conjectures.TriangleLogSaving.Zi01.1 a b c m hm (by positivity)).2.2 h).trans
    (pow_le_of_le_one (by positivity) ((div_le_one ha).mpr h) (by omega))

theorem fourier :
    ∃ C: ℝ, 0 < C ∧ ∀ {ι: Type} [Fintype ι] [DecidableEq ι] (P: Finset ι)
    (F b c: (ι → ℝ) → ℂ) (M A: ℝ), 0 < M → 0 ≤ A →
    Continuous F → Continuous b → Continuous c →
    (∀ x y, (∀ p, p ∉ P → x p = y p) → b x = b y ∧ c x = c y) →
    (∫ x in cube ι, ‖b x‖+‖c x‖) ≤ A →
    (∀ (x: ι → ℝ) (a: ℂ) (s: ℝ), 0 < s →
      (volume.restrict (cube ι)).real {y | ‖F (fun p => if p ∈ P then y p else x p)+a‖ ≤ s}
        ≤ M*s) →
    ∀ m: ℕ, 1 ≤ m →
    let H := fun (x: ι → ℝ) => (m:ℝ)*‖∫ u in Icc (0:ℝ) 1,
      (log ‖F x - b x - c x+b x*ZI.e u+c x*ZI.e (-u)‖:ℂ)*ZIFlow.wave m u‖
    IntegrableOn (fun x => H x^2) (cube ι) ∧
    (∫ x in cube ι, H x^2) ≤ C*M*A := by
  obtain ⟨C,hC,moment⟩ := ZIProb.logMoments
  refine ⟨C,hC,?_⟩
  intro ι _ _ P F b c M A hM _ hF hb hc hbc hA hball m hm H
  let: IsProbabilityMeasure (volume.restrict (cube ι)) := ZIMix.probability ι
  have hmeas: Measurable (fun x => H x^2) := by
    let f := fun t: (ι → ℝ) × ℝ =>
      F t.1 - b t.1 - c t.1+b t.1*ZI.e t.2+c t.1*ZI.e (-t.2)
    have hf: Continuous f := by unfold f ZI.e; fun_prop
    have hw: Continuous (fun t: (ι → ℝ) × ℝ => ZIFlow.wave m t.2) := by
      unfold ZIFlow.wave; fun_prop
    have hu := ((Complex.continuous_ofReal.measurable.comp hf.measurable.norm.log).mul
      hw.measurable).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc (0:ℝ) 1))
    exact (measurable_const.mul hu.measurable.norm).pow_const 2
  have hp (x): 0 ≤ H x := by unfold H; positivity
  have h1 (x): H x^2 ≤ 1 := by
    have h: H x ≤ 1 := ZIFlow.point _ m hm
      ⟨F x - b x - c x,b x,c x,fun _ => rfl⟩
    exact (pow_le_of_le_one (hp x) h two_ne_zero).trans h
  let g := fun x => C*M*(‖b x‖+‖c x‖)
  have hg: IntegrableOn g (cube ι) :=
    ((hb.norm.add hc.norm).const_mul (C*M)).continuousOn.integrableOn_compact isCompact_Icc
  have hfiber (x: ι → ℝ) :
      let f := fun y: ι → ℝ => H (fun i => if i ∈ P then y i else x i)^2
      IntegrableOn f (cube ι) ∧ (∫ y in cube ι, f y) ≤ g x := by
    intro f
    let T := fun (y: ι → ℝ) i => if i ∈ P then y i else x i
    have ht: Continuous T := by
      refine continuous_pi fun i => ?_
      by_cases hi: i ∈ P
      · simp only [T,ite_eq_left hi]
        exact continuous_apply i
      · simp only [T,ite_eq_right hi]
        exact continuous_const
    have hi: IntegrableOn f (cube ι) := by
      refine (integrable_const (μ := volume.restrict (cube ι)) (1:ℝ)).mono'
        (hmeas.comp ht.measurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h1 (T y)
    let a := fun y => F (T y)+(-b x - c x)
    let r := ‖b x‖+‖c x‖
    have hr: 0 ≤ r := by unfold r; positivity
    have ha: AEMeasurable a (volume.restrict (cube ι)) :=
      ((hF.comp ht).add continuous_const).aemeasurable
    have h := moment (volume.restrict (cube ι)) a a M r 1 hM hr one_pos le_rfl ha ha
      (fun _ => by simpa only [sub_self,norm_zero] using hr) (hball x _) (hball x _)
    refine ⟨hi,h.2.2.1 f hi (fun y => h1 (T y)) ?_⟩
    intro y hl hpos
    have he := hbc x (T y) (fun i hn => by simp [T,hn])
    have heq: a y = F (T y) - b (T y) - c (T y) := by
      rw [← he.1,← he.2]
      unfold a
      ring
    have req: r = ‖b (T y)‖+‖c (T y)‖ := by rw [← he.1,← he.2]
    change H (T y)^2 ≤ _
    refine pow_le_pow_left₀ (hp (T y)) ?_ 2
    rw [heq] at hl hpos ⊢
    rw [req] at hl ⊢
    exact decay _ _ _ m hm hl hpos
  obtain ⟨hi,hle⟩ := ZIMix.mix P (fun x => H x^2) g hmeas (fun _ => sq_nonneg _) hg hfiber
  refine ⟨hi,hle.trans ?_⟩
  unfold g
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hA (by positivity)

end ZIWeak
end

section
namespace ZIHop
open Set MeasureTheory Real Mesh12

private theorem chord (h: ℝ): ‖ZI.e h - 1‖ ≤ 8*|h| := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity: 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _)

private theorem perturb (b c: ℂ) (h: ℝ) (hh: 0 < h) :
    ‖b*(ZI.e h - 1)+c*(ZI.e (-h) - 1)‖ ≤ (‖b‖+‖c‖)*(8*h) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  · simpa [abs_of_pos hh] using chord h
  · simpa [abs_of_pos hh] using chord (-h)

theorem small: ∃ C: ℝ, 0 < C ∧ ∀ {ι: Type} [Fintype ι] [DecidableEq ι] (P: Finset ι)
    (F b c: (ι → ℝ) → ℂ) (M A: ℝ), 0 < M → 0 ≤ A →
    Continuous F → Continuous b → Continuous c →
    (∀ x y, (∀ p, p ∉ P → x p = y p) → b x = b y ∧ c x = c y) →
    (∫ x in cube ι, ‖b x‖+‖c x‖) ≤ A →
    (∀ (x: ι → ℝ) (a: ℂ) (s: ℝ), 0 < s →
      (volume.restrict (cube ι)).real
        {y | ‖F (fun p => if p ∈ P then y p else x p)+a‖ ≤ s} ≤ M*s) →
    ∀ h d: ℝ, 0 < h → h ≤ 1/2 → 0 < d → d ≤ 1 →
    let D := fun x => |log ‖F x - b x - c x+b x*ZI.e h+c x*ZI.e (-h)‖ - log ‖F x‖|
    IntegrableOn D (cube ι) ∧ IntegrableOn (fun x => D x^2) (cube ι) ∧
    (∫ x in cube ι, D x) ≤ C*(M*A*h*log (2/d)+d) ∧
    (∫ x in cube ι, D x^2) ≤ C*M*A*h := by
  obtain ⟨C,hC,hlog⟩ := ZIProb.logMoments
  refine ⟨8*C,by positivity,?_⟩
  intro ι _ _ P F b c M A hM _ hF hb hc hbc hA hball h d hh _ hd hd1 D
  let := ZIMix.probability ι
  let T := fun x y: ι → ℝ => fun p => if p ∈ P then y p else x p
  let R := fun x => ‖b x‖+‖c x‖
  let a := fun x => b x*(ZI.e h - 1)+c x*(ZI.e (-h) - 1)
  let B₁ := fun x => (C*M*(8*h)*log (2/d))*R x+C*d
  let B₂ := fun x => (C*M*(8*h))*R x
  have hD: Measurable D := by
    unfold D
    fun_prop
  have hR: IntegrableOn R (cube ι) :=
    (hb.norm.add hc.norm).continuousOn.integrableOn_compact isCompact_Icc
  have hB₁: IntegrableOn B₁ (cube ι) :=
    (hR.integrable.const_mul (C*M*(8*h)*log (2/d))).add (integrable_const (C*d))
  have hB₂: IntegrableOn B₂ (cube ι) := hR.integrable.const_mul (C*M*(8*h))
  have hs (x: ι → ℝ) :
      IntegrableOn (fun y => D (T x y)) (cube ι) ∧
      IntegrableOn (fun y => D (T x y)^2) (cube ι) ∧
      (∫ y in cube ι, D (T x y)) ≤ B₁ x ∧
      (∫ y in cube ι, D (T x y)^2) ≤ B₂ x := by
    let f := fun y => F (T x y)
    have ht: Continuous (T x) := by
      apply continuous_pi
      intro i
      by_cases hi: i ∈ P
      · simp only [T,ite_eq_left hi]
        exact continuous_apply i
      · simp only [T,ite_eq_right hi]
        exact continuous_const
    have hf: Continuous f := hF.comp ht
    have eq (y): D (T x y) = |log ‖f y+a x‖ - log ‖f y‖| := by
      obtain ⟨h₁,h₂⟩ := hbc (T x y) x (fun p hp => by simp [T,hp])
      unfold D a f
      rw [h₁,h₂]
      ring_nf
    have hr: 0 ≤ R x*(8*h) := by unfold R; positivity
    have hp (y): ‖f y+a x - f y‖ ≤ R x*(8*h) := by
      rw [add_sub_cancel_left]
      exact perturb (b x) (c x) h hh
    have hfball (s: ℝ) (hs: 0 < s) :
        (volume.restrict (cube ι)).real {y | ‖f y‖ ≤ s} ≤ M*s := by
      simpa only [add_zero] using hball x 0 s hs
    obtain ⟨h₁,h₂,_,hi₁,hi₂⟩ := hlog (volume.restrict (cube ι))
      (fun y => f y+a x) f M _ d hM hr hd hd1
      (hf.add continuous_const).aemeasurable hf.aemeasurable hp (hball x (a x)) hfball
    simp_rw [eq]
    refine ⟨hi₁,hi₂,h₁.trans_eq ?_,h₂.trans_eq ?_⟩
    · unfold B₁; ring
    · unfold B₂; ring
  obtain ⟨i₁,m₁⟩ := ZIMix.mix P D B₁ hD (fun _ => abs_nonneg _) hB₁
    (fun x => ⟨(hs x).1,(hs x).2.2.1⟩)
  obtain ⟨i₂,m₂⟩ := ZIMix.mix P (fun x => D x^2) B₂ (hD.pow_const 2)
    (fun _ => sq_nonneg _) hB₂ (fun x => ⟨(hs x).2.1,(hs x).2.2.2⟩)
  refine ⟨i₁,i₂,m₁.trans ?_,m₂.trans ?_⟩
  · have hl: 0 ≤ log (2/d) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
    have hv: volume.real (cube ι) = 1 := by simp [cube,measureReal_def,Real.volume_Icc_pi]
    unfold B₁
    rw [integral_add (hR.integrable.const_mul _) (integrable_const _),integral_const_mul,
      setIntegral_const, hv, one_smul]
    have hbnd := mul_le_mul_of_nonneg_left hA (by positivity: 0 ≤ C*M*(8*h)*log (2/d))
    exact (add_le_add_left hbnd (C*d)).trans (by nlinarith [mul_pos hC hd])
  · unfold B₂
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hA (by positivity: 0 ≤ C*M*(8*h))).trans_eq (by ring)

end ZIHop
end

section
namespace ZIWindow
open Set MeasureTheory Real Mesh12 Filter

private theorem log_scale {d: ℝ} (hd: 0 < d) (hd': d ≤ 1/2) :
    1 ≤ log (2/d) := by
  have he: 1 ≤ log (2*2) := by
    rw [log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  exact he.trans (log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith)))

theorem smallModes: ∃ C: ℝ, 0 < C ∧ ∀ᶠ K: ℕ in Filter.atTop, ∀ (t: ℝ), 0 < t →
    let l := 2*Real.sqrt t
    (∀ u ∈ Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G: ℂ → ℂ), SM23.IsLogGamma G →
    let L := 2*(deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re+11/5
    ∀ z ∈ box t l, |z.im| ≤ 2/L → Continuous (fun x => Y G K x z) →
    ∀ σ: Dir K, (∀ p, |σ p| ≤ 1) →
    let S := support σ
    ∀ γ: ℝ, 0 < γ → γ ≤ 1 → S ⊆ top K → (top K).card ≤ 2*(top K \ S).card →
    γ = Real.sqrt (Real.log K)*Real.sqrt ((S.card:ℝ)/K) →
    Modes (fun x => Y G K x z) σ γ C := by
  obtain ⟨Q,hQ,hgm⟩ := ZIGamma.bounds
  obtain ⟨E,hE,htop⟩ := ZITop.top Q hQ
  obtain ⟨D,hD,hballs⟩ := ZIMix.balls
  obtain ⟨U,hU,hfour⟩ := ZIWeak.fourier
  obtain ⟨V,hV,hhop⟩ := ZIHop.small
  let C := U*(D*E)+V*(D*E+1)
  have hcu: U*(D*E) ≤ C := le_add_of_nonneg_right (by positivity)
  have hcv: V*(D*E+1) ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (100:ℕ),hgm,hballs] with K hk hgm' hballs'
  intro t ht l hwin G hG L z hz him hF σ hσ S γ hγ hγ1 hS hP hval
  obtain ⟨hz',hp,hm⟩ := (hgm' t ht hwin G hG).2 z hz him
  obtain ⟨b,c,hb,hc,hbc,hshift,hamp⟩ :=
    htop K hk G z hz' hp hm σ hσ (fun p h => (Finset.mem_filter.mp (hS h)).2)
  let P := top K \ S
  let F := fun x => Y G K x z
  let M := D*Real.sqrt (Real.log K)
  let A := E*Real.sqrt ((S.card:ℝ)/K)
  have hM: 0 < M := by
    have hk': 0 < Real.log K := log_pos (by exact_mod_cast (show 1 < K by omega))
    unfold M
    positivity
  have hA: 0 ≤ A := by unfold A; positivity
  have hMA: M*A = D*E*γ := by unfold M A; rw [hval]; ring
  have hs (x y: Angle K) (h: ∀ p, p ∉ P → x p = y p) :
      b x = b y ∧ c x = c y := by
    apply hbc
    exact fun p hp' => h p (fun hm' => (Finset.mem_sdiff.mp hm').2 hp')
  have hball (x: Angle K) (a: ℂ) (s: ℝ) (h: 0 < s) :
      (volume.restrict (cube (Fin (K+1)))).real
        {y | ‖F (fun p => if p ∈ P then y p else x p)+a‖ ≤ s} ≤ M*s :=
    hballs' t ht hwin G hG P Finset.sdiff_subset hP x z a s h
  have hform (x: Angle K) (u: ℝ) :
      Y G K (sh σ x u) z = F x - b x - c x+b x*ZI.e u+c x*ZI.e (-u) := hshift x u
  constructor
  · intro m hmode
    dsimp only
    simp_rw [hform]
    obtain ⟨hi,hle⟩ := hfour P F b c M A hM hA hF hb hc hs hamp hball m hmode
    refine ⟨hi,hle.trans ?_⟩
    rw [mul_assoc U M A,hMA,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcu hγ.le
  · intro h hh hh'
    dsimp only
    simp_rw [hform]
    have hd: 0 < γ*h := by positivity
    have hd': γ*h ≤ 1/2 := (mul_le_of_le_one_left hh.le hγ1).trans hh'
    have hl := log_scale hd hd'
    obtain ⟨hi,hj,h1,h2⟩ :=
      hhop P F b c M A hM hA hF hb hc hs hamp hball h (γ*h) hh hh' hd (by linarith)
    refine ⟨hi,hj,h1.trans ?_,h2.trans ?_⟩
    · rw [hMA]
      calc
        _ ≤ V*(D*E*γ*h*log (2/(γ*h))+γ*h*log (2/(γ*h))) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_right hd.le hl) _) hV.le
        _ = V*(D*E+1)*(γ*h)*log (2/(γ*h)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcv hd.le)
          (zero_le_one.trans hl)
    · rw [mul_assoc V M A,hMA]
      have hv': V*(D*E) ≤ C :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hV.le).trans hcv
      exact (le_of_eq (by ring: V*(D*E*γ)*h = V*(D*E)*(γ*h))).trans
        (mul_le_mul_of_nonneg_right hv' hd.le)

end ZIWindow
end

section
namespace ZIWindow
open Mesh12 Set Real MeasureTheory

theorem largeModes {ε: ℝ} (he: 0 < ε) :
    ∃ C: ℝ, 0<C ∧ ∀ (K: ℕ) (G: ℂ → ℂ) (z: ℂ), Continuous (fun x => Y G K x z) →
    ∀ σ: Dir K, (∀ p, |σ p| ≤ 1) → ∀ γ: ℝ, ε ≤ γ → γ ≤ 1 →
      Modes (fun x => Y G K x z) σ γ C := by
  obtain ⟨C,hC,large⟩ := ZICube.large (ZICircle.diff (by
    obtain ⟨A,hA,mom⟩ := ZIProb.logMoments
    have prob: IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := by
      constructor
      simp [Real.volume_Icc]
    refine ⟨A,hA,?_⟩
    intro F G M r d hM hr hd hd' mf mg hfg hf hg
    obtain ⟨e₁,e₂,_,i₁,i₂⟩ := mom (volume.restrict (Icc (0:ℝ) 1)) F G M r d hM hr hd hd'
      mf.aemeasurable mg.aemeasurable hfg hf hg
    exact ⟨i₁,i₂,e₁,e₂⟩))
  let D := (1+C)/ε
  have hD: 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro K G z hy σ hs γ hγ hγ'
  have hgp := he.trans_le hγ
  have hlow: 1+C ≤ D*γ := by
    have et: D*ε = 1+C := div_mul_cancel₀ _ he.ne'
    exact et.symm.le.trans (mul_le_mul_of_nonneg_left hγ hD.le)
  have prob := ZIMix.probability (Fin (K+1))
  constructor
  · intro m hm H
    let f := fun p: Angle K × ℝ =>
      (log ‖Y G K (sh σ p.1 p.2) z‖: ℂ)*ZIFlow.wave m p.2
    have mf: Measurable f := by
      have hs': Continuous (fun p: Angle K × ℝ => sh σ p.1 p.2) := by
        unfold sh
        fun_prop
      have my: Measurable (fun p: Angle K × ℝ => Y G K (sh σ p.1 p.2) z) :=
        (hy.comp hs').measurable
      have mw: Continuous (fun p: Angle K × ℝ => ZIFlow.wave m p.2) := by
        unfold ZIFlow.wave
        fun_prop
      exact (Complex.continuous_ofReal.measurable.comp my.norm.log).mul mw.measurable
    have mH: Measurable H := by
      have mi: StronglyMeasurable (fun x => ∫ u in Icc (0:ℝ) 1, f (x,u)) :=
        mf.stronglyMeasurable.integral_prod_right'
      exact measurable_const.mul mi.measurable.norm
    have hH (x: Angle K): H x^2 ≤ 1 := by
      have p: H x ≤ 1 :=
        ZIFlow.point (fun u => Y G K (sh σ x u) z) m hm (ZIArc.arc K G σ hs x z)
      have q: 0 ≤ H x := by unfold H; positivity
      nlinarith
    have hi: IntegrableOn (fun x => H x^2) (cube (Fin (K+1))) :=
      (integrable_const (1:ℝ)).mono_nonneg (mH.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hH)
    refine ⟨hi,(integral_mono hi (integrable_const (1:ℝ)) hH).trans ?_⟩
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
      using (show 1 ≤ D*γ by linarith)
  intro h hh hh'
  obtain ⟨hi,hi',l₁,l₂⟩ := large K G z hy σ hs h hh hh'
  have hm: C*h ≤ D*(γ*h) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith: C ≤ D*γ) hh.le
  have hlog: 0 ≤ log (2/h) := Real.log_nonneg ((le_div_iff₀ hh).mpr (by linarith))
  have hinc: log (2/h) ≤ log (2/(γ*h)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hgp hh) (mul_le_of_le_one_left hh.le hγ'))
  exact ⟨hi,hi',l₁.trans (mul_le_mul hm hinc hlog (by positivity)),l₂.trans hm⟩

end ZIWindow
end

section
namespace ZIEnergy
open MeasureTheory Set Mesh12 Real

private lemma quad (t: ℝ) (u v: ℂ) :
    t*|‖u‖^2 - ‖v‖^2| ≤ (t*t)*‖u-v‖^2+(1/2)*(‖u‖^2+‖v‖^2) := by
  have h: (‖u‖-‖v‖)^2 ≤ ‖u-v‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le u v) 2
  have m := mul_le_mul_of_nonneg_left h (mul_self_nonneg t)
  rcases le_total 0 (‖u‖^2-‖v‖^2) with hp|hp
  · rw [abs_of_nonneg hp]
    linarith only [m,sq_nonneg (2*t*(‖u‖-‖v‖)-(‖u‖+‖v‖)),sq_nonneg (‖u‖-‖v‖)]
  rw [abs_of_nonpos hp]
  linarith only [m,sq_nonneg (2*t*(‖u‖-‖v‖)+(‖u‖+‖v‖)),sq_nonneg (‖u‖-‖v‖)]

theorem energy {K: ℕ} {G: ℂ → ℂ} (σ: Fin (K+1) → ℤ) (h: ℝ) (F: (ℂ → ℂ) → ℂ)
    (hc: Continuous (fun x => F (Y G K x))) :
    let f := fun x => F (Y G K x)
    let s := fun (x: Fin (K+1) → ℝ) p => x p+(σ p:ℝ)*h
    let B := cube (Fin (K+1))
    (∫ x in B, |‖f (s x)‖^2 - ‖f x‖^2|)^2 ≤
      4*(∫ x in B, ‖f (s x) - f x‖^2)*(∫ x in B, ‖f x‖^2) := by
  intro f s B
  have cs: Continuous s := continuous_pi fun p => (continuous_apply p).add continuous_const
  have cf: Continuous f := hc
  have cg: Continuous (fun x => f (s x)) := cf.comp cs
  have ic: IsCompact B := isCompact_Icc
  let μ := volume.restrict B
  have i₁: Integrable (fun x => ‖f (s x)‖^2) μ :=
    (cg.norm.pow 2).continuousOn.integrableOn_compact ic
  have i₂: Integrable (fun x => ‖f x‖^2) μ :=
    (cf.norm.pow 2).continuousOn.integrableOn_compact ic
  have i₃: Integrable (fun x => ‖f (s x)-f x‖^2) μ :=
    ((cg.sub cf).norm.pow 2).continuousOn.integrableOn_compact ic
  have i₄: Integrable (fun x => |‖f (s x)‖^2 - ‖f x‖^2|) μ := (i₁.sub i₂).abs
  have eq: (∫ x, ‖f (s x)‖^2 ∂μ) = ∫ x, ‖f x‖^2 ∂μ :=
    ZICube.shift σ h (fun y => ‖F y‖^2)
  have qq: discrim (∫ x, ‖f (s x)-f x‖^2 ∂μ) (-(∫ x, |‖f (s x)‖^2 - ‖f x‖^2| ∂μ))
      (∫ x, ‖f x‖^2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have ip: Integrable (fun x => (1/2:ℝ)*(‖f (s x)‖^2+‖f x‖^2)) μ :=
      by simpa only [Pi.add_apply] using (i₁.add i₂).const_mul (1/2:ℝ)
    have m: (∫ x, t*|‖f (s x)‖^2 - ‖f x‖^2| ∂μ) ≤
        ∫ x, (t*t)*‖f (s x)-f x‖^2+(1/2:ℝ)*(‖f (s x)‖^2+‖f x‖^2) ∂μ :=
      integral_mono (i₄.const_mul t) ((i₃.const_mul (t*t)).add ip) (fun x => quad t _ _)
    rw [integral_add (i₃.const_mul (t*t)) ip,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_add i₁ i₂,eq] at m
    linarith only [m]
  simpa only [discrim,neg_sq,sub_nonpos] using qq

theorem split: ∃ ε: ℝ, 0 < ε ∧ ∀ᶠ K: ℕ in Filter.atTop, ∀ S: Finset (Fin (K+1)),
    let top := Finset.univ.filter (fun p: Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
    let γ := @ite ℝ (S ⊆ top) (Classical.propDecidable _)
      (min 1 (Real.sqrt ((S.card:ℝ)*Real.log K/K))) 1
    0 ≤ γ ∧ γ ≤ 1 ∧ (γ = 0 → S = ∅) ∧ (ε ≤ γ ∨ (S ⊆ top ∧ top.card ≤ 2*(top \ S).card ∧
      γ = Real.sqrt (Real.log K)*Real.sqrt ((S.card:ℝ)/K))) := by
  obtain ⟨c,hc,K₀,h₀,hpr⟩ := AntiThree.primes
  refine ⟨min 1 (Real.sqrt c),by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop K₀] with K hK
  intro S top γ
  have hk: 1 < (K:ℝ) := by exact_mod_cast (by omega: 1 < K)
  have hk': 0 < (K:ℝ) := by linarith
  have hl := Real.log_pos hk
  by_cases hs: S ⊆ top
  · have eq: γ = min 1 (Real.sqrt ((S.card:ℝ)*Real.log K/K)) := ite_eq_left hs
    rw [eq]
    refine ⟨le_min zero_le_one (Real.sqrt_nonneg _),min_le_left _ _,?_,?_⟩
    · intro hz
      by_contra hn
      have hsc: 0 < (S.card:ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
      exact (ne_of_gt (lt_min one_pos (Real.sqrt_pos.2 (div_pos (mul_pos hsc hl) hk')))) hz
    by_cases ht: top.card ≤ 2*S.card
    · have h := (hpr K hK S hs ht).2
      have le: c ≤ (S.card:ℝ)*Real.log K/K := (le_div_iff₀ hk').mpr h
      exact Or.inl (min_le_min le_rfl (Real.sqrt_le_sqrt le))
    have hs': top.card ≤ 2*(top \ S).card := by
      rw [Finset.card_sdiff_of_subset hs]
      omega
    rcases le_total 1 (Real.sqrt ((S.card:ℝ)*Real.log K/K)) with hr|hr
    · exact Or.inl (le_min (min_le_left _ _) ((min_le_left _ _).trans hr))
    refine Or.inr ⟨hs,hs',?_⟩
    rw [min_eq_right hr,← Real.sqrt_mul hl.le]
    congr 1
    ring
  have eq: γ = 1 := ite_eq_right hs
  rw [eq]
  exact ⟨zero_le_one,le_rfl,fun h => (one_ne_zero h).elim,Or.inl (min_le_left _ _)⟩

end ZIEnergy
end

section
namespace ZITransfer

open Mesh12 Set MeasureTheory Filter
open scoped Topology

private theorem moment {β: Type} [MeasurableSpace β] {ν: Measure β} [IsFiniteMeasure ν]
    {f: β → ℝ} (hf: AEStronglyMeasurable f ν) {p: ℕ} (hp: p = 1 ∨ p = 2)
    (hi: Integrable (fun y => f y^p) ν) {v: ℝ} (hv: 0 < v)
    (hvol: ν.real univ ≤ v) :
    Integrable f ν ∧ (∫ y, f y ∂ν)^p ≤ v^(p-1)*∫ y, f y^p ∂ν := by
  rcases hp with rfl | rfl
  · simp only [pow_one,Nat.sub_self,pow_zero,one_mul,le_refl,and_true] at hi ⊢
    exact hi
  have hfi := ((memLp_two_iff_integrable_sq hf).2 hi).integrable (by norm_num)
  refine ⟨hfi,?_⟩
  let a := ∫ y, f y ∂ν
  have h: (∫ y, 2*a*f y ∂ν) ≤ ∫ y, v*f y^2+a^2/v ∂ν := by
    apply integral_mono (hfi.const_mul _) ((hi.const_mul v).add (integrable_const _))
    intro y
    dsimp
    rw [add_comm (v*f y^2),← sub_le_iff_le_add,le_div_iff₀ hv]
    nlinarith only [sq_nonneg (v*f y-a)]
  rw [integral_const_mul,integral_add (hi.const_mul v) (integrable_const _),
    integral_const_mul,integral_const,smul_eq_mul] at h
  have h2: ν.real univ*(a^2/v) ≤ a^2 :=
    (mul_le_mul_of_nonneg_right hvol (by positivity: 0 ≤ a^2/v)).trans (le_of_eq (by field_simp))
  change 2*a*a ≤ v*(∫ y, f y^2 ∂ν)+_ at h
  change a^2 ≤ v^1*_
  rw [pow_one]
  linarith

theorem transfer {α: Type} [MeasurableSpace α] {μ: Measure α} [IsFiniteMeasure μ]
    {D R: Set ℂ} (hD: IsCompact D) (hR: MeasurableSet R) (hfin: volume R < ⊤)
    {v A B: ℝ} (hv: 0 < v) (hvol: volume.real R ≤ v) (hA: 0 < A) (hB: 0 ≤ B)
    {p: ℕ} (hp: p = 1 ∨ p = 2)
    {f: α → ℂ → ℂ} {g: α → ℂ}
    (hf: AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict D)))
    (hm: ∀ z ∈ D ∩ R, Integrable (fun x => ‖f x z‖^p) μ ∧ (∫ x, ‖f x z‖^p ∂μ) ≤ B)
    {k: ℝ → ℂ → ℂ}
    (hk: ∀ᶠ r in 𝓝[>] (0:ℝ), (∀ z, ‖k r z‖ ≤ A) ∧ (∀ z, z ∉ R → k r z = 0))
    (ht: ∀ x, Tendsto (fun r => ∫ z in D, f x z*k r z) (𝓝[>] 0) (𝓝 (g x))) :
    (∫ x, ‖g x‖^p ∂μ) ≤ (A*v)^p*B := by
  let ν := (volume: Measure ℂ).restrict (D ∩ R)
  have hmR := hD.measurableSet.inter hR
  have: IsFiniteMeasure ν := ⟨by
    rw [show ν univ = volume (D ∩ R) by simp [ν]]
    exact lt_of_le_of_lt (measure_mono inter_subset_right) hfin⟩
  have hν: ν.real univ ≤ v := by
    rw [show ν.real univ = volume.real (D ∩ R) by simp [ν,measureReal_def]]
    exact (measureReal_mono inter_subset_right hfin.ne).trans hvol
  have hm': ∀ᵐ z ∂ν, Integrable (fun x => ‖f x z‖^p) μ ∧ (∫ x, ‖f x z‖^p ∂μ) ≤ B :=
    (ae_restrict_mem hmR).mono hm
  have hmf: AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) := by
    exact hf.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono inter_subset_left le_rfl))
  let H := fun x z => ‖f x z‖^p
  have hme: AEStronglyMeasurable (Function.uncurry H) (μ.prod ν) := hmf.norm.pow _
  have hint: Integrable (Function.uncurry H) (μ.prod ν) := by
    refine (integrable_prod_iff' hme).mpr ⟨hm'.mono fun _ h => h.1,?_⟩
    apply (integrable_const B).mono' hme.norm.prod_swap.integral_prod_right'
    filter_upwards [hm'] with z hz
    have h0 (x: α): 0 ≤ H x z := by unfold H; positivity
    change ‖∫ x, ‖H x z‖ ∂μ‖ ≤ B
    simp_rw [show ∀ x,‖H x z‖ = H x z from fun x => Real.norm_of_nonneg (h0 x)]
    rw [Real.norm_of_nonneg (integral_nonneg h0)]
    exact hz.2
  have ha: ∀ᵐ x ∂μ, ‖g x‖^p ≤ A^p*v^(p-1)*∫ z, H x z ∂ν := by
    filter_upwards [hint.prod_right_ae, hmf.prodMk_left] with x hx hxm
    have hmom := moment hxm.norm hp hx hv hν
    have hxg: ‖g x‖ ≤ A*∫ z, ‖f x z‖ ∂ν := by
      apply le_of_tendsto (ht x).norm
      filter_upwards [hk] with r hr
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
        (inter_subset_left: D ∩ R ⊆ D) (fun z hz => by rw [hr.2 z (fun h => hz.2 ⟨hz.1,h⟩),mul_zero]),
        ← integral_const_mul]
      apply norm_integral_le_of_norm_le (hmom.1.const_mul A)
      exact ae_of_all _ fun z => by
        rw [norm_mul,mul_comm A]; exact mul_le_mul_of_nonneg_left (hr.1 z) (norm_nonneg _)
    calc
      _ ≤ (A*∫ z, ‖f x z‖ ∂ν)^p := pow_le_pow_left₀ (norm_nonneg _) hxg p
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left hmom.2 (by positivity)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    (hint.integral_prod_left.const_mul _) ha).trans
  simp only [Function.uncurry_apply_pair]
  rw [integral_const_mul,integral_integral_swap hint]
  have hb: (∫ z, ∫ x, H x z ∂μ ∂ν) ≤ v*B := by
    apply (integral_mono_ae hint.integral_prod_right (integrable_const B)
      (hm'.mono fun _ h => h.2)).trans
    rw [integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hν hB
  apply (mul_le_mul_of_nonneg_left hb (by positivity: 0 ≤ A^p*v^(p-1))).trans
  rcases hp with rfl|rfl <;> norm_num <;> exact le_of_eq (by ring)

end ZITransfer
end

section
open Mesh12 MeasureTheory Set Metric
open scoped ENNReal

namespace ZIWindow

private theorem rectangle (a c L: ℝ) (ha: 1 ≤ a) (ha': a ≤ 10) (hL: 100 ≤ L) :
    ∃ R: Set ℂ, MeasurableSet R ∧ volume R < ⊤ ∧ volume.real R ≤ 100/L ∧ (∀ z ∈ R, |z.im| ≤ 2/L) ∧
      ∀ r: ℝ, 0 < r → r ≤ 1/L → ∀ z: ℂ, z ∉ R →
        Real.circleAverage (w a c L) z r - w a c L z = 0 := by
  have hL': 0 < L := by linarith
  have hsmall: 1/L ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  let S := Icc (c-11) (c+11) ×ˢ Icc (-(2/L)) (2/L)
  let R := Complex.measurableEquivRealProd ⁻¹' S
  have hS: MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hR: MeasurableSet R := hS.preimage Complex.measurableEquivRealProd.measurable
  have vol: volume R = ENNReal.ofReal (88/L) := by
    unfold R
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet,
      Measure.volume_eq_prod ℝ ℝ]
    unfold S
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith: 0 ≤ c+11 - (c - 11))]
    congr 1
    ring
  refine ⟨R,hR,by rw [vol]; exact ENNReal.ofReal_lt_top,?_,?_,?_⟩
  · rw [measureReal_def,vol,ENNReal.toReal_ofReal (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hL'.le
  · exact fun _ hz => abs_le.mpr hz.2
  obtain ⟨_,hzero,_⟩ := weight a c L (by linarith) hL'
  intro r hr hr' z hz
  have hh (u: ℂ) (hu: u ∈ closedBall z r): w a c L u = 0 := by
    apply hzero
    by_contra! h
    apply hz
    have hdist: ‖u-z‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hu
    have hre: |u.re-z.re| ≤ r := (Complex.abs_re_le_norm (u-z)).trans hdist
    have him: |u.im-z.im| ≤ r := (Complex.abs_im_le_norm (u-z)).trans hdist
    obtain ⟨h₁,h₂⟩ := abs_le.mp hre
    obtain ⟨h₃,h₄⟩ := abs_le.mp him
    obtain ⟨h₅,h₆⟩ := abs_le.mp h.1
    obtain ⟨h₇,h₈⟩ := abs_le.mp h.2
    change (c-11 ≤ z.re ∧ z.re ≤ c+11) ∧ (-(2/L) ≤ z.im ∧ z.im ≤ 2/L)
    rw [show 2/L = 1/L+1/L by ring]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [hh z (mem_closedBall_self hr.le),sub_zero]
  apply Real.circleAverage_const_on_circle
  intro u hu
  rw [abs_of_pos hr] at hu
  exact hh u (sphere_subset_closedBall hu)


open Mesh12.Jensen Filter ZIFlow
open scoped Topology

theorem kernels: ∃ H: ℝ, 0 < H ∧ ∀ {D: Set ℂ} {a c L: ℝ},
    1 ≤ a → a ≤ 10 → 100 ≤ L → Test D (w a c L) → Kern L (w a c L) (H*L) := by
  obtain ⟨C,hC,hC'⟩ := ZIWeight.uniform
  obtain ⟨b,hb,hb'⟩ := mass_lower
  refine ⟨C/b*100,by positivity,?_⟩
  intro D a c L ha ha' hL hw
  have hLp: 0 < L := by linarith
  obtain ⟨R,hR,hfin,hvol,hstrip,hzero⟩ := rectangle a c L ha ha' hL
  refine ⟨R,C*L^2/b,100/L,hR,hfin,hstrip,by positivity,hvol,by positivity,?_,?_⟩
  · exact le_of_eq (by field_simp)
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (by positivity: 0 < 1/L))] with r hr
  refine ⟨ker_est hw hb (by positivity: 0 < C*L^2) (hC' a c L ha hL) hb' hr.1
    (le_min_iff.mp hr.2.le).1,?_⟩
  intro z hz
  rw [ZIFlow.ker,hzero r hr.1 (le_min_iff.mp hr.2.le).2 z hz,zero_div]

theorem move {K: ℕ} {D: Set ℂ} (hD: IsCompact D)
    {L J B: ℝ} {w: ℂ → ℂ} (h: Kern L w J) (hB: 0 ≤ B)
    {p: ℕ} (hp: p = 1 ∨ p = 2)
    {f: Angle K → ℂ → ℂ} {g: Angle K → ℂ}
    (hf: AEStronglyMeasurable (Function.uncurry f)
      ((cubeMeasure (Fin (K+1))).prod (volume.restrict D)))
    (hm: ∀ z ∈ D, |z.im| ≤ 2/L →
      IntegrableOn (fun x => ‖f x z‖^p) (cube (Fin (K+1))) ∧
      (∫ x in cube (Fin (K+1)), ‖f x z‖^p) ≤ B)
    (ht: ∀ x, Tendsto (fun r => ∫ z in D, f x z*ZIFlow.ker w r z) (𝓝[>] 0) (𝓝 (g x))) :
    (∫ x in cube (Fin (K+1)), ‖g x‖^p) ≤ J^p*B := by
  obtain ⟨R,A,v,hR,hfin,hstrip,hv,hvol,hA,hJ,hk⟩ := h
  let: IsProbabilityMeasure (cubeMeasure (Fin (K+1))) := ZIMix.probability _
  apply (ZITransfer.transfer (μ := cubeMeasure (Fin (K+1))) hD hR hfin hv hvol hA hB hp hf
    (fun z hz => hm z hz.1 (hstrip z hz.2)) hk ht).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJ _) hB

end ZIWindow
end

section
namespace ZICFLim

open Mesh12 Mesh12.Jensen MeasureTheory Set Filter ZIFlow
open scoped Topology

theorem cfLimit {D: Set ℂ} (hD: IsCompact D) {w: ℂ → ℂ} (hw: Test D w)
    {A: ℝ} (hA: 0 < A) (hk: ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z, ‖ker w r z‖ ≤ A)
    {Y: ℝ → ℂ → ℂ}
    (hc: ContinuousOn (Function.uncurry Y) (Icc (0:ℝ) 1 ×ˢ D))
    (hy: ∀ u, ∀ z ∈ D, AnalyticAt ℂ (Y u) z ∧ analyticOrderAt (Y u) z ≠ ⊤)
    {B: ℝ} (hB: 0 < B) (hi: ∀ u, IntegrableOn (fun z => Real.log ‖Y u z‖) D ∧
      (∫ z in D, |Real.log ‖Y u z‖|) ≤ B) (m: ℕ) :
    Tendsto (fun r => ∫ z in D, ((m:ℂ)*(∫ u in Icc (0:ℝ) 1,
      (Real.log ‖Y u z‖:ℂ)*wave m u))*ker w r z) (𝓝[>] 0)
      (𝓝 ((m:ℂ)*∫ u in Icc (0:ℝ) 1, trace D w (Y u)*wave m u)) := by
  let I := Icc (0:ℝ) 1
  let μ := volume.restrict I
  let f := fun (u: ℝ) (z: ℂ) => (Real.log ‖Y u z‖:ℂ)*wave m u
  have hf: AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict D)) := by
    dsimp only [μ,I]
    rw [Measure.prod_restrict]
    have hwave: Continuous (fun p: ℝ × ℂ => wave m p.1) := by unfold wave; fun_prop
    exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable
      (hc.aemeasurable (measurableSet_Icc.prod hD.measurableSet)).norm.log).mul
        hwave.aemeasurable).aestronglyMeasurable
  have hfI (u: ℝ): IntegrableOn (f u) D ∧ (∫ z in D, ‖f u z‖) ≤ B := by
    refine ⟨(Complex.ofRealCLM.integrable_comp (hi u).1.integrable).mul_const _,?_⟩
    simpa only [f,wave,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.norm_real,
      Real.norm_eq_abs] using (hi u).2
  let F := fun r u => ∫ z in D, f u z*ker w r z
  have hfprod: Integrable (Function.uncurry f) ((volume.restrict I).prod (volume.restrict D)) := by
    refine (integrable_prod_iff hf).2 ⟨ae_of_all _ (fun u => (hfI u).1),?_⟩
    have hc: IntegrableOn (fun _ => B) I := integrableOn_const isCompact_Icc.measure_lt_top.ne
    apply hc.integrable.mono hf.norm.integral_prod_right'
    refine ae_of_all _ fun u => ?_
    change ‖∫ z in D, ‖f u z‖‖ ≤ ‖B‖
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
      Real.norm_of_nonneg hB.le]
    exact (hfI u).2
  have hfk: ∀ᶠ r in 𝓝[>] (0:ℝ), Integrable (Function.uncurry (fun u z => f u z*ker w r z))
      (μ.prod (volume.restrict D)) := by
    filter_upwards [hk] with r hr
    exact hfprod.mul_bdd ((ker_meas hD hw r).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd) (ae_of_all _ fun p => hr p.2)
  have haux: ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u, ‖F r u‖ ≤ B*A := by
    filter_upwards [hk] with r hr
    intro u
    calc
      ‖∫ z in D, f u z*ker w r z‖ ≤ ∫ z in D, ‖f u z‖*A := by
        apply norm_integral_le_of_norm_le ((hfI u).1.integrable.norm.mul_const A)
        refine ae_of_all _ fun z => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hr z) (norm_nonneg _)
      _ ≤ B*A := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hfI u).2 hA.le
  have hmf: ∀ᶠ r in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F r) μ :=
    hfk.mono fun _ hr => hr.integral_prod_left.aestronglyMeasurable
  have ht: Tendsto (fun r => ∫ u, F r u ∂μ) (𝓝[>] 0)
      (𝓝 (∫ u, trace D w (Y u)*wave m u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B*A)
      hmf
      (haux.mono fun _ hr => ae_of_all _ hr)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    exact ae_of_all _ fun u => ZIFlow.limit hD hw (hy u) (hi u).1 (wave m u)
  refine (ht.const_mul (m:ℂ)).congr' ?_
  filter_upwards [hfk] with r hr
  change (m:ℂ)*(∫ u, (∫ z in D, f u z*ker w r z) ∂μ) = _
  rw [integral_integral_swap hr,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [μ,I,f]
  rw [integral_mul_const,← mul_assoc]

end ZICFLim
end

section
namespace ZIWindow
open Mesh12 Mesh12.Jensen MeasureTheory Set
open scoped Topology

private theorem cfMeas {K: ℕ} {D V: Set ℂ} {G: ℂ → ℂ} (hD: IsCompact D)
    (hi: D ⊆ interior V) (hy: Regular V (Y G K)) (σ: Dir K) (m: ℕ) :
    AEStronglyMeasurable (Function.uncurry (fun (x: Angle K) (z: ℂ) =>
      (m:ℂ)*(∫ u in Icc (0:ℝ) 1, (Real.log ‖Y G K (sh σ x u) z‖:ℂ)*ZIFlow.wave m u)))
      ((cubeMeasure (Fin (K+1))).prod (volume.restrict D)) := by
  let T := fun p: (Angle K × ℂ) × ℝ => (sh σ p.1.1 p.2, p.1.2)
  have hT: Continuous T := by unfold T sh; fun_prop
  let B := cube (Fin (K+1))
  let I := Icc (0:ℝ) 1
  have hc: ContinuousOn (Function.uncurry (Y G K) ∘ T) ((B ×ˢ D) ×ˢ I) :=
    hy.1.comp hT.continuousOn (fun _ hp => ⟨mem_univ _,interior_subset (hi hp.1.2)⟩)
  let q := fun p: (Angle K × ℂ) × ℝ =>
    (Real.log ‖Y G K (sh σ p.1.1 p.2) p.1.2‖:ℂ)*ZIFlow.wave m p.2
  have hq: AEStronglyMeasurable q
      (((volume.restrict B).prod (volume.restrict D)).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict,Measure.prod_restrict]
    have hw: Continuous (fun p: (Angle K × ℂ) × ℝ => ZIFlow.wave m p.2) := by
      unfold ZIFlow.wave; fun_prop
    exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable
      (hc.aemeasurable ((measurableSet_Icc.prod hD.measurableSet).prod measurableSet_Icc)).norm.log).mul
        hw.aemeasurable).aestronglyMeasurable
  exact hq.integral_prod_right'.const_mul (m:ℂ)

theorem cfMove {K: ℕ} {D V: Set ℂ} {G w: ℂ → ℂ} {L J C γ: ℝ} {σ: Dir K}
    (hD: IsCompact D) (hi: D ⊆ interior V) (hy: Regular V (Y G K))
    (hw: Test D w) (hk: Kern L w J) (hC: 0 < C) (hγ: 0 < γ)
    (hm: ∀ z ∈ D, |z.im| ≤ 2/L → Modes (fun x => Y G K x z) σ γ C)
    (m: ℕ) (hm': 1 ≤ m) :
    (m:ℝ)^2*(∫ x in cube (Fin (K+1)), ‖∫ u in Icc (0:ℝ) 1,
      trace D w (Y G K (sh σ x u))*ZIFlow.wave m u‖^2) ≤ J^2*(C*γ) := by
  let f := fun (x: Angle K) (z: ℂ) => (m:ℂ)*(∫ u in Icc (0:ℝ) 1,
    (Real.log ‖Y G K (sh σ x u) z‖:ℂ)*ZIFlow.wave m u)
  let g := fun (x: Angle K) => (m:ℂ)*(∫ u in Icc (0:ℝ) 1,
    trace D w (Y G K (sh σ x u))*ZIFlow.wave m u)
  have hmod (z: ℂ) (hz: z ∈ D) (hl: |z.im| ≤ 2/L) :
      IntegrableOn (fun x => ‖f x z‖^2) (cube (Fin (K+1))) ∧
      (∫ x in cube (Fin (K+1)), ‖f x z‖^2) ≤ C*γ := by
    simp only [f,norm_mul,Complex.norm_natCast]
    exact (hm z hz hl).1 m hm'
  have ht (x: Angle K): Filter.Tendsto
      (fun r => ∫ z in D, f x z*ZIFlow.ker w r z) (𝓝[>] 0) (𝓝 (g x)) := by
    obtain ⟨R,A,v,_,_,_,_,_,hA,_,hker⟩ := hk
    obtain ⟨B,hB,hiB⟩ := ZICost.cost hD hi hy (ZIArc.per K G)
    let q := fun u => Y G K (sh σ x u)
    have hc: ContinuousOn (Function.uncurry q) (Icc (0:ℝ) 1 ×ˢ D) := by
      have hsc: Continuous (fun p: ℝ × ℂ => (sh σ x p.1, p.2)) := by unfold sh; fun_prop
      exact ContinuousOn.comp (f := fun p: ℝ × ℂ => (sh σ x p.1, p.2))
        (g := Function.uncurry (Y G K)) hy.1 hsc.continuousOn
        (fun p hp => ⟨mem_univ _,interior_subset (hi hp.2)⟩)
    exact ZICFLim.cfLimit hD hw hA (hker.mono fun _ hr => hr.1) hc
      (fun u z hz => hy.2.1 (sh σ x u) z (interior_subset (hi hz))) hB (fun u => hiB (sh σ x u)) m
  have h := move hD hk (mul_pos hC hγ).le (Or.inr rfl: (2:ℕ) = 1 ∨ 2 = 2)
    (cfMeas hD hi hy σ m) hmod ht
  simpa only [g,norm_mul,Complex.norm_natCast,mul_pow,integral_const_mul] using h

end ZIWindow
end

section
namespace ZIWindow
open Mesh12 Mesh12.Jensen MeasureTheory Set Filter Real
open scoped Topology

private theorem diffMove {K: ℕ} {D V: Set ℂ} {G w: ℂ → ℂ}
    {L J B: ℝ} {σ: Dir K} (hD: IsCompact D) (hi: D ⊆ interior V)
    (hy: Regular V (Y G K)) (hw: Test D w) (hk: Kern L w J) (hB: 0 ≤ B)
    (h: ℝ) (p: ℕ) (hp: p = 1 ∨ p = 2)
    (hm: ∀ z ∈ D, |z.im| ≤ 2/L →
      let d := fun x => |log ‖Y G K (sh σ x h) z‖ - log ‖Y G K x z‖|
      IntegrableOn (fun x => d x^p) (cube (Fin (K+1))) ∧
      (∫ x in cube (Fin (K+1)), d x^p) ≤ B) :
    (∫ x in cube (Fin (K+1)), ‖trace D w (Y G K (sh σ x h)) - trace D w (Y G K x)‖^p) ≤ J^p*B := by
  let f := fun (x: Angle K) (z: ℂ) => (log ‖Y G K x z‖: ℂ)
  have hmeas (s: Angle K → Angle K) (hs: Continuous s) :
      AEStronglyMeasurable (Function.uncurry (fun x => f (s x)))
        ((cubeMeasure (Fin (K+1))).prod (volume.restrict D)) := by
    have hc: Continuous (fun a: Angle K × ℂ => (s a.1, a.2)) := by fun_prop
    have ht: ContinuousOn (Function.uncurry (fun x => Y G K (s x))) (cube (Fin (K+1)) ×ˢ D) :=
      ContinuousOn.comp (f := fun a: Angle K × ℂ => (s a.1, a.2))
        (g := Function.uncurry (Y G K)) hy.1 hc.continuousOn
        (fun _ h => ⟨mem_univ _,interior_subset (hi h.2)⟩)
    unfold cubeMeasure
    rw [Measure.prod_restrict]
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (ht.aemeasurable (measurableSet_Icc.prod hD.measurableSet)).norm.log).aestronglyMeasurable
  let s := fun x => sh σ x h
  have hs: Continuous s := by unfold s sh; fun_prop
  have hf: AEStronglyMeasurable (Function.uncurry (fun x z => f (s x) z - f x z))
      ((cubeMeasure (Fin (K+1))).prod (volume.restrict D)) :=
    (hmeas s hs).sub (hmeas id continuous_id)
  apply move hD hk hB hp hf
  · intro z hz hstrip
    simpa only [f,s,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hm z hz hstrip
  intro x
  obtain ⟨_,_,hint⟩ := ZICost.cost hD hi hy (ZIArc.per K G)
  have hx (y: Angle K) :
      Tendsto (fun r => ∫ z in D, f y z*ZIFlow.ker w r z) (𝓝[>] (0:ℝ))
        (𝓝 (trace D w (Y G K y))) := by
    simpa only [f,mul_one] using ZIFlow.limit hD hw
      (fun z hz => hy.2.1 y z (interior_subset (hi hz))) (hint y).1 1
  refine ((hx (s x)).sub (hx x)).congr' ?_
  obtain ⟨_,A,_,_,_,_,_,_,_,_,hb⟩ := hk
  filter_upwards [hb] with r hr
  have hI (y: Angle K): IntegrableOn (fun z => f y z*ZIFlow.ker w r z) D :=
    (Complex.ofRealCLM.integrable_comp (hint y).1.integrable).mul_bdd
      (ZIFlow.ker_meas hD hw r) (ae_of_all _ hr.1)
  simp only [← integral_sub (hI (s x)).integrable (hI x).integrable,sub_mul]

theorem diffLaws {K: ℕ} {D V: Set ℂ} {G w: ℂ → ℂ}
    {L J C γ: ℝ} {σ: Dir K} (hD: IsCompact D) (hi: D ⊆ interior V)
    (hy: Regular V (Y G K)) (hw: Test D w) (hk: Kern L w J)
    (hC: 0 < C) (hγ: 0 < γ) (hγ': γ ≤ 1)
    (hm: ∀ z ∈ D, |z.im| ≤ 2/L → Modes (fun x => Y G K x z) σ γ C)
    (h: ℝ) (hh: 0 < h) (hh': h ≤ 1/2) :
    let W := fun x => trace D w (Y G K x)
    let B := cube (Fin (K+1))
    (∫ x in B, |‖W (sh σ x h)‖^2 - ‖W x‖^2|)^2 ≤
      4*(J^2*(C*(γ*h)))*(∫ x in B, ‖W x‖^2) ∧
    (∫ x in B, ‖W (sh σ x h) - W x‖) ≤ J*(C*(γ*h)*log (2/(γ*h))) := by
  intro W B
  have hδ: γ*h ≤ 1/2 := (mul_le_of_le_one_left hh.le hγ').trans hh'
  have hl: 0 ≤ log (2/(γ*h)) :=
    Real.log_nonneg ((le_div_iff₀ (by positivity: 0 < γ*h)).2 (by linarith))
  have h1 := diffMove (σ := σ) hD hi hy hw hk
    (by positivity: 0 ≤ C*(γ*h)*log (2/(γ*h))) h 1 (Or.inl rfl)
    (fun z hz hstrip => by
      obtain ⟨ha,_,hb,_⟩ := (hm z hz hstrip).2 h hh hh'
      simpa only [pow_one] using And.intro ha hb)
  have h2 := diffMove (σ := σ) hD hi hy hw hk (by positivity: 0 ≤ C*(γ*h)) h 2
    (Or.inr rfl) (fun z hz hstrip => by
      obtain ⟨_,ha,_,hb⟩ := (hm z hz hstrip).2 h hh hh'
      exact ⟨ha,hb⟩)
  refine ⟨?_,by simpa only [pow_one] using h1⟩
  apply (ZIEnergy.energy (G := G) σ h (trace D w)
    (ZICost.cont hD hi hy (ZIArc.per K G) hw)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
    (integral_nonneg (fun _ => sq_nonneg _))

end ZIWindow
end

section
namespace ZIWindow

open Mesh12 Mesh12.Jensen MeasureTheory Set Filter Real

def Laws {K: ℕ} (F: Angle K → ℂ) (σ: Dir K) (γ C: ℝ): Prop :=
  let B := cube (Fin (K+1))
  (∀ m: ℕ, 1 ≤ m →
    (m:ℝ)^2*(∫ x in B, ‖∫ u in Icc (0:ℝ) 1, F (sh σ x u)*ZIFlow.wave m u‖^2)
      ≤ C*(Real.log K)^2*γ) ∧
  (∀ h: ℝ, 0 ≤ h → h ≤ 1/2 →
    (∫ x in B, |‖F (sh σ x h)‖^2 - ‖F x‖^2|)^2 ≤
      C*(Real.log K)^2*γ*h*(∫ x in B, ‖F x‖^2)) ∧
  (∀ h: ℝ, 0 ≤ h → h ≤ 1/2 →
    let δ := γ*h
    (∫ x in B, ‖F (sh σ x h) - F x‖) ≤
      C*Real.log K*(if δ = 0 then 0 else δ*Real.log (2/δ)))

theorem vacuous {K: ℕ} (F: Angle K → ℂ) {σ: Dir K} (C: ℝ)
    (hs: support σ = ∅): Laws F σ 0 C := by
  have hs' (x: Angle K) (u: ℝ): sh σ x u = x := by
    funext p
    have hz: σ p = 0 := by
      by_contra h
      have hp: p ∈ support σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [hs] at hp
      exact Finset.notMem_empty p hp
    simp [sh,hz]
  have he (m: ℕ) (hm: 1 ≤ m): (∫ u in Icc (0:ℝ) 1, ZIFlow.wave m u) = 0 := by
    have hw (u: ℝ): ZIFlow.wave m u = ZI.e (-(m:ℝ)*u) := by
      unfold ZIFlow.wave ZI.e
      rw [show -2*Real.pi*(m:ℝ)*u = 2*Real.pi*(-(m:ℝ)*u) by ring]
    simpa only [hw,ZI.cf,Complex.ofReal_one,one_mul] using ZI.cf_const 1 m hm
  refine ⟨?_,?_,?_⟩
  · intro m hm
    simp only [hs',integral_const_mul,he m hm,mul_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,integral_zero,le_refl]
  · intro h _ _
    simp [hs']
  · intro h _ _
    simp [hs']

theorem finish {K: ℕ} {D V: Set ℂ} {G w: ℂ → ℂ} {L H C C' γ: ℝ} {σ: Dir K}
    (hD: IsCompact D) (hi: D ⊆ interior V) (hy: Regular V (Y G K))
    (hw: Test D w) (hk: Kern L w (H*L)) (hC: 0 < C) (hγ: 0 < γ) (hγ': γ ≤ 1)
    (hH: 0 < H) (hL: 100 ≤ L) (hl: L ≤ 3*log K)
    (hC₁: 4*(H*3)^2*C ≤ C') (hC₂: H*3*C ≤ C')
    (hm: ∀ z ∈ D, |z.im| ≤ 2/L → Modes (fun x => Y G K x z) σ γ C) :
    Laws (fun x => trace D w (Y G K x)) σ γ C' := by
  have hlp: 0 < L := by linarith
  have ht: 0 < log K := by linarith
  have hj: H*L ≤ (H*3)*log K := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hH.le
  have hb: 4*((H*L)^2*(C*γ)) ≤ C'*(log K)^2*γ := by
    calc
      _ ≤ 4*(((H*3)*log K)^2*(C*γ)) := by gcongr
      _ = (4*(H*3)^2*C)*(log K)^2*γ := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_,?_,?_⟩
  · intro m hh
    exact (cfMove hD hi hy hw hk hC hγ hm m hh).trans
      (le_trans (by linarith [show 0 ≤ (H*L)^2*(C*γ) by positivity]) hb)
  · intro h hh hh'
    rcases hh.eq_or_lt with rfl|hp
    · simp [show ∀ x,sh σ x 0 = x from fun x => by funext i; simp [sh]]
    apply (diffLaws hD hi hy hw hk hC hγ hγ' hm h hp hh').1.trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => sq_nonneg _))
    exact (le_of_eq (by ring: 4*((H*L)^2*(C*(γ*h))) = 4*((H*L)^2*(C*γ))*h)).trans
      (mul_le_mul_of_nonneg_right hb hp.le)
  · intro h hh hh'
    rcases hh.eq_or_lt with rfl|hp
    · simp [show ∀ x,sh σ x 0 = x from fun x => by funext i; simp [sh]]
    have hδ: 0 < γ*h := by positivity
    have hδ': γ*h ≤ 1/2 := (mul_le_of_le_one_left hp.le hγ').trans hh'
    have hd: 0 ≤ log (2/(γ*h)) := log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
    dsimp only
    rw [ite_eq_right hδ.ne']
    apply (diffLaws hD hi hy hw hk hC hγ hγ' hm h hp hh').2.trans
    calc
      _ ≤ H*3*log K*(C*(γ*h)*log (2/(γ*h))) := by gcongr
      _ = (H*3*C)*log K*(γ*h*log (2/(γ*h))) := by ring
      _ ≤ _ := by gcongr

end ZIWindow
end


set_option maxHeartbeats 900000 in
theorem Conjectures.TriangleLogSaving.Zi04 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let sh := fun (σ : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) (u : ℝ) (p : Fin (K+1)) =>
  x p + (σ p:ℝ)*u
let traceCoeff := fun (σ : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) (j m : ℕ) =>
  ∫ u in Set.Icc (0:ℝ) 1, W (Y (sh σ x u)) j * e (-2*Real.pi*m*u)
let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
∀ σ : Fin (K+1) → ℤ, (∀ p, |σ p| ≤ 1) →
let S := Finset.univ.filter (fun p => σ p ≠ 0)
let γ := @ite ℝ (S ⊆ top) (Classical.propDecidable _)
  (min 1 (Real.sqrt ((S.card:ℝ)*Real.log K/K))) 1
∀ j ∈ J,
  (∀ m : ℕ, 1 ≤ m →
    (m:ℝ)^2*(∫ x in B, ‖traceCoeff σ x j m‖^2) ≤ C*(Real.log K)^2*γ) ∧
  (∀ h₀ : ℝ, 0 ≤ h₀ → h₀ ≤ 1/2 →
    (∫ x in B, |X (sh σ x h₀) j - X x j|)^2 ≤
      C*(Real.log K)^2*γ*h₀*(∫ x in B, X x j)) ∧
  (∀ h₀ : ℝ, 0 ≤ h₀ → h₀ ≤ 1/2 →
    let δ := γ*h₀
    (∫ x in B, ‖W (Y (sh σ x h₀)) j - W (Y x) j‖) ≤
      C*Real.log K*(if δ = 0 then 0 else δ*Real.log (2/δ)))) := by
  obtain ⟨H,hH,hkern⟩ := ZIWindow.kernels
  obtain ⟨ε,he,hcases⟩ := ZIEnergy.split
  obtain ⟨A,hA,hlarge⟩ := ZIWindow.largeModes he
  obtain ⟨T,hT,hsmall⟩ := ZIWindow.smallModes
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((Mesh12.setup.and ZIFlow.scales).and (hcases.and hsmall))
  let P := A + T
  have hP : 0 < P := add_pos hA hT
  let C := 4*(H*3)^2*P + H*3*P
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,max N 100,by omega,?_⟩
  intro K t hK ht l hwin G hg₀ hg θ v a R e F Y g L J c h w W X B sh traceCoeff top σ hs S γ j hj
  obtain ⟨⟨hSetup,hk,hscale⟩,hcase,hsm⟩ := hN K (by omega)
  have hG : SM23.IsLogGamma G := ⟨hg₀,hg⟩
  obtain ⟨_,hL,⟨V,hV,hi,hDom⟩,hcen⟩ := hSetup t ht hwin G hG
  obtain ⟨ha,ha',hU⟩ := hscale t ht hwin G hG
  obtain ⟨hl,hr⟩ := hcen j hj
  have hy := Mesh12.regular K hk G hG V hV hDom
  obtain ⟨hD,hw,heq⟩ := Mesh12.window (by linarith : 0 < a) hL hl hr
  have hker := hkern ha ha' hL hw
  change ZIWindow.Laws (fun x => Mesh12.W t l a (c j) L (Mesh12.Y G K x)) σ γ C
  have hwE : (fun x => Mesh12.W t l a (c j) L (Mesh12.Y G K x)) =
      (fun x => Mesh12.Jensen.trace (Mesh12.box t l) (Mesh12.w a (c j) L) (Mesh12.Y G K x)) :=
    funext fun x => heq (Mesh12.Y G K x)
  rw [hwE]
  obtain ⟨hn,h1,hz,hsp⟩ := hcase S
  change 0 ≤ γ at hn
  change γ ≤ 1 at h1
  rcases hn.eq_or_lt with h0 | hγ
  · rw [← h0]
    exact ZIWindow.vacuous _ C (hz h0.symm)
  have hc (z : ℂ) (hz : z ∈ Mesh12.box t l) :
      Continuous (fun x => Mesh12.Y G K x z) := by
    have hc' : Continuous (fun x : Fin (K+1) → ℝ => (x,z)) := by fun_prop
    exact continuousOn_univ.mp (ContinuousOn.comp
      (f := fun x : Fin (K+1) → ℝ => (x,z)) (g := Function.uncurry (Mesh12.Y G K))
      hy.1 hc'.continuousOn (fun _ _ => ⟨Set.mem_univ _,interior_subset (hi hz)⟩))
  have hbound (Q : ℝ) (hq : Q ≤ P) :
      4*(H*3)^2*Q ≤ C ∧ H*3*Q ≤ C := by
    refine ⟨(mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4*(H*3)^2)).trans ?_,
      (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ H*3)).trans ?_⟩
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  rcases hsp with hbig | ⟨hsub,hcard,heqγ⟩
  · obtain ⟨hc₁,hc₂⟩ := hbound A (le_add_of_nonneg_right hT.le)
    exact ZIWindow.finish hD hi hy hw hker hA hγ h1 hH hL hU hc₁ hc₂
      (fun z hz _ => hlarge K G z (hc z hz) σ hs γ hbig h1)
  · obtain ⟨hc₁,hc₂⟩ := hbound T (le_add_of_nonneg_left hA.le)
    exact ZIWindow.finish hD hi hy hw hker hT hγ h1 hH hL hU hc₁ hc₂
      (fun z hz hy => hsm t ht hwin G hG z hz hy (hc z hz) σ hs γ hγ h1 hsub hcard heqγ)
