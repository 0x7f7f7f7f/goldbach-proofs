import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook037Square
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book038Cubic, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Strips.Difference
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
lemma pole_change (n : ℕ) (hu : 0 < δ) (hx : δ ≤ ‖s‖) (hy : 20*δ ≤ w.re)
    (hd : ‖w-s‖ ≤ 21*δ) :
    ‖(n:ℂ)/s - (n:ℂ)/w‖ ≤ 24 * ((n:ℂ)/w).re := by
  have hs := hu.trans_le hx
  have hl : 0 < w.re := by linarith
  have hw := hl.trans_le (re_le_norm _)
  have hr : ‖w‖ ≤ 22*‖s‖ := by linarith [norm_le_norm_sub_add w s]
  have h₁ := norm_pos_iff.mp hs
  have h₂ := norm_pos_iff.mp hw
  have heq : (n:ℂ)/s - (n:ℂ)/w = n*(w-s)/(s*w) := by field_simp
  rw [heq,norm_div,norm_mul,
    Complex.norm_natCast,norm_mul,Complex.div_re,natCast_re,natCast_im,zero_mul,zero_div,add_zero,
    normSq_eq_norm_sq]
  field_simp
  have he : ‖w-s‖ * ‖w‖ ≤ 24*(‖s‖*w.re) := by
    refine (mul_le_mul hd hr hw.le (by positivity)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hy hs.le]
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]
lemma Disk.difference (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hc : ∀ y : ℝ, |y-t| ≤ 1 → ∀ x : ℝ, 1-2*δ ≤ x → F (point x y) ≠ 0)
    (hσ : 1-δ ≤ σ) (hσ' : σ ≤ 1+δ) :
    ‖logDeriv F (point σ t)‖ ≤ 25*‖logDeriv F (point (test δ) t)‖ + 9000000*B := by
  have hn := hc t (by simp) σ (by linarith)
  obtain ⟨Z,hZ,_,he⟩ := h.fraction
  let S := point σ t
  let U := point (test δ) t
  let part (v : ℂ) := ∑ z ∈ Z, (analyticOrderNatAt F z:ℂ)/(v-z)
  have ht := test_gt hd
  have hl := test_le hd'
  have h₁ : ‖logDeriv F S - part S‖ ≤ 325500*B :=
    he _ (outer_mem (by linarith) (by linarith) _) hn
  have h₂ : ‖logDeriv F U - part U‖ ≤ 325500*B :=
    he _ (outer_mem (by linarith) hl _) (h.free U ht)
  have hu := h.penalty ht hl (Z:=Z) (fun z hz => ((hZ z).mp hz).symm)
  have hp : ‖part S - part U‖ ≤ 24 * ∑ z ∈ Z, ((analyticOrderNatAt F z:ℂ)/(U-z)).re := by
    unfold part
    rw [mul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro z hz
    have hv := ((hZ z).mp hz).2
    refine pole_change _ hd ?_ ?_ ?_
    · by_contra! h₀
      have hx := (abs_re_le_norm _).trans_lt h₀
      have hy := (abs_im_le_norm _).trans_lt h₀
      rw [Complex.sub_re] at hx
      rw [Complex.sub_im] at hy
      change |σ-z.re| < δ at hx
      change |t-z.im| < δ at hy
      exact hc z.im (by rw [abs_sub_comm];linarith) z.re (by linarith [(abs_lt.mp hx).2]) hv
    · rw [Complex.sub_re]
      have hz' : z.re ≤ 1 := le_of_not_gt fun hz' => h.free z hz' hv
      change 20*δ ≤ test δ-z.re
      unfold test; linarith
    rw [sub_sub_sub_cancel_right,point_sub,norm_real,Real.norm_eq_abs,abs_le]
    unfold test
    constructor <;> linarith
  change ‖logDeriv F S‖ ≤ 25*‖logDeriv F U‖ + 9000000*B
  change (∑ z ∈ Z, ((analyticOrderNatAt F z:ℂ)/(U-z)).re) - (logDeriv F U).re ≤ _ at hu
  rw [norm_sub_rev] at h₂
  linarith only [h₁,h₂,hu,hp,h.size,Complex.re_le_norm (logDeriv F U),
    norm_le_norm_sub_add (logDeriv F S) (part S),norm_le_norm_sub_add (part S) (part U),
    norm_le_norm_sub_add (part U) (logDeriv F U)]
end GLPrime.Line
end
end

-- Strips.Avoid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
lemma Disk.avoid (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (ht : δ*B ≤ 1/1000000000000)
    (hc : (logDeriv F (point (test δ) t)).re ≤ 199/(4000*δ)) (hx : 1-δ/20 ≤ x) :
    F (point x t) ≠ 0 := by
  intro hz
  have hle : x ≤ 1 := le_of_not_gt fun h' => h.free _ h' hz
  have hz' : point x t ∈ closedBall (anchor t) (22/25*(2/5)) :=
    closedBall_subset_closedBall (by norm_num : (83:ℝ)/100*(2/5) ≤ 22/25*(2/5))
      (outer_mem (by linarith) (by linarith) _)
  have hp := h.penalty (test_gt hd) (test_le hd') (Z:={point x t})
    (by intro z H;rw [mem_singleton.mp H];exact ⟨hz,hz'⟩)
  have hn : (1:ℝ) ≤ analyticOrderNatAt F (point x t) :=
    by exact_mod_cast h.order (closedBall_subset_closedBall (by norm_num :
      (22:ℝ)/25*(2/5) ≤ 2/5) hz') hz
  rw [sum_singleton,point_sub,Complex.div_ofReal_re,Complex.natCast_re] at hp
  have hm : 20/(401*δ) ≤ analyticOrderNatAt F (point x t)/(test δ-x:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by unfold test;linarith)]
    unfold test
    nlinarith
  have hh : 20/(401*δ) ≤ 199/(4000*δ)+325500*B := by linarith only [hm,hc,hp]
  field_simp at hh
  nlinarith only [hh,ht]
lemma Fine.avoid (h : Fine F t B) (hd : 0 < δ)
    (hb : δ*B ≤ 1/1000000000000) (hc : (logDeriv F (point (test δ) t)).re ≤ 199/(4000*δ))
    (hx : 1-δ/20 ≤ x) : F (point x t) ≠ 0 := by
  obtain ⟨r,hr,_,h⟩ := h
  have hl := test_gt (div_pos hd hr)
  have hd' := thin hr h.size hd (by linarith only [hb])
  have he : (logDeriv (F ∘ contract r) (point (test (δ/r)) (t/r))).re ≤ 199/(4000*(δ/r)) := by
    rw [scaled_deriv hr (h.analytic _ (point_mem (by linarith) (test_le hd') _)),
      ← test_scaled hr,contract_offset hr,Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hc hr.le).trans_eq (by field_simp)
  have hx' : 1-(δ/r)/20 ≤ offset r x := by
    rw [offset]
    field_simp
    linarith
  have hb' : δ/r*(r*B) ≤ 1/1000000000000 := by rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'];exact hb
  have ht := h.avoid (div_pos hd hr) hd' hb' he hx'
  rw [Function.comp_apply,contract_offset hr] at ht
  exact ht
end GLPrime.Line
end
end

-- Strips.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
lemma Fine.diff (h : Fine F t B) (hd : 0 < δ) (hb : δ*B ≤ 1/100000000)
    (hc : ∀ y : ℝ, |y-t| ≤ 1 → ∀ x : ℝ, 1-2*δ ≤ x → F (point x y) ≠ 0)
    (hσ : 1-δ ≤ σ) (hσ' : σ ≤ 1+δ) :
    AnalyticAt ℂ F (point σ t) ∧ ‖logDeriv F (point σ t)‖ ≤
      25*‖logDeriv F (point (test δ) t)‖ + 9000000*B := by
  obtain ⟨r,hr,hr',h⟩ := h
  have hd' := thin hr h.size hd hb
  have hl : 1-δ/r ≤ offset r σ := by unfold offset;field_simp;linarith
  have hu : offset r σ ≤ 5/4 := by
    unfold offset
    have : (σ-1)/r ≤ δ/r := div_le_div_of_nonneg_right (by linarith) hr.le
    linarith
  have hh : offset r σ ≤ 1+δ/r := by unfold offset;field_simp;linarith
  have hv (y : ℝ) (hy : |y-t/r| ≤ 1) (x : ℝ) (hx : 1-2*(δ/r) ≤ x) :
      (F ∘ contract r) (point x y) ≠ 0 := by
    rw [Function.comp_apply,contract_at]
    refine hc _ ?_ _ ?_
    · have h' := mul_le_mul_of_nonneg_left hy hr.le
      rw [← abs_of_pos hr,← abs_mul,mul_sub,abs_of_pos hr,mul_div_cancel₀ _ hr.ne',mul_one] at h'
      exact h'.trans hr'
    · have h' := mul_le_mul_of_nonneg_left hx hr.le
      rw [mul_sub,mul_left_comm r 2,mul_div_cancel₀ _ hr.ne'] at h'
      linarith
  have he := h.difference (div_pos hd hr) hd' hv hl hh
  have ha := h.analytic _ (point_mem (by linarith) hu (t/r))
  have ht := h.analytic _ (point_mem (by linarith [test_gt (div_pos hd hr)]) (test_le hd') (t/r))
  have hf := recover hr ha
  rw [contract_offset hr] at hf
  rw [scaled_deriv hr ha,contract_offset hr,scaled_deriv hr ht,← test_scaled hr,contract_offset hr,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at he
  exact ⟨hf,le_of_mul_le_mul_left (by linarith only [he]) hr⟩
def Edge (F : ℂ → ℂ) (t δ K : ℝ) : Prop :=
  ∀ z : ℂ, |z.re-1| ≤ δ → |z.im-t| ≤ δ →
    AnalyticAt ℂ F z ∧ F z ≠ 0 ∧ ‖logDeriv F z‖ ≤ K/δ
lemma edge (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000000000)
    (h : ∀ u, |u-t| ≤ 2 → Fine F u B)
    (hle : ∀ u, |u-t| ≤ 2 → (logDeriv F (point (test (40*δ)) u)).re ≤ 199/(4000*(40*δ)))
    (hn : ∀ u, ‖logDeriv F (point (test δ) u)‖ ≤ K/δ) :
    Edge F t δ (25*K+1) := by
  intro z hx hy
  have hc (y : ℝ) (h₁ : |y-z.im| ≤ 1) (x : ℝ) (h₂ : 1-2*δ ≤ x) : F (point x y) ≠ 0 := by
    have hv : |y-t| ≤ 2 := by linarith [abs_sub_le y z.im t]
    exact (h y hv).avoid (by positivity : 0 < 40*δ) (by linarith) (hle _ hv) (by linarith)
  obtain ⟨ha,he⟩ := (h z.im (by linarith)).diff hδ (by linarith) hc
    (by linarith [(abs_le.mp hx).1] : 1-δ ≤ z.re) (by linarith [(abs_le.mp hx).2])
  have hv := hc z.im (by simp) z.re (by linarith [(abs_le.mp hx).1])
  refine ⟨ha,hv,he.trans ?_⟩
  have ht : 9000000*B ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hn _) (by norm_num : (0:ℝ) ≤ 25)) ht).trans_eq ?_
  ring
end GLPrime.Line
end
end

-- Strips.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
def Rigid (a : ℕ → ℂ) (C : ℝ) (m q : ℕ) :=
  ∃ F, Matches F a ∧ (∀ s : ℂ, 1 < s.re → s.re ≤ 5/4 → AnalyticAt ℂ F s) ∧
    ∀ t : ℝ, Fine F t (cost C 0 m q t)
namespace Series
lemma Model.rigid (h : Model a d C q) (hd : 0 < d) (hd' : d ≤ 1) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ A) (hp : ∀ n : ℕ, ¬n.Prime → a n = 0)
    (hk : 2*C+4*A/d+1 ≤ d*(K*((m:ℝ)+1)^0)) : Rigid a K m q := by
  obtain ⟨F,hf,he⟩ := h
  have hA := (norm_nonneg _).trans (ha 1)
  refine ⟨F,?_,?_,fun t => ⟨d,hd,hd',?_⟩⟩
  · intro s hs _
    have hv : F =ᶠ[𝓝 s] (Complex.exp ∘ LSeries a) :=
      (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
        fun z hz => he z hz
    rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
    exact log_deriv ha hp hs
  · intro z hz hz'
    exact (hf z ⟨by linarith,by linarith⟩).1
  have hw := mul_le_mul_of_nonneg_right hk (toll_pos q t).le
  have hu : 2*C*toll q t + 4*A/d + 1 ≤ d*cost K 0 m q t := by
    change _ ≤ d*(K*((m:ℝ)+1)^0*toll q t)
    linarith only [hw,le_mul_of_one_le_right (by positivity : 0 ≤ 4*A/d) (toll_base q t),
      toll_base q t]
  refine ⟨by linarith [show 0 ≤ 2*C*toll q t by have := toll_pos q t;positivity,
    show 0 ≤ 4*A/d by positivity],?_,?_,?_⟩
  · intro z hz
    exact (hf _ (strip_near hd hd' hz).1).1.comp (contract_analytic _ _)
  · intro z hz
    rw [Function.comp_apply,he _ (by rw [contract_re];nlinarith)]
    exact Complex.exp_ne_zero _
  intro z hz
  obtain ⟨hs,hz'⟩ := strip_near hd hd' hz
  refine (hf _ hs).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (center_lower hd he ha (hp _ Nat.not_prime_one) t) (Real.exp_pos _).le))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (toll_near q hz') hC])
end Series
end GLPrime.Line
end
end

-- Strips.Safe
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
open Series (toll toll_base toll_pos)
def Safe (a : ℕ → ℂ) (C : ℝ) (q : ℕ) :=
  ∀ u δ : ℝ, 0 < δ → δ*(C*toll q u) ≤ 1/10000000000000 →
    ∃ g : ℕ → ℝ, Upper (test δ) g (199/(4000*δ)) ∧ ∀ n, 0 ≤ g n + project a u n
lemma Safe.fall (h : Safe a C q) (hf : Matches F a) (ha : ∀ n, ‖a n‖ ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*(C*toll q u) ≤ 1/10000000000000) :
    (logDeriv F (point (test δ) u)).re ≤ 199/(4000*δ) := by
  obtain ⟨_,⟨x,h₁,h₂⟩,h₃⟩ := h u δ hd hb
  have hv := (h₁.add (hf.moment ha (test_gt hd) (test_le hd') u)).nn h₃
  linarith
lemma Safe.grow (h : Safe a C q) (hc : C ≤ D) : Safe a D q := by
  intro u δ hd hb
  exact h u δ hd ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (toll_pos q u).le) hd.le).trans hb)
def WeightBound (A : ℝ) :=
  ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (∑' n, weight σ n) ≤ 1/(σ-1)+A
lemma Matches.direct (hf : Matches F a) (ha : ∀ n, ‖a n‖ ≤ M)
    (hA : 0 < A) (hw : WeightBound A) (hd : 0 < δ) (hd' : δ ≤ 1/100) (u : ℝ) :
    ‖logDeriv F (point (test δ) u)‖ ≤ ((1+A)*M)/δ := by
  have he := test_gt hd
  have hs := test_le hd'
  rw [← norm_neg,hf _ he hs]
  have hm := (norm_nonneg _).trans (ha 0)
  refine (series_le he ha u).trans ((mul_le_mul_of_nonneg_right
    (hw _ he (by linarith)) hm).trans ?_)
  rw [test,add_sub_cancel_left]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd' hA.le,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' hA.le) hm, mul_nonneg hA.le hm]
lemma charge_near (q : ℕ) (hu : |u-t| ≤ 2) : toll q u ≤ 2*toll q t := by
  have hh : |u| ≤ |t|+2 := by linarith [abs_sub_abs_le_abs_sub u t]
  have hv := Real.log_le_log (by positivity : 0 < 2+|u|) (by linarith [abs_nonneg t] :
    2+|u| ≤ 2*(2+|t|))
  rw [Real.log_mul (by norm_num) (by positivity)] at hv
  have hx := toll_base q t
  unfold toll at hx ⊢
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
def radius (C : ℝ) (q : ℕ) (t : ℝ) := 1/(10^16*(C*toll q t))
lemma sized (hC : 1 ≤ C) (t : ℝ) (q : ℕ) :
    0 < radius C q t ∧ radius C q t ≤ 1/4000 ∧
    radius C q t * (2*(C*toll q t)) ≤ 1/1000000000000000 := by
  have h := one_le_mul_of_one_le_of_one_le hC (toll_base q t)
  have hp := zero_lt_one.trans_le h
  have := toll_pos q t
  rw [radius]
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by norm_num;linarith),?_⟩
  field_simp
  norm_num
def earned (A M : ℝ) := 25*((1+A)*M)+1
lemma Safe.edge (h : Safe a C q) (hC : 1 ≤ C) (ha : ∀ n, ‖a n‖ ≤ M)
    (hf : Matches F a) (hu : ∀ u, Fine F u (C*toll q u)) (hA : 0 < A)
    (hw : WeightBound A) (t : ℝ) : Edge F t (radius C q t) (earned A M) := by
  obtain ⟨h₁,h₂,h₃⟩ := sized hC t q
  have he (u : ℝ) (hs : |u-t| ≤ 2) : C*toll q u ≤ 2*(C*toll q t) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (charge_near q hs) (by linarith)
  refine GLPrime.Line.edge h₁ (by linarith) (by linarith only [h₃] :
    radius C q t * (2*(C*toll q t)) ≤ 1/100000000000000)
    (fun u hs => (hu u).grow (he u hs)) ?_ (hf.direct ha hA hw h₁ (by linarith))
  intro u hs
  exact h.fall hf ha (by positivity) (by linarith)
    (by linarith only [mul_le_mul_of_nonneg_left (he u hs) h₁.le,h₃])
end GLPrime.Line
end
end

-- Strips.Division
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
open Series (toll toll_base toll_pos)
def RightRegular (F : ℂ → ℂ) :=
   ∀ s : ℂ, 1 < s.re → s.re ≤ 5/4 → AnalyticAt ℂ F s
lemma Rigid.extract (h : Rigid a C m q) (hc : C ≤ D) :
    ∃ F, Matches F a ∧ RightRegular F ∧ ∀ t, Fine F t (D*toll q t) := by
  obtain ⟨F,hf,hr,hu⟩ := h
  refine ⟨F,hf,hr,fun t => (hu t).grow ?_⟩
  rw [cost,pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_right hc (toll_pos _ _).le
lemma earned_one (hA : 0 < A) (hM : 0 ≤ M) : 1 ≤ earned A M := by
  unfold earned
  exact le_add_of_nonneg_left (by positivity)
end GLPrime.Line
end
end

-- Strips.One
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
namespace Series
open OGP Satake
variable {k : ℕ} {χ : DirichletCharacter ℂ N}
theorem rigid_one (f : Form N k χ a) : ∃ C, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Rigid (sym N k a 1 ψ) C 1 q := by
  obtain ⟨P,hP,hN,_,ht⟩ := depleted f
  let _ : NeZero P := ⟨hP.ne'⟩
  have g := DM.Exclude.form (q:=P) f
  obtain ⟨B,hB,he⟩ := first_saving g
  obtain ⟨H,hH,hh⟩ := prime_bound f
  let d : ℝ := 1/4
  have hd : 0 < d := by norm_num [d]
  let C := 20*B/d+3+budget 4+2*(log P+1)*(H+1+4)
  have hC : 0 < C := by
    have := Real.log_natCast_nonneg P
    have := budget_nn 4
    unfold C
    positivity
  refine ⟨(2*C+4*(H+1)/d+1)/d,by positivity,fun q hq ψ => ?_⟩
  have hu := ht.first_euler g ψ
  have hz := hu.single (he q hq ψ) hB.le le_rfl
  have hw := sym_one_bound hH hh N ψ
  have hp (n : ℕ) (h : ¬n.Prime) : sym N k a 1 ψ n = 0 := by simp [sym,h]
  exact (hz.change le_rfl hP hq hu.bounded hw (same_one hN hP hq ψ)).rigid hd
    (by norm_num) hC.le hw hp (by rw [pow_zero,mul_one,mul_div_cancel₀ _ hd.ne'])
end Series
end GLPrime.Line
end
end

-- Strips.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
open Series (toll toll_base toll_pos)
open OGP HolShift
open Satake (P sym)
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
lemma sat_unit (z : ℂ) : ‖z / (‖z‖:ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _
lemma sym_bounded (hf : Form N k χ a) (m : ℕ) (ψ : DirichletCharacter ℂ q) :
    ∃ H : ℝ, ∀ n, ‖sym N k a m ψ n‖ ≤ H := by
  apply Satake.bounded (M:=m+1)
  filter_upwards [Satake.eventual_bound hf] with p h
  rw [sym]
  split
  next hp =>
    rw [norm_mul,Satake.term,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (by positivity) (ψ.norm_le_one _)).trans ?_
    rw [norm_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (sat_unit _))).trans (Satake.P_le (norm_nonneg _) (h hp.1) _)
  rw [norm_zero]; positivity
end GLPrime.Line
end
end

-- Strips.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
open Series (toll toll_base toll_pos)
open OGP HolShift
open Satake (P sym)
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
def evenAt (N k : ℕ) (a : ℕ → ℂ) (m : ℕ) :=
  project (sym N k a m (1:DirichletCharacter ℂ 1)) 0
lemma even_on (hp : p.Prime ∧ ¬p ∣ N) (i : ℕ) :
    evenAt N k a (2*i) p = P (absolute k a p) (2*i) := by
  rw [evenAt,project,Satake.sym_even,ite_eq_left hp,turn_zero,mul_one,ofReal_re]
def scalarX (z : ℂ) (ψ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :=
  ((z/(‖z‖:ℂ)*ψ p)*turn t p).re
lemma x_small (z : ℂ) (ψ : DirichletCharacter ℂ q) (t : ℝ) (hp : p.Prime) :
    |scalarX z ψ t p| ≤ 1 := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul,turn_unit t hp.pos,mul_one,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sat_unit _)).trans (ψ.norm_le_one _)
lemma odd_on (hp : p.Prime ∧ ¬p ∣ N) (h : m % 2 = 1) :
    project (sym N k a m ψ) t p =
      P (absolute k a p) m * scalarX (normalized k a p) ψ t p := by
  rw [project,sym,ite_eq_left hp,Satake.term,h,pow_one,mul_assoc,mul_assoc,
    Complex.re_ofReal_mul,← mul_assoc _ (ψ p) _]
  rfl
end GLPrime.Line
end
end

-- Strips.Prices
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
open Series (toll toll_base toll_pos)
open OGP HolShift
open Satake (P sym)
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
lemma Flexible.cap (h : Flexible a D 0 m q) (ha : ∀ n, ‖a n‖ ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000)
    (hc : D*toll q u ≤ B) : Upper (test δ) (project a u) (325500*B) := by
  obtain ⟨F,hf,hg⟩ := h
  refine ⟨_,hf.moment ha (test_gt hd) (test_le hd') u,?_⟩
  exact ((hg u).grow (by rw [cost,pow_zero,mul_one];exact hc : cost D 0 m q u ≤ B)).upper hd hb
lemma center_cost (hq : 0 < q) (u : ℝ) : toll 1 0 ≤ toll q u := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold toll
  rw [Nat.cast_one,abs_zero]
  gcongr
  exact abs_nonneg _
structure Small (δ B : ℝ) : Prop where
  pos : 0 < δ
  tiny : δ ≤ 1/100
  pay : δ*B ≤ 1/10000000000000
lemma small_of (hc : 1 ≤ C) (hd : 0 < δ) (he : δ*(C*toll q u) ≤ 1/10000000000000) :
    Small δ (C*toll q u) := by
  have h := le_mul_of_one_le_right hd.le (one_le_mul_of_one_le_of_one_le hc (toll_base q u))
  exact ⟨hd,by linarith,he⟩
lemma Small.constant (h : Small δ B) (ha : WeightBound A) (hA : A ≤ B) :
    Upper (test δ) (fun _ => 1) (1/(20*δ)+B) := by
  have hg := test_gt h.pos
  refine ⟨_,?_,(ha _ hg (by linarith [test_le h.tiny])).trans ?_⟩
  · simpa only [hasMoment,mul_one] using (weights hg).hasSum
  rw [test,add_sub_cancel_left]
  exact add_le_add le_rfl hA
lemma Small.even (h : Small δ (C*toll q u)) (hf : Form N k χ a) (hq : 0 < q)
    (ha : Flexible (sym N k a m (1 : DirichletCharacter ℂ 1)) D 0 m 1)
    (hD : 0 < D) (hc : D ≤ C) :
    Upper (test δ) (evenAt N k a m) (325500*(C*toll q u)) := by
  obtain ⟨H,hH⟩ := sym_bounded hf m (1:DirichletCharacter ℂ 1)
  exact ha.cap hH h.pos h.tiny (by linarith [h.pay])
    (mul_le_mul hc (center_cost hq u) (toll_pos _ _).le (by linarith))
end GLPrime.Line
end
end

-- Square.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
open Outer (bandwidth bandwidth_pos)
variable {D : ℝ}
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
open GLPrime.Line
open GLPrime.Line.Series (InStrip Covered toll const_exp q_exp t_exp factor selected Model)
open Metric
variable {F G : ℂ → ℂ} {a₀ : ℕ → ℂ} {K A : ℝ}
open Goldbach
def Clean (b : ℕ) := ∀ p : ℕ, p.Prime → p < 4096 → p ∣ b
def plain (ψ : DirichletCharacter ℂ b) (n : ℕ) := ψ n
lemma clean_zero (h : Clean b) (ψ : DirichletCharacter ℂ b) : plain ψ 0 = 0 := by
  have ht := h 2 Nat.prime_two (by decide)
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_zero_left]
  intro he
  rw [he] at ht
  exact absurd ht (by decide)
lemma plain_power (h : Clean b) (hp : p.Prime) (hl : (p:ℝ) < 4096)
    (ψ : DirichletCharacter ℂ b) (hj : 0 < j) : plain ψ (p^j) = 0 := by
  have hd := h p hp (by exact_mod_cast hl)
  rw [plain,Nat.cast_pow,map_pow,Series.char_zero hp hd,zero_pow hj.ne']
lemma plain_euler (h : Clean b) (ψ : DirichletCharacter ℂ b) : Euler (plain ψ) 1 := by
  refine ⟨le_rfl,clean_zero h ψ,by simp [plain],fun _ _ _ => by simp [plain],
    fun p _ j => ?_,fun p hp hl j hj => plain_power h hp (by linarith) ψ hj,
    fun s hs => Series.bounded_sum (fun n => ψ.norm_le_one n) hs⟩
  rw [one_pow]
  exact ψ.norm_le_one _
lemma prime_power (m₀ : Datum) (ψ : DirichletCharacter ℂ b) (hp : p.Prime) (j : ℕ) :
    ‖coeffs m₀ ψ (p^j)‖ ≤ (16:ℝ)^j := by
  rw [coeffs,norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
  apply (mul_le_of_le_one_left (sq_nonneg _) (ψ.norm_le_one _)).trans
  have h : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast Nat.lt_pow_self (n:=j) (by decide : 1 < 2)
  rw [coeff_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (coeff_power m₀ hp j) 2).trans ?_
  refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) h 2) 2).trans_eq ?_
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul]
  norm_num
lemma square_euler (m₀ : Datum) (h : Clean b) (ψ : DirichletCharacter ℂ b) :
    Euler (coeffs m₀ ψ) 16 := by
  refine ⟨by norm_num,by simp [coeffs],by simp [coeffs,coeff_one],?_,fun _ hp => prime_power m₀ ψ hp,
    fun p hp hl j hj => ?_,fun s hs => ?_⟩
  · intro m n hm
    simp only [coeffs,Nat.cast_mul,map_mul,(coeff_mul m₀).map_mul_of_coprime hm,norm_mul,
      mul_pow,ofReal_mul]
    ring
  · rw [coeffs,show ψ ↑(p^j) = 0 from plain_power h hp (by linarith) ψ hj,zero_mul]
  rw [LSeriesSummable,← zterm_eq]
  exact zterm_sum m₀ ψ hs
lemma plain_eq [NeZero b] (ψ : DirichletCharacter ℂ b) (hs : 1 < s.re) :
    regularizedL ψ s = Series.factor (decide (ψ = 1)) s * LSeries (plain ψ) s := by
  have hz : s ≠ 1 := fun hu => by simp [hu] at hs
  rw [show LSeries (plain ψ) s = ψ.LFunction s from (ψ.LFunction_eq_LSeries hs).symm]
  by_cases he : ψ = 1
  · rw [regularizedL,ite_eq_left he,he,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz]
    simp [Series.factor]
  rw [regularizedL,ite_eq_right he]
  simp [Series.factor,he]
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Inequality
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
open Outer (bandwidth bandwidth_pos)
variable {D : ℝ}
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
open GLPrime.Line
open GLPrime.Line.Series (InStrip Covered toll const_exp q_exp t_exp factor selected Model)
open Metric
variable {F G : ℂ → ℂ} {a₀ : ℕ → ℂ} {K A : ℝ}
open Goldbach
open GLPrime.Line.Satake (P sym)
open HolShift (absolute absolute_nn)
open GLPrime.Line.Series (budget)
lemma even_step (x : ℝ) (n : ℕ) :
    P x (n+4) = (x^2-2)*P x (n+2)-P x n := by
  change x*(x*P x (n+2)-P x (n+1))-P x (n+2) = _
  rw [show P x (n+2) = x*P x (n+1)-P x n from rfl]
  ring
lemma p₂ (x : ℝ) : P x 2 = x^2-1 := by norm_num [P]; ring
lemma p₄ (x : ℝ) : P x 4 = (x^2)^2-3*x^2+1 := by
  rw [even_step x 0]; norm_num [P]; ring
lemma p₂_sq (x : ℝ) : P x 4 + P x 2 = P x 2 ^ 2-1 := by rw [p₂,p₄];ring
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
open Outer (bandwidth bandwidth_pos)
variable {D : ℝ}
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
open GLPrime.Line
open GLPrime.Line.Series (InStrip Covered toll const_exp q_exp t_exp factor selected Model)
open Metric
variable {F G : ℂ → ℂ} {a₀ : ℕ → ℂ} {K A : ℝ}
open Goldbach
open GLPrime.Line.Satake (P sym)
open HolShift (absolute absolute_nn)
open GLPrime.Line.Series (budget)
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
def values (m : ℕ) := sym m₀.L m₀.k m₀.c m ψ
def packet4 := values m₀ ψ 4 + values m₀ ψ 2
def core (p : ℕ) := absolute m₀.k m₀.c p
def good (p : ℕ) := p.Prime ∧ ¬p ∣ m₀.L
lemma core_nonneg (p : ℕ) : 0 ≤ core m₀ p := norm_nonneg _
lemma core_le (hp : good m₀ p) : core m₀ p ≤ 2 := m₀.good p hp.1 hp.2
lemma value_on (hp : good m₀ p) (hm : m % 2 = 0) :
    values m₀ ψ m p = (P (core m₀ p) m:ℂ) * ψ p := by
  unfold good at hp
  simp only [values,sym,ite_eq_left hp,Satake.term,hm,pow_zero,mul_one,core]
lemma packet_on (hp : good m₀ p) :
    packet4 m₀ ψ p = ((P (core m₀ p) 2 ^ 2-1:ℝ):ℂ) * ψ p := by
  rw [packet4,Pi.add_apply,value_on _ _ hp (by decide : 4 % 2 = 0),
    value_on _ _ hp (by decide : 2 % 2 = 0),← add_mul,← ofReal_add,p₂_sq]
lemma coeff_prime (hp : p.Prime) : coeff m₀ p = (P (core m₀ p) 2:ℂ) := by
  rw [coeff_eq,Periodic.A_prime _ _ m₀.form hp,p₂,ofReal_sub,ofReal_one]
  rfl
lemma selected_on (hp : p.Prime) :
    selected (coeffs m₀ ψ) p = ψ p * ((P (core m₀ p) 2 ^ 2:ℝ):ℂ) := by
  rw [Series.selected,ite_eq_left hp,coeffs,coeff_prime _ hp,norm_real,Real.norm_eq_abs,sq_abs]
lemma values_bound (m n : ℕ) : ‖values m₀ ψ m n‖ ≤ (m:ℝ)+1 := by
  rw [values,sym]
  split
  next hp =>
    rw [norm_mul,Satake.term,norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (by positivity) (ψ.norm_le_one _)).trans
    apply (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (sat_unit _))).trans
    exact Satake.P_le (core_nonneg m₀ n) (core_le m₀ hp) m
  rw [norm_zero]; positivity
lemma packet_bound (n : ℕ) : ‖packet4 m₀ ψ n‖ ≤ 8 := by
  rw [packet4,Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (values_bound m₀ ψ 4 n)
    (values_bound m₀ ψ 2 n)).trans (by norm_num))
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Restore
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {D : ℝ}
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
open GLPrime.Line
open GLPrime.Line.Series (InStrip Covered toll const_exp q_exp t_exp factor selected Model)
open Metric
variable {F G : ℂ → ℂ} {a₀ : ℕ → ℂ} {K A : ℝ}
open Goldbach
open GLPrime.Line.Satake (P sym)
open HolShift (absolute absolute_nn)
open GLPrime.Line.Series (budget)
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open GLPrime.Line.Series (Fixed degree_two toll_base toll_pos inflated budget_nn)
variable {r₀ : ℕ}
lemma match_packet (hr : 0 < r₀) (hl : m₀.L ∣ r₀) (hb : 0 < b)
    (n : ℕ) (hn : n ∉ (r₀*b).primeFactors) :
    (selected (coeffs m₀ (inflated r₀ ψ)) - selected (plain (inflated r₀ ψ))) n =
      packet4 m₀ ψ n := by
  by_cases hp : n.Prime
  · have hc := hp.coprime_iff_not_dvd.mpr fun hh =>
      hn (Nat.mem_primeFactors.mpr ⟨hp,hh,(mul_pos hr hb).ne'⟩)
    have hd : good m₀ n := ⟨hp,hp.coprime_iff_not_dvd.mp
      (hc.of_dvd_right (hl.trans (dvd_mul_right r₀ b)))⟩
    have he : inflated r₀ ψ n = ψ n := Series.base_unit hc ψ
    rw [Pi.sub_apply,selected_on _ _ hp,selected,ite_eq_left hp,plain,he,packet_on _ _ hd,ofReal_sub,
      ofReal_one]
    ring
  simp [selected,packet4,values,sym,hp]
lemma large_modulus (m₀ : Datum) : ∃ r₀ : ℕ, 0 < r₀ ∧ m₀.L ∣ r₀ ∧
    ∀ b : ℕ, Select.Suitable m₀ (r₀*b) ∧ Clean (r₀*b) := by
  let R := 16*m₀.L^2
  have hs : Select.Suitable m₀ R := ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩
  have h0 : 0 < R := by have := NeZero.pos m₀.L; unfold R; positivity
  have h (j : ℕ) (hj : 4096 ≤ j) : ∃ r₀ : ℕ, 0 < r₀ ∧ m₀.L ∣ r₀ ∧
      ∀ b : ℕ, Select.Suitable m₀ (r₀*b) ∧ Clean (r₀*b) := by
    refine ⟨R*j.factorial,Nat.mul_pos h0 (Nat.factorial_pos j),
      dvd_mul_of_dvd_left (hs.level m₀) _,fun b => ⟨?_,?_⟩⟩
    · exact hs.enlarged m₀ ((dvd_mul_right R _).trans (dvd_mul_right _ _))
    intro p hp ht
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (ht.le.trans hj)) _) _
  exact h 4096 le_rfl
end GLPrime.Eisen.Quartic.Square
end
end

-- Mertens.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Mertens
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open OGP.Model OGP.Gain.Pairs
open Real (log exp)
variable {C K X A Y B σ δ : ℝ} {v : ℕ → ℂ} {F : ℂ → ℂ}
open OGP (wt Form)
open HolShift (absolute absolute_nn HasCM)
variable {c : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
open Square
theorem witness (hf : Form N k ξ c) (hn : ¬HasCM c) :
    ∃ m₀ : Datum, m₀.k = k ∧ ∀ᶠ n : ℕ in atTop, n.Prime → m₀.c n = c n := by
  obtain ⟨P,hP,_,_,m₀,_,hk,hc⟩ := datum_exists hf hn
  refine ⟨m₀,hk,?_⟩
  filter_upwards [eventually_gt_atTop P] with p hp h
  rw [hc,DM.Exclude.value c (h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hP hp))]
end GLPrime.Eisen.Quartic.Mertens
end
end

end Ogp01AnglesFixedProof
end SignedDelta
