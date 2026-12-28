import Conjectures.TriangleLogSaving.Rv01.PhaseAngles

noncomputable section
namespace TriangleRv01.Circle
open Complex Osc Low Finset
open scoped ComplexConjugate
variable {c : Case}

structure Component where
  z : ℂ
  th : ℂ
  u : ℂ

namespace Component
variable (b : Component)

def opp : Component := ⟨conj b.z,conj b.th,conj b.u⟩
def rate (m : ℝ) := ((m:ℂ)-b.z)*I
def amp (l : ℕ) (δ : ℝ) :=
  b.u * exp ((b.th+(δ:ℂ)-b.z*(Real.log l:ℂ))*I) / (Real.sqrt l:ℂ)

structure Fit (a : Plan c) : Prop where
  close : |b.z.re-a.e.center| ≤ 48
  narrow : c.H * |b.z.im| ≤ 5
  gamma : |b.th.im| ≤ 9
  weight : ‖b.u‖ ≤ c.H^100000

variable {b} {a : Plan c}

lemma Fit.opp (h : b.Fit a) : b.opp.Fit a := by
  refine ⟨h.close,?_,?_,?_⟩
  · simpa only [Component.opp,conj_im,abs_neg] using h.narrow
  · simpa only [Component.opp,conj_im,abs_neg] using h.gamma
  simpa only [Component.opp,norm_conj] using h.weight

lemma Fit.thin (h : b.Fit a) : |b.z.im| ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_right
    (show 100 ≤ c.H from a.e.legal.time.log) (abs_nonneg b.z.im)
  linarith only [hh,h.narrow]

lemma Fit.bounded (h : b.Fit a) : ‖b.rate a.e.center‖ ≤ 100 := by
  rw [rate,norm_mul,norm_I,mul_one]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re,sub_im,ofReal_im,ofReal_re,zero_sub,abs_neg,abs_sub_comm]
  linarith only [h.thin,h.close]

lemma Fit.growth (h : b.Fit a) : c.H * |(b.rate a.e.center).re| ≤ 5 := by
  simpa only [rate,mul_I_re,sub_im,ofReal_im,zero_sub,neg_neg] using h.narrow

lemma Fit.size (h : b.Fit a) {l : ℕ} (hl : l ∈ a.low) (δ : ℝ) :
    ‖b.amp l δ‖ ≤ Real.exp (3*c.Z) := by
  obtain ⟨hp,_,_,hu⟩ := a.low_mem.mp hl
  have hs : 1 ≤ Real.sqrt l := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
  rw [amp,norm_div,norm_mul,norm_exp,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_self (by positivity) hs).trans ?_
  have hz : -((b.th+(δ:ℂ)-b.z*(Real.log l:ℂ)).im) ≤ 9+c.Z := by
    simp only [sub_im,add_im,ofReal_im,ofReal_re,add_zero,mul_im,mul_zero,zero_add]
    have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.thin) (Real.log_natCast_nonneg l)
    linarith only [hh,hu,(neg_le_abs _).trans h.gamma]
  rw [mul_I_re]
  refine (mul_le_mul h.weight (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le
    (pow_nonneg a.D.H_pos.le _)).trans ?_
  rw [← Real.log_le_log_iff (mul_pos (pow_pos a.D.H_pos _) (Real.exp_pos _)) (Real.exp_pos _),
    Real.log_mul (pow_pos a.D.H_pos _).ne' (Real.exp_pos _).ne',Real.log_pow,
    Real.log_exp,Real.log_exp]
  push_cast
  have hx : 100010 ≤ Real.log c.H := by linarith only [a.D.log_lo]
  have hy := mul_le_mul_of_nonneg_right hx (Real.log_nonneg a.D.H_one)
  have ht := mul_le_mul_of_nonneg_right hx (sq_nonneg (Real.log c.H))
  rw [Case.Z]
  nlinarith only [hx,hy,ht,sq_nonneg (Real.log c.H)]

end Component

def component (c : Case) (z u : ℂ) : Component := ⟨z,Rsv.th c.G z,u⟩

lemma fit_at (a : Plan c) {j : ℕ} (hj : c.inside j)
    (he : a.e.center = peak c.t (c.E/c.K) j) {z u : ℂ} (hz : z ∈ c.sheetAt j)
    (hu : ‖u‖ ≤ c.H^100000) : (component c z u).Fit a := by
  have p := a.e.legal.time
  have hp := p.peak_inside (show j < c.K by have := hj.2; omega)
  have h₁ : |z.re-peak c.t (c.E/c.K) j| ≤ 3*(c.E/c.K) := hz.1
  have h₂ : |c.L*z.im| ≤ 5 := hz.2
  rw [abs_mul] at h₂
  have hl : c.H ≤ |c.L| := le_trans (by change Real.log c.K ≤ c.L; linarith [p.freq,p.log]) (le_abs_self _)
  have ht := (mul_le_mul_of_nonneg_right hl (abs_nonneg z.im)).trans h₂
  have hh : |z.re-peak c.t (c.E/c.K) j| ≤ 48 := by linarith [p.dy]
  have hq : Close c.K z := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hh
    refine ⟨p.large,p.log,by linarith [p.lo,hp.1],by linarith [p.hi,hp.2],?_⟩
    change |z.im| * c.H ≤ 8
    rw [mul_comm]
    linarith only [ht]
  exact ⟨by rw [he]; exact hh,ht,hq.psi_im a.e.legal.gamma,hu⟩

structure Scene (c : Case) where
  a : Plan c
  z : ℂ
  w : ℂ
  u : ℂ
  v : ℂ
  left : (component c z u).Fit a
  right : (component c w v).Fit a

namespace Scene
variable (s : Scene c)

def branch (i : Fin 4) : Component :=
  match i with
  | 0 => component c s.z s.u
  | 1 => (component c s.z s.u).opp
  | 2 => component c s.w s.v
  | 3 => (component c s.w s.v).opp

lemma branch_fit (i : Fin 4) : (s.branch i).Fit s.a := by
  match i with
  | 0 => exact s.left
  | 1 => exact s.left.opp
  | 2 => exact s.right
  | 3 => exact s.right.opp

def modes (x : Point c) : Modes c where
  s := s.a.low
  rates i := (s.branch i).rate s.a.e.center
  coeff l i := (s.branch i).amp l (s.a.bottom x l)
  mem _ hl := mem_Icc.mpr ⟨(s.a.low_mem.mp hl).1,(s.a.low_mem.mp hl).2.1⟩
  short _ hl := (s.a.low_mem.mp hl).2.2.2
  size _ hl i := (s.branch_fit i).size hl _
  bounded i := (s.branch_fit i).bounded
  growth i := (s.branch_fit i).growth

end Scene
end TriangleRv01.Circle
end
